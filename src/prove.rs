//! Lean proofs: Lean checks the file, and then tlala asks it what each proof rests on. Lean's own exit code is 0 for
//! a file whose proofs are `sorry`, or follow from an axiom that says what was to be proved.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The axioms that Lean's own library rests on.
const STANDARD: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Prints each theorem of the module `MODULE`, each axiom that something in it rests on and each module that it imports,
/// then a last line, without which the answer isn't whole. The module is loaded, not imported: its notations and names
/// would be this program's too.
const AUDIT: &str = r#"import Lean
open Lean Elab Command in
run_cmd do
  let env ← importModules #[{ module := `MODULE }] {}
  let some i := env.getModuleIdx? `MODULE | throwError "the module isn't there"
  let escape (s : String) := ((s.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n"
  let say (parts : List String) : IO Unit := IO.println ("\t".intercalate ("tlala" :: parts.map escape))
  liftCoreM <| withEnv env do
    for n in env.header.moduleData[i]!.constNames do
      let some c := env.find? n | continue
      if c matches .axiomInfo _ then continue
      let shown := toString ((privateToUserName? n).getD n)
      -- What Lean adds by itself, as a structure's `injEq`, has no place in the file.
      let kind := if (← findDeclarationRanges? n).isNone then "part" else if c matches .thmInfo _ && !env.isProjectionFn n then "theorem" else "def"
      say [kind, shown]
      for a in ← collectAxioms n do
        say ["rests", kind, shown, toString a]
  for m in env.header.moduleNames do
    unless m == `MODULE do
      say ["imports", toString m, (← IO.FS.realPath (← findOLean m)).toString]
  say ["end"]
"#;

/// A file whose proofs hold.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Proved {
    pub(crate) theorems: usize,
    pub(crate) axioms: BTreeSet<String>,
}

#[derive(Debug)]
pub(crate) enum Failure {
    Unreadable(std::io::Error),
    /// Lean isn't there, or didn't do what it was asked.
    Tool(String),
    /// Lean's errors.
    Wrong(String),
    /// Lean takes the file, but it doesn't prove what it says: why, a line for each reason.
    Unproved(Vec<String>),
}

/// Checks one `.lean` file. `allowed` names the axioms it may use beside Lean's own three.
pub(crate) fn prove(file: &Path, allowed: &[String]) -> Result<Proved, Failure> {
    let file = file.canonicalize().map_err(Failure::Unreadable)?;
    let text = std::fs::read(&file).map_err(Failure::Unreadable)?;
    let dir = Scratch::new().map_err(|e| Failure::Tool(format!("make a temporary directory: {e}")))?;
    // Its own name each time: a project may have a module of any other, which Lean would take for it.
    let module = dir.0.file_name().unwrap_or_default().to_string_lossy().replace('-', "_");
    let lean = Lean::find(&file, &dir.0)?;

    let compiled = dir.0.join(&module).with_extension("olean");
    let (ok, said) = lean.compile(&file, &compiled)?;
    if !ok {
        return Err(Failure::Wrong(said));
    }
    let unfinished = says_sorry(&said, &file);
    let mut why = left_out(&String::from_utf8_lossy(&text));
    let audit = dir.0.join("audit.lean");
    std::fs::write(&audit, AUDIT.replace("MODULE", &module)).map_err(|e| Failure::Tool(format!("{}: {e}", audit.display())))?;
    // Lean's kernel once more, on what was compiled: a tactic can put a theorem in without the kernel seeing it.
    // Beside the audit, as neither needs the other.
    let (audited, checked) = std::thread::scope(|s| {
        let checked = s.spawn(|| lean.run("leanchecker", &[OsStr::new(&module)]));
        let audited = lean.run("lean", &[audit.as_os_str()]);
        (audited, checked.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (ok, said) = audited?;
    if !ok {
        return Err(Failure::Tool(format!("Lean can't say what the proofs rest on:\n{said}")));
    }
    let (proved, imports) = judge(&said, allowed, &mut why)?;
    // The audit finds a `sorry` in all that has a name.
    if unfinished && why.is_empty() {
        why.push("something without a name in it is unfinished (`sorry`)".to_owned());
    }
    let mut checked = vec![checked?];
    let own: Vec<&OsStr> = imports.iter().filter(|(_, at)| lean.is_own(at)).map(|(m, _)| OsStr::new(m)).collect();
    if !own.is_empty() {
        checked.push(lean.run("leanchecker", &own)?);
    }
    for (_, said) in checked.iter().filter(|c| !c.0) {
        why.push(format!("leanchecker doesn't accept it:\n{}", said.trim_end()));
    }
    if why.is_empty() { Ok(proved) } else { Err(Failure::Unproved(why)) }
}

/// What in the text of a file Lean leaves nothing of in the compiled one, so that nothing can be said of it: an
/// `example`, and all that follows an `#exit`.
fn left_out(text: &str) -> Vec<String> {
    let is_word = |c: char| c.is_alphanumeric() || "_'!?".contains(c);
    let all: Vec<char> = text.chars().collect();
    let at = |i: usize| all.get(i).copied().unwrap_or('\0');
    let (mut i, mut line, mut why) = (0, 1, Vec::new());
    while i < all.len() {
        let from = i;
        match (all[i], at(i + 1)) {
            ('-', '-') => i += all[i..].iter().take_while(|&&c| c != '\n').count(),
            ('/', '-') => {
                let mut open = 1;
                i += 2;
                while open > 0 && i < all.len() {
                    let step = match (all[i], at(i + 1)) {
                        ('/', '-') => 1,
                        ('-', '/') => -1,
                        _ => 0,
                    };
                    open += step;
                    i += if step == 0 { 1 } else { 2 };
                }
            }
            ('"', _) => i = text_end(&all, i),
            ('«', _) => i += all[i..].iter().take_while(|&&c| c != '»').count() + 1,
            ('\'', '\\') => i += 3 + all[(i + 3).min(all.len())..].iter().take_while(|&&c| c != '\'').count() + 1,
            ('\'', _) if at(i + 2) == '\'' => i += 3,
            (c, _) if is_word(c) && c != '\'' => {
                i += all[i..].iter().take_while(|&&c| is_word(c)).count();
                let word: String = all[from..i].iter().collect();
                let before = from.checked_sub(1).map_or(' ', |b| all[b]);
                let marks = all[i..].iter().take_while(|&&c| c == '#').count();
                if word == "r" && at(i + marks) == '"' {
                    // A raw string ends at a quote with as many marks as it began with.
                    i += marks + 1;
                    while i < all.len() && !(all[i] == '"' && all[i + 1..].iter().take_while(|&&c| c == '#').count() >= marks) {
                        i += 1;
                    }
                    i += marks + 1;
                } else if word == "example" && !matches!(before, '.' | '`') {
                    why.push(format!("line {line}: an `example` has no name to ask what it rests on: make it a theorem"));
                } else if word == "exit" && before == '#' {
                    why.push(format!("line {line}: Lean reads nothing after `#exit`"));
                    return why;
                }
            }
            _ => i += 1,
        }
        i = i.min(all.len());
        line += all[from..i].iter().filter(|&&c| c == '\n').count();
    }
    why
}

/// Where the string that starts at `i` ends.
fn text_end(all: &[char], mut i: usize) -> usize {
    i += 1;
    while i < all.len() && all[i] != '"' {
        i += if all[i] == '\\' { 2 } else { 1 };
    }
    i + 1
}

/// The modules that a file imports, and the compiled file of each.
type Imports = Vec<(String, PathBuf)>;

/// Reads what the audit printed, and adds to `why` what is wrong with it.
fn judge(said: &str, allowed: &[String], why: &mut Vec<String>) -> Result<(Proved, Imports), Failure> {
    let mut proved = Proved { theorems: 0, axioms: BTreeSet::new() };
    let (mut named, mut parts, mut whole) = (BTreeMap::new(), BTreeMap::new(), false);
    let mut imports = Vec::new();
    for line in said.lines() {
        match line.split('\t').collect::<Vec<_>>()[..] {
            ["tlala", "theorem", _] => proved.theorems += 1,
            ["tlala", "def" | "part", _] => {}
            ["tlala", "rests", kind, name, axiom] => {
                if STANDARD.contains(&axiom) || allowed.iter().any(|a| a == axiom) {
                    proved.axioms.insert(axiom.to_owned());
                } else {
                    let to = if kind == "part" { &mut parts } else { &mut named };
                    to.entry(name).or_insert_with(Vec::new).push(axiom);
                }
            }
            ["tlala", "imports", module, at] => imports.push((module.to_owned(), PathBuf::from(at))),
            ["tlala", "end"] => whole = true,
            _ => return Err(Failure::Tool(format!("Lean says something else than what the proofs rest on:\n{line}"))),
        }
    }
    if !whole {
        return Err(Failure::Tool(format!("Lean didn't finish saying what the proofs rest on:\n{said}")));
    }
    // Lean's own parts of a proof only repeat what is said of the proof.
    let bad = if named.is_empty() { parts } else { named };
    for (name, axioms) in bad {
        for axiom in axioms {
            why.push(match axiom {
                "sorryAx" => format!("`{name}` rests on `sorry`"),
                _ => format!("`{name}` rests on the axiom `{axiom}`"),
            });
        }
    }
    if proved.theorems == 0 {
        why.push("it has no theorem".to_owned());
    }
    Ok((proved, imports))
}

/// Whether Lean warned of an unfinished proof in `file`: Lake repeats the warnings of the files it imports. How the
/// word is quoted differs between versions.
fn says_sorry(said: &str, file: &Path) -> bool {
    let start = format!("{}:", file.display());
    said.lines().any(|l| l.starts_with(&start) && l.contains("declaration uses") && l.contains("sorry"))
}

/// The Lake project a file is in: the nearest directory above it with a lakefile.
fn project(file: &Path) -> Option<PathBuf> {
    let has = |d: &&Path| d.join("lakefile.toml").is_file() || d.join("lakefile.lean").is_file();
    file.ancestors().skip(1).find(has).map(Path::to_owned)
}

struct Lean<'a> {
    /// Where the Lean that the file's directory asks for is installed.
    prefix: PathBuf,
    /// Where Lean runs: in the project, or beside the file.
    dir: PathBuf,
    in_project: bool,
    /// Where the compiled file goes, and all else that is made.
    out: &'a Path,
    /// Where Lean looks for modules: first in `out`.
    path: OsString,
}

impl<'a> Lean<'a> {
    fn find(file: &Path, out: &'a Path) -> Result<Self, Failure> {
        let project = project(file);
        let in_project = project.is_some();
        let dir = project.or_else(|| file.parent().map(Path::to_owned)).unwrap_or_else(|| PathBuf::from("/"));
        // elan goes by the directory, and gets that Lean first if it isn't there: what it says of that is shown as it comes.
        let mut c = Command::new("lean");
        c.arg("--print-prefix").current_dir(&dir).stderr(Stdio::inherit());
        let (ok, prefix) = said(c)?;
        if !ok || prefix.trim().is_empty() {
            return Err(Failure::Tool(format!("the Lean that {} asks for doesn't run", dir.display())));
        }
        let mut lean = Self { prefix: PathBuf::from(prefix.trim()), dir, in_project, out, path: OsString::new() };
        for program in ["lean", "leanchecker"].into_iter().chain(in_project.then_some("lake")) {
            if !lean.program(program).is_file() {
                return Err(Failure::Tool(format!("the Lean in {} has no `{program}`: use a newer one", lean.prefix.display())));
            }
        }
        let old = if in_project {
            let mut c = lean.command("lake");
            c.arg("env");
            let (ok, all) = said(c)?;
            let path = all.lines().find_map(|l| l.strip_prefix("LEAN_PATH=")).filter(|_| ok);
            OsString::from(path.ok_or_else(|| Failure::Tool(format!("Lake can't read the project:\n{all}")))?)
        } else {
            std::env::var_os("LEAN_PATH").unwrap_or_default()
        };
        let dirs = std::iter::once(out.to_owned()).chain(std::env::split_paths(&old).filter(|p| p != Path::new("")));
        lean.path = std::env::join_paths(dirs).map_err(|e| Failure::Tool(format!("LEAN_PATH: {e}")))?;
        Ok(lean)
    }

    fn program(&self, name: &str) -> PathBuf {
        self.prefix.join("bin").join(format!("{name}{}", std::env::consts::EXE_SUFFIX))
    }

    fn command(&self, program: &str) -> Command {
        let mut c = Command::new(self.program(program));
        // `lake lean` leaves a file in the temporary directory.
        c.current_dir(&self.dir).env("TMPDIR", self.out).env("LEAN_SYSROOT", &self.prefix);
        c
    }

    /// Compiles the file; in a project, builds what it imports first.
    fn compile(&self, file: &Path, to: &Path) -> Result<(bool, String), Failure> {
        let mut c = if self.in_project {
            let mut c = self.command("lake");
            c.arg("lean").arg(file).arg("--");
            c
        } else {
            let mut c = self.command("lean");
            c.arg(file);
            c
        };
        c.arg("-o").arg(to);
        said(c)
    }

    /// Runs one of Lean's programs where it finds the compiled file, and in a project what that imports.
    fn run(&self, program: &str, args: &[&OsStr]) -> Result<(bool, String), Failure> {
        let mut c = self.command(program);
        c.args(args).env("LEAN_PATH", &self.path);
        said(c)
    }

    /// Whether a compiled file is neither Lean's own nor of a package that Lake got.
    fn is_own(&self, compiled: &Path) -> bool {
        let lean = self.prefix.canonicalize().unwrap_or_else(|_| self.prefix.clone());
        let names: Vec<_> = compiled.iter().collect();
        !compiled.starts_with(lean) && !names.windows(2).any(|w| w == [".lake", "packages"])
    }
}

/// Runs a program: whether it ended well, and what it said.
fn said(mut c: Command) -> Result<(bool, String), Failure> {
    let name = Path::new(c.get_program()).file_name().unwrap_or_default().to_string_lossy().into_owned();
    let out = c.stdin(Stdio::null()).output().map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => Failure::Tool(format!("`{name}` isn't on the PATH: install Lean (https://lean-lang.org/install)")),
        _ => Failure::Tool(format!("{name}: {e}")),
    })?;
    let mut said = String::from_utf8_lossy(&out.stdout).into_owned();
    said.push_str(&String::from_utf8_lossy(&out.stderr));
    match out.status.code() {
        Some(code) => Ok((code == 0, said)),
        None => Err(Failure::Tool(format!("{name} was stopped: {}\n{said}", out.status))),
    }
}

/// A directory of its own, removed at the end.
struct Scratch(PathBuf);

impl Scratch {
    #[expect(clippy::disallowed_methods, reason = "the rule is for tests, which set TMPDIR for this")]
    fn new() -> std::io::Result<Self> {
        let base = std::env::temp_dir().canonicalize()?;
        let pid = std::process::id();
        let mut n = 0_u32;
        loop {
            let dir = base.join(format!("tlala-prove-{pid}-{n}"));
            match std::fs::create_dir(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && n < 1000 => n += 1,
                Err(e) => return Err(e),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::{Failure, judge, left_out, says_sorry};
    use std::path::Path;

    fn why(said: &str, allowed: &[&str]) -> (usize, Vec<String>) {
        let mut why = Vec::new();
        let allowed: Vec<String> = allowed.iter().map(|&a| a.to_owned()).collect();
        let (proved, _) = judge(said, &allowed, &mut why).expect("a whole answer");
        (proved.theorems, why)
    }

    #[test]
    fn leans_own_axioms_are_fine_and_others_only_when_allowed() {
        let said = "tlala\ttheorem\ta\ntlala\trests\ttheorem\ta\tpropext\ntlala\trests\ttheorem\ta\tmine\ntlala\tend\n";
        assert_eq!(why(said, &["mine"]), (1, vec![]));
        assert_eq!(why(said, &[]), (1, vec!["`a` rests on the axiom `mine`".to_owned()]));
    }

    #[test]
    fn parts_of_a_proof_are_named_only_when_nothing_else_is() {
        let part = "tlala\trests\tpart\ta._proof_1\tsorryAx\n";
        let all = format!("tlala\ttheorem\ta\n{part}tlala\trests\ttheorem\ta\tsorryAx\ntlala\tend\n");
        assert_eq!(why(&all, &[]).1, ["`a` rests on `sorry`"]);
        let only = format!("tlala\ttheorem\ta\n{part}tlala\tend\n");
        assert_eq!(why(&only, &[]).1, ["`a._proof_1` rests on `sorry`"]);
    }

    #[test]
    fn no_theorem_is_not_a_proof() {
        assert_eq!(why("tlala\tdef\tf\ntlala\tend\n", &[]), (0, vec!["it has no theorem".to_owned()]));
    }

    #[test]
    fn an_answer_that_stops_short_is_not_one() {
        for said in ["tlala\ttheorem\ta\n", "tlala\ttheorem\ta\tb\ntlala\tend\n", "tlala\tend\nmore\n"] {
            assert!(matches!(judge(said, &[], &mut Vec::new()), Err(Failure::Tool(_))), "{said}");
        }
    }

    #[test]
    fn what_lean_leaves_nothing_of_is_found_in_the_text() {
        for (text, lines) in [
            ("theorem a : p := h\nexample : q := h\n", &[2][..]),
            ("open X in example : q := h\nprivate def b := 1\n@[simp] example : q := h", &[1, 3]),
            ("/-- An example /- of -/ two -/\ntheorem a : p := h -- example\n", &[]),
            ("def s := \"an \\\" example\" ++ r#\"\" example\"#\ndef c := '\"'\nexample : q := h", &[3]),
            ("def c := ['\\'', '\\\\', '\\n', '\\x22']\nexample : q := h", &[2]),
            ("def x' := `example\ndef Y.example := «example»\ndef examples := example_1", &[]),
            ("theorem a : p := h\n\n#exit\nexample : q := h", &[3]),
            ("#eval 1\ndef exit := 2", &[]),
        ] {
            let why = left_out(text);
            let starts: Vec<String> = lines.iter().map(|l| format!("line {l}: ")).collect();
            assert!(why.len() == lines.len() && why.iter().zip(&starts).all(|(w, s)| w.starts_with(s.as_str())), "{text}: {why:?}");
        }
    }

    #[test]
    fn the_warning_of_either_lean_is_seen() {
        let of_a = |said| says_sorry(said, Path::new("/p/A.lean"));
        assert!(of_a("/p/A.lean:1:8: warning: declaration uses `sorry`"));
        assert!(of_a("/p/A.lean:1:8: warning: declaration uses 'sorry'"));
        assert!(!of_a("/p/A.lean:1:8: warning: unused variable `sorry`"));
        assert!(!of_a("warning: B.lean:1:8: declaration uses `sorry`"));
    }
}
