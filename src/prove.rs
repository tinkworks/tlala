//! Lean proofs: Lean checks the file, and then tlala asks it what each proof rests on. Lean's own exit code is 0 for
//! a file whose proofs are `sorry`, or follow from an axiom that says what was to be proved.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The axioms that Lean's own library rests on.
const STANDARD: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Compiles a file as `lean -o` does, and writes down what Lean leaves nothing of in the compiled file: each `example`, and
/// an `#exit`. Its arguments: the file, where to write the compiled one and the notes, and how Lake sets the file up.
///
/// Lean itself says which commands it comes to, as no scan of the text can: a file may add to Lean's syntax. Lean's table of
/// what elaborates each kind of command gets an entry before its own, which looks at the command and passes it on. So it sees
/// each one, also what a macro of any file writes and what is below another command, and nothing is elaborated twice.
/// `Lean.runFrontend` is all that `lean` itself runs, and 1025 the trust level it runs it with.
const COMPILE: &str = r#"module
import Lean.Elab.Frontend
open Lean Elab Command

public unsafe def main (args : List String) : IO UInt32 := do
  let file :: compiled :: notes :: setup := args | throw (IO.userError "tlala: too few arguments")
  let seen ← IO.mkRef #[]
  let look (kind : Name) (what : String) (find : Syntax → Array Syntax) :=
    commandElabAttribute.addBuiltin kind `tlala fun stx => do
      for found in find stx do
        -- What a macro writes is where the macro is used.
        let pos := (found.getPos?.orElse fun _ => stx.getPos?).getD (← read).cmdPos
        let line := ((← getFileMap).toPosition pos).line
        seen.modify (·.push s!"tlala\t{what}\t{line}\n")
      throwUnsupportedSyntax
  let examples (all : Array Syntax) := all.filter (·[1].isOfKind ``Parser.Command.example)
  look ``Parser.Command.declaration "example" fun stx => examples #[stx]
  look ``Parser.Command.mutual "example" fun stx => examples stx[1].getArgs
  look ``Parser.Command.exit "exit" fun stx => #[stx]
  look ``Parser.Command.eoi "end" fun stx => #[stx]
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let setup? ← setup.head?.mapM (ModuleSetup.load ·)
  let name := (setup?.map (·.name)).getD (.mkSimple ((file : System.FilePath).fileStem.getD "_stdin"))
  let text := String.fromUTF8Lossy (← IO.FS.readBinFile file)
  let env? ← runFrontend text {} file name (trustLevel := 1025) (oleanFileName? := some compiled) (setup? := setup?)
  IO.FS.writeFile notes (String.join (← seen.get).toList)
  IO.Process.exit (if env?.isSome then 0 else 1)
"#;

/// Prints each theorem of the module `MODULE`, each axiom that something in it rests on, each module that it imports,
/// also through others, and where Lake keeps each package it got, then a last line, without which the answer isn't whole.
/// The module is loaded, not imported: its notations and names would be this program's too.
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
      let at_ ← findOLean m
      let root := m.components.foldl (fun p _ => p.parent.getD p) at_
      say ["imports", toString m, toString m.getRoot, root.toString, at_.toString, (← IO.FS.realPath at_).toString]
  if let .ok text ← (IO.FS.readFile "lake-manifest.json").toBaseIO then
    let .ok manifest := Json.parse text | throwError "lake-manifest.json isn't JSON"
    let dir := (manifest.getObjValAs? String "packagesDir").toOption.getD ".lake/packages"
    for p in ((manifest.getObjValAs? (Array Json) "packages").toOption.getD #[]) do
      if let (.ok "git", .ok name) := (p.getObjValAs? String "type", p.getObjValAs? Name "name") then
        if let .ok at_ ← (IO.FS.realPath (System.FilePath.mk dir / name.toString (escape := false))).toBaseIO then
          say ["package", at_.toString]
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
    /// The file's name doesn't end in `.lean`.
    NotLean,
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
    let is_lean = file.extension() == Some(OsStr::new("lean"));
    let file = file.canonicalize().map_err(Failure::Unreadable)?;
    std::fs::read(&file).map_err(Failure::Unreadable)?;
    if !is_lean {
        return Err(Failure::NotLean);
    }
    let dir = Scratch::new().map_err(|e| Failure::Tool(format!("make a temporary directory: {e}")))?;
    // Its own name each time: a project may have a module of any other, which Lean would take for it.
    let module = dir.0.file_name().unwrap_or_default().to_string_lossy().replace('-', "_");
    let lean = Lean::find(&file, &dir.0)?;

    let compiled = dir.0.join(&module).with_extension("olean");
    let notes = dir.0.join("notes");
    let (ok, said) = lean.compile(&file, &compiled, &notes)?;
    if !ok {
        return Err(Failure::Wrong(said));
    }
    let unfinished = says_sorry(&said, &file);
    let mut why = left_out(&std::fs::read_to_string(&notes).unwrap_or_default())?;
    let audit = dir.0.join("audit.lean");
    write(&audit, &AUDIT.replace("MODULE", &module))?;
    // Lean's kernel once more, on what was compiled: a tactic can put a theorem in without the kernel seeing it.
    // Beside the audit, as neither needs the other.
    let (audited, checked) = std::thread::scope(|s| {
        let checked = s.spawn(|| lean.run("leanchecker", &[OsStr::new(&module)], &lean.path));
        let audited = lean.run("lean", &[audit.as_os_str()], &lean.path);
        (audited, checked.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (ok, said) = audited?;
    if !ok {
        return Err(Failure::Tool(format!("Lean can't say what the proofs rest on:\n{said}")));
    }
    let Audit { proved, imports, packages } = judge(&said, allowed, &mut why)?;
    // The audit finds a `sorry` in all that has a name.
    if unfinished && why.is_empty() {
        why.push("something without a name in it is unfinished (`sorry`)".to_owned());
    }
    for (ok, said) in [checked?, lean.check_imports(&imports, &packages)?] {
        if !ok {
            why.push(format!("leanchecker doesn't accept it:\n{}", said.trim_end()));
        }
    }
    if why.is_empty() { Ok(proved) } else { Err(Failure::Unproved(why)) }
}

/// Reads the notes that `COMPILE` took: what there is in the file that nothing can be said of, as the compiled one has
/// nothing of it.
fn left_out(notes: &str) -> Result<Vec<String>, Failure> {
    let (mut why, mut exit, mut whole) = (Vec::new(), None, false);
    for note in notes.lines() {
        match note.split('\t').collect::<Vec<_>>()[..] {
            ["tlala", "example", line] => {
                let example = format!("line {line}: an `example` has no name to ask what it rests on: make it a theorem");
                // A macro may write several.
                if why.last() != Some(&example) {
                    why.push(example);
                }
            }
            ["tlala", "exit", line] => exit = Some(line),
            ["tlala", "end", _] => whole = true,
            _ => return Err(Failure::Tool(format!("Lean says something else than what is in the file:\n{note}"))),
        }
    }
    // Lean stops at an `#exit`, but not at one that a macro writes.
    match (whole, exit) {
        (true, _) => {}
        (false, Some(line)) => why.push(format!("line {line}: Lean reads nothing after `#exit`")),
        (false, None) => return Err(Failure::Tool("Lean didn't say that it read the file to its end".to_owned())),
    }
    Ok(why)
}

fn write(path: &Path, text: &str) -> Result<(), Failure> {
    std::fs::write(path, text).map_err(|e| Failure::Tool(format!("{}: {e}", path.display())))
}

/// A module that the file imports, itself or through others.
struct Import {
    module: String,
    /// The first part of its name.
    top: String,
    /// The directory of the search path that it was found in, its compiled file there, and where that really is.
    root: PathBuf,
    compiled: PathBuf,
    real: PathBuf,
}

/// What the audit printed.
struct Audit {
    proved: Proved,
    imports: Vec<Import>,
    /// Where the packages are that Lake got from elsewhere, by the project's manifest. One at a path of its own isn't one.
    packages: Vec<PathBuf>,
}

/// Reads what the audit printed, and adds to `why` what is wrong with it.
fn judge(said: &str, allowed: &[String], why: &mut Vec<String>) -> Result<Audit, Failure> {
    let mut proved = Proved { theorems: 0, axioms: BTreeSet::new() };
    let (mut named, mut parts, mut whole) = (BTreeMap::new(), BTreeMap::new(), false);
    let (mut imports, mut packages) = (Vec::new(), Vec::new());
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
            ["tlala", "imports", module, top, root, compiled, real] => imports.push(Import {
                module: module.to_owned(),
                top: top.to_owned(),
                root: root.into(),
                compiled: compiled.into(),
                real: real.into(),
            }),
            ["tlala", "package", at] => packages.push(at.into()),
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
    Ok(Audit { proved, imports, packages })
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
    /// The caller's `LEAN_PATH`, from the root: Lean runs elsewhere.
    given: OsString,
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
        let here = std::env::current_dir().map_err(|e| Failure::Tool(format!("the current directory: {e}")))?;
        let given = std::env::var_os("LEAN_PATH").unwrap_or_default();
        let given = search_path(std::env::split_paths(&given).filter(|p| p != Path::new("")).map(|p| here.join(p)))?;
        let mut lean = Self { prefix: PathBuf::from(prefix.trim()), dir, in_project, out, path: OsString::new(), given };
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
            lean.given.clone()
        };
        let old = std::env::split_paths(&old).filter(|p| p != Path::new("")).map(|p| lean.dir.join(p));
        lean.path = search_path(std::iter::once(out.to_owned()).chain(old))?;
        Ok(lean)
    }

    fn program(&self, name: &str) -> PathBuf {
        self.prefix.join("bin").join(format!("{name}{}", std::env::consts::EXE_SUFFIX))
    }

    fn command(&self, program: &str) -> Command {
        let mut c = Command::new(self.program(program));
        // Nothing that they make stays behind.
        c.current_dir(&self.dir).env("TMPDIR", self.out).env("LEAN_SYSROOT", &self.prefix).env_remove("LEAN_PATH");
        // An empty one would name the directory that Lean runs in.
        if !self.given.is_empty() {
            c.env("LEAN_PATH", &self.given);
        }
        c
    }

    /// Compiles the file; in a project, builds what it imports first. What Lean leaves out goes to `notes`.
    fn compile(&self, file: &Path, to: &Path, notes: &Path) -> Result<(bool, String), Failure> {
        let program = self.out.join("compile.lean");
        write(&program, COMPILE)?;
        let mut args = vec![OsStr::new("--run"), program.as_os_str(), file.as_os_str(), to.as_os_str(), notes.as_os_str()];
        let setup = self.out.join("setup.json");
        if self.in_project {
            // What Lake answers Lean's language server when it opens the file.
            let mut c = self.command("lake");
            c.arg("setup-file").arg(file);
            let (ok, answer, log) = output(c)?;
            if !ok {
                return Ok((false, answer + &log));
            }
            write(&setup, &answer)?;
            args.push(setup.as_os_str());
        }
        self.run("lean", &args, &self.path)
    }

    /// Runs one of Lean's programs where it finds the modules in `path`.
    fn run(&self, program: &str, args: &[&OsStr], path: &OsStr) -> Result<(bool, String), Failure> {
        let mut c = self.command(program);
        c.args(args).env("LEAN_PATH", path);
        said(c)
    }

    /// Has leanchecker check those of the imported modules that are neither Lean's own nor of a package that Lake got.
    ///
    /// Asked for a module `A`, leanchecker checks each `A.B` too that it finds, though nothing may import that, and it may be
    /// left from an earlier build. So it finds only what is imported: a directory made for it holds those modules, and of
    /// the search path only what the packages need is left.
    fn check_imports(&self, imports: &[Import], packages: &[PathBuf]) -> Result<(bool, String), Failure> {
        let lean = self.prefix.canonicalize().unwrap_or_else(|_| self.prefix.clone());
        let made = self.out.join("imports");
        let (mut path, mut own, mut tops) = (vec![made.clone()], Vec::new(), BTreeSet::new());
        for i in imports.iter().filter(|i| !i.real.starts_with(&lean)) {
            if self.in_project && packages.iter().any(|p| i.real.starts_with(p)) {
                if !path.contains(&i.root) {
                    path.push(i.root.clone());
                }
                continue;
            }
            let failed = |e: &dyn std::fmt::Display| Failure::Tool(format!("{}: {e}", i.compiled.display()));
            put(&i.compiled, &made.join(i.compiled.strip_prefix(&i.root).map_err(|e| failed(&e))?)).map_err(|e| failed(&e))?;
            own.push(&i.module);
            tops.insert(OsStr::new(&i.top));
        }
        if own.is_empty() {
            return Ok((true, String::new()));
        }
        // It goes through all it finds for each name it is given: the first parts are few. It says what it checked.
        let args: Vec<&OsStr> = std::iter::once(OsStr::new("-v")).chain(tops).collect();
        let (ok, said) = self.run("leanchecker", &args, &search_path(path)?)?;
        let done: BTreeSet<&str> = said.lines().filter_map(|l| l.strip_prefix("replaying ")).collect();
        match own.iter().find(|m| ok && !done.contains(m.as_str())) {
            Some(module) => Err(Failure::Tool(format!("leanchecker didn't check `{module}`, which the file imports:\n{said}"))),
            None => Ok((ok, said.lines().filter(|l| !l.starts_with("replaying ")).collect::<Vec<_>>().join("\n"))),
        }
    }
}

/// Puts a compiled module, all its parts, in another place. No symbolic link: leanchecker goes by where a file really is.
fn put(compiled: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to.parent().unwrap_or(to))?;
    for part in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] {
        // A module's own name may have a dot in it, but this is the last.
        let from = match compiled.with_extension(part).canonicalize() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && part != "olean" => continue,
            from => from?,
        };
        let to = to.with_extension(part);
        // Another file system can't share the file.
        std::fs::hard_link(&from, &to).or_else(|_| std::fs::copy(&from, &to).map(drop))?;
    }
    Ok(())
}

fn search_path(dirs: impl IntoIterator<Item = PathBuf>) -> Result<OsString, Failure> {
    std::env::join_paths(dirs).map_err(|e| Failure::Tool(format!("LEAN_PATH: {e}")))
}

/// Runs a program: whether it ended well, and what it said.
fn said(c: Command) -> Result<(bool, String), Failure> {
    output(c).map(|(ok, out, err)| (ok, out + &err))
}

/// As `said`, with what it wrote to its standard output and to its error output apart.
fn output(mut c: Command) -> Result<(bool, String, String), Failure> {
    let name = Path::new(c.get_program()).file_name().unwrap_or_default().to_string_lossy().into_owned();
    let out = c.stdin(Stdio::null()).output().map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => Failure::Tool(format!("`{name}` isn't on the PATH: install Lean (https://lean-lang.org/install)")),
        _ => Failure::Tool(format!("{name}: {e}")),
    })?;
    let (said, err) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
    match out.status.code() {
        Some(code) => Ok((code == 0, said, err)),
        None => Err(Failure::Tool(format!("{name} was stopped: {}\n{said}{err}", out.status))),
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
        let audit = judge(said, &allowed, &mut why).expect("a whole answer");
        (audit.proved.theorems, why)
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
    fn what_lean_leaves_out_is_refused_and_so_is_no_answer() {
        for (notes, lines) in [
            ("tlala\tend\t2\n", &[][..]),
            ("tlala\texample\t2\ntlala\texample\t9\ntlala\tend\t10\n", &[2, 9]),
            ("tlala\texample\t2\ntlala\texit\t3\n", &[2, 3]),
            // One that a macro wrote: Lean read on.
            ("tlala\texit\t3\ntlala\tend\t10\n", &[]),
        ] {
            let why = left_out(notes).expect("a whole answer");
            let starts: Vec<String> = lines.iter().map(|l| format!("line {l}: ")).collect();
            assert!(why.len() == lines.len() && why.iter().zip(&starts).all(|(w, s)| w.starts_with(s.as_str())), "{notes}: {why:?}");
        }
        for notes in ["", "tlala\texample\t2\n", "tlala\tend\n", "end\n"] {
            assert!(matches!(left_out(notes), Err(Failure::Tool(_))), "{notes}");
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
