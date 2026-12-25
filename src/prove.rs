//! Lean proofs: Lean checks the file, and then tlala asks it what each proof rests on. Lean's own exit code is 0 for
//! a file whose proofs are `sorry`, or follow from an axiom that says what was to be proved.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The axioms that Lean's own library rests on.
const STANDARD: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// The name the compiled file is imported by. Not its own: a project may hold an older build of that.
const MODULE: &str = "TlalaProof";

/// Prints each theorem of the module, and each axiom that something in it rests on, then a last line, without which
/// the answer isn't whole.
const AUDIT: &str = r#"import Lean
import TlalaProof
open Lean in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `TlalaProof | throwError "the module isn't there"
  for n in env.header.moduleData[i]!.constNames do
    let some c := env.find? n | continue
    if c matches .axiomInfo _ then continue
    let shown := (privateToUserName? n).getD n
    -- What Lean adds by itself, as a structure's `injEq`, has no place in the file.
    let kind := if (← findDeclarationRanges? n).isNone then "part" else if c matches .thmInfo _ && !env.isProjectionFn n then "theorem" else "def"
    IO.println s!"tlala\t{kind}\t{shown}"
    for a in ← collectAxioms n do
      IO.println s!"tlala\trests\t{kind}\t{shown}\t{a}"
  IO.println "tlala\tend"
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
    std::fs::File::open(&file).map_err(Failure::Unreadable)?;
    let dir = Scratch::new().map_err(|e| Failure::Tool(format!("make a temporary directory: {e}")))?;
    let lean = Lean { project: project(&file), file: &file, out: &dir.0 };

    let compiled = dir.0.join(MODULE).with_extension("olean");
    let args = [OsStr::new("-o"), compiled.as_os_str()];
    let (ok, said) = lean.compile(&args)?;
    if !ok {
        return Err(Failure::Wrong(said));
    }
    let unfinished = says_sorry(&said, &file);
    let mut why = Vec::new();
    let audit = dir.0.join("audit.lean");
    std::fs::write(&audit, AUDIT).map_err(|e| Failure::Tool(format!("{}: {e}", audit.display())))?;
    // Lean's kernel once more, on what was compiled: a tactic can put a theorem in without the kernel seeing it.
    // Beside the audit, as neither needs the other.
    let (audited, checked) = std::thread::scope(|s| {
        let checked = s.spawn(|| lean.run("leanchecker", &[OsStr::new(MODULE)]));
        let audited = lean.run("lean", &[audit.as_os_str()]);
        (audited, checked.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (ok, said) = audited?;
    if !ok {
        return Err(Failure::Tool(format!("Lean can't say what the proofs rest on:\n{said}")));
    }
    let proved = judge(&said, allowed, &mut why)?;
    // The audit finds a `sorry` in all that has a name. An `example` has none.
    if unfinished && !why.iter().any(|w| w.ends_with("`sorry`")) {
        why.push("an `example` in it is unfinished (`sorry`)".to_owned());
    }
    let (ok, said) = checked?;
    if !ok {
        why.push(format!("leanchecker doesn't accept it:\n{}", said.trim_end()));
    }
    if why.is_empty() { Ok(proved) } else { Err(Failure::Unproved(why)) }
}

/// Reads what the audit printed, and adds to `why` what is wrong with it.
fn judge(said: &str, allowed: &[String], why: &mut Vec<String>) -> Result<Proved, Failure> {
    let mut proved = Proved { theorems: 0, axioms: BTreeSet::new() };
    let (mut named, mut parts, mut whole) = (BTreeMap::new(), BTreeMap::new(), false);
    for line in said.lines() {
        match line.split('\t').collect::<Vec<_>>()[..] {
            ["tlala", "theorem", _] => proved.theorems += 1,
            ["tlala", "rests", kind, name, axiom] => {
                if STANDARD.contains(&axiom) || allowed.iter().any(|a| a == axiom) {
                    proved.axioms.insert(axiom.to_owned());
                } else {
                    let to = if kind == "part" { &mut parts } else { &mut named };
                    to.entry(name).or_insert_with(Vec::new).push(axiom);
                }
            }
            ["tlala", "end"] => whole = true,
            _ => {}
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
    Ok(proved)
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
    project: Option<PathBuf>,
    file: &'a Path,
    /// Where the compiled file goes.
    out: &'a Path,
}

impl Lean<'_> {
    /// Compiles the file; in a project, builds what it imports first.
    fn compile(&self, args: &[&OsStr]) -> Result<(bool, String), Failure> {
        let mut c = if self.project.is_some() {
            let mut c = Command::new("lake");
            c.arg("lean").arg(self.file).arg("--");
            c
        } else {
            let mut c = Command::new("lean");
            c.arg(self.file);
            c
        };
        c.args(args);
        self.finish(c)
    }

    /// Runs one of Lean's programs where it finds the compiled file, and in a project what that imports.
    fn run(&self, program: &str, args: &[&OsStr]) -> Result<(bool, String), Failure> {
        let mut c = if self.project.is_some() {
            let mut c = Command::new("lake");
            c.arg("env").arg(program);
            c
        } else {
            Command::new(program)
        };
        c.args(args);
        let old = std::env::var_os("LEAN_PATH").unwrap_or_default();
        let dirs = std::iter::once(self.out.to_owned()).chain(std::env::split_paths(&old).filter(|p| p != Path::new("")));
        let path = std::env::join_paths(dirs).map_err(|e| Failure::Tool(format!("LEAN_PATH: {e}")))?;
        c.env("LEAN_PATH", path);
        self.finish(c)
    }

    /// Runs it in the project or beside the file, which is where elan looks for the version of Lean to use.
    fn finish(&self, mut c: Command) -> Result<(bool, String), Failure> {
        let dir = self.project.as_deref().or(self.file.parent()).unwrap_or(Path::new("/"));
        let name = c.get_program().to_string_lossy().into_owned();
        // `lake lean` leaves a file in the temporary directory.
        let out = c.current_dir(dir).env("TMPDIR", self.out).output().map_err(|e| match e.kind() {
            std::io::ErrorKind::NotFound => {
                Failure::Tool(format!("`{name}` isn't on the PATH: install Lean (https://lean-lang.org/install)"))
            }
            _ => Failure::Tool(format!("{name}: {e}")),
        })?;
        let mut said = String::from_utf8_lossy(&out.stdout).into_owned();
        said.push_str(&String::from_utf8_lossy(&out.stderr));
        match out.status.code() {
            Some(code) => Ok((code == 0, said)),
            None => Err(Failure::Tool(format!("{name} was stopped: {}\n{said}", out.status))),
        }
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
    use super::{Failure, judge, says_sorry};
    use std::path::Path;

    fn why(said: &str, allowed: &[&str]) -> (usize, Vec<String>) {
        let mut why = Vec::new();
        let allowed: Vec<String> = allowed.iter().map(|&a| a.to_owned()).collect();
        let proved = judge(said, &allowed, &mut why).expect("a whole answer");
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
        assert!(matches!(judge("tlala\ttheorem\ta\n", &[], &mut Vec::new()), Err(Failure::Tool(_))));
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
