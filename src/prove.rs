//! Lean proofs: Lean checks the file, and then tlala asks it what each proof rests on. Lean's own exit code is 0 for
//! a file whose proofs are `sorry`, or follow from an axiom that says what was to be proved.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::io::BufRead;
#[cfg(unix)]
use std::os::unix::fs::symlink;
#[cfg(windows)]
use std::os::windows::fs::symlink_file as symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// The axioms that Lean's own library rests on.
const STANDARD: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Compiles a file as `lean -o` does, and writes down what Lean leaves nothing of in the compiled file: each `example`, and
/// an `#exit`. Its arguments: the file, where to write the compiled one and the notes, and how Lake sets the file up. The notes
/// are there also when Lean finds errors: without them, it is this program that failed.
///
/// Lean itself says which commands it comes to, as no scan of the text can: a file may add to Lean's syntax. Lean's table of
/// what elaborates each kind of command gets an entry before its own, which looks at the command and passes it on. So it sees
/// each one, also what a macro of any file writes and what is below another command, and nothing is elaborated twice.
/// `Lean.runFrontend` is all that `lean` itself runs, and 1025 the trust level it runs it with. Like `lean`, it leaves out a
/// first line `#lang lean4`.
///
/// Of a file that is a `module`, the notes have the imports as a file that isn't one would have them (`Lean::ask_lake`).
const COMPILE: &str = r##"module
import Lean.Elab.Frontend
import Lean.Elab.ParseImportsFast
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
  let lines := text.splitOn "\n"
  let text := if lines.head? matches some "#lang lean4" then "\n".intercalate ("" :: lines.tail) else text
  let env? ← runFrontend text {} file name (trustLevel := 1025) (oleanFileName? := some compiled) (setup? := setup?)
  if env?.isSome then
    let header ← parseImports' text file
    if header.isModule then
      let imports := header.imports.map fun i => ({ module := i.module } : Import)
      let header := { header with imports, isModule := false }
      seen.modify (·.push s!"tlala\theader\t{(toJson header).compress}\n")
  IO.FS.writeFile notes (String.join (← seen.get).toList)
  IO.Process.exit (if env?.isSome then 0 else 1)
"##;

/// Prints each theorem of the module `MODULE`, each axiom that something in it rests on, each module that it imports, also
/// through others, but not Lean's own, and where Lake keeps each package it got, then a last line, without which the answer
/// isn't whole. The module is loaded, not imported: its notations and names would be this program's too.
///
/// Lake says where the compiled modules are, in `setup.json` beside this program: with its artifact cache they are there and
/// not in the build directory, which may hold older ones.
const AUDIT: &str = r#"import Lean
open Lean Elab Command in
run_cmd do
  let setup := System.FilePath.withFileName (← getFileName) "setup.json"
  let arts : NameMap ImportArtifacts ← if ← setup.pathExists then (·.importArts) <$> ModuleSetup.load setup else pure {}
  let lean ← getEnv
  let env ← importModules #[{ module := `MODULE }] {} (arts := arts)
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
  let core := (← IO.FS.realPath (← getLibDir (← findSysroot))).components
  let (oleans, irs) := (["olean", "olean.server", "olean.private"], ["ir.sig", "ir"])
  -- Every file imports `Init` but one that starts with `prelude`. That one may import what has only parts of `Init`, as
  -- Lean's own files do, and have what the other parts have. This program has all of `Init` to compare with. A theorem is no
  -- harm: its proof is looked through as any other, and Lean adds some where they are first needed.
  let bare (m : Name) : IO Unit := do
    let some i := env.getModuleIdx? m | return
    let data := env.header.moduleData[i]!
    if data.imports.any (·.module == `Init) then return
    let own := (data.constNames.zip data.constants).filterMap fun (n, c) => do
      if c matches .thmInfo _ then none
      let of ← lean.getModuleIdxFor? n
      guard ((← lean.header.moduleNames[of.toNat]?).getRoot == `Init)
      return toString n
    let own := own.qsort fun a b => a.length < b.length || a.length == b.length && a < b
    unless own.isEmpty do say (["bare", if m == `MODULE then "" else toString m] ++ (own.take 3).toList)
  bare `MODULE
  for m in env.header.moduleNames do
    if m == `MODULE then continue
    let within := (modToFilePath "." m "olean").toString
    let tell (by_ : String) (root : String) (parts : List (String × System.FilePath)) : IO Unit :=
      say (["imports", toString m, toString m.getRoot, within, by_, root] ++ parts.flatMap fun (part, at_) => [part, at_.toString])
    let rootOf (at_ : System.FilePath) := (m.components.foldl (fun p _ => p.parent.getD p) at_).toString
    match arts.find? m with
    | some files =>
      bare m
      let of (i : Nat) := (files.toArrays[i]?.getD #[]).toList
      let parts := oleans.zip (of 0) ++ irs.zip (of 1)
      -- Whether the search path leads to the same files, and to no other part.
      let same (at_ : System.FilePath) : IO Bool := do
        for (part, file) in parts do
          let there := at_.withExtension part
          unless there == file do
            unless ← there.pathExists do return false
            unless (← IO.FS.realPath there) == (← IO.FS.realPath file) do return false
        for part in oleans.drop (of 0).length do
          if ← (at_.withExtension part).pathExists then return false
        return true
      match ← (findOLean m).toBaseIO with
      | .ok at_ => tell "lake" (if ← same at_ then rootOf at_ else "") parts
      | .error _ => tell "lake" "" parts
    | none =>
      let at_ ← findOLean m
      if (← IO.FS.realPath at_).components.take core.length == core then continue
      bare m
      let mut parts := []
      for part in oleans ++ irs do
        let file := at_.withExtension part
        if ← file.pathExists then parts := parts ++ [(part, file)]
      tell "path" (rootOf at_) parts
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
    /// How many of the modules it imports are of packages that Lake got, so that leanchecker didn't check them.
    pub(crate) unchecked: usize,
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

/// Takes a line that says what is being done, while it is.
type Tell<'a> = &'a (dyn Fn(&str) + Sync);

/// Checks one `.lean` file. `allowed` names the axioms it may use beside Lean's own three. What takes long is told to `tell`.
pub(crate) fn prove(file: &Path, allowed: &[String], tell: Tell) -> Result<Proved, Failure> {
    let is_lean = file.extension() == Some(OsStr::new("lean"));
    let file = file.canonicalize().map_err(Failure::Unreadable)?;
    std::fs::read(&file).map_err(Failure::Unreadable)?;
    if !is_lean {
        return Err(Failure::NotLean);
    }
    let dir = Scratch::new().map_err(|e| Failure::Tool(format!("make a temporary directory: {e}")))?;
    // Its own name each time: a project may have a module of any other, which Lean would take for it.
    let module = dir.0.file_name().unwrap_or_default().to_string_lossy().replace('-', "_");
    let lean = Lean::find(&file, &dir.0, tell)?;

    let compiled = dir.0.join(&module).with_extension("olean");
    let notes = dir.0.join("notes");
    let (ok, said) = lean.compile(&file, &compiled, &notes)?;
    if !ok && !notes.is_file() {
        return Err(Failure::Tool(format!("Lean didn't come to an answer:\n{said}")));
    }
    if !ok {
        let hint = if !lean.in_project && lacks_import(&said) { NO_PROJECT } else { "" };
        return Err(Failure::Wrong(said + hint));
    }
    let unfinished = says_sorry(&said, &file);
    let (mut why, header) = left_out(&std::fs::read_to_string(&notes).unwrap_or_default())?;
    if let Some(header) = header.filter(|_| lean.in_project) {
        let (ok, said) = lean.ask_lake(&file, Some(&header))?;
        if !ok {
            return Err(Failure::Tool(format!("Lake doesn't say where the imported modules are:\n{said}")));
        }
    }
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
    let Audit { mut proved, imports, packages } = judge(&said, allowed, &mut why)?;
    // The audit finds a `sorry` in all that has a name.
    if unfinished && why.is_empty() {
        why.push("something without a name in it is unfinished (`sorry`)".to_owned());
    }
    let (own, others) = lean.split(imports, &packages)?;
    proved.unchecked = others.len();
    let answers = if own.iter().chain(&others).all(|i| i.root.is_some()) {
        vec![checked?, lean.check(&own, &others, None)?]
    } else {
        // That one went by the search path, where some of the modules aren't, or are older ones.
        vec![lean.check(&own, &others, Some((&module, &compiled)))?]
    };
    for (_, said) in answers.iter().filter(|a| !a.0) {
        why.push(format!("leanchecker doesn't accept it:\n{}", said.trim_end()));
    }
    if why.is_empty() { Ok(proved) } else { Err(Failure::Unproved(why)) }
}

/// Reads the notes that `COMPILE` took: what there is in the file that nothing can be said of, as the compiled one has
/// nothing of it. Beside that, its imports if it is a `module`.
fn left_out(notes: &str) -> Result<(Vec<String>, Option<String>), Failure> {
    let (mut why, mut exit, mut whole, mut header) = (Vec::new(), None, false, None);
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
            ["tlala", "header", imports] => header = Some(imports.to_owned()),
            _ => return Err(Failure::Tool(format!("Lean says something else than what is in the file:\n{note}"))),
        }
    }
    // Lean stops at an `#exit`, but not at one that a macro writes.
    match (whole, exit) {
        (true, _) => {}
        (false, Some(line)) => why.push(format!("line {line}: Lean reads nothing after `#exit`")),
        (false, None) => return Err(Failure::Tool("Lean didn't say that it read the file to its end".to_owned())),
    }
    Ok((why, header))
}

fn write(path: &Path, text: &str) -> Result<(), Failure> {
    std::fs::write(path, text).map_err(|e| Failure::Tool(format!("{}: {e}", path.display())))
}

/// A module that the file imports, itself or through others, and that isn't Lean's own.
struct Import {
    module: String,
    /// The first part of its name.
    top: String,
    /// Where its compiled file belongs in a directory of the search path.
    within: PathBuf,
    /// Whether Lake said where it is. Otherwise the search path did.
    by_lake: bool,
    /// The directory of the search path that has these same files, if one does.
    root: Option<PathBuf>,
    /// Its compiled files, each with what it is: its name's ending.
    parts: Vec<(String, PathBuf)>,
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
    let mut proved = Proved { theorems: 0, axioms: BTreeSet::new(), unchecked: 0 };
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
            ["tlala", "imports", module, top, within, by, root, ref parts @ ..] if !parts.is_empty() && parts.len().is_multiple_of(2) => {
                imports.push(Import {
                    module: module.to_owned(),
                    top: top.to_owned(),
                    within: within.into(),
                    by_lake: by == "lake",
                    root: (!root.is_empty()).then(|| root.into()),
                    parts: parts.as_chunks().0.iter().map(|[part, at]| ((*part).to_owned(), PathBuf::from(at))).collect(),
                });
            }
            ["tlala", "bare", module, ref own @ ..] if !own.is_empty() => {
                let it = if module.is_empty() { "it".to_owned() } else { format!("`{module}`") };
                why.push(format!(
                    "{it} starts with `prelude` and has its own `{}`: a proof takes for granted that what has such a name is Lean's",
                    own.join("`, `")
                ));
            }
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

/// What to do about an import that isn't found outside a Lake project. Compiled files beside the file aren't looked for:
/// they may be older than their sources, and only Lake knows.
const NO_PROJECT: &str = "\nThe file is in no Lake project, so nothing builds what it imports: put a `lakefile.toml` that names those modules \
                          in the directory that their names start from (for `A.B`, the one that has `A/`), or compile them and name \
                          the directory that the compiled files' names start from in LEAN_PATH";

/// Whether Lean didn't find the compiled file of an import: nothing of its name's first part, or only a directory of that name.
fn lacks_import(said: &str) -> bool {
    said.lines()
        .any(|l| l.contains("error: unknown module prefix '") || l.contains("error: object file '") && l.ends_with(" does not exist"))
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
    /// Where the sources of the project and its packages are, by Lake.
    sources: Vec<PathBuf>,
    tell: Tell<'a>,
}

impl<'a> Lean<'a> {
    fn find(file: &Path, out: &'a Path, tell: Tell<'a>) -> Result<Self, Failure> {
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
        let mut lean =
            Self { prefix: PathBuf::from(prefix.trim()), dir, in_project, out, path: OsString::new(), given, sources: Vec::new(), tell };
        for program in ["lean", "leanchecker"].into_iter().chain(in_project.then_some("lake")) {
            if !lean.program(program).is_file() {
                return Err(Failure::Tool(format!("the Lean in {} has no `{program}`: use a newer one", lean.prefix.display())));
            }
        }
        let old = if in_project {
            let mut c = lean.command("lake");
            c.arg("env");
            // Lake first gets the packages that aren't there yet.
            let (ok, out, log) = output(c, |line| {
                if let Some(step) = line.strip_prefix("info: ") {
                    tell(&format!("Lake: {step}"));
                }
            })?;
            let all = out + &log;
            let path = all.lines().find_map(|l| l.strip_prefix("LEAN_PATH=")).filter(|_| ok);
            let sources = all.lines().find_map(|l| l.strip_prefix("LEAN_SRC_PATH=")).unwrap_or_default();
            lean.sources = std::env::split_paths(sources).filter(|p| p != Path::new("")).map(|p| lean.dir.join(p)).collect();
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
        c.stderr(Stdio::piped());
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
        let setup = self.setup();
        if self.in_project {
            let (ok, said) = self.ask_lake(file, None)?;
            if !ok {
                // As when Lean itself doesn't find an import, or finds an error in it.
                write(notes, "")?;
                return Ok((false, said));
            }
            args.push(setup.as_os_str());
        }
        self.run("lean", &args, &self.path)
    }

    fn setup(&self) -> PathBuf {
        self.out.join("setup.json")
    }

    /// Has Lake build what the file imports and write down where that is and with which options Lean reads the file: what it
    /// answers Lean's language server when it opens the file. The compiled modules may be in Lake's artifact cache.
    ///
    /// For a `module`, that leaves out what such a file doesn't see of its imports, a proof for one. The audit needs all, so
    /// it is asked again with a header that has the same imports in a file that is no `module`.
    fn ask_lake(&self, file: &Path, header: Option<&str>) -> Result<(bool, String), Failure> {
        let mut c = self.command("lake");
        // Without `-v` Lake says nothing of a module that it builds without a warning.
        c.arg("setup-file").arg(file).args(header).arg("-v");
        let mut building = Building::default();
        let (ok, answer, log) = output(c, |line| {
            for told in building.see(line, Instant::now(), |module| self.comes_with_mathlib(module)) {
                (self.tell)(&told);
            }
        })?;
        if ok {
            write(&self.setup(), &answer)?;
        }
        Ok((ok, answer + &less_verbose(&log)))
    }

    /// Whether `lake exe cache get` gets this module compiled: Mathlib's own, and those of the packages that Mathlib's manifest
    /// names. Lake keeps these beside Mathlib, or below it in Mathlib's own project.
    fn comes_with_mathlib(&self, module: &str) -> bool {
        let Some(mathlib) = self.sources.iter().find(|s| s.join("Mathlib.lean").is_file()) else {
            return false;
        };
        if module.split('.').next() == Some("Mathlib") {
            return true;
        }
        let manifest = std::fs::read_to_string(mathlib.join("lake-manifest.json")).unwrap_or_default();
        let places: Vec<PathBuf> = mathlib.parent().map(Path::to_owned).into_iter().chain([mathlib.join(".lake/packages")]).collect();
        let needed: Vec<PathBuf> = names(&manifest).flat_map(|name| places.iter().map(move |p| p.join(name))).collect();
        let source = PathBuf::from(module.replace('.', "/")).with_extension("lean");
        let mut theirs = self.sources.iter().filter(|s| needed.iter().any(|n| s.starts_with(n)) && !self.dir.starts_with(s));
        theirs.any(|s| s.join(&source).is_file())
    }

    /// Runs one of Lean's programs where it finds the modules in `path`.
    fn run(&self, program: &str, args: &[&OsStr], path: &OsStr) -> Result<(bool, String), Failure> {
        let mut c = self.command(program);
        c.args(args).env("LEAN_PATH", path);
        said(c)
    }

    /// Which of the imported modules are the project's own, and which of a package that Lake got.
    fn split(&self, imports: Vec<Import>, packages: &[PathBuf]) -> Result<(Vec<Import>, Vec<Import>), Failure> {
        let real = |p: &Path| p.canonicalize().map_err(|e| Failure::Tool(format!("{}: {e}", p.display())));
        let of_package = |at: &Path| packages.iter().any(|p| at.starts_with(p));
        let (mut own, mut others) = (Vec::new(), Vec::new());
        for i in imports {
            // What Lake doesn't know can only be from the caller's path: elsewhere it may be of an earlier build.
            let given = |root: &PathBuf| {
                std::env::split_paths(&self.given).any(|g| g == *root || g.canonicalize().ok() == root.canonicalize().ok())
            };
            if self.in_project && !i.by_lake && !i.root.as_ref().is_some_and(given) {
                return Err(Failure::Tool(format!("Lake doesn't say where `{}` is, which the file imports", i.module)));
            }
            let other = self.in_project
                && (of_package(&real(&i.parts[0].1)?)
                    || i.root.is_none() && {
                        // One in Lake's cache is of where its source is.
                        let source = i.within.with_extension("lean");
                        let mut found = self.sources.iter().filter_map(|s| s.join(&source).canonicalize().ok()).peekable();
                        found.peek().is_some() && found.all(|s| of_package(&s))
                    });
            if other { others.push(i) } else { own.push(i) }
        }
        Ok((own, others))
    }

    /// Has leanchecker check the project's own modules, and the file itself (its module and compiled file) if it is given.
    ///
    /// Asked for a module `A`, leanchecker checks each `A.B` too that it finds, though nothing may import that, and it may be
    /// left from an earlier build. So it finds only what is imported: a directory made for it holds those modules, and of
    /// the search path only what the packages need is left, or nothing if that doesn't lead to all of them.
    fn check(&self, own: &[Import], others: &[Import], file: Option<(&str, &Path)>) -> Result<(bool, String), Failure> {
        if own.is_empty() && file.is_none() {
            return Ok((true, String::new()));
        }
        let made = self.out.join("imports");
        let mut path = vec![made.clone()];
        for i in others {
            match &i.root {
                Some(root) if file.is_none() => {
                    if !path.contains(root) {
                        path.push(root.clone());
                    }
                }
                _ => put(&i.parts, &made.join(&i.within), Put::Link)?,
            }
        }
        let path = search_path(path)?;
        let mut all: Vec<Checked> =
            own.iter().map(|i| Checked { module: &i.module, top: &i.top, parts: i.parts.clone(), to: made.join(&i.within) }).collect();
        if let Some((module, compiled)) = file {
            let parts = ["olean", "olean.server", "olean.private", "ir.sig", "ir"].map(|p| (p.to_owned(), compiled.with_extension(p)));
            let parts = parts.into_iter().filter(|(part, at)| part == "olean" || at.exists()).collect();
            all.push(Checked { module, top: module, parts, to: made.join(module).with_extension("olean") });
        }
        for c in &all {
            put(&c.parts, &c.to, Put::There)?;
        }
        let together = self.replay(&all, &path);
        if together.is_ok() || all.len() < 2 {
            return together;
        }
        // The one of Lean 4.36.0 crashes when it has checked a module and goes on to one that imports much. So each in a
        // run of its own, which finds the others only as links.
        for c in &all {
            c.put_again(Put::Link)?;
        }
        let (mut accepted, mut answers) = (true, Vec::new());
        for c in &all {
            c.put_again(Put::There)?;
            let (ok, said) = self.replay(std::slice::from_ref(c), &path)?;
            c.put_again(Put::Link)?;
            accepted &= ok;
            answers.extend(Some(said).filter(|s| !s.is_empty()));
        }
        Ok((accepted, answers.join("\n")))
    }

    /// Runs leanchecker once on these modules. That it accepts them counts only if it says that it checked each.
    fn replay(&self, all: &[Checked], path: &OsStr) -> Result<(bool, String), Failure> {
        // It goes through all it finds for each name it is given: the first parts are few. It says what it checked.
        let tops: BTreeSet<&OsStr> = all.iter().map(|c| OsStr::new(c.top)).collect();
        let args: Vec<&OsStr> = std::iter::once(OsStr::new("-v")).chain(tops).collect();
        let (ok, said) = self.run("leanchecker", &args, path)?;
        let done: BTreeSet<&str> = said.lines().filter_map(|l| l.strip_prefix("replaying ")).collect();
        match all.iter().find(|c| ok && !done.contains(c.module)) {
            Some(c) => Err(Failure::Tool(format!("leanchecker didn't check `{}`, though it was to:\n{said}", c.module))),
            None => Ok((ok, said.lines().filter(|l| !l.starts_with("replaying ")).collect::<Vec<_>>().join("\n"))),
        }
    }
}

/// A module that leanchecker is to check, and where its `.olean` is put for that.
struct Checked<'a> {
    module: &'a str,
    /// The first part of its name.
    top: &'a str,
    parts: Vec<(String, PathBuf)>,
    to: PathBuf,
}

impl Checked<'_> {
    /// Puts it there in another way than it is now.
    fn put_again(&self, how: Put) -> Result<(), Failure> {
        for (part, _) in &self.parts {
            // One that can't be removed is in the way of the new one, which says so.
            let _ = std::fs::remove_file(self.to.with_extension(part));
        }
        put(&self.parts, &self.to, how)
    }
}

/// How `put` does it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Put {
    /// The file itself: leanchecker goes by where a file really is, and passes over a symbolic link when it looks for what
    /// to check.
    There,
    /// A symbolic link: found when something imports it, but not checked.
    Link,
}

/// Puts the parts of a compiled module in another place, where `to` is its `.olean`.
fn put(parts: &[(String, PathBuf)], to: &Path, how: Put) -> Result<(), Failure> {
    let failed = |at: &Path, e: std::io::Error| Failure::Tool(format!("{}: {e}", at.display()));
    let dir = to.parent().unwrap_or(to);
    std::fs::create_dir_all(dir).map_err(|e| failed(dir, e))?;
    for (part, at) in parts {
        let from = match at.canonicalize() {
            // Lake names what Lean runs of a module also where it leaves that out.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && part.starts_with("ir") => continue,
            from => from.map_err(|e| failed(at, e))?,
        };
        let to = to.with_extension(part);
        let done = match how {
            Put::Link => symlink(&from, &to),
            // Another file system can't share the file.
            Put::There => std::fs::hard_link(&from, &to).or_else(|_| std::fs::copy(&from, &to).map(drop)),
        };
        done.map_err(|e| failed(at, e))?;
    }
    Ok(())
}

fn search_path(dirs: impl IntoIterator<Item = PathBuf>) -> Result<OsString, Failure> {
    std::env::join_paths(dirs).map_err(|e| Failure::Tool(format!("LEAN_PATH: {e}")))
}

/// The names in a `lake-manifest.json`, as directories have them: of each package, and of the one whose manifest it is.
fn names(manifest: &str) -> impl Iterator<Item = &str> {
    // Lean writes a name like `doc-gen4` in `«»`.
    let after = manifest.split("\"name\"").skip(1);
    let names = after.filter_map(|rest| rest.trim_start().strip_prefix(':')?.trim_start().strip_prefix('"')?.split('"').next());
    names.map(|n| n.trim_matches(['«', '»'])).filter(|n| !n.is_empty())
}

/// What was told of a build by Lake.
#[derive(Default)]
struct Building {
    /// When a module was last told of.
    told: Option<Instant>,
    /// Whether it was told how to get Mathlib compiled.
    hinted: bool,
}

impl Building {
    /// How long nothing more is told: Mathlib has thousands of modules.
    const PAUSE: Duration = Duration::from_secs(10);

    /// What to tell when Lake writes `line`: the first module that it built, and then one now and then.
    fn see(&mut self, line: &str, now: Instant, comes_with_mathlib: impl Fn(&str) -> bool) -> Vec<String> {
        let mut tell = Vec::new();
        // As `✔ [3/11] Built Dep.Basic (2.5s)`.
        let Some((step, built)) = line.split_once(" [").and_then(|(_, rest)| rest.split_once("] Built ")) else {
            return tell;
        };
        let module = built.split([' ', ':']).next().unwrap_or_default();
        if self.told.is_none_or(|told| now.duration_since(told) >= Self::PAUSE) {
            let first = if self.told.is_none() { "Lake is building what it imports" } else { "Lake is still building" };
            tell.push(format!("{first}: {module} [{step}]"));
            self.told = Some(now);
        }
        if !self.hinted && comes_with_mathlib(module) {
            tell.push("Mathlib takes long to build: to download it compiled, stop this and run `lake exe cache get` first".to_owned());
            self.hinted = true;
        }
        tell
    }
}

/// Lake's log without what only `-v` adds to it: what went well, and the commands that did.
fn less_verbose(log: &str) -> String {
    let mut failed = false;
    let mut kept = String::new();
    for line in log.split_inclusive('\n') {
        let well = line.starts_with("✔ [") || line.starts_with("ℹ [");
        if well || line.starts_with("⚠ [") || line.starts_with("✖ [") {
            failed = line.starts_with('✖');
        }
        if !well && (failed || !line.starts_with("trace: ")) {
            kept.push_str(line);
        }
    }
    kept
}

/// Runs a program: whether it ended well, and what it said.
fn said(c: Command) -> Result<(bool, String), Failure> {
    output(c, |_| {}).map(|(ok, out, err)| (ok, out + &err))
}

/// As `said`, with what it wrote to its standard output and to its error output apart. `see` gets each line of the latter as
/// it comes, if `c` pipes it.
fn output(mut c: Command, mut see: impl FnMut(&str) + Send) -> Result<(bool, String, String), Failure> {
    let name = Path::new(c.get_program()).file_name().unwrap_or_default().to_string_lossy().into_owned();
    let failed = |e: std::io::Error| Failure::Tool(format!("{name}: {e}"));
    let mut child = c.stdin(Stdio::null()).stdout(Stdio::piped()).spawn().map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => Failure::Tool(format!("`{name}` isn't on the PATH: install Lean (https://lean-lang.org/install)")),
        _ => failed(e),
    })?;
    let log = child.stderr.take();
    // Both at once: a program waits when nobody reads one of them.
    let (out, err) = std::thread::scope(|s| {
        let err = s.spawn(move || {
            let mut all = Vec::new();
            let Some(mut log) = log.map(std::io::BufReader::new) else { return Ok(all) };
            loop {
                let start = all.len();
                if log.read_until(b'\n', &mut all)? == 0 {
                    return Ok(all);
                }
                see(String::from_utf8_lossy(&all[start..]).trim_end());
            }
        });
        (child.wait_with_output(), err.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (out, err) = (out.map_err(failed)?, err.map_err(failed)?);
    let (said, err) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&err).into_owned());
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
    use super::{Building, Failure, judge, lacks_import, left_out, less_verbose, says_sorry};
    use std::path::Path;
    use std::time::Instant;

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
    fn a_module_with_its_own_basics_is_refused_whatever_is_allowed() {
        let said = "tlala\ttheorem\ta\ntlala\trests\ttheorem\ta\tpropext\ntlala\tbare\tDep\tFalse\tpropext\ntlala\tend\n";
        let (theorems, why) = why(said, &["propext"]);
        assert_eq!((theorems, why.len()), (1, 1));
        assert!(why[0].starts_with("`Dep` starts with `prelude` and has its own `False`, `propext`:"), "{why:?}");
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
            let (why, _) = left_out(notes).expect("a whole answer");
            let starts: Vec<String> = lines.iter().map(|l| format!("line {l}: ")).collect();
            assert!(why.len() == lines.len() && why.iter().zip(&starts).all(|(w, s)| w.starts_with(s.as_str())), "{notes}: {why:?}");
        }
        for notes in ["", "tlala\texample\t2\n", "tlala\tend\n", "end\n"] {
            assert!(matches!(left_out(notes), Err(Failure::Tool(_))), "{notes}");
        }
    }

    #[test]
    fn a_long_build_is_told_of_now_and_then_and_the_hint_once() {
        let start = Instant::now();
        let mut building = Building::default();
        let mut see = |line, after| building.see(line, start + after, |module| module.starts_with("Mathlib."));
        for quiet in ["✔ [1/9] Ran Dep:extraDep", "⚠ [2/9] Replayed Dep.A", "info: Dep/A.lean:1:0: [1/2] x", ""] {
            assert!(see(quiet, Building::PAUSE).is_empty(), "{quiet}");
        }
        assert_eq!(see("⚠ [3/9] Built Dep.B (2.5s)", Building::PAUSE), ["Lake is building what it imports: Dep.B [3/9]"]);
        let soon = see("✔ [4/9] Built Dep.C", Building::PAUSE);
        assert!(soon.is_empty(), "{soon:?}");
        let hint = see("ℹ [5/9] Built Mathlib.Init (1s)", Building::PAUSE);
        assert!(hint.len() == 1 && hint[0].contains("`lake exe cache get`"), "{hint:?}");
        assert_eq!(see("✔ [6/9] Built Mathlib.Order:c (1s)", Building::PAUSE * 2), ["Lake is still building: Mathlib.Order [6/9]"]);
    }

    #[test]
    fn of_lakes_log_what_went_well_is_left_out() {
        let log = "✔ [0/9] Ran job computation\nℹ [3/9] Built A (1s)\ntrace: .> lean A\n⚠ [5/9] Built B\ntrace: .> lean B\n\
                   warning: B.lean:2:8: no\n✖ [7/9] Building C\ntrace: .> lean C\nerror: C.lean:3:0: no\n  1\n✔ [9/9] Ran it\nfailed\n";
        let kept = "⚠ [5/9] Built B\nwarning: B.lean:2:8: no\n✖ [7/9] Building C\ntrace: .> lean C\nerror: C.lean:3:0: no\n  1\nfailed\n";
        assert_eq!(less_verbose(log), kept);
    }

    #[test]
    fn an_import_that_lean_does_not_find_is_told_from_other_errors() {
        assert!(lacks_import("/p/A.lean:1:0: error: unknown module prefix 'Dep'\n\nNo directory 'Dep' or file 'Dep.olean' in"));
        assert!(lacks_import("/p/A.lean:1:0: error: object file '/p/Dep/Sub.olean' of module Dep.Sub does not exist\n"));
        assert!(!lacks_import("/p/A.lean:2:8: error: unknown identifier 'Dep'"));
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
