//! What the `CommunityModules` do in Java with files and programs: `CSV`, the files of `Json` and `CBOR`, and of `IOUtils`
//! `Serialize`, `Deserialize` and those that run a program. A file is looked for from the folder that the check runs in.
//!
//! What a spec is told of a mistake in its arguments is an error here, where `Serialize` and `Deserialize` of TLC give a record
//! with the words of a Java exception. What they say of the file itself is the same.

use crate::json::{self, As};
use crate::program::{Read, Run, Write};
use crate::value::{Out, TRUE, Val, Values, fault};
use std::borrow::Cow;
use std::fs::OpenOptions;
use std::io::{ErrorKind, Write as _};
use std::path::Path;
use std::process::{Command, Stdio};

fn string<'v>(vals: &'v Values, v: Val, what: &str) -> Out<&'v str> {
    match vals.as_str(v) {
        Some(s) => Ok(s),
        None => fault(format!("{} isn't a string{what}", vals.show(v))),
    }
}

fn path(vals: &Values, v: Val) -> Out<&str> {
    string(vals, v, " that names a file")
}

fn sequence<'v>(vals: &'v Values, v: Val, of: &str) -> Out<&'v [Val]> {
    match vals.as_seq(v) {
        Some(all) => Ok(all),
        None => fault(format!("{of} takes a sequence, and this is {}", vals.show(v))),
    }
}

/// An error of the system without its number, which Java leaves out.
fn why(e: &std::io::Error) -> String {
    let said = e.to_string();
    said.split_once(" (os error").map_or(said.as_str(), |s| s.0).to_owned()
}

/// What `r` reads.
pub(crate) fn read(vals: &Values, r: Read, args: &[Val]) -> Out<Val> {
    match r {
        Read::Json | Read::JsonLines => json::file(vals, path(vals, args[0])?, r == Read::JsonLines),
        Read::Cbor => {
            let path = path(vals, args[0])?;
            match std::fs::read(path) {
                Ok(bytes) => crate::cbor::decode(vals, &bytes).map_err(|mut e| {
                    e.msg = format!("{path}: {}", e.msg);
                    e
                }),
                Err(e) => fault(format!("{path}: {e}")),
            }
        }
        Read::CsvRecords => {
            let text = csv(path(vals, args[0])?)?;
            Ok(vals.int(i32::try_from(text.split_terminator('\n').count()).unwrap_or(i32::MAX)))
        }
        Read::Csv => csv_read(vals, args[0], string(vals, args[1], " that is between fields")?, path(vals, args[2])?),
        Read::Text => {
            let (charset, path) = (options(vals, args[1])?, path(vals, args[0])?);
            let said = |e: String| told(vals, 1, "", &format!("Deserialize error reading from the file: {e}"));
            let bytes = match std::fs::read(path) {
                Ok(bytes) => bytes,
                Err(e) if e.kind() == ErrorKind::IsADirectory => return said(format!("java.io.IOException: {}", why(&e))),
                Err(e) => return said(exception(path, &e)),
            };
            let malformed = |len: usize| format!("java.nio.charset.MalformedInputException: Input length = {len}");
            match charset {
                Charset::Latin1 => told(vals, 0, &bytes.iter().map(|&b| char::from(b)).collect::<String>(), ""),
                Charset::Ascii if !bytes.is_ascii() => said(malformed(1)),
                _ => match std::str::from_utf8(&bytes) {
                    Ok(text) => told(vals, 0, text, ""),
                    Err(e) => said(malformed(e.error_len().unwrap_or(1))),
                },
            }
        }
    }
}

/// Does what `w` says, or with `again` only says what it said the first time.
pub(crate) fn write(vals: &Values, w: Write, args: &[Val], again: bool) -> Out<Val> {
    match w {
        Write::Json => {
            let (path, v) = (path(vals, args[0])?, args[1]);
            // TLC takes no more than these, though it could write others.
            let record =
                vals.domain_of(v)?.map(|d| vals.elems(d)).transpose()?.is_some_and(|d| d.iter().all(|&k| vals.as_str(k).is_some()));
            if vals.as_seq(v).is_none() && !record {
                return fault(format!("JsonSerialize takes a sequence or a record, and this is {}", vals.show(v)));
            }
            whole(path, json::text(vals, v, As::Any)?.as_bytes(), again)
        }
        Write::JsonLines => {
            let path = path(vals, args[0])?;
            let mut text = String::new();
            for &v in sequence(vals, args[1], "ndJsonSerialize")? {
                text.push_str(&json::text(vals, v, As::Any)?);
                text.push('\n');
            }
            whole(path, text.as_bytes(), again)
        }
        Write::Cbor => whole(path(vals, args[0])?, &crate::cbor::encode(vals, args[1])?, again),
        Write::Csv => {
            let template = string(vals, args[0], " that is a template")?;
            let shown: Vec<String> = sequence(vals, args[1], "CSVWrite")?.iter().map(|&v| vals.show(v)).collect();
            more(path(vals, args[2])?, &(format(template, &shown)? + "\n"), again)
        }
        Write::CsvRecord => {
            let record = args[0];
            let dom = vals.domain_of(record)?.map_or(Ok(&[][..]), |d| vals.elems(d))?;
            let names = dom.iter().map(|&k| vals.as_str(k)).collect::<Option<Vec<_>>>();
            let Some(names) = names.filter(|_| vals.domain_of(record).is_ok_and(|d| d.is_some())) else {
                return fault(format!("CSVWriteRecord takes a record, and this is {}", vals.show(record)));
            };
            let between = string(vals, args[1], " that is between fields")?;
            let headers = match args[2] {
                v if v == TRUE => names.join(between) + "\n",
                v if v == Val::bool(false) => String::new(),
                v => {
                    return fault(format!(
                        "CSVWriteRecord with {} for whether to write the names, which isn't TRUE or FALSE",
                        vals.show(v)
                    ));
                }
            };
            let fields = dom.iter().map(|&k| Ok(vals.show(vals.apply(record, k)?))).collect::<Out<Vec<_>>>()?;
            more(path(vals, args[3])?, &(headers + &fields.join(between) + "\n"), again)
        }
        Write::Text => text_write(vals, args, again),
    }
}

/// Makes a file with only these bytes in it, and the folders that it is in.
fn whole(path: &str, bytes: &[u8], again: bool) -> Out<Val> {
    if again {
        return Ok(TRUE);
    }
    let folder = Path::new(path).parent().filter(|p| !p.as_os_str().is_empty());
    match folder.map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(path, bytes)) {
        Ok(()) => Ok(TRUE),
        Err(e) => fault(format!("{path}: {e}")),
    }
}

/// Puts `text` at the end of a file.
fn more(path: &str, text: &str, again: bool) -> Out<Val> {
    if again {
        return Ok(TRUE);
    }
    match OpenOptions::new().append(true).create(true).open(path).and_then(|mut f| f.write_all(text.as_bytes())) {
        Ok(()) => Ok(TRUE),
        Err(e) => fault(format!("{path}: {e}")),
    }
}

// CSV.

/// The text of a file, with `\n` after each line, or nothing for one that isn't there.
fn csv(path: &str) -> Out<String> {
    match std::fs::read(path).map(String::from_utf8) {
        Ok(Ok(text)) => Ok(with_lines(&text)),
        Ok(Err(_)) => fault(format!("{path}: it isn't UTF-8")),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(String::new()),
        Err(e) => fault(format!("{path}: {e}")),
    }
}

/// A text whose lines `\n` ends, where `\r` or both did too.
fn with_lines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

fn csv_read(vals: &Values, columns: Val, between: &str, path: &str) -> Out<Val> {
    let columns = sequence(vals, columns, "CSVRead")?;
    let text = csv(path)?;
    if text.is_empty() {
        return Ok(vals.seq(&[]));
    }
    for (i, &c) in columns.iter().enumerate() {
        string(vals, c, " that names a column")?;
        if columns[..i].contains(&c) {
            return fault(format!("CSVRead with two columns named {}", vals.show(c)));
        }
    }
    let between = literal(between)?;
    let mut all = Vec::new();
    for (i, line) in text.split_terminator('\n').enumerate() {
        let mut fields: Vec<&str> = line.split(between.as_str()).collect();
        // As Java splits: empty fields at the end are none, but a line without a separator is one field.
        while fields.len() > 1 && fields.last().is_some_and(|f| f.is_empty()) {
            fields.pop();
        }
        if fields == [""] && !line.is_empty() {
            fields.clear();
        }
        if fields.len() < columns.len() {
            return fault(format!("{path}:{}: it has {} fields for {} columns", i + 1, fields.len(), columns.len()));
        }
        let pairs: Vec<_> = columns.iter().zip(fields).map(|(&c, f)| (c, vals.str(f))).collect();
        all.push(vals.fun_of(&pairs)?);
    }
    Ok(vals.seq(&all))
}

/// What a separator stands for, which to Java is a regular expression: only those that stand for one text.
fn literal(between: &str) -> Out<String> {
    let mut out = String::new();
    let mut chars = between.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some(c) if !c.is_ascii_alphanumeric() => out.push(c),
                _ => out.clear(),
            },
            '[' | ']' | '(' | ')' | '{' | '}' | '.' | '*' | '+' | '?' | '^' | '$' | '|' => {
                return fault(format!(
                    "CSVRead with the separator \"{between}\": TLC takes it for a regular expression, and that can't be checked yet; for `{c}` itself write `\\\\{c}`"
                ));
            }
            c => out.push(c),
        }
        if out.is_empty() {
            return fault(format!("CSVRead with the separator \"{between}\": an escape like that can't be checked yet"));
        }
    }
    if out.is_empty() { fault("CSVRead with an empty separator can't be checked yet") } else { Ok(out) }
}

/// Java's `String.format`, for arguments that are all strings.
fn format(template: &str, args: &[String]) -> Out<String> {
    let mut out = String::new();
    let (mut next, mut last) = (0, None);
    let mut rest = template;
    while let Some(at) = rest.find('%') {
        out.push_str(&rest[..at]);
        rest = &rest[at + 1..];
        let whole = rest;
        let number = |rest: &mut &str| {
            let len = rest.len() - rest.trim_start_matches(|c: char| c.is_ascii_digit()).len();
            let (n, after) = rest.split_at(len);
            *rest = after;
            (len > 0).then(|| n.parse::<i32>().ok().and_then(|n| usize::try_from(n).ok()))
        };
        // Nothing if there is none, and nothing in it if it is over Java's largest.
        // An index has a `$` after it, and anything else is a width, or a flag.
        let mut after = rest;
        let index = number(&mut after).flatten().filter(|_| after.starts_with('$'));
        if index.is_some() {
            rest = &after[1..];
        }
        let len = rest.len() - rest.trim_start_matches(['-', '#', '+', ' ', '0', ',', '(', '<']).len();
        let (flags, after) = rest.split_at(len);
        rest = after;
        let width = number(&mut rest);
        let mut precision = None;
        let mut odd = width == Some(None);
        let width = width.flatten();
        if let Some(after) = rest.strip_prefix('.') {
            rest = after;
            precision = number(&mut rest).flatten();
            odd |= precision.is_none();
        }
        let conversion = rest.chars().next().unwrap_or(' ');
        rest = &rest[conversion.len_utf8().min(rest.len())..];
        let said = &whole[..whole.len() - rest.len()];
        let (left, same) = (flags.contains('-'), flags.contains('<'));
        // Which can be there once, and `-` needs a width.
        odd |= flags.len() != usize::from(left) + usize::from(same) || left && width.is_none() || index == Some(0);
        let takes = matches!(conversion, 's' | 'S' | 'b' | 'B' | 'h' | 'H');
        odd |= match conversion {
            'n' => width.is_some() || precision.is_some() || !flags.is_empty(),
            '%' => precision.is_some(),
            _ => !takes,
        };
        if odd {
            return fault(format!("the template \"{template}\" has `%{said}`, which isn't one for a string in Java's `String.format`"));
        }
        let is: Cow<str> = if takes {
            let at = match index {
                _ if same => last,
                Some(i) => Some(i - 1),
                None => {
                    next += 1;
                    Some(next - 1)
                }
            };
            let Some(arg) = at.and_then(|i| args.get(i)) else {
                return fault(format!("the template \"{template}\" has `%{said}`, and there are {} values", args.len()));
            };
            last = at;
            match conversion {
                's' | 'S' => arg.into(),
                'b' | 'B' => "true".into(),
                _ => format!("{:x}", arg.encode_utf16().fold(0_u32, |h, c| h.wrapping_mul(31).wrapping_add(c.into()))).into(),
            }
        } else {
            if conversion == '%' { "%" } else { "\n" }.into()
        };
        // Java counts in units of UTF-16.
        let mut units = 0;
        let cut: String = is
            .chars()
            .take_while(|c| {
                units += c.len_utf16();
                precision.is_none_or(|p| units <= p)
            })
            .collect();
        let cut = if conversion.is_ascii_uppercase() { cut.to_uppercase() } else { cut };
        let pad = " ".repeat(width.unwrap_or(0).saturating_sub(cut.encode_utf16().count()));
        let (before, after) = if left { ("", pad.as_str()) } else { (pad.as_str(), "") };
        out.extend([before, &cut, after]);
    }
    out.push_str(rest);
    Ok(out)
}

// Text and programs.

#[derive(Clone, Copy, PartialEq, Eq)]
enum Charset {
    Utf8,
    Ascii,
    Latin1,
}

fn field(vals: &Values, record: Val, name: &str) -> Out<Val> {
    let is = match vals.domain_of(record)? {
        Some(dom) => vals.elems(dom)?.contains(&vals.str(name)),
        None => false,
    };
    if is { vals.apply(record, vals.str(name)) } else { fault(format!("the options {} have no `{name}`", vals.show(record))) }
}

/// The charset that the options of `Serialize` and `Deserialize` name.
fn options(vals: &Values, of: Val) -> Out<Charset> {
    let format = field(vals, of, "format")?;
    if vals.as_str(format) != Some("TXT") {
        return fault(format!("the format {}: TLC has only \"TXT\"", vals.show(format)));
    }
    let name = string(vals, field(vals, of, "charset")?, " that names a charset")?;
    match name.to_ascii_uppercase().as_str() {
        "UTF-8" | "UTF8" => Ok(Charset::Utf8),
        "US-ASCII" | "ASCII" => Ok(Charset::Ascii),
        "ISO-8859-1" | "ISO8859_1" | "LATIN1" => Ok(Charset::Latin1),
        _ => fault(format!("the charset {name} can't be used yet, only UTF-8, US-ASCII and ISO-8859-1")),
    }
}

/// What the operators of `IOUtils` give: how it ended, and what was said of it.
fn told(vals: &Values, exit: i32, out: &str, err: &str) -> Out<Val> {
    let fields = [("exitValue", vals.int(exit)), ("stdout", vals.str(out)), ("stderr", vals.str(err))];
    vals.fun_of(&fields.map(|(name, v)| (vals.str(name), v)))
}

/// An error of a file, as Java names it.
fn exception(path: &str, e: &std::io::Error) -> String {
    match e.kind() {
        ErrorKind::NotFound => format!("java.nio.file.NoSuchFileException: {path}"),
        ErrorKind::AlreadyExists => format!("java.nio.file.FileAlreadyExistsException: {path}"),
        ErrorKind::PermissionDenied => format!("java.nio.file.AccessDeniedException: {path}"),
        _ => format!("java.nio.file.FileSystemException: {path}: {}", why(e)),
    }
}

fn text_write(vals: &Values, args: &[Val], again: bool) -> Out<Val> {
    let charset = options(vals, args[2])?;
    let text = string(vals, args[0], " to write to a file")?;
    let path = path(vals, args[1])?;
    let open = field(vals, args[2], "openOptions")?;
    let open = sequence(vals, open, "`openOptions`")?.iter().map(|&o| string(vals, o, " that says how to open a file"));
    let open = open.collect::<Out<Vec<_>>>()?;

    let said = |e: String| told(vals, 1, "", &format!("Serialize error writing to the file: {e}"));
    let not_allowed = |what: &str| said(format!("java.lang.IllegalArgumentException: {what}"));
    let known = ["READ", "WRITE", "APPEND", "TRUNCATE_EXISTING", "CREATE", "CREATE_NEW", "DELETE_ON_CLOSE", "SPARSE", "SYNC", "DSYNC"];
    if let Some(odd) = open.iter().find(|o| !known.contains(o)) {
        return not_allowed(&format!("No enum constant java.nio.file.StandardOpenOption.{odd}"));
    }
    let cannot = |c: char| match charset {
        Charset::Utf8 => false,
        Charset::Ascii => !c.is_ascii(),
        Charset::Latin1 => u32::from(c) > 0xff,
    };
    if let Some(c) = text.chars().find(|&c| cannot(c)) {
        return said(format!("java.nio.charset.UnmappableCharacterException: Input length = {}", c.len_utf16()));
    }
    let has = |o: &str| open.contains(&o);
    if has("READ") {
        return not_allowed("READ not allowed");
    }
    if has("APPEND") && has("TRUNCATE_EXISTING") {
        return not_allowed("APPEND + TRUNCATE_EXISTING not allowed");
    }
    let done = || told(vals, 0, "Finish writing to the file with success!", "");
    if again {
        return done();
    }
    let bytes = match charset {
        Charset::Latin1 => text.chars().filter_map(|c| u8::try_from(u32::from(c)).ok()).collect(),
        _ => text.as_bytes().to_vec(),
    };
    let none = open.is_empty();
    let file = OpenOptions::new()
        .write(true)
        .append(has("APPEND"))
        .truncate(none || has("TRUNCATE_EXISTING"))
        .create(none || has("CREATE"))
        .create_new(has("CREATE_NEW"))
        .open(path);
    let wrote = file.and_then(|mut f| {
        f.write_all(&bytes)?;
        if has("SYNC") || has("DSYNC") { f.sync_all() } else { Ok(()) }
    });
    match wrote.and_then(|()| if has("DELETE_ON_CLOSE") { std::fs::remove_file(path) } else { Ok(()) }) {
        Ok(()) => done(),
        Err(e) => said(exception(path, &e)),
    }
}

/// Runs a program and waits for its end. It has nothing to read.
pub(crate) fn run(vals: &Values, r: Run, args: &[Val]) -> Out<Val> {
    let (env, args) = if matches!(r, Run::Env | Run::EnvTemplate) { (Some(args[0]), &args[1..]) } else { (None, args) };
    let strings = |v: Val| {
        let all = sequence(vals, v, "what runs a program")?;
        all.iter().map(|&v| string(vals, v, ", as all that a program is given has to be").map(str::to_owned)).collect::<Out<Vec<_>>>()
    };
    let mut command = strings(args[0])?;
    if matches!(r, Run::Template | Run::EnvTemplate) {
        let with = strings(args[1])?;
        command = command.iter().map(|part| format(part, &with)).collect::<Out<_>>()?;
    }
    let Some((program, given)) = command.split_first() else { return fault("there is no program in `<<>>` to run") };
    let mut run = Command::new(program);
    run.args(given).stdin(Stdio::null());
    if let Some(env) = env {
        let Some(names) = vals.domain_of(env)? else {
            return fault(format!("the environment of a program is a record, and this is {}", vals.show(env)));
        };
        for &name in vals.elems(names)? {
            let v = vals.apply(env, name)?;
            let name = string(vals, name, " that names a variable of the environment")?;
            if name.is_empty() || name.contains(['=', '\0']) {
                return fault(format!("\"{name}\" can't be the name of a variable of the environment"));
            }
            run.env(name, vals.as_str(v).map_or_else(|| vals.show(v), str::to_owned));
        }
    }
    match run.output() {
        Ok(done) => told(vals, exit(done.status), &String::from_utf8_lossy(&done.stdout), &String::from_utf8_lossy(&done.stderr)),
        Err(e) => fault(format!("the program {program} can't be run: {e}")),
    }
}

/// How a program ended: as in a shell, one that a signal ended has 128 more than its number.
fn exit(status: std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return 128 + signal;
    }
    status.code().unwrap_or(-1)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each is what Java 21 gives.
    #[test]
    fn a_template_is_javas() {
        let args = ["\"ab\"", "123456", "\"c\"", "\"d\""].map(str::to_owned);
        for (template, is) in [
            ("a%sb%s", "a\"ab\"b123456"),
            ("%2$s %s %s %<s", "123456 \"ab\" 123456 123456"),
            ("%5s|%-8s|%.1s|%S", " \"ab\"|123456  |\"|\"D\""),
            ("%2$8.3s|%2$-8.2s|%5%|%-3%|%n|", "     123|12      |    %|%  |\n|"),
            ("%b|%.1b|%6B", "true|t|  TRUE"),
            ("%2$h", "56760663"),
            ("no", "no"),
        ] {
            assert_eq!(format(template, &args).map_err(|e| e.msg).as_deref(), Ok(is), "{template}");
        }
        for template in ["%", "%d", "%-s", "%5n", "%.1%", "%#s", "%0$s", "%05s", "%--5s", "%c", "%.s", "%<s", "%5$s", "%s%s%s%s%s", "%é"] {
            assert!(format(template, &args).is_err(), "{template}");
        }
        // Java's largest is that of 32 bits.
        for size in ["2147483648", "18446744073709551615", "99999999999999999999999"] {
            for template in [format!("%{size}s"), format!("%-{size}s"), format!("%{size}%"), format!("%.{size}s"), format!("%{size}.1s")] {
                let said = format(&template, &args).expect_err("it is too large").msg;
                assert!(said.contains(&template), "{said}");
            }
        }
    }

    #[test]
    fn a_file_has_the_lines_that_java_sees() {
        for (text, are) in [
            ("", &[][..]),
            ("a", &["a"]),
            ("a\nb\n", &["a", "b"]),
            ("a\rb\r\nc", &["a", "b", "c"]),
            ("\n", &[""]),
            ("a\r\n\r\n", &["a", ""]),
            ("a\r", &["a"]),
            ("a\n\rb", &["a", "", "b"]),
        ] {
            assert_eq!(with_lines(text).split_terminator('\n').collect::<Vec<_>>(), are, "{text:?}");
        }
    }

    #[test]
    fn a_separator_stands_for_one_text() {
        for (between, is) in [
            (",", Some(",")),
            ("::", Some("::")),
            ("\\|", Some("|")),
            ("a\\.b", Some("a.b")),
            ("|", None),
            ("", None),
            ("\\t", None),
            ("a\\d", None),
            ("\\", None),
        ] {
            assert_eq!(literal(between).ok().as_deref(), is, "{between}");
        }
    }
}
