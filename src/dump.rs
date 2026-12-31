//! `--dump` and `--dot`: files with the states that a check finds, and with the steps between them. They are written while the
//! search goes on, in its order. The states are numbered from 1 in both.

use std::fs::File;
use std::io::{BufWriter, Error, Write};
use std::path::PathBuf;

/// A file to write to, with its name.
type Named = (PathBuf, BufWriter<File>);

/// The files, if they are asked for.
#[derive(Default)]
pub(crate) struct Dump {
    states: Option<Named>,
    graph: Option<Named>,
    /// The first state of each level of the search but the first.
    levels: Vec<u32>,
    /// The steps from the state `from` that are written, each with its name.
    from: u32,
    steps: Vec<(u32, String)>,
    /// What went wrong first.
    failed: Option<(PathBuf, Error)>,
}

impl Dump {
    pub(crate) fn new(states: Option<Named>, graph: Option<Named>) -> Self {
        Self { states, graph, ..Self::default() }
    }

    pub(crate) fn is_wanted(&self) -> bool {
        self.states.is_some() || self.graph.is_some()
    }

    pub(crate) fn has_failed(&self) -> bool {
        self.failed.is_some()
    }

    fn write(&mut self, to: To, text: &str) {
        let file = if to == To::States { &mut self.states } else { &mut self.graph };
        if let Some((path, file)) = file
            && self.failed.is_none()
            && let Err(e) = file.write_all(text.as_bytes())
        {
            self.failed = Some((path.clone(), e));
        }
    }

    pub(crate) fn start(&mut self) {
        self.write(To::Graph, "digraph States {\nnode [shape=box];\n");
    }

    /// Adds the state `n`, as it is shown.
    pub(crate) fn state(&mut self, n: u32, state: &str, is_initial: bool) {
        let n = n + 1;
        if self.states.is_some() {
            self.write(To::States, &format!("State {n}:\n{state}\n"));
        }
        if self.graph.is_some() {
            let style = if is_initial { ", style=filled" } else { "" };
            self.write(To::Graph, &format!("{n} [label=\"{}\"{style}];\n", escaped(state.trim_end())));
        }
    }

    /// Adds a step, once for each name that it has.
    pub(crate) fn step(&mut self, from: u32, to: u32, name: &str) {
        if self.graph.is_none() {
            return;
        }
        if self.from != from {
            self.from = from;
            self.steps.clear();
        }
        if self.steps.iter().any(|(t, n)| *t == to && n == name) {
            return;
        }
        self.steps.push((to, name.to_owned()));
        self.write(To::Graph, &format!("{} -> {} [label=\"{}\"];\n", from + 1, to + 1, escaped(name)));
    }

    /// Notes that the states from `first` on are of the next level of the search.
    pub(crate) fn level(&mut self, first: u32) {
        self.levels.push(first);
    }

    /// Ends the files, with how many states there are. The error is of the first file that couldn't be written.
    pub(crate) fn end(&mut self, states: u32) -> Result<(), (PathBuf, Error)> {
        let mut first = 0;
        for after in std::mem::take(&mut self.levels).into_iter().chain([states]) {
            if first == after {
                continue;
            }
            let level: Vec<String> = (first..after).map(|n| (n + 1).to_string()).collect();
            self.write(To::Graph, &format!("{{rank=same; {};}}\n", level.join("; ")));
            first = after;
        }
        self.write(To::Graph, "}\n");
        for (path, file) in [&mut self.states, &mut self.graph].into_iter().flatten() {
            if self.failed.is_none()
                && let Err(e) = file.flush()
            {
                self.failed = Some((path.clone(), e));
            }
        }
        self.failed.take().map_or(Ok(()), Err)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum To {
    States,
    Graph,
}

/// `text` as it is in a string of the DOT language, its lines to the left.
fn escaped(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\l"),
            c => out.push(c),
        }
    }
    if text.contains('\n') {
        out.push_str("\\l");
    }
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_label_is_one_string_with_its_lines_to_the_left() {
        assert_eq!(super::escaped("/\\ x = \"a\\\"b\"\n/\\ y = 1"), r#"/\\ x = \"a\\\"b\"\l/\\ y = 1\l"#);
        assert_eq!(super::escaped("Up"), "Up");
    }
}
