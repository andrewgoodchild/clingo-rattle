//! `--lemma-out`, `--lemma-in`, `--hcc-out` and `--compute`: what a search learns, written to a file and read from one.
//!
//! What is written follows from the program alone, and not from the answers that were found before. So a later search that
//! reads it has the same answers.

use crate::Control;
use crate::aspif::Reader;
use crate::backend::outer;
use search::{Lit, negate};
use std::io::{Read, Write};
use std::sync::{Arc, Mutex};

/// What the options ask for.
#[derive(Clone, Default)]
pub struct Asked {
    pub input: Option<String>,
    pub output: Option<String>,
    /// It writes no lemma that depends on more decisions, and no more than so many.
    pub most_rank: Option<usize>,
    pub most: Option<usize>,
    /// Only those about atoms that are shown.
    pub is_shown: bool,
    /// As constraints that people can read.
    pub is_text: bool,
    pub inner: Option<String>,
    /// This literal has to be true, with atoms as in the intermediate format.
    pub compute: i64,
}

impl Asked {
    /// What is wrong with the names of files.
    pub fn check(&self, files: &[String]) -> Result<(), String> {
        if let Some(it) = self.output.as_ref().filter(|it| !is_standard(it, "stdout")) {
            if files.contains(it) || self.input.as_ref() == Some(it) {
                return Err("'lemma-out': cowardly refusing to overwrite input file!".to_string());
            }
        }
        if let Some(it) = self.input.as_ref().filter(|it| !is_standard(it, "stdin")) {
            if std::fs::File::open(it).is_err() {
                return Err("'lemma-in': could not open file!".to_string());
            }
        }
        Ok(())
    }
}

fn is_standard(file: &str, name: &str) -> bool {
    file == "-" || file == name
}

/// How far it is with the files.
#[derive(Default)]
pub struct Progress {
    /// What is left to read, step by step and from the last one.
    steps: Option<Vec<String>>,
    out: Option<Arc<Mutex<Out>>>,
    has_computed: bool,
    /// How many atoms there were before what the search needs was added.
    atoms: usize,
}

struct Out {
    file: std::fs::File,
    text: String,
    is_text: bool,
    left: usize,
}

impl Out {
    fn flush(&mut self) {
        let _ = self.file.write_all(self.text.as_bytes());
        self.text.clear();
    }
}

impl Drop for Out {
    fn drop(&mut self) {
        if !self.is_text {
            self.text.push_str("0\n");
        }
        self.flush();
    }
}

/// Writes lemmas for one call.
struct Writer {
    out: Arc<Mutex<Out>>,
    most_rank: usize,
    /// For each atom, its number in the text, if lemmas may be about it. A name is there if people are to read it.
    numbers: Vec<Option<i32>>,
    names: Vec<Option<String>>,
}

impl search::Sink for Writer {
    fn lemma(&self, clause: &[Lit], rank: usize) {
        if rank > self.most_rank {
            return;
        }
        let mut parts = Vec::new();
        for lit in clause.iter() {
            // The clause says that one is true, and the constraint that not all are false.
            let lit = negate(*lit);
            let Some(Some(number)) = self.numbers.get(lit / 2) else { return };
            parts.push(match self.names.get(lit / 2) {
                Some(name) => {
                    let sign = if lit % 2 == 1 { "not " } else { "" };
                    name.as_ref().map_or_else(|| format!("{sign}__atom({number})"), |it| format!("{sign}{it}"))
                }
                None if lit % 2 == 1 => format!("-{number}"),
                None => number.to_string(),
            });
        }
        let Ok(mut out) = self.out.lock() else { return };
        if out.left == 0 {
            return;
        }
        out.left -= 1;
        let line = if out.is_text { format!(":- {}.  %lbd = {rank}\n", parts.join(", ")) } else { format!("1 0 0 0 {} {}\n", parts.len(), parts.join(" ")) };
        out.text.push_str(&line);
        if out.text.len() > 1 << 12 {
            out.flush();
        }
    }
}

impl Control {
    /// Takes up what the next step's lemmas say, and what `--compute` asks for. It has to come after all other rules.
    pub fn take_lemmas(&mut self) -> Result<(), String> {
        let asked = self.asked.clone();
        self.progress.atoms = self.grounder.atom_count();
        if asked.input.is_none() && asked.compute == 0 {
            return Ok(());
        }
        let mut reader = std::mem::take(&mut self.reader);
        if !self.has_aspif() {
            reader = Reader::plain(self.progress.atoms);
        }
        let done = self.take_with(&asked, &mut reader);
        self.reader = reader;
        self.progress.atoms = self.grounder.atom_count();
        done
    }

    fn take_with(&mut self, asked: &Asked, reader: &mut Reader) -> Result<(), String> {
        if asked.compute != 0 && !self.progress.has_computed {
            self.progress.has_computed = true;
            reader.line(&format!("1 0 0 0 1 {}", -asked.compute), self)?;
        }
        let Some(file) = &asked.input else { return Ok(()) };
        if self.progress.steps.is_none() {
            let mut text = String::new();
            let done = if is_standard(file, "stdin") { std::io::stdin().read_to_string(&mut text) } else { std::fs::File::open(file).and_then(|mut it| it.read_to_string(&mut text)) };
            let rest = text.strip_prefix("asp 1 0 0").and_then(|it| it.split_once('\n'));
            let (Ok(_), Some((_, rest))) = (done, rest) else { return Err("'lemma-in': invalid input file!".to_string()) };
            let mut steps: Vec<String> = Vec::new();
            let mut current = String::new();
            for line in rest.replace('\r', "").lines() {
                if line == "0" {
                    steps.push(std::mem::take(&mut current));
                } else {
                    current.push_str(line);
                    current.push('\n');
                }
            }
            if !current.is_empty() {
                steps.push(current);
            }
            steps.reverse();
            self.progress.steps = Some(steps);
        }
        let step = self.progress.steps.as_mut().and_then(|it| it.pop()).unwrap_or_default();
        for line in step.lines().filter(|it| !it.is_empty() && *it != "0") {
            reader.line(line, self).map_err(|error| format!("'lemma-in': {error}"))?;
        }
        Ok(())
    }

    /// What tells of lemmas in this call, if that is wanted.
    pub fn lemma_writer(&mut self, shown: &[bool]) -> Result<Option<Arc<dyn search::Sink>>, String> {
        let asked = self.asked.clone();
        let Some(file) = &asked.output else { return Ok(None) };
        let out = match &self.progress.out {
            Some(it) => {
                if let (false, Ok(mut out)) = (asked.is_text, it.lock()) {
                    out.text.push_str("0\n");
                }
                it.clone()
            }
            None => {
                let name = if is_standard(file, "stdout") { "/dev/stdout" } else { file };
                let file = std::fs::File::create(name).map_err(|_| format!("Could not open lemma log file '{file}'!"))?;
                let head = if self.is_incremental { "asp 1 0 0 incremental\n" } else { "asp 1 0 0\n" };
                let text = if asked.is_text { String::new() } else { head.to_string() };
                let out = Arc::new(Mutex::new(Out { file, text, is_text: asked.is_text, left: 0 }));
                self.progress.out = Some(out.clone());
                out
            }
        };
        if let Ok(mut out) = out.lock() {
            out.left = asked.most.unwrap_or(usize::MAX);
        }
        let count = self.progress.atoms;
        let mut numbers: Vec<Option<i32>> = (0..count).map(|it| Some(outer(2 * it))).collect();
        if self.has_aspif() {
            // Atoms have to be those of the file that was read.
            numbers = vec![None; count];
            for (number, atom) in self.reader.numbers() {
                if let Some(it) = numbers.get_mut(atom) {
                    *it = i32::try_from(number).ok();
                }
            }
        }
        for (atom, it) in numbers.iter_mut().enumerate() {
            if asked.is_shown && !shown.get(atom).copied().unwrap_or(false) {
                *it = None;
            }
        }
        let mut names = Vec::new();
        if asked.is_text {
            // Some atoms have a text that isn't an atom's, such as those of weak constraints.
            let is_atom = |it: &String| it.starts_with(|it: char| it.is_alphabetic() || it == '_' || it == '-');
            names = (0..count).map(|it| if self.grounder.is_named(it) { Some(self.grounder.name_of(it)).filter(is_atom) } else { None }).collect();
        }
        Ok(Some(Arc::new(Writer { out, most_rank: asked.most_rank.unwrap_or(usize::MAX), numbers, names })))
    }

    /// Writes the problems that say whether disjunctions support each other, in the DIMACS format and a file for each loop.
    pub fn write_inner(&self, search: &mut search::Search) -> Result<(), String> {
        let Some(file) = &self.asked.inner else { return Ok(()) };
        for (i, text) in search.testers().iter().enumerate() {
            let name = format!("{file}.{i}");
            std::fs::write(&name, text).map_err(|_| format!("Could not open cnf file '{name}'!"))?;
        }
        Ok(())
    }
}
