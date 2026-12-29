//! Reads files and what they include, each once.

use crate::formats::{self, Variables};
use std::collections::HashSet;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use text::Program;

/// The folders to look for files in, as `CLINGOPATH` gives them. A library can't ask for that by itself.
pub static FOLDERS: OnceLock<String> = OnceLock::new();

pub struct Loader {
    seen: HashSet<PathBuf>,
    /// Files that were included again, for warnings.
    pub again: Vec<String>,
    /// Programs in the intermediate format, by name.
    pub ground: Vec<(String, String)>,
    /// All programs have to be in that format.
    pub is_ground: bool,
    /// If the problem has variables and no atoms, what they are.
    pub variables: Option<Variables>,
}

/// Whether this may be a program. A pipe is one too, such as the shell's `<(..)`.
fn is_readable(path: &Path) -> bool {
    path.exists() && !path.is_dir()
}

impl Loader {
    pub fn new() -> Loader {
        Loader { seen: HashSet::new(), again: Vec::new(), ground: Vec::new(), is_ground: false, variables: None }
    }

    /// The file itself, or the one beside `from`, or in a folder of `CLINGOPATH`.
    pub fn find(file: &str, from: Option<&str>) -> Option<PathBuf> {
        let whole = PathBuf::from(file);
        if is_readable(&whole) {
            return Some(whole);
        }
        if let Some(near) = from.and_then(|it| Path::new(it).parent()).map(|it| it.join(file)).filter(|it| is_readable(it)) {
            return Some(near);
        }
        // An absolute name stays what it is.
        from?;
        let folders = FOLDERS.get()?;
        folders.split(':').map(|it| Path::new(it).join(file)).find(|it| is_readable(it))
    }

    /// `from` is the file that includes this one, and where it does. What is built in stays in the program's list. This text
    /// starts in the part `part`, and goes on in `first` after a file that it includes. It returns whether the file is new.
    pub fn load(&mut self, file: &str, from: Option<(&str, &str)>, part: usize, first: usize, program: &mut Program) -> Result<bool, String> {
        let (from, place) = (from.map(|it| it.0), from.map_or("<cmd>", |it| it.1));
        let mut source = String::new();
        let mut name = file.to_string();
        if file == "-" {
            if !self.seen.insert(PathBuf::from("-")) {
                self.again.push("<cmd>: warning: already included file:\n  <stdin>\n".to_string());
                return Ok(false);
            }
            std::io::stdin().read_to_string(&mut source).map_err(|error| format!("<stdin>: error: {error}"))?;
        } else {
            let path = Loader::find(file, from).ok_or_else(|| format!("{place}: error: file could not be opened:\n  {file}"))?;
            let whole = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
            if !self.seen.insert(whole) {
                self.again.push(format!("{place}: warning: already included file:\n  {}\n", path.display()));
                return Ok(false);
            }
            name = path.to_string_lossy().to_string();
            source = std::fs::read_to_string(&path).map_err(|error| format!("{name}: error: {error}"))?;
        }
        if file == "-" {
            name = "-".to_string();
        }
        if crate::is_aspif_header(&source) {
            self.ground.push((name, source));
            return Ok(true);
        }
        if self.is_ground {
            if !formats::starts(&source) {
                return Err(format!("{name}:1:1-2: error: unrecognized input format"));
            }
            let (text, variables) = formats::translate(&source).map_err(|(line, text)| format!("{name}:{line}:1-2: error: {text}"))?;
            self.variables = variables;
            self.ground.push((name, text));
            return Ok(true);
        }
        program.file = name;
        self.parse(&source, part, first, program)?;
        Ok(true)
    }

    /// Reads this text, which is the one of `program.file`, and all that it includes.
    pub fn parse(&mut self, source: &str, part: usize, first: usize, program: &mut Program) -> Result<(), String> {
        let name = program.file.clone();
        text::parse_part(source, part, first, program, &mut |it, part, first, program| {
            self.load(&it.name, Some((&name, &it.place.text())), part, first, program)
        })
    }
}
