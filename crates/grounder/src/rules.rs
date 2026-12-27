//! The ground rules, which a search can use while they stay here.

use crate::copied;
use stable::Rule;
use std::ops::Deref;
use std::rc::Rc;

pub struct Rules {
    /// What was lent has some more at the end.
    all: Rc<Vec<Rule>>,
    own: usize,
}

impl Deref for Rules {
    type Target = [Rule];

    fn deref(&self) -> &[Rule] {
        &self.all[..self.own]
    }
}

impl Rules {
    pub fn new() -> Rules {
        Rules { all: Rc::new(Vec::new()), own: 0 }
    }

    /// Changes the rules. If someone still uses what was lent, they keep that.
    pub fn change<T>(&mut self, how: impl FnOnce(&mut Vec<Rule>) -> T) -> T {
        if Rc::get_mut(&mut self.all).is_none() {
            self.all = Rc::new(self.iter().map(copied).collect());
        }
        match Rc::get_mut(&mut self.all) {
            Some(it) => {
                it.truncate(self.own);
                let out = how(it);
                self.own = it.len();
                out
            }
            None => panic!("new rules are shared"),
        }
    }

    pub fn push(&mut self, rule: Rule) {
        self.change(|it| it.push(rule));
    }

    /// All rules, and `more` after them.
    pub fn lend(&mut self, mut more: Vec<Rule>) -> Rc<Vec<Rule>> {
        let own = self.own;
        self.change(|it| it.append(&mut more));
        self.own = own;
        self.all.clone()
    }
}
