//! Programs as syntax trees: `text` reads them by clingo's grammar, and this makes clingo's nodes of what it gives.

use crate::ast::{Ast, Node, Val, fixed};
use crate::attributes::*;
use crate::control::{Ctl, Location, Logger, ctl};
use crate::glue::*;
use crate::kinds;
use crate::symbols::{self, Symbol};
use engine::loader::Loader;
use std::path::PathBuf;
use text::lexer::Comment;
use text::parser::{Around, Sink, Stop};
use text::tree::*;
use text::{Fold, Kind, Op, Rel};

type Read<T = ()> = Result<T, Stop>;

/// Gets the trees.
struct Output {
    f: u64,
    data: u64,
    log: Logger,
    has_error: bool,
    seen: Vec<PathBuf>,
    is_incremental: bool,
}

impl Output {
    fn emit(&mut self, it: Ast) -> Read {
        call(self.f, &[it.pointer() as u64, self.data]).map_err(|_| Stop::Halt)
    }

    /// `text` goes on after the `:`.
    fn mistake(&mut self, at: &str, text: &str) {
        self.has_error = true;
        self.log.say(1, &format!("{at}:{text}\n"));
    }
}

/// Makes the nodes of one text.
struct Maker<'a> {
    out: &'a mut Output,
    file: &'static str,
    /// The program part that this text starts in.
    part: (String, Vec<Ast>),
}

fn number(value: i32) -> Val {
    Val::Num(value)
}

fn text(it: &str) -> Val {
    Val::Str(fixed(it))
}

fn comparison(it: Rel) -> i32 {
    match it {
        Rel::Gt => 0,
        Rel::Lt => 1,
        Rel::Le => 2,
        Rel::Ge => 3,
        Rel::Ne => 4,
        Rel::Eq => 5,
    }
}

/// With its sides exchanged.
fn flipped(it: Rel) -> Rel {
    match it {
        Rel::Gt => Rel::Lt,
        Rel::Lt => Rel::Gt,
        Rel::Le => Rel::Ge,
        Rel::Ge => Rel::Le,
        it => it,
    }
}

fn operator(it: Op) -> i32 {
    match it {
        Op::Xor => 0,
        Op::Or => 1,
        Op::And => 2,
        Op::Add => 3,
        Op::Sub => 4,
        Op::Mul => 5,
        Op::Div => 6,
        Op::Mod => 7,
        Op::Pow => 8,
    }
}

fn node(value: Ast) -> Val {
    Val::Node(value)
}

fn guard((relation, term): (Rel, Ast)) -> Ast {
    Ast::new(kinds::GUARD, vec![(COMPARISON, number(comparison(relation))), (TERM, node(term))])
}

impl Maker<'_> {
    fn at(&self, (from, to): Loc) -> Location {
        let file = self.file.as_ptr();
        Location { begin_file: file, end_file: file, begin_line: from.0, end_line: to.0, begin_column: from.1, end_column: to.1 }
    }

    /// A node with a place.
    fn make(&self, kind: i32, at: Loc, more: Vec<(i32, Val)>) -> Ast {
        let mut values = vec![(LOCATION, Val::At(self.at(at)))];
        values.extend(more);
        Ast::new(kind, values)
    }

    fn all<T>(&self, all: Vec<T>, one: impl Fn(&Self, T) -> Ast) -> Val {
        Val::Nodes(all.into_iter().map(|it| one(self, it)).collect())
    }

    // Terms

    fn symbol(&self, at: Loc, symbol: Symbol) -> Ast {
        self.make(kinds::SYMBOLIC_TERM, at, vec![(SYMBOL, Val::Sym(symbol))])
    }

    fn function(&self, at: Loc, name: &str, all: Vec<Expr>, is_external: bool) -> Ast {
        self.make(kinds::FUNCTION, at, vec![(NAME, text(name)), (ARGUMENTS, self.all(all, Self::term)), (EXTERNAL, number(is_external as i32))])
    }

    fn variable(&self, at: Loc, name: &str) -> Ast {
        self.make(kinds::VARIABLE, at, vec![(NAME, text(name))])
    }

    fn term(&self, it: Expr) -> Ast {
        let at = it.at;
        match it.kind {
            ExprKind::Num(it) => self.symbol(at, symbols::number(it as i32)),
            ExprKind::Str(it) => self.symbol(at, symbols::text(&it)),
            ExprKind::Inf => self.symbol(at, symbols::INF),
            ExprKind::Sup => self.symbol(at, symbols::SUP),
            ExprKind::Sym(name) => self.symbol(at, symbols::function(&name, &[], true)),
            ExprKind::Var(name) => self.variable(at, &name),
            ExprKind::Unnamed(_) => self.variable(at, "_"),
            ExprKind::Fun(name, all) => self.function(at, &name, all, false),
            ExprKind::Tuple(all) => self.function(at, "", all, false),
            ExprKind::Call(name, all) => self.function(at, &name, all, true),
            ExprKind::Pool(all) => self.make(kinds::POOL, at, vec![(ARGUMENTS, self.all(all, Self::term))]),
            ExprKind::Unary(sign, of) => self.unary(at, sign, self.term(*of)),
            ExprKind::Binary(op, left, right) => {
                let sides = [(LEFT, node(self.term(*left))), (RIGHT, node(self.term(*right)))];
                self.make(kinds::BINARY_OPERATION, at, [(OPERATOR_TYPE, number(operator(op)))].into_iter().chain(sides).collect())
            }
            ExprKind::Range(left, right) => self.make(kinds::INTERVAL, at, vec![(LEFT, node(self.term(*left))), (RIGHT, node(self.term(*right)))]),
        }
    }

    fn unary(&self, at: Loc, sign: Sign, of: Ast) -> Ast {
        let sign = match sign {
            Sign::Minus => 0,
            Sign::Complement => 1,
            Sign::Absolute => 2,
        };
        self.make(kinds::UNARY_OPERATION, at, vec![(OPERATOR_TYPE, number(sign)), (ARGUMENT, node(of))])
    }

    /// An atom, which is always a function, at a place that all of its parts have.
    fn atom_term(&self, it: Expr, at: Loc) -> Ast {
        match it.kind {
            ExprKind::Sym(name) => self.function(at, &name, Vec::new(), false),
            ExprKind::Fun(name, all) => self.function(at, &name, all, false),
            ExprKind::Pool(all) => self.make(kinds::POOL, at, vec![(ARGUMENTS, self.all(all, |maker, it| maker.atom_term(it, at)))]),
            ExprKind::Unary(sign, of) => self.unary(at, sign, self.atom_term(*of, at)),
            kind => self.term(Expr { at, kind }),
        }
    }

    fn atom(&self, it: Atom) -> Ast {
        Ast::new(kinds::SYMBOLIC_ATOM, vec![(SYMBOL, node(self.atom_term(it.term, it.at)))])
    }

    // Literals

    fn signed(&self, at: Loc, nots: u8, atom: Ast) -> Ast {
        self.make(kinds::LITERAL, at, vec![(SIGN, number(nots as i32)), (ATOM, node(atom))])
    }

    fn boolean(&self, at: Loc, value: bool) -> Ast {
        self.signed(at, 0, Ast::new(kinds::BOOLEAN_CONSTANT, vec![(VALUE, number(value as i32))]))
    }

    fn literal(&self, it: Lit) -> Ast {
        let atom = match it.test {
            Test::Bool(value) => return self.boolean(it.at, value),
            Test::Atom(atom) => self.atom(atom),
            Test::Compare(left, guards) => {
                let guards = guards.into_iter().map(|(relation, term)| guard((relation, self.term(term)))).collect();
                Ast::new(kinds::COMPARISON, vec![(TERM, node(self.term(left))), (GUARDS, Val::Nodes(guards))])
            }
        };
        self.signed(it.at, it.nots, atom)
    }

    fn conditional(&self, it: Conditional) -> Ast {
        let values = vec![(LITERAL, node(self.literal(it.literal))), (CONDITION, self.all(it.condition, Self::literal))];
        self.make(kinds::CONDITIONAL_LITERAL, it.at, values)
    }

    fn aggregate(&self, it: Aggregate) -> Ast {
        let side = |it: Option<(Rel, Expr)>| Val::Maybe(it.map(|(relation, term)| guard((relation, self.term(term)))));
        // One guard alone is on the left.
        let (left, right) = match (it.left, it.right) {
            (None, Some((relation, term))) => (Some((flipped(relation), term)), None),
            it => it,
        };
        let mut values = vec![(LEFT_GUARD, side(left))];
        let fold = match it.fold {
            Fold::Sum => 1,
            Fold::SumPlus => 2,
            Fold::Min => 3,
            Fold::Max => 4,
            _ => 0,
        };
        let (kind, elements) = match it.members {
            Members::Set(all) => (kinds::AGGREGATE, self.all(all, Self::conditional)),
            Members::Head(all) => {
                let one = |maker: &Self, (tuple, it): (Vec<Expr>, Conditional)| {
                    Ast::new(kinds::HEAD_AGGREGATE_ELEMENT, vec![(TERMS, maker.all(tuple, Self::term)), (CONDITION, node(maker.conditional(it)))])
                };
                (kinds::HEAD_AGGREGATE, self.all(all, one))
            }
            Members::Body(all) => {
                let one = |maker: &Self, (tuple, condition): (Vec<Expr>, Vec<Lit>)| {
                    let values = vec![(TERMS, maker.all(tuple, Self::term)), (CONDITION, maker.all(condition, Self::literal))];
                    Ast::new(kinds::BODY_AGGREGATE_ELEMENT, values)
                };
                (kinds::BODY_AGGREGATE, self.all(all, one))
            }
        };
        if kind != kinds::AGGREGATE {
            values.push((FUNCTION, number(fold)));
        }
        values.push((ELEMENTS, elements));
        values.push((RIGHT_GUARD, side(right)));
        self.make(kind, it.at, values)
    }

    fn item(&self, it: Item) -> Ast {
        match it {
            Item::Literal(it) => self.literal(it),
            Item::Conditional(it) => self.conditional(it),
            Item::Aggregate(at, nots, it) => self.signed(at, nots, self.aggregate(it)),
            Item::Theory(at, nots, it) => self.signed(at, nots, self.theory_atom(it)),
        }
    }

    fn body(&self, all: Vec<Item>) -> (i32, Val) {
        (BODY, self.all(all, Self::item))
    }

    fn head(&self, it: Head) -> Ast {
        match it {
            Head::Literal(it) => self.literal(it),
            Head::Either(at, all) => self.make(kinds::DISJUNCTION, at, vec![(ELEMENTS, self.all(all, Self::conditional))]),
            Head::Aggregate(it) => self.aggregate(it),
            Head::Theory(it) => self.theory_atom(it),
        }
    }

    // Theories

    fn theory_atom(&self, it: TheoryAtom) -> Ast {
        let element = |maker: &Self, (terms, condition): (Vec<TheoryTerm>, Vec<Lit>)| {
            let values = vec![(TERMS, maker.all(terms, Self::theory_term)), (CONDITION, maker.all(condition, Self::literal))];
            Ast::new(kinds::THEORY_ATOM_ELEMENT, values)
        };
        let guard = it.guard.map(|(operator, term)| {
            Ast::new(kinds::THEORY_GUARD, vec![(OPERATOR_NAME, text(&operator)), (TERM, node(self.theory_term(term)))])
        });
        let name = it.name.at;
        let values = vec![(TERM, node(self.atom_term(it.name, name))), (ELEMENTS, self.all(it.elements, element)), (GUARD, Val::Maybe(guard))];
        self.make(kinds::THEORY_ATOM, it.at, values)
    }

    fn theory_term(&self, it: TheoryTerm) -> Ast {
        let at = it.at;
        let sequence = |kind: i32, all: Vec<TheoryTerm>| {
            self.make(kinds::THEORY_SEQUENCE, at, vec![(SEQUENCE_TYPE, number(kind)), (TERMS, self.all(all, Self::theory_term))])
        };
        match it.kind {
            TheoryKind::Num(it) => self.symbol(at, symbols::number(it as i32)),
            TheoryKind::Str(it) => self.symbol(at, symbols::text(&it)),
            TheoryKind::Inf => self.symbol(at, symbols::INF),
            TheoryKind::Sup => self.symbol(at, symbols::SUP),
            TheoryKind::Sym(name) => self.symbol(at, symbols::function(&name, &[], true)),
            TheoryKind::Var(name) => self.variable(at, &name),
            TheoryKind::Fun(name, all) => self.make(kinds::THEORY_FUNCTION, at, vec![(NAME, text(&name)), (ARGUMENTS, self.all(all, Self::theory_term))]),
            TheoryKind::Tuple(all) => sequence(0, all),
            TheoryKind::Set(all) => sequence(1, all),
            TheoryKind::List(all) => sequence(2, all),
            TheoryKind::Mixed(all) => {
                let part = |maker: &Self, (operators, term): (Vec<String>, TheoryTerm)| {
                    let operators = Val::Strs(operators.iter().map(|it| fixed(it)).collect());
                    Ast::new(kinds::THEORY_UNPARSED_TERM_ELEMENT, vec![(OPERATORS, operators), (TERM, node(maker.theory_term(term)))])
                };
                self.make(kinds::THEORY_UNPARSED_TERM, at, vec![(ELEMENTS, self.all(all, part))])
            }
        }
    }

    fn theory_definition(&self, at: Loc, name: &str, terms: Vec<TermDef>, atoms: Vec<AtomDef>) -> Ast {
        let operator = |maker: &Self, it: OperatorDef| {
            let kind = match it.arity {
                Arity::Unary => 0,
                Arity::Left => 1,
                Arity::Right => 2,
            };
            let values = vec![(NAME, text(&it.name)), (PRIORITY, number(it.priority as i32)), (OPERATOR_TYPE, number(kind))];
            maker.make(kinds::THEORY_OPERATOR_DEFINITION, it.at, values)
        };
        let term = |maker: &Self, it: TermDef| {
            maker.make(kinds::THEORY_TERM_DEFINITION, it.at, vec![(NAME, text(&it.name)), (OPERATORS, maker.all(it.operators, operator))])
        };
        let atom = |maker: &Self, it: AtomDef| {
            let kind = match it.kind {
                Kind::Head => 0,
                Kind::Body => 1,
                Kind::Any => 2,
                Kind::Directive => 3,
            };
            let guard = it.guard.map(|(operators, term)| {
                let operators = Val::Strs(operators.iter().map(|it| fixed(it)).collect());
                Ast::new(kinds::THEORY_GUARD_DEFINITION, vec![(OPERATORS, operators), (TERM, text(&term))])
            });
            let values = vec![
                (ATOM_TYPE, number(kind)),
                (NAME, text(&it.name)),
                (ARITY, number(it.arity as i32)),
                (TERM, text(&it.elements)),
                (GUARD, Val::Maybe(guard)),
            ];
            maker.make(kinds::THEORY_ATOM_DEFINITION, it.at, values)
        };
        self.make(kinds::THEORY_DEFINITION, at, vec![(NAME, text(name)), (TERMS, self.all(terms, term)), (ATOMS, self.all(atoms, atom))])
    }

    // Statements

    fn signature(&self, at: Loc, kind: i32, it: Signature) -> Ast {
        let values = vec![(NAME, text(&it.name)), (ARITY, number(it.arity as i32)), (POSITIVE, number(!it.is_negative as i32))];
        self.make(kind, at, values)
    }

    /// Without a priority, this is 0, and where that is said to be.
    fn priority(&self, it: Option<Expr>, at: Loc) -> (i32, Val) {
        (PRIORITY, node(it.map_or_else(|| self.symbol(at, symbols::number(0)), |it| self.term(it))))
    }

    fn cost(&self, at: Loc, it: Cost, is_gain: bool, body: Val) -> Ast {
        let mut weight = self.term(it.weight);
        if is_gain {
            weight = self.unary(it.at, Sign::Minus, weight);
        }
        self.make(kinds::MINIMIZE, at, vec![(WEIGHT, node(weight)), self.priority(it.priority, it.at), (TERMS, self.all(it.more, Self::term)), (BODY, body)])
    }

    fn part_node(&self, at: Loc, name: &str, parameters: Vec<Ast>) -> Ast {
        self.make(kinds::PROGRAM, at, vec![(NAME, text(name)), (PARAMETERS, Val::Nodes(parameters))])
    }

    /// Says which part this text starts in.
    fn start_part(&mut self) -> Read {
        let it = self.part_node(((1, 1), (1, 1)), &self.part.0, self.part.1.clone());
        self.out.emit(it)
    }

    fn include(&mut self, at: Loc, name: &str, is_builtin: bool) -> Read {
        let place = self.at(at).text();
        if is_builtin {
            if name != "incmode" {
                self.out.mistake(&place, &format!(" error: file could not be opened:\n  <{name}>"));
            } else if std::mem::replace(&mut self.out.is_incremental, true) {
                self.out.log.say(3, &format!("{place}: warning: already included file:\n  <incmode>\n"));
            }
            return Ok(());
        }
        let Some((path, source)) = open(self.out, &place, name, Some(self.file)) else { return Ok(()) };
        read(self.out, &path, &source, self.part.clone())?;
        // As in clingo, what follows is in the part that this text started in, whatever `#program` came since.
        self.start_part()
    }
}

impl Sink for Maker<'_> {
    fn comment(&mut self, it: Comment, source: &str) -> Read {
        let values = vec![(VALUE, text(&source[it.at..it.end])), (COMMENT_TYPE, number(it.is_block as i32))];
        let it = self.make(kinds::COMMENT, it.loc, values);
        self.out.emit(it)
    }

    fn statement(&mut self, it: Statement, whole: Extent, _around: &Around) -> Read {
        let at = whole.loc;
        let it = match it {
            Statement::Rule(head, body) => {
                let head = head.map_or_else(|| self.boolean(at, false), |it| self.head(it));
                self.make(kinds::RULE, at, vec![(HEAD, node(head)), self.body(body)])
            }
            Statement::Weak(body, cost) => self.cost(at, cost, false, self.body(body).1),
            Statement::Optimize { is_gain, cost, body } => self.cost(at, cost, is_gain, self.all(body, Self::literal)),
            Statement::ShowSignature(it) => {
                let it = it.unwrap_or(Signature { is_negative: false, name: String::new(), arity: 0 });
                self.signature(at, kinds::SHOW_SIGNATURE, it)
            }
            Statement::Show(term, body) => self.make(kinds::SHOW_TERM, at, vec![(TERM, node(self.term(term))), self.body(body)]),
            Statement::Defined(it) => self.signature(at, kinds::DEFINED, it),
            Statement::ProjectSignature(it) => self.signature(at, kinds::PROJECT_SIGNATURE, it),
            Statement::Project(atom, body) => self.make(kinds::PROJECT_ATOM, at, vec![(ATOM, node(self.atom(atom))), self.body(body)]),
            Statement::Edge(pairs, body) => {
                let body = self.body(body);
                for (from, to) in pairs {
                    let it = self.make(kinds::EDGE, at, vec![(NODE_U, node(self.term(from))), (NODE_V, node(self.term(to))), body.clone()]);
                    self.out.emit(it)?;
                }
                return Ok(());
            }
            Statement::Heuristic { atom, body, bias, priority, modifier } => {
                let atom = (ATOM, node(self.atom(atom)));
                let values = vec![atom, self.body(body), (BIAS, node(self.term(bias))), self.priority(priority, at), (MODIFIER, node(self.term(modifier)))];
                self.make(kinds::HEURISTIC, at, values)
            }
            Statement::Const { name, value, is_default } => {
                let values = vec![(NAME, text(&name)), (VALUE, node(self.term(value))), (IS_DEFAULT, number(is_default as i32))];
                self.make(kinds::DEFINITION, at, values)
            }
            Statement::External { atom, body, value } => {
                let value = value.map_or_else(|| self.symbol(at, symbols::function("false", &[], true)), |it| self.term(it));
                self.make(kinds::EXTERNAL, at, vec![(ATOM, node(self.atom(atom))), self.body(body), (EXTERNAL_TYPE, node(value))])
            }
            Statement::Program(name, all) => {
                let all = all.into_iter().map(|(at, name)| self.make(kinds::ID, at, vec![(NAME, text(&name))])).collect();
                self.part_node(at, &name, all)
            }
            Statement::Script { language, code } => self.make(kinds::SCRIPT, at, vec![(NAME, text(&language)), (CODE, text(&code))]),
            Statement::Theory { name, terms, atoms } => self.theory_definition(at, &name, terms, atoms),
            Statement::Include { name, is_builtin } => return self.include(at, &name, is_builtin),
        };
        self.out.emit(it)
    }
}

/// Makes the nodes of a text that starts in this program part. What is wrong with it is reported.
fn read(out: &mut Output, file: &str, source: &str, part: (String, Vec<Ast>)) -> Read {
    let mut maker = Maker { out, file: fixed(file), part };
    maker.start_part()?;
    for it in text::parser::read(source, &mut maker)? {
        out.mistake(file, &it);
    }
    Ok(())
}

/// The path and the text of a file that wasn't read yet. What is wrong is reported.
fn open(out: &mut Output, place: &str, file: &str, from: Option<&str>) -> Option<(String, String)> {
    let path = if file == "-" { Some(PathBuf::from("-")) } else { Loader::find(file, from) };
    let Some(path) = path else {
        out.mistake(place, &format!(" error: file could not be opened:\n  {file}"));
        return None;
    };
    let whole = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
    if out.seen.contains(&whole) {
        out.log.say(3, &format!("{place}: warning: already included file:\n  {file}\n"));
        return None;
    }
    out.seen.push(whole);
    let mut source = String::new();
    let result = if file == "-" {
        std::io::Read::read_to_string(&mut std::io::stdin(), &mut source).map(|_| ())
    } else {
        std::fs::read_to_string(&path).map(|it| source = it)
    };
    if result.is_err() {
        out.mistake(place, &format!(" error: file could not be opened:\n  {file}"));
        return None;
    }
    Some((if file == "-" { "-".to_string() } else { path.to_string_lossy().to_string() }, source))
}

fn finish(result: Read, out: &Output) -> Done {
    match result {
        Err(Stop::Halt) => Err(known()),
        _ if out.has_error => fail("syntax error"),
        _ => Ok(()),
    }
}

fn base() -> (String, Vec<Ast>) {
    ("base".to_string(), Vec::new())
}

fn output(f: u64, data: u64, logger: u64, logger_data: u64, limit: u32) -> Output {
    Output { f, data, log: Logger::new(logger, logger_data, limit), has_error: false, seen: Vec::new(), is_incremental: false }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_parse_string(source: *const u8, f: u64, data: u64, _control: *mut Ctl, logger: u64, logger_data: u64, limit: u32) -> bool {
    crate::control::take_folders();
    let mut out = output(f, data, logger, logger_data, limit);
    let source = unsafe { string(source) };
    let result = read(&mut out, "<string>", &source, base());
    done(finish(result, &out))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_parse_files(files: *const *const u8, size: usize, f: u64, data: u64, _control: *mut Ctl, logger: u64, logger_data: u64, limit: u32) -> bool {
    crate::control::take_folders();
    let mut out = output(f, data, logger, logger_data, limit);
    let mut files: Vec<String> = unsafe { slice(files, size).iter().map(|it| string(*it)).collect() };
    if files.is_empty() {
        files.push("-".to_string());
    }
    let mut result = Ok(());
    let mut texts = Vec::new();
    for it in files.iter() {
        texts.extend(open(&mut out, "<cmd>", it, None));
    }
    // Clingo has them on a stack.
    for (path, source) in texts.iter().rev() {
        result = read(&mut out, path, source, base());
        if result.is_err() {
            break;
        }
    }
    done(finish(result, &out))
}

// A program builder is the control that it adds to.

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_init(it: *mut Ctl, out: *mut *mut Ctl) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_begin(it: *mut Ctl) -> bool {
    unsafe { ctl(it).part = ("base".to_string(), Vec::new()) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_end(it: *mut Ctl) -> bool {
    done(unsafe { ctl(it) }.after_reading())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_add(it: *mut Ctl, node: *mut Node) -> bool {
    done(unsafe { ctl(it).add_tree(&Ast::shared(node)) })
}
