import Grounding.Syntax

/-!
# Showing programs

This writes a program as text. `RoundTrip.lean` proves that the checker reads this text as the very same program. So to
know what the checker has read, whatever the source looked like, one needs to trust this file and not the parser.
-/

namespace Grounding

inductive Mark where
  | implied | weak | iff
  | eq | ne | lt | le | gt | ge
  | xor | or | and | plus | minus | times | slash | backslash | power
  | compl | bar | dots
  | lpar | rpar | lbrace | rbrace | lbracket | rbracket
  | comma | semicolon | colon | dot | at
deriving Repr, DecidableEq, Inhabited

inductive Directive where
  | inf | sup | true | false | count | sum | sumPlus | min | max | minimize | maximize | const | show | delayed
  | other (name : String)
deriving Repr, DecidableEq, Inhabited

inductive Token where
  | num (n : Nat)
  /-- It starts with a small letter, perhaps after some `_`. -/
  | name (s : String)
  | var (s : String)
  | str (s : String)
  | not
  | directive (d : Directive)
  | mark (m : Mark)
deriving Repr, DecidableEq, Inhabited

/-! ## Tokens as text -/

def Mark.text : Mark → List Char
  | .implied => [':', '-'] | .weak => [':', '~'] | .iff => ['<', '=', '>']
  | .eq => ['='] | .ne => ['!', '='] | .lt => ['<'] | .le => ['<', '='] | .gt => ['>'] | .ge => ['>', '=']
  | .xor => ['^'] | .or => ['?'] | .and => ['&'] | .plus => ['+'] | .minus => ['-'] | .times => ['*']
  | .slash => ['/'] | .backslash => ['\\'] | .power => ['*', '*']
  | .compl => ['~'] | .bar => ['|'] | .dots => ['.', '.']
  | .lpar => ['('] | .rpar => [')'] | .lbrace => ['{'] | .rbrace => ['}'] | .lbracket => ['['] | .rbracket => [']']
  | .comma => [','] | .semicolon => [';'] | .colon => [':'] | .dot => ['.'] | .at => ['@']

def Directive.text : Directive → List Char
  | .inf => ['i', 'n', 'f'] | .sup => ['s', 'u', 'p'] | .true => ['t', 'r', 'u', 'e']
  | .false => ['f', 'a', 'l', 's', 'e'] | .count => ['c', 'o', 'u', 'n', 't'] | .sum => ['s', 'u', 'm']
  | .min => ['m', 'i', 'n'] | .max => ['m', 'a', 'x']
  | .sumPlus => ['s', 'u', 'm', '+'] | .minimize => "minimize".toList | .maximize => "maximize".toList
  | .const => "const".toList | .show => "show".toList | .delayed => "delayed".toList
  | .other s => s.toList

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

/-- The decimal digits of a number. -/
def digits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else digits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

def escape : List Char → List Char
  | [] => []
  | '\n' :: cs => '\\' :: 'n' :: escape cs
  | '\\' :: cs => '\\' :: '\\' :: escape cs
  | '"' :: cs => '\\' :: '"' :: escape cs
  | c :: cs => c :: escape cs

def Token.text : Token → List Char
  | .num n => digits n
  | .name s | .var s => s.toList
  | .str s => '"' :: (escape s.toList ++ ['"'])
  | .not => ['n', 'o', 't']
  | .directive d => '#' :: d.text
  | .mark m => m.text

def isWord (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Whether the text of a token ends for sure if this comes next. -/
def Token.endsAt : Token → Char → Bool
  | .str _, _ => true
  | .directive _, c => !isWord c && c != '+'
  | .mark m, c => match m with
    | .lt => c != '=' && c != '>'
    | .le => c != '>'
    | .gt | .eq => c != '='
    | .colon => c != '-' && c != '~'
    | .dot => c != '.'
    | .times => c != '*'
    | _ => true
  | _, c => !isWord c

/-- What looks better without a space between these. -/
def isTight (a b : Token) : Bool :=
  let arithmetic : List Mark := [.xor, .or, .and, .plus, .minus, .times, .slash, .backslash, .power, .compl, .dots, .at]
  let relations : List Mark := [.implied, .weak, .comma, .semicolon, .colon, .eq, .ne, .lt, .le, .gt, .ge]
  match a, b with
  | .not, _ | .mark .dot, .mark .lbracket => false
  | .mark .comma, .mark .rpar => true
  | .mark a, .mark b => !relations.contains a && !relations.contains b || [.comma, .semicolon].contains b
  | .mark a, _ => arithmetic.contains a || [.lpar, .lbrace, .lbracket, .bar].contains a
  | _, .mark b => arithmetic.contains b || [.lpar, .rpar, .rbrace, .rbracket, .bar, .comma, .semicolon, .dot].contains b ||
    match a with
    | .directive _ => b = .lbrace
    | _ => false
  | _, _ => false

/-- What is between two tokens. A statement ends in `.` or in `]`. -/
def gap (a b : Token) : List Char :=
  if a = .mark .rbracket || a = .mark .dot && b != .mark .lbracket then ['\n']
  else if isTight a b && a.endsAt (b.text.headD ' ') then []
  else [' ']

def render : List Token → List Char
  | [] => []
  | [a] => a.text ++ ['\n']
  | a :: b :: rest => a.text ++ gap a b ++ render (b :: rest)

/-! ## Programs as tokens -/

def Op.mark : Op → Mark
  | .add => .plus | .sub => .minus | .mul => .times | .div => .slash | .mod => .backslash
  | .pow => .power | .and => .and | .or => .or | .xor => .xor

def Rel.mark : Rel → Mark
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- `a < b` is `b > a`. -/
def Rel.flip : Rel → Rel
  | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | rel => rel

/-- Whether it needs parentheses to be a part of another term. -/
def Term.isCompound : Term → Bool
  | .bin .. | .neg _ | .compl _ | .range .. => true
  | .val (.num n) => n < 0
  | _ => false

def wrap (t : Term) (toks : List Token) : List Token :=
  if t.isCompound then .mark .lpar :: (toks ++ [.mark .rpar]) else toks

def nameToks (s : String) : List Token := if s = "" then [.mark .lpar, .mark .rpar] else [.name s]

/-- The name before the parentheses, if there is one. -/
def Term.name : Term → String
  | .fn f _ => f
  | .val (.sym s) => s
  | _ => ""

/-- The name of all these terms, or nothing if there is no such name. -/
def sharedName : List Term → String
  | [] => ""
  | t :: ts => if ts.all fun t' => t'.name = t.name then t.name else ""

mutual
def Term.toks : Term → List Token
  | .val .inf => [.directive .inf]
  | .val .sup => [.directive .sup]
  | .val (.num n) => if n < 0 then [.mark .minus, .num n.natAbs] else [.num n.natAbs]
  | .val (.sym s) => nameToks s
  | .val (.str s) => [.str s]
  -- The parser gives no such term.
  | .val (.fn _ _) => []
  | .var x => [.var x]
  | .fn f ts =>
    (if f = "" then [] else [.name f]) ++ .mark .lpar :: (Term.allToks .comma ts ++
      -- `(a)` is just `a`, and `(a,)` is a tuple.
      (if f = "" && ts.length = 1 then [.mark .comma] else []) ++ [.mark .rpar])
  | .bin op a b => wrap a a.toks ++ .mark op.mark :: wrap b b.toks
  | .neg a => .mark .minus :: wrap a a.toks
  | .compl a => .mark .compl :: wrap a a.toks
  | .abs a => .mark .bar :: (a.toks ++ [.mark .bar])
  | .range a b => wrap a a.toks ++ .mark .dots :: wrap b b.toks
  -- `(p(1);p(2))` is `p(1;2)`, and as an atom it has to be written like that.
  | .pool ts =>
    if sharedName ts = "" then .mark .lpar :: (Term.allToks .semicolon ts ++ [.mark .rpar])
    else .name (sharedName ts) :: .mark .lpar :: (Term.partsToks ts ++ [.mark .rpar])
/-- These, with a mark between them. -/
def Term.allToks (m : Mark) : List Term → List Token
  | [] => []
  | [t] => t.toks
  | t :: t' :: ts => t.toks ++ .mark m :: Term.allToks m (t' :: ts)
/-- What is between the parentheses of a term with a name. -/
def Term.partToks : Term → List Token
  | .fn _ ts => Term.allToks .comma ts
  | _ => []
def Term.partsToks : List Term → List Token
  | [] => []
  | [t] => t.partToks
  | t :: t' :: ts => t.partToks ++ .mark .semicolon :: Term.partsToks (t' :: ts)
end

/-- Lists of tokens, with a mark between them. -/
def joined (m : Mark) : List (List Token) → List Token
  | [] => []
  | [a] => a
  | a :: b :: rest => a ++ .mark m :: joined m (b :: rest)

def Sign.toks : Sign → List Token
  | .pos => []
  | .neg => [.not]
  | .nneg => [.not, .not]

def Lit.toks : Lit → List Token
  | .atom s t => s.toks ++ t.toks
  | .cmp a rel b => a.toks ++ .mark rel.mark :: b.toks

/-- `: a, b`, or nothing without a condition. -/
def condToks (cond : List Lit) : List Token :=
  if cond.isEmpty then [] else .mark .colon :: joined .comma (cond.map Lit.toks)

/-- An element of a choice. -/
def Element.toks (e : Element) : List Token := e.atom.toks ++ condToks e.cond

/-- An element of an aggregate, which has a tuple. -/
def Element.tupleToks (e : Element) : List Token :=
  match e.atom, e.cond with
  | .fn _ [], [] => [.mark .colon]
  | .fn _ ts, cond => Term.allToks .comma ts ++ condToks cond
  -- The parser gives no such element.
  | _, _ => []

def Fold.directive : Fold → Directive
  | .count => .count | .sum => .sum | .sumPlus => .sumPlus
  | .min => .min | .max => .max
  -- The parser gives no such aggregate.
  | .all => .count

def braces (all : List (List Token)) : List Token := .mark .lbrace :: (joined .semicolon all ++ [.mark .rbrace])

/-- With two guards, the first is on the left. -/
def Agg.toks (a : Agg) : List Token :=
  let whole := .directive a.fold.directive :: braces (a.elements.map Element.tupleToks)
  a.sign.toks ++ match a.guards with
  | [] => whole
  | [(rel, t)] => whole ++ .mark rel.mark :: t.toks
  | (rel, t) :: (rel', t') :: _ => t.toks ++ .mark rel.flip.mark :: (whole ++ .mark rel'.mark :: t'.toks)

/-- `lit : a, b`. -/
def Conditional.toks (c : Conditional) : List Token := c.lit.toks ++ .mark .colon :: joined .comma (c.cond.map Lit.toks)

/-- After a condition there has to be `;`, so these come last. -/
def bodyToks (body : List Lit) (aggs : List Agg) (conds : List Conditional) : List Token :=
  joined .semicolon ((if body.isEmpty && aggs.isEmpty then [] else [joined .comma (body.map Lit.toks ++ aggs.map Agg.toks)]) ++
    conds.map Conditional.toks)

/-- `<= t`, or nothing without a bound. -/
def upperToks : Option Term → List Token
  | some t => .mark .le :: t.toks
  | none => []

def Head.toks : Head → List Token
  | .constraint => []
  | .atom t => t.toks
  | .choice lower es upper =>
    (match lower with | some t => t.toks ++ [.mark .le] | none => []) ++ braces (es.map Element.toks) ++ upperToks upper
  | .either es => joined .semicolon (es.map Element.toks)

def Rule.toks (r : Rule) : List Token :=
  let needsMark := match r.head with | .constraint => true | _ => !(r.body.isEmpty && r.aggs.isEmpty && r.conds.isEmpty)
  r.head.toks ++ (if needsMark then [.mark .implied] else []) ++ bodyToks r.body r.aggs r.conds ++ [.mark .dot]

def Weak.toks (w : Weak) : List Token :=
  .mark .weak :: (bodyToks w.body w.aggs w.conds ++ .mark .dot :: .mark .lbracket :: (w.weight.toks ++ .mark .at ::
    (w.priority.toks ++ (if w.tuple.isEmpty then [] else .mark .comma :: Term.allToks .comma w.tuple) ++ [.mark .rbracket])))

def Task.toks (T : Task) : List Token := T.rules.flatMap Rule.toks ++ T.weak.flatMap Weak.toks

/-- The program as text, with its rules first. -/
def Task.shown (T : Task) : String := String.ofList (render T.toks)

end Grounding
