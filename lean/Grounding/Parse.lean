import Grounding.Show
import Grounding.Signs

/-!
# Reading programs

It reads the same language as `crates/text`. It also reads the `#delayed` lines with which `clingo --text` writes choices
with bounds. `RoundTrip.lean` proves that what `Show.lean` writes is read as it was. Nothing here has to be trusted if one
looks at that text.

Each function that can go on for long has a number that says how deep it may still go. `items` starts with enough.
-/

namespace Grounding.Parse

/-! ## Tokens -/

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 99

/-- A number in this base, and what comes after it. It is `none` without a digit. -/
def number (radix : Nat) (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile fun c => digit c < radix
  if ds.isEmpty then none
  else some (ds.foldl (fun n c => n * radix + digit c) 0, cs.dropWhile fun c => digit c < radix)

/-- The rest of a string, and what comes after it. -/
def string (text : List Char) : List Char → Except String (List Char × List Char)
  | '"' :: cs => .ok (text.reverse, cs)
  | '\\' :: 'n' :: cs => string ('\n' :: text) cs
  | '\\' :: '\\' :: cs => string ('\\' :: text) cs
  | '\\' :: '"' :: cs => string ('"' :: text) cs
  | '\\' :: _ => .error "unknown escape in a string"
  | '\n' :: _ => .error "this string has no end"
  | c :: cs => string (c :: text) cs
  | [] => .error "this string has no end"

/-- What comes after a comment, and the line that this is on. There are comments of `depth` more around it, and
`isLine` tells whether a `%` in it hides the rest of its line. -/
def comment (line depth : Nat) (isLine : Bool) : List Char → Option (Nat × List Char)
  | [] => none
  | '\n' :: cs => comment (line + 1) depth false cs
  | '*' :: '%' :: cs =>
    if isLine then comment line depth true cs
    else match depth with
      | 0 => some (line, cs)
      | depth + 1 => comment line depth false cs
  | '%' :: '*' :: cs => comment line (if isLine then depth else depth + 1) isLine cs
  | '%' :: cs => comment line depth true cs
  | _ :: cs => comment line depth isLine cs

def mark : List Char → Option (Mark × List Char)
  | '<' :: '=' :: '>' :: cs => some (.iff, cs)
  | '<' :: '=' :: cs => some (.le, cs)
  | '<' :: '>' :: cs => some (.ne, cs)
  | '<' :: cs => some (.lt, cs)
  | '>' :: '=' :: cs => some (.ge, cs)
  | '>' :: cs => some (.gt, cs)
  | '=' :: '=' :: cs => some (.eq, cs)
  | '=' :: cs => some (.eq, cs)
  | '!' :: '=' :: cs => some (.ne, cs)
  | ':' :: '-' :: cs => some (.implied, cs)
  | ':' :: '~' :: cs => some (.weak, cs)
  | ':' :: cs => some (.colon, cs)
  | '.' :: '.' :: cs => some (.dots, cs)
  | '.' :: cs => some (.dot, cs)
  | '*' :: '*' :: cs => some (.power, cs)
  | '*' :: cs => some (.times, cs)
  | '^' :: cs => some (.xor, cs)
  | '?' :: cs => some (.or, cs)
  | '&' :: cs => some (.and, cs)
  | '+' :: cs => some (.plus, cs)
  | '-' :: cs => some (.minus, cs)
  | '/' :: cs => some (.slash, cs)
  | '\\' :: cs => some (.backslash, cs)
  | '~' :: cs => some (.compl, cs)
  | '|' :: cs => some (.bar, cs)
  | '(' :: cs => some (.lpar, cs)
  | ')' :: cs => some (.rpar, cs)
  | '{' :: cs => some (.lbrace, cs)
  | '}' :: cs => some (.rbrace, cs)
  | '[' :: cs => some (.lbracket, cs)
  | ']' :: cs => some (.rbracket, cs)
  | ',' :: cs => some (.comma, cs)
  | ';' :: cs => some (.semicolon, cs)
  | '@' :: cs => some (.at, cs)
  | _ => none

def directive (word : List Char) (cs : List Char) : Directive × List Char :=
  match word, cs with
  | ['s', 'u', 'm'], '+' :: cs => (.sumPlus, cs)
  | ['s', 'u', 'm'], cs => (.sum, cs)
  | ['i', 'n', 'f'], cs => (.inf, cs)
  | ['s', 'u', 'p'], cs => (.sup, cs)
  | ['t', 'r', 'u', 'e'], cs => (.true, cs)
  | ['f', 'a', 'l', 's', 'e'], cs => (.false, cs)
  | ['c', 'o', 'u', 'n', 't'], cs => (.count, cs)
  | ['m', 'i', 'n'], cs => (.min, cs)
  | ['m', 'a', 'x'], cs => (.max, cs)
  | word, cs => match String.ofList word with
    | "minimize" | "minimise" => (.minimize, cs)
    | "maximize" | "maximise" => (.maximize, cs)
    | "const" => (.const, cs)
    | "show" => (.show, cs)
    | "delayed" => (.delayed, cs)
    | s => (.other s, cs)

/-- Whether a word is a name, and not a variable. -/
def isNameWord (word : List Char) : Bool := ((word.dropWhile (· == '_')).head?.map Char.isLower).getD false

/-- Whether a word is a variable. -/
def isVarWord (word : List Char) : Bool :=
  word = ['_'] || ((word.dropWhile (· == '_')).head?.map Char.isUpper).getD false

def wordToken (word : List Char) : Token :=
  if word = ['n', 'o', 't'] then .not
  else if isNameWord word then .name (String.ofList word) else .var (String.ofList word)

/-- Each token with its line, the last one first. -/
def lex : Nat → Nat → List (Token × Nat) → List Char → Except String (List (Token × Nat))
  | 0, line, _, _ => .error s!"line {line}: this is too long"
  | _ + 1, _, out, [] => .ok out
  | n + 1, line, out, c :: cs =>
    let error {α} (what : String) : Except String α := .error s!"line {line}: {what}"
    if c = '\n' then lex n (line + 1) out cs
    else if c.isWhitespace then lex n line out cs
    else if c = '%' then match cs with
      | '*' :: cs => match comment line 0 false cs with
        | some (line, cs) => lex n line out cs
        | none => error "this comment has no end"
      | cs => lex n line out (cs.dropWhile (· ≠ '\n'))
    else if c = '"' then match string [] cs with
      | .ok (text, cs) => lex n line ((.str (String.ofList text), line) :: out) cs
      | .error what => error what
    else if c = '#' then
      let (d, cs) := directive (cs.takeWhile isWord) (cs.dropWhile isWord)
      lex n line ((.directive d, line) :: out) cs
    else if c.isDigit then
      let found := match c, cs with
        | '0', 'x' :: cs => number 16 cs
        | '0', 'o' :: cs => number 8 cs
        | '0', 'b' :: cs => number 2 cs
        | '0', cs => some (0, cs)
        | _, _ => number 10 (c :: cs)
      match found with
      | some (k, cs) => lex n line ((.num k, line) :: out) cs
      | none => error "a number needs a digit"
    else if isWord c then
      let word := (c :: cs).takeWhile isWord
      if isNameWord word || isVarWord word then lex n line ((wordToken word, line) :: out) ((c :: cs).dropWhile isWord)
      else error "this is neither a name nor a variable"
    else match mark (c :: cs) with
      | some (m, cs) => lex n line ((.mark m, line) :: out) cs
      | none => error "unexpected character"

/-- Each `_` becomes a variable of its own, with a name that the program doesn't have. -/
def nameBlanks (toks : List Token) : List Token :=
  if toks.contains (.var "_") then
    let used := Std.HashSet.ofList (toks.filterMap fun | .var x => some x | _ => none)
    let rec go : Nat → List Token → List Token → List Token
      | _, out, [] => out.reverse
      | k, out, .var x :: toks =>
        if x = "_" then
          -- Of these names, not all can be in use.
          let k := ((List.range (used.size + 1)).find? fun i => !used.contains s!"_X{k + i}").getD 0 + k
          go (k + 1) (.var s!"_X{k}" :: out) toks
        else go k (.var x :: out) toks
      | k, out, tok :: toks => go k (tok :: out) toks
    go 1 [] toks
  else toks

/-! ## Terms -/

/-- What was read, and the tokens after it. An error says how many tokens were left. -/
local notation "Read " α:max => Except (String × Nat) (α × List Token)

def fail {α} (what : String) (toks : List Token) : Except (String × Nat) α := .error (what, toks.length)

def tooDeep {α} (toks : List Token) : Except (String × Nat) α := fail "this is nested too deeply" toks

def expect (m : Mark) : List Token → Except (String × Nat) (List Token)
  | .mark m' :: toks => if m' = m then .ok toks else fail s!"expected `{String.ofList m.text}`" (.mark m' :: toks)
  | toks => fail s!"expected `{String.ofList m.text}`" toks

/-- An operator, and how strongly it binds. -/
def binary : Mark → Option (Op × Nat)
  | .xor => some (.xor, 1)
  | .or => some (.or, 2)
  | .and => some (.and, 3)
  | .plus => some (.add, 4)
  | .minus => some (.sub, 4)
  | .times => some (.mul, 5)
  | .slash => some (.div, 5)
  | .backslash => some (.mod, 5)
  | .power => some (.pow, 6)
  | _ => none

def oneOrPool : List Term → Term
  | [t] => t
  | ts => .pool ts

def isPlainAtom : Term → Bool
  | .val (.sym s) => s ≠ ""
  | .fn f _ => f ≠ ""
  | .pool ts => sharedName ts ≠ ""
  | _ => false

/-- `p(X)` or `-p(X)`. -/
def isAtom : Term → Bool
  | .neg t => isPlainAtom t
  | t => isPlainAtom t

def negate : Term → Term
  | .val (.num n) => .val (.num (-n))
  | t => .neg t

/-- A name with one part of what is between its parentheses. -/
def call (f : String) (part : List Term × Bool) : Term := if part.1.isEmpty then .val (.sym f) else .fn f part.1

/-- One part of what is between parentheses without a name. The flag says that a comma came last. -/
def tuple : List Term × Bool → Term
  | ([t], false) => t
  | ([], _) => .val (.sym "")
  | (ts, _) => .fn "" ts

mutual
def term : Nat → List Token → Read Term
  | 0, toks => tooDeep toks
  | n + 1, toks => do
    let (a, toks) ← level n 1 toks
    match toks with
    | .mark .dots :: toks =>
      let (b, toks) ← level n 1 toks
      return (.range a b, toks)
    | toks => return (a, toks)
/-- All operators but `**` group to the left. -/
def level : Nat → Nat → List Token → Read Term
  | 0, _, toks => tooDeep toks
  | n + 1, least, toks => do
    let (a, toks) ← unary n toks
    more n least a toks
def more : Nat → Nat → Term → List Token → Read Term
  | 0, _, _, toks => tooDeep toks
  | n + 1, least, left, .mark m :: toks => match binary m with
    | some (op, l) =>
      if l < least then .ok (left, .mark m :: toks)
      else do
        let (right, toks) ← level n (if op = .pow then l else l + 1) toks
        more n least (.bin op left right) toks
    | none => .ok (left, .mark m :: toks)
  | _ + 1, _, left, toks => .ok (left, toks)
def unary : Nat → List Token → Read Term
  | 0, toks => tooDeep toks
  | n + 1, .mark .minus :: toks => do
    let (t, toks) ← unary n toks
    return (negate t, toks)
  | n + 1, .mark .compl :: toks => do
    let (t, toks) ← unary n toks
    return (.compl t, toks)
  | n + 1, toks => primary n toks
def primary : Nat → List Token → Read Term
  | 0, toks => tooDeep toks
  | _ + 1, .num k :: toks => .ok (.val (.num k), toks)
  | _ + 1, .str s :: toks => .ok (.val (.str s), toks)
  | _ + 1, .var x :: toks => .ok (.var x, toks)
  | _ + 1, .directive .inf :: toks => .ok (.val .inf, toks)
  | _ + 1, .directive .sup :: toks => .ok (.val .sup, toks)
  | n + 1, .name f :: .mark .lpar :: toks => do
    let (parts, toks) ← arguments n [] toks
    if parts.any (·.2) then fail "expected a term after a comma" toks
    return (oneOrPool (parts.map (call f)), toks)
  | _ + 1, .name f :: toks => .ok (.val (.sym f), toks)
  | n + 1, .mark .lpar :: toks => do
    let (parts, toks) ← arguments n [] toks
    return (oneOrPool (parts.map tuple), toks)
  | n + 1, .mark .bar :: toks => do
    let (t, toks) ← term n toks
    return (.abs t, ← expect .bar toks)
  | _ + 1, toks => fail "expected a term" toks
/-- What is between parentheses, for each part of a pool. -/
def arguments : Nat → List (List Term × Bool) → List Token → Read (List (List Term × Bool))
  | 0, _, toks => tooDeep toks
  | n + 1, done, toks => do
    let (part, toks) ← list n [] toks
    match toks with
    | .mark .semicolon :: toks => arguments n (part :: done) toks
    | toks => return ((part :: done).reverse, ← expect .rpar toks)
def list : Nat → List Term → List Token → Read (List Term × Bool)
  | 0, _, toks => tooDeep toks
  | _ + 1, done, .mark .rpar :: toks => .ok ((done.reverse, !done.isEmpty), .mark .rpar :: toks)
  | _ + 1, done, .mark .semicolon :: toks => .ok ((done.reverse, !done.isEmpty), .mark .semicolon :: toks)
  | n + 1, done, toks => do
    let (t, toks) ← term n toks
    match toks with
    | .mark .comma :: toks => list n (t :: done) toks
    | toks => return (((t :: done).reverse, false), toks)
end

/-- Terms with commas between them. -/
def terms : Nat → List Term → List Token → Read (List Term)
  | 0, _, toks => tooDeep toks
  | n + 1, done, toks => do
    let (t, toks) ← term n toks
    match toks with
    | .mark .comma :: toks => terms n (t :: done) toks
    | toks => return ((t :: done).reverse, toks)

/-! ## Constants -/

mutual
def replace (cs : Std.HashMap String Term) : Term → Term
  | .val (.sym c) => cs.getD c (.val (.sym c))
  | .fn f ts => .fn f (replaceAll cs ts)
  | .bin op a b => .bin op (replace cs a) (replace cs b)
  | .neg a => negate (replace cs a)
  | .compl a => .compl (replace cs a)
  | .abs a => .abs (replace cs a)
  | .range a b => .range (replace cs a) (replace cs b)
  | .pool ts => .pool (replaceAll cs ts)
  | t => t
def replaceAll (cs : Std.HashMap String Term) : List Term → List Term
  | [] => []
  | t :: ts => replace cs t :: replaceAll cs ts
end

mutual
/-- A constant doesn't replace the name of a predicate. -/
def replaceIn (cs : Std.HashMap String Term) : Term → Term
  | .val v => .val v
  | .pool ts => .pool (replaceInAll cs ts)
  | .neg t => .neg (replaceIn cs t)
  | t => replace cs t
def replaceInAll (cs : Std.HashMap String Term) : List Term → List Term
  | [] => []
  | t :: ts => replaceIn cs t :: replaceInAll cs ts
end

mutual
def mentions (cs : Std.HashMap String Term) : Term → Bool
  | .val (.sym c) => cs.contains c
  | .fn _ ts | .pool ts => mentionsAny cs ts
  | .bin _ a b | .range a b => mentions cs a || mentions cs b
  | .neg a | .compl a | .abs a => mentions cs a
  | _ => false
def mentionsAny (cs : Std.HashMap String Term) : List Term → Bool
  | [] => false
  | t :: ts => mentions cs t || mentionsAny cs ts
end

/-- What the program says elsewhere: its constants, if it has any, and the heads that `#delayed` stands for. -/
structure Env where
  constants : Option (Std.HashMap String Term) := none
  delayed : Std.HashMap Nat Head := ∅
  /-- No variable of the program starts with this. -/
  fresh : String := "_H"

def Env.term (env : Env) (t : Term) : Term :=
  match env.constants with
  | none => t
  | some cs => replace cs t

def Env.atom (env : Env) (t : Term) : Term :=
  match env.constants with
  | none => t
  | some cs => replaceIn cs t

/-! ## Intervals and pools in atoms

`{a(1..2)}` has two atoms, and `a(1..2) ; b` needs both or `b`. So a variable takes the place of such a term, and a
condition says what it is. -/

mutual
/-- The variable has the name `p`, or one that starts with it. -/
def hoist (p : String) : Term → Term × List Lit
  | .pool ts => (.var p, [.cmp (.var p) .eq (.pool ts)])
  | .range a b => (.var p, [.cmp (.var p) .eq (.range a b)])
  | .fn f ts => let (ts, ls) := hoistAll p 0 ts; (.fn f ts, ls)
  | .bin op a b =>
    let (a, ls) := hoist (p ++ "a") a
    let (b, ls') := hoist (p ++ "b") b
    (.bin op a b, ls ++ ls')
  | .neg a => let (a, ls) := hoist (p ++ "a") a; (.neg a, ls)
  | .compl a => let (a, ls) := hoist (p ++ "a") a; (.compl a, ls)
  | .abs a => let (a, ls) := hoist (p ++ "a") a; (.abs a, ls)
  | t => (t, [])
def hoistAll (p : String) (i : Nat) : List Term → List Term × List Lit
  | [] => ([], [])
  | t :: ts =>
    let (t, ls) := hoist s!"{p}_{i}" t
    let (ts, ls') := hoistAll p (i + 1) ts
    (t :: ts, ls ++ ls')
end

mutual
/-- The atoms that this one stands for, without intervals and pools. -/
def singles (p : String) : Term → List (Term × List Lit)
  | .pool ts => singlesAll p 0 ts
  | t => [hoist p t]
def singlesAll (p : String) (i : Nat) : List Term → List (Term × List Lit)
  | [] => []
  | t :: ts => singles s!"{p}p{i}" t ++ singlesAll p (i + 1) ts
end

/-- A name for what is read here. -/
def Env.name (env : Env) (toks : List Token) : String := s!"{env.fresh}{toks.length}"

/-! ## Literals -/

def relation : Mark → Option Rel
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | _ => none

def Rel.negated : Rel → Rel
  | .eq => .ne | .ne => .eq | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt

/-- No literal starts with another `not`. -/
def signs : List Token → Sign × List Token
  | .not :: .not :: toks => (.nneg, toks)
  | .not :: toks => (.neg, toks)
  | toks => (.pos, toks)

def seesAggregate : List Token → Bool
  | .mark .lbrace :: _ | .directive .count :: _ | .directive .sum :: _ | .directive .sumPlus :: _
  | .directive .min :: _ | .directive .max :: _ => true
  | _ => false

/-- Comparisons after a term, the last one first. -/
def chain (env : Env) (sign : Sign) : Nat → Term → List Lit → List Token → Read (List Lit)
  | 0, _, _, toks => tooDeep toks
  | n + 1, left, out, .mark m :: toks => match relation m with
    | none => .ok (out, .mark m :: toks)
    | some rel => do
      if seesAggregate toks then fail "expected one term before an aggregate, and none in a condition" toks
      let (right, toks) ← term n toks
      let right := env.term right
      chain env sign n right (.cmp left (if sign = .neg then Rel.negated rel else rel) right :: out) toks
  | _ + 1, _, out, toks => .ok (out, toks)

/-- What follows a literal's first term, if that isn't an aggregate. -/
def comparison (env : Env) (n : Nat) (sign : Sign) (left : Term) (toks : List Token) : Read (List Lit) := do
  let (out, rest) ← chain env sign n (env.term left) [] toks
  match out with
  | [] => if isAtom left then return ([.atom sign (env.atom left)], rest) else fail "expected a comparison" rest
  | [_] => return (out, rest)
  | _ =>
    if sign = .neg then fail "`not` of a chain of comparisons isn't supported" rest
    -- Both comparisons of such a term are about the same one of its values.
    else if out.dropLast.any fun | .cmp a _ _ => !a.isSingle | _ => false then
      fail "an interval or a pool inside a chain of comparisons isn't supported" rest
    else return (out.reverse, rest)

def zero : Term := .val (.num 0)

/-- A literal that is no aggregate. -/
def literal (env : Env) (n : Nat) (toks : List Token) : Read (List Lit) :=
  let (sign, toks) := signs toks
  match toks with
  | .directive .true :: toks => .ok ([.cmp zero (if sign = .neg then .ne else .eq) zero], toks)
  | .directive .false :: toks => .ok ([.cmp zero (if sign = .neg then .eq else .ne) zero], toks)
  | toks => do
    if seesAggregate toks then fail "an aggregate in a condition isn't supported" toks
    let (left, toks) ← term n toks
    if seesAggregate toks then fail "an aggregate in a condition isn't supported" toks
    comparison env n sign left toks

/-- The literals of a condition. The argument has those before them, the last one first. -/
def literals (env : Env) (d : Nat) : Nat → List Lit → List Token → Read (List Lit)
  | 0, _, toks => tooDeep toks
  | n + 1, out, toks => do
    let (ls, toks) ← literal env d toks
    match toks with
    | .mark .comma :: toks => literals env d n (ls.reverse ++ out) toks
    | toks => return ((ls.reverse ++ out).reverse, toks)

def condition (env : Env) (n : Nat) : List Token → Read (List Lit)
  | .mark .colon :: .mark .semicolon :: toks => .ok ([], .mark .semicolon :: toks)
  | .mark .colon :: .mark .rbrace :: toks => .ok ([], .mark .rbrace :: toks)
  | .mark .colon :: toks => literals env n n [] toks
  | toks => .ok ([], toks)

/-- What `read` reads, up to `}`, with `;` between. -/
def upToBrace {α} (read : List Token → Read α) : Nat → List α → List Token → Read (List α)
  | 0, _, toks => tooDeep toks
  | _ + 1, out, .mark .rbrace :: toks => .ok (out.reverse, toks)
  | n + 1, out, toks => do
    let (a, toks) ← read toks
    match toks with
    | .mark .semicolon :: toks => upToBrace read n (a :: out) toks
    | toks => return ((a :: out).reverse, ← expect .rbrace toks)

/-- An atom with a condition, as in `{a : b; not c}`. As clingo has it, the tuple names the atom so that it counts once. An
atom such as `a(1..2)` stands for several. -/
def setMember (env : Env) (n : Nat) (toks : List Token) : Read (List Element) := do
  let p := env.name toks
  let (sign, toks) := signs toks
  let (a, toks) ← term n toks
  if !isAtom a then fail "expected an atom" toks
  let a := env.atom a
  let (cond, toks) ← condition env n toks
  let k := match sign with | .pos => 0 | .neg => 1 | .nneg => 2
  return ((singles p a).map fun (a, ls) => ⟨.fn "" [.val (.num k), a], ls ++ .atom sign a :: cond⟩, toks)

def tupleMember (env : Env) (n : Nat) (toks : List Token) : Read Element := do
  let (ts, toks) ← match toks with
    | .mark .colon :: _ => .ok ([], toks)
    | toks => terms n [] toks
  let (cond, toks) ← condition env n toks
  return (⟨.fn "" (ts.map env.term), cond⟩, toks)

def endsBody : List Token → Bool
  | .mark .comma :: _ | .mark .semicolon :: _ | .mark .dot :: _ | .mark .colon :: _ => true
  | _ => false

/-- The guard on the right. A term alone is an upper bound. -/
def guard (env : Env) (n : Nat) (toks : List Token) : Read (List (Rel × Term)) :=
  let after (rel : Rel) (toks : List Token) : Read (List (Rel × Term)) := do
    let (t, toks) ← term n toks
    return ([(rel, env.term t)], toks)
  match toks with
  | .mark m :: rest => match relation m with
    | some rel => after rel rest
    | none => if endsBody toks then .ok ([], toks) else after .le toks
  | toks => after .le toks

/-- It starts at the name, or at `{`, which counts atoms. -/
def aggregate (env : Env) (n : Nat) (sign : Sign) (left : List (Rel × Term)) (toks : List Token) : Read Agg := do
  let of (fold : Fold) (member : List Token → Read Element) (toks : List Token) : Read Agg := do
    let (es, toks) ← upToBrace member n [] (← expect .lbrace toks)
    let (right, toks) ← guard env n toks
    return (⟨sign, fold, es, left ++ right⟩, toks)
  match toks with
  | .directive .count :: toks => of .count (tupleMember env n) toks
  | .directive .sum :: toks => of .sum (tupleMember env n) toks
  | .directive .sumPlus :: toks => of .sumPlus (tupleMember env n) toks
  | .directive .min :: toks => of .min (tupleMember env n) toks
  | .directive .max :: toks => of .max (tupleMember env n) toks
  | toks => do
    let (es, toks) ← upToBrace (setMember env n) n [] (← expect .lbrace toks)
    let (right, toks) ← guard env n toks
    return (⟨sign, .count, es.flatten, left ++ right⟩, toks)

/-- One part of a body: literals, or an aggregate. -/
def bodyPart (env : Env) (n : Nat) (toks : List Token) : Read (List Lit × List Agg) := do
  let (sign, after) := signs toks
  let one (left : List (Rel × Term)) (toks : List Token) : Read (List Lit × List Agg) := do
    let (a, toks) ← aggregate env n sign left toks
    return (([], [a]), toks)
  let plain (r : Read (List Lit)) : Read (List Lit × List Agg) := do
    let (ls, toks) ← r
    return ((ls, []), toks)
  if seesAggregate after then one [] after
  else match after with
  | .directive .true :: _ | .directive .false :: _ => plain (literal env n toks)
  | after =>
    let (left, rest) ← term n after
    if seesAggregate rest then one [(.ge, env.term left)] rest
    else match rest with
    | .mark m :: rest' => match relation m with
      | some rel =>
        if seesAggregate rest' then one [(rel.flip, env.term left)] rest' else plain (comparison env n sign left rest)
      | none => plain (comparison env n sign left rest)
    | rest => plain (comparison env n sign left rest)

/-- `not` of these comparisons together, as a count of one that holds if they do. -/
def notAll (ls : List Lit) : Agg := ⟨.neg, .count, [⟨.fn "" [.val (.num 1)], ls⟩], [(.ge, .val (.num 1))]⟩

/-- `not 1 < X < 3`, too. -/
def widePart (env : Env) (n : Nat) (toks : List Token) : Read (List Lit × List Agg) :=
  match bodyPart env n toks with
  | .ok r => .ok r
  | .error e => match signs toks with
    | (.neg, toks) => do
      let (left, rest) ← term n toks
      let (out, rest) ← chain env .pos n (env.term left) [] rest
      if out.length < 2 then .error e
      -- Clingo takes one rule for each of a pool's terms, and not one for all.
      else if out.any fun | .cmp a _ b => !(a.isSingle && b.isSingle) | _ => false then
        fail "an interval or a pool in `not` of a chain of comparisons isn't supported" rest
      else return (([], [notAll out.reverse]), rest)
    | _ => .error e

structure Body where
  lits : List Lit := []
  aggs : List Agg := []
  conds : List Conditional := []

/-- What comes after the `:` of a conditional literal, up to a `;` or the end of the body. -/
def bodyCondition (env : Env) (n : Nat) : List Token → Read (List Lit)
  | .mark .semicolon :: toks => .ok ([], .mark .semicolon :: toks)
  | .mark .dot :: toks => .ok ([], .mark .dot :: toks)
  | toks => literals env n n [] toks

/-- In a body `;` separates literals as `,` does, except after a `:`. The argument has those before, the last one first. -/
def bodyParts (env : Env) (d : Nat) : Nat → Body → List Token → Read Body
  | 0, _, toks => tooDeep toks
  | n + 1, b, toks => do
    let ((ls, as), toks) ← widePart env d toks
    match toks with
    | .mark .comma :: toks | .mark .semicolon :: toks =>
      bodyParts env d n { b with lits := ls.reverse ++ b.lits, aggs := as.reverse ++ b.aggs } toks
    | .mark .colon :: toks => match ls, as with
      | [l], [] => do
        let (cond, toks) ← bodyCondition env d toks
        let b := { b with conds := ⟨l, cond⟩ :: b.conds }
        match toks with
        | .mark .semicolon :: toks => bodyParts env d n b toks
        | toks => return (⟨b.lits.reverse, b.aggs.reverse, b.conds.reverse⟩, toks)
      | _, _ => fail "a condition has to follow one literal" toks
    | toks => return (⟨(ls.reverse ++ b.lits).reverse, (as.reverse ++ b.aggs).reverse, b.conds.reverse⟩, toks)

/-- A body, which may be empty, and the `.` after it. -/
def body (env : Env) (n : Nat) : List Token → Read Body
  | .mark .dot :: toks => .ok ({}, toks)
  | toks => do
    let (b, toks) ← bodyParts env n n {} toks
    return (b, ← expect .dot toks)

/-! ## Heads -/

def choiceElement (env : Env) (n : Nat) (toks : List Token) : Read Element := do
  let (a, toks) ← term n toks
  if !isAtom a then fail "expected an atom" toks
  let (cond, toks) ← condition env n toks
  return (⟨env.atom a, cond⟩, toks)

def choice (env : Env) (n : Nat) (lower : Option Term) (toks : List Token) : Read Head := do
  let (es, toks) ← upToBrace (choiceElement env n) n [] (← expect .lbrace toks)
  let bound (h : Term → Head) (toks : List Token) : Read Head := do
    let (t, toks) ← term n toks
    return (h (env.term t), toks)
  let only (h : Term → Head) (toks : List Token) : Read Head :=
    if lower.isSome then fail "expected no second bound" toks else bound h toks
  match toks with
  | .mark .eq :: toks => only (fun t => .choice (some t) es (some t)) toks
  | .mark .ge :: toks => only (fun t => .choice (some t) es none) toks
  | .mark .le :: toks => bound (fun t => .choice lower es (some t)) toks
  | .mark .lt :: _ | .mark .gt :: _ | .mark .ne :: _ => fail "this bound isn't supported" toks
  | .mark .implied :: _ | .mark .dot :: _ => return (.choice lower es none, toks)
  | toks => bound (fun t => .choice lower es (some t)) toks

/-- The heads of a disjunction. A `,` separates them too, but after a `:` it goes on with the condition. -/
def headElements (env : Env) (d : Nat) : Nat → List Element → List Token → Read (List Element)
  | 0, _, toks => tooDeep toks
  | n + 1, out, toks => do
    let (e, toks) ← choiceElement env d toks
    match toks with
    | .mark .semicolon :: toks | .mark .bar :: toks | .mark .comma :: toks => headElements env d n (e :: out) toks
    | toks => return ((e :: out).reverse, toks)

def disjunction (env : Env) (n : Nat) (toks : List Token) : Read Head := do
  let (es, toks) ← headElements env n n [] toks
  match es with
  | [⟨a, []⟩] => return (.atom a, toks)
  | es => if es.all (·.atom.isSingle) then return (.either es, toks) else fail "an interval or a pool in a disjunction" toks

def head (env : Env) (n : Nat) : List Token → Read Head
  | .mark .implied :: toks => .ok (.constraint, .mark .implied :: toks)
  | .mark .lbrace :: toks => choice env n none (.mark .lbrace :: toks)
  | all => do
    let (t, toks) ← term n all
    match toks with
    | .mark .lbrace :: _ => choice env n (some (env.term t)) toks
    | .mark .le :: toks => choice env n (some (env.term t)) toks
    | .mark .semicolon :: _ | .mark .bar :: _ | .mark .comma :: _ | .mark .colon :: _ => disjunction env n all
    | toks => if isAtom t then return (.atom (env.atom t), toks) else fail "expected an atom" toks

/-! ## Statements -/

inductive Item where
  | rule (r : Rule)
  | weak (w : Weak)
deriving Repr, Inhabited

/-- What comes after a head. -/
def ruleBody (env : Env) (n : Nat) (h : Head) : List Token → Read (List Item)
  | .mark .implied :: toks => do
    let (b, toks) ← body env n toks
    return ([.rule ⟨h, b.lits, b.aggs, b.conds⟩], toks)
  | toks => do return ([.rule ⟨h, [], [], []⟩], ← expect .dot toks)

/-- A weight, perhaps a priority, and the rest of a tuple. `#maximize` negates the weight. -/
def cost (env : Env) (n : Nat) (isGain : Bool) (toks : List Token) : Read (Term × Term × List Term) := do
  let (w, toks) ← term n toks
  let (p, toks) ← match toks with
    | .mark .at :: toks => term n toks
    | toks => .ok (zero, toks)
  let (ts, toks) ← match toks with
    | .mark .comma :: toks => terms n [] toks
    | toks => .ok ([], toks)
  let w := env.term w
  return ((if isGain then negate w else w, env.term p, ts.map env.term), toks)

/-- Each element of `#minimize` is a weak constraint. -/
def costElement (env : Env) (n : Nat) (isGain : Bool) (toks : List Token) : Read Item := do
  let ((w, p, ts), toks) ← cost env n isGain toks
  let (cond, toks) ← condition env n toks
  return (.weak ⟨w, p, ts, cond, [], []⟩, toks)

def optimize (env : Env) (n : Nat) (isGain : Bool) (toks : List Token) : Read (List Item) := do
  let (ws, toks) ← upToBrace (costElement env n isGain) n [] (← expect .lbrace toks)
  return (ws, ← expect .dot toks)

/-- After `#const`. -/
def constant (n : Nat) : List Token → Read (String × Term)
  | .name c :: toks => do
    let (t, toks) ← term n (← expect .eq toks)
    return ((c, t), ← expect .dot toks)
  | toks => fail "expected a name" toks

/-- The elements of the `#count` of a choice, which start with a tuple that has to name the atom. For an atom that is a
fact clingo writes `#true`. The flag says so. -/
def delayedElement (n : Nat) (toks : List Token) : Read (Element × Bool) := do
  let wrong {α} (toks : List Token) : Except (String × Nat) α := fail "this `#count` isn't the one of a choice" toks
  match toks with
  | .num 0 :: toks =>
    let (t, toks) ← term n (← expect .comma toks)
    if !isAtom t then wrong toks
    match ← expect .colon toks with
    | .directive .true :: toks => return ((⟨t, []⟩, true), toks)
    | toks =>
      let (a, toks) ← term n toks
      if (repr t).pretty ≠ (repr a).pretty then wrong toks
      let (cond, toks) ← condition {} n toks
      return ((⟨a, cond⟩, false), toks)
  | toks => wrong toks

/-- The lower and the upper bound on the left of a `#count`. -/
def boundsBefore (n : Nat) : List Token → Read (Option Term × Option Term)
  | .directive .count :: toks => .ok ((none, none), .directive .count :: toks)
  | toks => do
    let (t, toks) ← term n toks
    match toks with
    | .mark .le :: toks => return ((some t, none), toks)
    | .mark .ge :: toks => return ((none, some t), toks)
    | .mark .eq :: toks => return ((some t, some t), toks)
    | toks => fail "this bound isn't supported" toks

/-- `1<=#count{0,a:a;0,b:b:c}<=2`, and the atoms that it calls true. -/
def countDefinition (n : Nat) (toks : List Token) : Read (Head × List Term) := do
  let ((lower, upper), toks) ← boundsBefore n toks
  match toks with
  | .directive .count :: toks =>
    let (es, toks) ← upToBrace (delayedElement n) n [] (← expect .lbrace toks)
    let claimed := es.filterMap fun (e, isFact) => if isFact then some e.atom else none
    let es := es.map (·.1)
    match toks with
    | .mark .le :: toks =>
      let (t, toks) ← term n toks
      return ((.choice lower es (some t), claimed), toks)
    | .mark .ge :: toks =>
      let (t, toks) ← term n toks
      return ((.choice (some t) es upper, claimed), toks)
    | toks => return ((.choice lower es upper, claimed), toks)
  | toks => fail "expected `#count`" toks

/-- What a `#delayed` stands for: the `#count` of a choice, or a disjunction. -/
def definition (n : Nat) (toks : List Token) : Read (Head × List Term) := do
  match toks with
  | .directive .count :: _ => countDefinition n toks
  | _ =>
    let (_, rest) ← term n toks
    match rest with
    | .mark .le :: _ | .mark .ge :: _ | .mark .eq :: _ => countDefinition n toks
    | _ =>
      let (h, rest) ← disjunction {} n toks
      return ((h, []), rest)

def statement (env : Env) (n : Nat) : List Token → Read (List Item)
  | .mark .weak :: toks => do
    let (b, toks) ← body env n toks
    let ((w, p, ts), toks) ← cost env n false (← expect .lbracket toks)
    return ([.weak ⟨w, p, ts, b.lits, b.aggs, b.conds⟩], ← expect .rbracket toks)
  | .directive .minimize :: toks => optimize env n false toks
  | .directive .maximize :: toks => optimize env n true toks
  -- `constants` has read it.
  | .directive .const :: toks => do return ([], (← constant n toks).2)
  -- This only selects what is printed.
  | .directive .show :: toks => match toks with
    | .mark .dot :: toks => .ok ([], toks)
    | .name _ :: .mark .slash :: .num _ :: toks => do return ([], ← expect .dot toks)
    | .mark .minus :: .name _ :: .mark .slash :: .num _ :: toks => do return ([], ← expect .dot toks)
    | toks => fail "expected a name and an arity" toks
  | .directive .delayed :: toks => match toks with
    -- `definitions` has read it.
    | .mark .lpar :: .num _ :: .mark .rpar :: .mark .iff :: toks => do return ([], (← definition n toks).2)
    | .mark .lpar :: .num k :: .mark .rpar :: toks => match env.delayed[k]? with
      | some h => ruleBody env n h toks
      | none => fail s!"`#delayed({k})` has no definition" toks
    | toks => fail "expected a number" toks
  | toks => do
    let (h, toks) ← head env n toks
    ruleBody env n h toks

/-! ## More statements

`statement` reads all that `Show.lean` writes, and this the rest. It writes that in other words, so that only the parser has
to know of it. -/

/-- What a head asks for: one of these, unless the body holds. `not a` as a head is `not not a` in the body. -/
structure Heads where
  elements : List Element := []
  body : Body := {}
  /-- The variables of comparisons, which the rule's own body has to give values. -/
  needs : List String := []

/-- One head: an atom with a condition, or a literal, whose opposite goes into the body. -/
def headPart (env : Env) (n : Nat) (hs : Heads) (toks : List Token) : Read Heads := do
  let holds (hs : Heads) (ls : List Lit) : Heads := { hs with body := { hs.body with lits := hs.body.lits ++ ls } }
  let fails (hs : Heads) : List Lit → Heads
    | [.cmp a rel b] => holds hs [.cmp a (Rel.negated rel) b]
    | ls => { hs with body := { hs.body with aggs := hs.body.aggs ++ [notAll ls] } }
  let ends (hs : Heads) (toks : List Token) : Read Heads := match toks with
    | .mark .colon :: _ => fail "a condition on such a head isn't supported" toks
    | toks => .ok (hs, toks)
  match signs toks with
  | (_, .directive .true :: _) | (_, .directive .false :: _) =>
    let (ls, toks) ← literal env n toks
    ends (fails hs ls) toks
  | (sign, after) =>
    let (left, rest) ← term n after
    let (out, rest) ← chain env .pos n (env.term left) [] rest
    match sign, out.reverse with
    | _, [] =>
      if !isAtom left then fail "expected an atom" rest
      let a := env.atom left
      match sign with
      | .pos =>
        let (cond, rest) ← condition env n rest
        return ({ hs with elements := hs.elements ++ [⟨a, cond⟩] }, rest)
      | .neg => ends (holds hs [.atom .nneg a]) rest
      | .nneg => ends (holds hs [.atom .neg a]) rest
    | sign, ls =>
      if !ls.all (fun | .cmp a _ b => a.isSingle && b.isSingle | _ => true) then
        fail "an interval or a pool in a comparison in a head isn't supported" rest
      let hs := { hs with needs := hs.needs ++ varsOf ls }
      ends (if sign = .neg then holds hs ls else fails hs ls) rest

def headParts (env : Env) (d : Nat) : Nat → Heads → List Token → Read Heads
  | 0, _, toks => tooDeep toks
  | n + 1, hs, toks => do
    let (hs, toks) ← headPart env d hs toks
    match toks with
    | .mark .semicolon :: toks | .mark .bar :: toks | .mark .comma :: toks => headParts env d n hs toks
    | toks => return (hs, toks)

/-- What comes after a head. -/
def bodyAfter (env : Env) (n : Nat) : List Token → Read Body
  | .mark .implied :: toks => body env n toks
  | toks => do return ({}, ← expect .dot toks)

/-- `p(1..2) ; q` as several disjunctions, whose bodies have more. A variable that only the condition has can't be in such an
interval or pool. -/
def spread (p : String) (shared : List String) : Nat → List Element → Option (List (List Element × List Lit))
  | _, [] => some [([], [])]
  | i, e :: es => do
    let rest ← spread p shared (i + 1) es
    if e.atom.isSingle then return rest.map fun (es, ls) => (e :: es, ls)
    if !e.cond.isEmpty && !e.atom.vars.all shared.contains then none
    return (singles s!"{p}h{i}" e.atom).flatMap fun (a, more) => rest.map fun (es, ls) => (⟨a, e.cond⟩ :: es, more ++ ls)

def disjunctions (env : Env) (n : Nat) (toks : List Token) : Read (List Item) := do
  let p := env.name toks
  let (hs, toks) ← headParts env n n {} toks
  let (b, toks) ← bodyAfter env n toks
  let shared := varsOf b.lits ++ b.aggs.flatMap fun a => guardVars a.guards
  if !hs.needs.all shared.contains then fail "a variable in the head isn't safe" toks
  let b : Body := ⟨b.lits ++ hs.body.lits, b.aggs ++ hs.body.aggs, b.conds⟩
  let rule (h : Head) (more : List Lit) : Item := .rule ⟨h, b.lits ++ more, b.aggs, b.conds⟩
  match hs.elements with
  | [⟨a, []⟩] => return ([rule (.atom a) []], toks)
  | es => match spread p (varsOf b.lits ++ b.aggs.flatMap fun a => guardVars a.guards) 0 es with
    | none => fail "an interval or a pool in a disjunction, with a variable of its condition, isn't supported" toks
    | some all => return (all.map fun (es, more) => match es with
      | [] => rule .constraint more
      | [⟨a, []⟩] => rule (.atom a) more
      | es => rule (.either es) more, toks)

/-- An element of `{a : c; b} > 1` or of `#sum{1 : a : c; 2 : b} > 1` as a head: what may be chosen, and what counts. -/
def countedElement (env : Env) (n : Nat) (fold : Fold) (isSet : Bool) (toks : List Token) : Read (List (Element × List Element)) := do
  let p := env.name toks
  if isSet then
    let (e, toks) ← choiceElement env n toks
    return ([(e, (singles p e.atom).map fun (a, ls) => ⟨.fn "" [zero, a], ls ++ .atom .pos a :: e.cond⟩)], toks)
  let (ts, toks) ← match toks with
    | .mark .colon :: _ => .ok ([], toks)
    | toks => terms n [] toks
  let (e, toks) ← choiceElement env n (← expect .colon toks)
  let ts := ts.map env.term
  -- Clingo leaves out an element without a weight, so its atom can't be chosen either.
  if fold ≠ .count && ts.isEmpty then return ([], toks)
  let isNumber : List Lit := match fold, ts with
    | _, .val (.num _) :: _ => []
    | .sum, t :: _ | .sumPlus, t :: _ => [.cmp (.bin .add t zero) .eq t]
    | _, _ => []
  let e : Element := ⟨e.atom, e.cond ++ isNumber⟩
  return ([(e, [⟨.fn "" ts, .atom .pos e.atom :: e.cond⟩])], toks)

/-- The bounds of a choice, if it can have these. -/
def asBounds : List (Rel × Term) → Option (Option Term × Option Term)
  | [] => some (none, none)
  | [(.ge, t)] => some (some t, none)
  | [(.le, t)] => some (none, some t)
  | [(.eq, t)] => some (some t, some t)
  | [(.ge, t), (.le, u)] => some (some t, some u)
  | _ => none

/-- That this guard has a value. Without one, clingo leaves out the whole rule. -/
def hasValue : Rel × Term → List Lit
  | (_, .val _) | (_, .var _) | (_, .fn _ []) => []
  | (_, t) => [.cmp t .eq t]

/-- A choice with a constraint on what it chooses. -/
def limited (env : Env) (n : Nat) (left : List (Rel × Term)) (toks : List Token) : Read (List Item) := do
  let (fold, isSet, toks) := match toks with
    | .directive .count :: toks => (Fold.count, false, toks)
    | .directive .sum :: toks => (.sum, false, toks)
    | .directive .sumPlus :: toks => (.sumPlus, false, toks)
    | .directive .min :: toks => (.min, false, toks)
    | .directive .max :: toks => (.max, false, toks)
    | toks => (.count, true, toks)
  let (es, toks) ← upToBrace (countedElement env n fold isSet) n [] (← expect .lbrace toks)
  let es := es.flatten
  let (right, toks) ← match toks with
    | .mark .implied :: _ => .ok ([], toks)
    | toks => guard env n toks
  let (b, toks) ← bodyAfter env n toks
  let guards := left ++ right
  match if isSet || guards.isEmpty then asBounds guards else none with
  | some (lower, upper) => return ([.rule ⟨.choice lower (es.map (·.1)) upper, b.lits, b.aggs, b.conds⟩], toks)
  | none =>
    let count : Agg := ⟨.neg, fold, es.flatMap (·.2), guards⟩
    -- With a rule for each, a condition on one of these atoms doesn't tie the others to it.
    let each := es.map fun (e, _) => .rule ⟨.choice none [e] none, b.lits ++ guards.flatMap hasValue, b.aggs, b.conds⟩
    return (each ++ [.rule ⟨.constraint, b.lits, b.aggs ++ [count], b.conds⟩], toks)

def wideRule (env : Env) (n : Nat) (toks : List Token) : Read (List Item) :=
  if seesAggregate toks then limited env n [] toks
  else match term n toks with
    | .error _ => disjunctions env n toks
    | .ok (t, rest) =>
      if seesAggregate rest then limited env n [(.ge, env.term t)] rest
      else match rest with
        | .mark m :: rest' => match relation m with
          | some rel => if seesAggregate rest' then limited env n [(rel.flip, env.term t)] rest' else disjunctions env n toks
          | none => disjunctions env n toks
        | _ => disjunctions env n toks

/-- `p/2.` or `-p/2.` -/
def signature : List Token → Option (List Token)
  | .name _ :: .mark .slash :: .num _ :: .mark .dot :: toks => some toks
  | .mark .minus :: .name _ :: .mark .slash :: .num _ :: .mark .dot :: toks => some toks
  | _ => none

/-- `: body.`, or only the `.`. -/
def endWithBody (env : Env) (n : Nat) : List Token → Except (String × Nat) (List Token)
  | .mark .colon :: toks => do return (← body env n toks).2
  | toks => expect .dot toks

/-- The parameters of a program part, and whether there are any. -/
def parameters : Nat → List Token → Except (String × Nat) (Bool × List Token)
  | n + 1, .name _ :: .mark .comma :: toks => do return (true, (← parameters n toks).2)
  | _, .name _ :: .mark .rpar :: toks => .ok (true, toks)
  | _, .mark .rpar :: toks => .ok (false, toks)
  | _, toks => fail "expected a name" toks

/-- The flag says that a part of the program starts, and whether it is `base`. Clingo leaves out the others. -/
def wideStatement (env : Env) (n : Nat) (toks : List Token) : Read (List Item × Option Bool) := do
  let atom (toks : List Token) : Read Unit := do
    let (a, toks) ← term n toks
    if !isAtom a then fail "expected an atom" toks
    return ((), toks)
  match toks with
  -- This only selects what is printed.
  | .directive .show :: toks =>
    let (_, toks) ← term n toks
    return (([], none), ← endWithBody env n toks)
  | .directive (.other "defined") :: toks => match signature toks with
    | some toks => return (([], none), toks)
    | none => fail "expected a name and an arity" toks
  -- Only other options of clingo use it.
  | .directive (.other "project") :: toks => match signature toks with
    | some toks => return (([], none), toks)
    | none => return (([], none), ← endWithBody env n (← atom toks).2)
  -- This only says how to search.
  | .directive (.other "heuristic") :: toks =>
    let toks ← endWithBody env n (← atom toks).2
    let (_, toks) ← cost env n false (← expect .lbracket toks)
    return (([], none), ← expect .rbracket toks)
  -- It is false unless a rule gives it, as any other atom.
  | .directive (.other "external") :: toks =>
    let toks ← endWithBody env n (← atom toks).2
    match toks with
    | .mark .lbracket :: .name "false" :: .mark .rbracket :: toks => return (([], none), toks)
    | .mark .lbracket :: _ => fail "an `#external` that isn't false isn't supported" toks
    | toks => return (([], none), toks)
  | .directive (.other "program") :: .name p :: toks =>
    let (hasMore, toks) ← match toks with
      | .mark .lpar :: toks => parameters n toks
      | toks => .ok (false, toks)
    return (([], some (p = "base" && !hasMore)), ← expect .dot toks)
  | toks =>
    let (found, toks) ← wideRule env n toks
    return ((found, none), toks)

/-- Of two errors, the one that comes later in the text says more. -/
def anyStatement (env : Env) (n : Nat) (toks : List Token) : Read (List Item × Option Bool) :=
  match statement env n toks with
  | .ok (found, toks) => .ok ((found, none), toks)
  | .error e => match wideStatement env n toks with
    | .ok r => .ok r
    | .error e' => .error (if e'.2 < e.2 then e' else e)

def statements (env : Env) (d : Nat) : Nat → Bool → List Item → List Token → Except (String × Nat) (List Item)
  | _, _, out, [] => .ok out.reverse
  | 0, _, _, toks => tooDeep toks
  | n + 1, isBase, out, toks => do
    let ((found, part), toks) ← anyStatement env d toks
    statements env d n (part.getD isBase) (if isBase then found.reverse ++ out else out) toks

/-- It is longer than any variable. -/
def freshName (toks : List Token) : String :=
  "_H" ++ String.ofList (List.replicate ((toks.filterMap fun | .var x => some x.length | _ => none).foldl max 0) 'H')

/-- All that `#const` defines. -/
def constants (n : Nat) (out : List (String × Term)) : List Token → Except (String × Nat) (List (String × Term))
  | .directive .const :: toks => do
    let (it, _) ← constant n toks
    if out.any (·.1 = it.1) then fail s!"the constant `{it.1}` is defined twice" toks
    constants n (it :: out) toks
  | _ :: toks => constants n out toks
  | [] => .ok out

/-- All that `#delayed` stands for, and the atoms that this calls true. -/
def definitions (n : Nat) (out : Std.HashMap Nat Head) (claimed : List Term) :
    List Token → Except (String × Nat) (Std.HashMap Nat Head × List Term)
  | .directive .delayed :: toks => match toks with
    | .mark .lpar :: .num k :: .mark .rpar :: .mark .iff :: rest => do
      let ((h, more), _) ← definition n rest
      definitions n (out.insert k h) (more ++ claimed) toks
    | _ => definitions n out claimed toks
  | _ :: toks => definitions n out claimed toks
  | [] => .ok (out, claimed)

/-- One constant may use another, whatever their order. -/
def resolved (all : List (String × Term)) : Except String (Option (Std.HashMap String Term)) := do
  if all.isEmpty then return none
  let mut cs := Std.HashMap.ofList all
  for _ in all do
    cs := Std.HashMap.ofList (all.map fun (c, t) => (c, replace cs t))
  if all.any fun (_, t) => mentions cs (replace cs t) then throw "a constant depends on itself"
  return some cs

def checkClaimed (claimed : List Term) (items : List Item) : Except String Unit :=
  if claimed.isEmpty then .ok ()
  else
    let facts : Std.HashSet String := .ofList (items.filterMap fun
      | .rule ⟨.atom t, [], [], []⟩ => some (repr t).pretty
      | _ => none)
    match claimed.find? fun t => !facts.contains (repr t).pretty with
    | some t => .error s!"a `#count` calls this true, and it isn't a fact: {(repr t).pretty}"
    | none => .ok ()

/-- Finds the line of an error. -/
def located {α} (toks : List (Token × Nat)) : Except (String × Nat) α → Except String α
  | .ok a => .ok a
  | .error (what, left) =>
    -- `toks` has the last token first, so the one at the error has `left - 1` before it.
    .error s!"line {((toks.drop (left - 1)).head?.map (·.2)).getD 1}: {what}"

/-- `not p(X,_)` says that there is no atom `p(X,..)` at all. So this writes it as `#false : p(X,_)`. An interval or a pool
would mean something else there. -/
def unnamed (isBlank : String → Bool) (body : List Lit) : List Lit × List Conditional :=
  let found : Lit → Option Conditional
    | .atom .neg t => if t.isSingle && t.vars.any isBlank then
        some ⟨.cmp (.val (.num 0)) .ne (.val (.num 0)), [.atom .pos t]⟩ else none
    | _ => none
  (body.filter fun l => (found l).isNone, body.filterMap found)

/-- The same for a rule or a weak constraint. `toks` are those of the source, which names no blank. -/
def Item.named (toks : List Token) (it : Item) : Item :=
  let isBlank (x : String) : Bool := x.startsWith "_X" && !toks.contains (.var x)
  match it with
  | .rule r => let (body, conds) := unnamed isBlank r.body; .rule { r with body, conds := r.conds ++ conds }
  | .weak w => let (body, conds) := unnamed isBlank w.body; .weak { w with body, conds := w.conds ++ conds }

def items (source : String) : Except String (List Item) := do
  let chars := source.toList
  let found ← lex (chars.length + 1) 1 [] chars
  let written := (found.map (·.1)).reverse
  let toks := nameBlanks written
  let n := 12 * toks.length + 12
  let cs ← resolved (← located found (constants n [] toks))
  let (delayed, claimed) ← located found (definitions n ∅ [] toks)
  let items ← located found (statements { constants := cs, delayed, fresh := freshName toks } n n true [] toks)
  checkClaimed claimed items
  return if written.contains (.var "_") then items.map (Item.named written) else items

def taskOf (items : List Item) : Task where
  rules := items.filterMap fun | .rule r => some r | _ => none
  weak := items.filterMap fun | .weak w => some w | _ => none

/-! ## What the parser gives -/

/-- A word that is read as a name. -/
def isName (s : String) : Bool := s.toList.all isWord && isNameWord s.toList && s.toList ≠ ['n', 'o', 't']

/-- A word that is read as a variable, but not `_`. -/
def isVar (s : String) : Bool :=
  s.toList.all isWord && !isNameWord s.toList && isVarWord s.toList && s ≠ "_"

mutual
/-- Whether the parser can give this term. -/
def wellFormed : Term → Bool
  | .val (.sym s) => s = "" || isName s
  | .val (.fn _ _) => false
  | .val _ => true
  | .var x => isVar x
  | .fn f ts => (f = "" || isName f) && !ts.isEmpty && allWellFormed ts
  | .bin _ a b | .range a b => wellFormed a && wellFormed b
  | .neg a => wellFormed a && match a with | .val (.num _) => false | _ => true
  | .compl a | .abs a => wellFormed a
  | .pool ts => 2 ≤ ts.length && allWellFormed ts
def allWellFormed : List Term → Bool
  | [] => true
  | t :: ts => wellFormed t && allWellFormed ts
end

def litOk : Lit → Bool
  | .atom _ t => isAtom t && wellFormed t
  | .cmp a _ b => wellFormed a && wellFormed b

def elementOk (e : Element) : Bool := isAtom e.atom && wellFormed e.atom && e.cond.all litOk

def memberOk (e : Element) : Bool :=
  e.cond.all litOk && match e.atom with
    | .fn f ts => f = "" && allWellFormed ts
    | _ => false

def aggOk (a : Agg) : Bool := a.fold ≠ .all && a.guards.length ≤ 2 && a.guards.all (fun g => wellFormed g.2) && a.elements.all memberOk

def boundOk : Option Term → Bool
  | none => true
  | some t => wellFormed t

def headOk : Head → Bool
  | .constraint => true
  | .atom t => isAtom t && wellFormed t
  | .choice lower es upper => boundOk lower && es.all elementOk && boundOk upper
  | .either es => es.all elementOk && es.all (·.atom.isSingle) && match es with | [] => false | [e] => !e.cond.isEmpty | _ => true

def conditionalOk (c : Conditional) : Bool := litOk c.lit && c.cond.all litOk

def ruleOk (r : Rule) : Bool := headOk r.head && r.body.all litOk && r.aggs.all aggOk && r.conds.all conditionalOk

def weakOk (w : Weak) : Bool :=
  wellFormed w.weight && wellFormed w.priority && allWellFormed w.tuple && w.body.all litOk && w.aggs.all aggOk && w.conds.all conditionalOk

def taskOk (T : Task) : Bool := T.rules.all ruleOk && T.weak.all weakOk && separatesSigns T.rules

/-- With `:- p(X1), -p(X1).` for each predicate that needs it. The text that is shown has these, too. -/
def separated (T : Task) : Task := { T with rules := T.rules ++ (missing T.rules).map conflict }

/-- Reads a program. -/
def task (source : String) : Except String Task := do
  let T := separated (taskOf (← items source))
  -- This always holds. To check it spares a proof that it does.
  if taskOk T then return T else throw "internal error: the parser gave a program that no text has"

end Grounding.Parse
