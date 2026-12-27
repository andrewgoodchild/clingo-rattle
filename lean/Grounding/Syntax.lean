import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Programs

The syntax of the logic programs that the checker reads, after parsing.
-/

namespace Grounding

/-- A ground term. An atom is one too: `p` is `sym "p"`, and `p(1)` is `fn "p" [num 1]`. A name that starts with `-` is
that of a negated term, such as `-a`. The empty tuple is `sym ""`. -/
inductive Value where
  | inf
  | num (n : Int)
  | sym (name : String)
  | str (text : String)
  /-- A tuple has the empty name. -/
  | fn (name : String) (args : List Value)
  | sup
deriving Repr, Hashable, Inhabited

mutual
def Value.decEq : (a b : Value) → Decidable (a = b)
  | .inf, b => by cases b <;> first | exact isTrue rfl | exact isFalse (by simp)
  | .sup, b => by cases b <;> first | exact isTrue rfl | exact isFalse (by simp)
  | .num n, b => match b with
    | .num m => if h : n = m then isTrue (by rw [h]) else isFalse (by simpa using h)
    | .inf | .sup | .sym _ | .str _ | .fn _ _ => isFalse (by simp)
  | .sym n, b => match b with
    | .sym m => if h : n = m then isTrue (by rw [h]) else isFalse (by simpa using h)
    | .inf | .sup | .num _ | .str _ | .fn _ _ => isFalse (by simp)
  | .str n, b => match b with
    | .str m => if h : n = m then isTrue (by rw [h]) else isFalse (by simpa using h)
    | .inf | .sup | .num _ | .sym _ | .fn _ _ => isFalse (by simp)
  | .fn f as, b => match b with
    | .fn g bs =>
      if h : f = g then
        match Value.decEqs as bs with
        | isTrue h' => isTrue (by rw [h, h'])
        | isFalse h' => isFalse (by simp [h'])
      else isFalse (by simp [h])
    | .inf | .sup | .num _ | .sym _ | .str _ => isFalse (by simp)
def Value.decEqs : (as bs : List Value) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | a :: as, b :: bs => match Value.decEq a b with
    | isTrue h => match Value.decEqs as bs with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (by simp [h'])
    | isFalse h => isFalse (by simp [h])
end

instance : DecidableEq Value := Value.decEq

inductive Op where
  | add | sub | mul | div | mod | pow | and | or | xor
deriving Repr, DecidableEq

inductive Rel where
  | eq | ne | lt | le | gt | ge
deriving Repr, DecidableEq

inductive Term where
  | val (v : Value)
  | var (name : String)
  | fn (name : String) (args : List Term)
  | bin (op : Op) (a b : Term)
  | neg (a : Term)
  | compl (a : Term)
  | abs (a : Term)
  /-- The interval `a..b`. -/
  | range (a b : Term)
  /-- The alternatives `a;b`. -/
  | pool (all : List Term)
deriving Repr, Inhabited

/-- `a`, `not a`, or `not not a`. -/
inductive Sign where
  | pos | neg | nneg
deriving Repr, DecidableEq, Hashable, Inhabited

inductive Lit where
  | atom (sign : Sign) (atom : Term)
  | cmp (a : Term) (rel : Rel) (b : Term)
deriving Repr

instance : Inhabited Lit := ⟨.atom .pos default⟩

/-- `atom : cond`, in a choice. -/
structure Element where
  atom : Term
  cond : List Lit
deriving Repr, Inhabited

inductive Head where
  | constraint
  | atom (a : Term)
  | choice (lower : Option Term) (elements : List Element) (upper : Option Term)
  /-- `atom : cond; ..`, of which at least one has to be true. A single atom without a condition is `atom`. -/
  | either (elements : List Element)
deriving Repr, Inhabited

inductive Fold where
  | count | sum
  /-- It leaves out negative numbers. -/
  | sumPlus
  /-- The least and the greatest first term. -/
  | min | max
  /-- It has no name in a program. `Conditional.agg` uses it. -/
  | all
deriving Repr, DecidableEq, Hashable, Inhabited

/-- `#sum{1,X : p(X); ..} >= 3`, or such. -/
structure Agg where
  sign : Sign
  fold : Fold
  /-- Here, an element's `atom` is a tuple. -/
  elements : List Element
  /-- The total is on the left, and has to meet all of them. -/
  guards : List (Rel × Term)
deriving Repr, Inhabited

/-- `lit : cond` in a body: `lit` holds wherever `cond` does, for all values of the variables that only these have. -/
structure Conditional where
  lit : Lit
  cond : List Lit
deriving Repr, Inhabited

/-- A body has its aggregates and its conditional literals apart from its other literals. -/
structure Rule where
  head : Head
  body : List Lit
  aggs : List Agg := []
  conds : List Conditional := []
deriving Repr, Inhabited

abbrev Program := List Rule

/-- `:~ body. [weight@priority,tuple]`. An element of `#minimize` is one too. -/
structure Weak where
  weight : Term
  priority : Term
  tuple : List Term
  body : List Lit
  aggs : List Agg := []
  conds : List Conditional := []
deriving Repr, Inhabited

/-- A program whose answers may have costs. -/
structure Task where
  rules : Program
  weak : List Weak
deriving Repr, Inhabited

mutual
def Term.vars : Term → List String
  | .val _ => []
  | .var x => [x]
  | .fn _ ts => Term.varsAll ts
  | .bin _ a b => a.vars ++ b.vars
  | .neg a => a.vars
  | .compl a => a.vars
  | .abs a => a.vars
  | .range a b => a.vars ++ b.vars
  | .pool ts => Term.varsAll ts
def Term.varsAll : List Term → List String
  | [] => []
  | t :: ts => t.vars ++ Term.varsAll ts
end

mutual
/-- It has one value at most: no interval and no pool is in it. In the head of a disjunction, clingo takes all values of
such a term together, and not one of them. -/
def Term.isSingle : Term → Bool
  | .val _ => true
  | .var _ => true
  | .fn _ ts => Term.allSingle ts
  | .bin _ a b => a.isSingle && b.isSingle
  | .neg a => a.isSingle
  | .compl a => a.isSingle
  | .abs a => a.isSingle
  | .range _ _ => false
  | .pool _ => false
def Term.allSingle : List Term → Bool
  | [] => true
  | t :: ts => t.isSingle && Term.allSingle ts
end

def Lit.vars : Lit → List String
  | .atom _ t => t.vars
  | .cmp a _ b => a.vars ++ b.vars

def varsOf (body : List Lit) : List String := body.flatMap Lit.vars

def boundVars : Option Term → List String
  | none => []
  | some t => t.vars

def guardVars (gs : List (Rel × Term)) : List String := gs.flatMap (·.2.vars)

/-- The variables that a whole rule shares. Any other in an element of a choice or an aggregate, or in a conditional
literal, is local to that. -/
def Rule.globals (r : Rule) : List String :=
  let body := varsOf r.body ++ r.aggs.flatMap fun a => guardVars a.guards
  match r.head with
  | .choice lower _ upper => body ++ boundVars lower ++ boundVars upper
  | _ => body

/-- A conditional literal as an aggregate, whose tuples have the values of its variables. One that starts with 1 says that
the condition holds for these values, and one that starts with 0 that the literal does too. So each that starts with 1
needs the same one with 0, as `Fold.Gives` has it. `Conditional.holds_iff` in `Conditional.lean` says the same without aggregates. -/
def Conditional.agg (c : Conditional) : Agg :=
  let vars := (varsOf c.cond ++ c.lit.vars).map Term.var
  { sign := .pos
    fold := .all
    elements := [⟨.fn "" (.val (.num 1) :: vars), c.cond⟩, ⟨.fn "" (.val (.num 0) :: vars), c.cond ++ [c.lit]⟩]
    guards := [] }

/-- The rule's aggregates, with those that its conditional literals stand for. -/
def Rule.parts (r : Rule) : List Agg := r.aggs ++ r.conds.map Conditional.agg

end Grounding
