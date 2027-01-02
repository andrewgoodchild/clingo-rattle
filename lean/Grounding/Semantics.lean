import Grounding.Syntax

/-!
# What a program means

This file and `Syntax.lean` are what one has to read to know what the checker's theorem says. A rule stands for all of
its instances: every variable may be any ground term at all, so there are infinitely many. Numbers are integers without
a limit on their size. `Formulas.lean` and `LeanASP.lean` prove that other definitions give the same answers.
-/

namespace Grounding

/-! ## Terms -/

/-- `a ^ b` for a `b` that may be negative, rounded toward zero. -/
def powInt (a b : Int) : Option Int :=
  if 0 ≤ b then some (a ^ b.toNat)
  else if a = 0 then none
  else if a = 1 then some 1
  else if a = -1 then some (if b % 2 = 0 then 1 else -1)
  else some 0

/-- `-a - 1`, which flips each bit of the two's complement. -/
def complInt (a : Int) : Int := -a - 1

/-- Bitwise operations on two's complement numbers with infinitely many bits. -/
def andInt : Int → Int → Int
  | .ofNat a, .ofNat b => (a &&& b : Nat)
  | .ofNat a, .negSucc b => (a ^^^ (a &&& b) : Nat)
  | .negSucc a, .ofNat b => (b ^^^ (b &&& a) : Nat)
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def orInt (a b : Int) : Int := complInt (andInt (complInt a) (complInt b))

def xorInt : Int → Int → Int
  | .ofNat a, .ofNat b => (a ^^^ b : Nat)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => (a ^^^ b : Nat)

/-- `none` where the operation isn't defined. Division rounds toward zero. -/
def Op.int : Op → Int → Int → Option Int
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a.tdiv b)
  | .mod, a, b => if b = 0 then none else some (a.tmod b)
  | .pow, a, b => powInt a b
  | .and, a, b => some (andInt a b)
  | .or, a, b => some (orInt a b)
  | .xor, a, b => some (xorInt a b)

/-- Only numbers have arithmetic. -/
def Op.apply (op : Op) : Value → Value → Option Value
  | .num a, .num b => (op.int a b).map .num
  | _, _ => none

def Value.mapNum (f : Int → Int) : Value → Option Value
  | .num a => some (.num (f a))
  | _ => none

/-- `-a` for `a`, and the other way round. No name in a program starts with `-`, so there is never more than one; to
count them only makes this undo itself for every string. -/
def flipName (s : String) : String :=
  if (s.toList.takeWhile (· = '-')).length % 2 = 1 then String.ofList (s.toList.drop 1) else String.ofList ('-' :: s.toList)

/-- `-a` is a term of its own, whose negation is `a`. -/
def Value.negate : Value → Option Value
  | .num n => some (.num (-n))
  | .sym s => some (.sym (flipName s))
  | .fn f vs => some (.fn (flipName f) vs)
  | _ => none

/-- The numbers from `a` to `b`. -/
def interval : Value → Value → List Value
  | .num a, .num b => (List.range (b + 1 - a).toNat).map fun i : Nat => .num (a + i)
  | _, _ => []

mutual
/-- The values of a term. An interval or a pool has several, and `1/0` or `a+1` has none. -/
def Term.vals (σ : String → Value) : Term → List Value
  | .val v => [v]
  | .var x => [σ x]
  | .fn f ts => (Term.valsAll σ ts).map (.fn f)
  | .bin op a b => (a.vals σ).flatMap fun x => (b.vals σ).filterMap fun y => op.apply x y
  | .neg a => (a.vals σ).filterMap Value.negate
  | .compl a => (a.vals σ).filterMap (Value.mapNum complInt)
  | .abs a => (a.vals σ).filterMap (Value.mapNum fun n => (n.natAbs : Int))
  | .range a b => (a.vals σ).flatMap fun x => (b.vals σ).flatMap fun y => interval x y
  | .pool ts => Term.valsAny σ ts
/-- Each way to choose a value for each of these. -/
def Term.valsAll (σ : String → Value) : List Term → List (List Value)
  | [] => [[]]
  | t :: ts => (t.vals σ).flatMap fun v => (Term.valsAll σ ts).map (v :: ·)
/-- The values of any of these. -/
def Term.valsAny (σ : String → Value) : List Term → List Value
  | [] => []
  | t :: ts => t.vals σ ++ Term.valsAny σ ts
end

def Value.kind : Value → Nat
  | .inf => 0
  | .num _ => 1
  | .sym _ => 2
  | .str _ => 3
  | .fn _ _ => 4
  | .sup => 5

/-- 1 for the name of a negated term. -/
def signOf (s : String) : Nat := if s.toList.head? = some '-' then 1 else 0

mutual
/-- Numbers come first, then constants, strings, and functions by arity, name and arguments. Among constants, and among
functions, those that are negated come last. -/
def Value.cmp : Value → Value → Ordering
  | .num a, .num b => compare a b
  | .sym a, .sym b => (compare (signOf a) (signOf b)).then (compare a b)
  | .str a, .str b => compare a b
  | .fn f as, .fn g bs =>
    (compare (signOf f) (signOf g)).then
      ((compare as.length bs.length).then ((compare f g).then (Value.cmpAll as bs)))
  | a, b => compare a.kind b.kind
def Value.cmpAll : List Value → List Value → Ordering
  | a :: as, b :: bs => (Value.cmp a b).then (Value.cmpAll as bs)
  | _, _ => .eq
end

def Rel.holds : Rel → Value → Value → Bool
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a.cmp b = .lt
  | .le, a, b => a.cmp b ≠ .gt
  | .gt, a, b => a.cmp b = .gt
  | .ge, a, b => a.cmp b ≠ .lt

/-! ## Ground programs -/

structure GLit where
  sign : Sign
  atom : Value
deriving Repr, DecidableEq, Hashable

/-- `head :- body.`, or `{head} :- body.` if it is free. -/
structure GRule where
  head : Value
  free : Bool
  body : List GLit
deriving Repr, DecidableEq, Hashable

/-- If the body holds, then the number of atoms that some element makes true has to be within the bounds. -/
structure Count where
  body : List GLit
  lower : Option Value
  upper : Option Value
  /-- `atom : cond` is an element. -/
  elements : Value → List GLit → Prop

/-- A program without variables. It may be infinite. -/
structure Ground where
  rules : GRule → Prop
  /-- The bodies of constraints. -/
  forbidden : List GLit → Prop
  counts : Count → Prop

/-! ## Stable models -/

abbrev Model := Value → Prop

def GLit.holds (I : Model) : GLit → Prop
  | ⟨.pos, a⟩ => I a
  | ⟨.neg, a⟩ => ¬ I a
  | ⟨.nneg, a⟩ => I a

def Holds (I : Model) (body : List GLit) : Prop := ∀ l ∈ body, l.holds I

/-- What the rules derive, if `not` is read in `I`. A free atom is derived only if `I` has it. A derivation is finite and
starts from nothing, so atoms can't support each other in a circle. -/
inductive Derived (G : Ground) (I : Model) : Value → Prop where
  | rule (r : GRule) : G.rules r →
      (∀ a, ⟨.pos, a⟩ ∈ r.body → Derived G I a) →
      (∀ a, ⟨.neg, a⟩ ∈ r.body → ¬ I a) →
      (∀ a, ⟨.nneg, a⟩ ∈ r.body → I a) →
      (r.free = true → I r.head) →
      Derived G I r.head

/-- At least `n` atoms are in `S`. -/
def AtLeast (S : Value → Prop) (n : Nat) : Prop :=
  ∃ all : List Value, all.Nodup ∧ (∀ a ∈ all, S a) ∧ all.length = n

/-- The atoms that a choice counts. -/
def Count.chosen (c : Count) (I : Model) (a : Value) : Prop :=
  I a ∧ ∃ cond, c.elements a cond ∧ Holds I cond

def Count.within (c : Count) (I : Model) : Prop :=
  (∀ v, c.lower = some v → ∃ n, AtLeast (c.chosen I) n ∧ Rel.holds .le v (.num n) = true) ∧
  (∀ v, c.upper = some v → ∀ n, AtLeast (c.chosen I) n → Rel.holds .le (.num n) v = true)

structure Ground.Stable (G : Ground) (I : Model) : Prop where
  /-- Its atoms are those that the rules derive. -/
  exact : ∀ a, I a ↔ Derived G I a
  allowed : ∀ body, G.forbidden body → ¬ Holds I body
  counted : ∀ c, G.counts c → Holds I c.body → c.within I

/-- `S` is closed under the rules, with `not` read in `I`. -/
def Closed (G : Ground) (I S : Model) : Prop :=
  ∀ r, G.rules r → (∀ a, ⟨.pos, a⟩ ∈ r.body → S a) → (∀ a, ⟨.neg, a⟩ ∈ r.body → ¬ I a) →
    (∀ a, ⟨.nneg, a⟩ ∈ r.body → I a) → (r.free = true → I r.head) → S r.head

/-! ## Aggregates -/

/-- What a tuple adds to the total. It has no meaning for `#min` and `#max`. -/
def Fold.weight : Fold → Value → Int
  | .count, _ => 1
  | .sum, .fn _ (.num n :: _) => n
  | .sumPlus, .fn _ (.num n :: _) => Max.max n 0
  | _, _ => 0

/-- `n` is the sum over all that are in `T`, of which there must be finitely many. -/
def Total (weight : Value → Int) (T : Value → Prop) (n : Int) : Prop :=
  ∃ all : List Value, all.Nodup ∧ (∀ t, t ∈ all ↔ T t) ∧ n = (all.map weight).sum

def firstOf : Value → Option Value
  | .fn _ (v :: _) => some v
  | _ => none

/-- `v` is a first term of a tuple in `T`, and all others come before it, or after it, as `rel` says. Without any, it is
`empty`, which is on the other side of every term. So it can't be `empty` if some first term isn't. -/
def Extreme (rel : Rel) (empty : Value) (T : Value → Prop) (v : Value) : Prop :=
  (v = empty ∨ ∃ t, T t ∧ firstOf t = some v) ∧ ∀ t w, T t → firstOf t = some w → rel.holds w v = true

/-- What an aggregate comes to, if the tuples in `T` count. -/
def Fold.Gives (fold : Fold) (T : Value → Prop) (v : Value) : Prop :=
  match fold with
  | .min => Extreme .ge .sup T v
  | .max => Extreme .le .inf T v
  | .all => v = .num 1 ∧ ∀ vs, T (.fn "" (.num 1 :: vs)) → T (.fn "" (.num 0 :: vs))
  | fold => ∃ n, v = .num n ∧ Total fold.weight T n

/-- An aggregate without variables. -/
structure GAgg where
  sign : Sign
  fold : Fold
  /-- `tuple : cond` is an element. -/
  elements : Value → List GLit → Prop
  guards : List (Rel × Value)

/-- With its positive literals read in `S`, and the others in `I`. -/
def GLit.holdsAt (S I : Model) (l : GLit) : Prop :=
  match l with
  | ⟨.pos, a⟩ => S a
  | l => l.holds I

/-- What it comes to meets the guards. Each tuple counts once, if one of its conditions holds. -/
def GAgg.met (x : GAgg) (S I : Model) : Prop :=
  ∃ v, x.fold.Gives (fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt S I) v ∧
    ∀ g ∈ x.guards, g.1.holds v g.2 = true

/-- What `S` has must be enough for an aggregate without `not`, and so must be all of `I`. -/
def GAgg.holds (S I : Model) (x : GAgg) : Prop :=
  match x.sign with
  | .pos => x.met S I ∧ x.met I I
  | .neg => ¬ x.met I I
  | .nneg => x.met I I

/-- A program without variables, each part of which has the aggregates of its body. -/
structure AGround where
  rules : GRule → List GAgg → Prop
  forbidden : List GLit → List GAgg → Prop
  counts : Count → List GAgg → Prop

/-- The parts whose aggregates hold, without them. -/
def AGround.read (G : AGround) (S I : Model) : Ground where
  rules r := ∃ xs, G.rules r xs ∧ ∀ x ∈ xs, x.holds S I
  forbidden b := ∃ xs, G.forbidden b xs ∧ ∀ x ∈ xs, x.holds S I
  counts c := ∃ xs, G.counts c xs ∧ ∀ x ∈ xs, x.holds S I

/-- `I` is closed under the rules, and no smaller set is. Without aggregates, this is `Ground.Stable`, as
`Textbook.lean` shows. -/
structure AGround.Stable (G : AGround) (I : Model) : Prop where
  closed : Closed (G.read I I) I I
  least : ∀ S : Model, (∀ a, S a → I a) → Closed (G.read S I) I S → ∀ a, I a → S a
  allowed : ∀ body, (G.read I I).forbidden body → ¬ Holds I body
  counted : ∀ c, (G.read I I).counts c → Holds I c.body → c.within I

/-! ## Instances -/

/-- The ways to satisfy a literal's terms: none if a comparison is false, or a term isn't defined. -/
def Lit.instances (σ : String → Value) : Lit → List (List GLit)
  | .atom s t => (t.vals σ).map fun a => [⟨s, a⟩]
  | .cmp a rel b => if (a.vals σ).any fun x => (b.vals σ).any fun y => rel.holds x y then [[]] else []

def instances (σ : String → Value) : List Lit → List (List GLit)
  | [] => [[]]
  | l :: ls => (l.instances σ).flatMap fun x => (instances σ ls).map (x ++ ·)

def boundVals (σ : String → Value) : Option Term → List (Option Value)
  | none => [none]
  | some t => (t.vals σ).map some

/-- These assign the same values to the variables in `xs`. -/
def Agree (xs : List String) (σ τ : String → Value) : Prop := ∀ x ∈ xs, σ x = τ x

/-- `atom : cond` is an instance of an element, for these values of the rule's shared variables. -/
def ElementOf (r : Rule) (σ : String → Value) (e : Element) (a : Value) (cond : List GLit) : Prop :=
  ∃ τ, Agree r.globals σ τ ∧ a ∈ e.atom.vals τ ∧ cond ∈ instances τ e.cond

def guardVals (σ : String → Value) : List (Rel × Term) → List (List (Rel × Value))
  | [] => [[]]
  | (rel, t) :: gs => (t.vals σ).flatMap fun v => (guardVals σ gs).map ((rel, v) :: ·)

/-- `x` is an instance of the aggregate `a`, for these values of the rule's shared variables. -/
def AggOf (r : Rule) (σ : String → Value) (a : Agg) (x : GAgg) : Prop :=
  x.sign = a.sign ∧ x.fold = a.fold ∧ x.guards ∈ guardVals σ a.guards ∧
    x.elements = fun t cond => ∃ e ∈ a.elements, ElementOf r σ e t cond

def AggsOf (r : Rule) (σ : String → Value) : List Agg → List GAgg → Prop
  | [], [] => True
  | a :: as, x :: xs => AggOf r σ a x ∧ AggsOf r σ as xs
  | _, _ => False

/-- The condition of a head is read in the answer, like `not not`. -/
def GLit.inAnswer : GLit → GLit
  | ⟨.pos, a⟩ => ⟨.nneg, a⟩
  | l => l

/-- `#min{0 : a; 1 : b, cond} != 1`, for each other head `b : cond`. So if some other head is there, then `a` is too. -/
def othersGive (heads : Value → List GLit → Prop) (a : Value) : GAgg where
  sign := .pos
  fold := .min
  elements t c := (t = .fn "" [.num 0] ∧ c = [⟨.pos, a⟩]) ∨
    (t = .fn "" [.num 1] ∧ ∃ b cond, heads b cond ∧ b ≠ a ∧ c = ⟨.pos, b⟩ :: cond.map GLit.inAnswer)
  guards := [(.ne, .num 1)]

/-- `not #min{1 : cond} = 1`, for each head's condition. So none of these conditions holds. -/
def noHead (heads : Value → List GLit → Prop) : GAgg where
  sign := .neg
  fold := .min
  elements t c := t = .fn "" [.num 1] ∧ ∃ a, heads a c
  guards := [(.eq, .num 1)]

/-- The heads of a disjunction, for these values of the rule's shared variables. -/
def headsOf (r : Rule) (σ : String → Value) (es : List Element) (a : Value) (cond : List GLit) : Prop :=
  ∃ e ∈ es, ElementOf r σ e a cond

/-- A disjunction gives a rule for each head, which needs that if another head is there, then this one is too.
`Textbook.lean` proves that these say together that some head is there. -/
inductive RuleOf (P : Program) : GRule → List GAgg → Prop where
  | atom {r h σ a body xs} : r ∈ P → r.head = .atom h → a ∈ h.vals σ → body ∈ instances σ r.body →
      AggsOf r σ r.parts xs → RuleOf P ⟨a, false, body⟩ xs
  | choice {r lower es upper e σ lo hi a body cond xs} : r ∈ P → r.head = .choice lower es upper → e ∈ es →
      lo ∈ boundVals σ lower → hi ∈ boundVals σ upper →
      body ∈ instances σ r.body → AggsOf r σ r.parts xs → ElementOf r σ e a cond →
      RuleOf P ⟨a, true, body ++ cond⟩ xs
  | either {r es σ a body cond xs} : r ∈ P → r.head = .either es → body ∈ instances σ r.body →
      AggsOf r σ r.parts xs → headsOf r σ es a cond →
      RuleOf P ⟨a, false, body ++ cond.map GLit.inAnswer⟩ (othersGive (headsOf r σ es) a :: xs)

inductive ForbiddenBy (P : Program) : List GLit → List GAgg → Prop where
  | constraint {r σ body xs} : r ∈ P → r.head = .constraint → body ∈ instances σ r.body →
      AggsOf r σ r.parts xs → ForbiddenBy P body xs
  /-- No head's condition holds. -/
  | either {r es σ body xs} : r ∈ P → r.head = .either es → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
      ForbiddenBy P body (noHead (headsOf r σ es) :: xs)

inductive CountOf (P : Program) : Count → List GAgg → Prop where
  | choice {r lower es upper σ lo hi body xs} : r ∈ P → r.head = .choice lower es upper →
      lo ∈ boundVals σ lower → hi ∈ boundVals σ upper → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
      CountOf P ⟨body, lo, hi, fun a cond => ∃ e ∈ es, ElementOf r σ e a cond⟩ xs

/-- All instances of a program's rules. -/
def Program.ground (P : Program) : AGround := ⟨RuleOf P, ForbiddenBy P, CountOf P⟩

/-- `I` is an answer of the program `P`. -/
def Program.Stable (P : Program) (I : Model) : Prop := P.ground.Stable I

/-! ## Costs -/

/-- The constraint with the same body, which has the same variables. -/
def Weak.constraint (w : Weak) : Rule := ⟨.constraint, w.body, w.aggs, w.conds⟩

/-- Some instance of a weak constraint, whose body holds in `I`, ends in `[n@p,ts]`. A weight or a priority that isn't a
number costs nothing. -/
inductive Task.Pays (T : Task) (I : Model) : Int → Int → List Value → Prop where
  | weak {w σ n p ts body xs} : w ∈ T.weak → .num n ∈ w.weight.vals σ → .num p ∈ w.priority.vals σ →
      ts ∈ Term.valsAll σ w.tuple → body ∈ instances σ w.body → AggsOf w.constraint σ w.constraint.parts xs →
      Holds I body → (∀ x ∈ xs, x.holds I I) → T.Pays I n p ts

/-- At the priority `p`, the weights sum up to `c`. Whatever is paid for several reasons counts once. -/
def Task.Cost (T : Task) (I : Model) (p c : Int) : Prop :=
  ∃ all : List (Int × List Value), all.Nodup ∧ (∀ x, x ∈ all ↔ T.Pays I x.1 p x.2) ∧ c = (all.map (·.1)).sum

/-- `I` costs less than `J` at some priority, and the same at each higher one. -/
def Task.Better (T : Task) (I J : Model) : Prop :=
  ∃ p, (∃ a b, T.Cost I p a ∧ T.Cost J p b ∧ a < b) ∧ ∀ q, p < q → ∃ c, T.Cost I q c ∧ T.Cost J q c

/-- `I` is an answer, and no answer is better. -/
structure Task.Optimal (T : Task) (I : Model) : Prop where
  stable : T.rules.Stable I
  best : ∀ J, T.rules.Stable J → ¬ T.Better J I

end Grounding
