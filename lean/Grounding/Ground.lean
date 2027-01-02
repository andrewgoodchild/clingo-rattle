import Grounding.Cost
import Grounding.RoundTrip

/-!
# A grounder whose result is checked

`ground` turns a program into one without variables, all by itself. How it finds the instances and writes them down isn't
proved. But it gives a program only if `checkTask` accepts it, so `ground_sound` holds whatever that part does: both
programs have the same answers at the same costs, and the text that is printed reads as just this program.

It may fail, such as for a program that has no finite ground version.
-/

namespace Grounding

/-! ## Writing a ground program -/

mutual
/-- The term that the parser gives for a value. -/
def Value.asTerm : Value → Term
  | .sym s => if s.startsWith "-" then .neg (.val (.sym (s.drop 1).toString)) else .val (.sym s)
  | .fn f vs => if f.startsWith "-" then .neg (.fn (f.drop 1).toString (Value.asTerms vs)) else .fn f (Value.asTerms vs)
  | v => .val v
def Value.asTerms : List Value → List Term
  | [] => []
  | v :: vs => v.asTerm :: Value.asTerms vs
end

def GLit.asLit (l : GLit) : Lit := .atom l.sign l.atom.asTerm

def asElement (e : Value × List GLit) : Element := ⟨e.1.asTerm, e.2.map GLit.asLit⟩

def ALit.asAgg (x : ALit) : Agg := ⟨x.1, x.2.fold, x.2.elements.map asElement, [(.ge, .val (.num x.2.least))]⟩

/-- A head, for a body and aggregates. -/
inductive GHead where
  | one (a : Value)
  | either (heads : List (Value × List GLit))
deriving DecidableEq, Hashable

/-- The heads of a disjunction, with no conditions, and the other aggregates of its rules. -/
abbrev Shape := List Value × List ALit

/-- What this rule may be for, if it is for one head of a disjunction: its shape, and the other heads with their conditions. -/
def othersOf (a : Value) (xs : List ALit) : List (Shape × List (Value × List GLit)) :=
  (xs.filter fun x => isOthers a x && x.2.elements.any (·.1 = oneItem)).filterMap fun x => do
    let others ← (othersIn x).mapM fun c => (c.find? isPos).map fun l => (l.atom, c.erase l)
    return ((canon (a :: others.map (·.1)), xs.erase x), others)

/-- For each shape, the heads that have a rule for it, and the conditions of each as the others' rules have them. -/
abbrev Shapes := Std.HashMap Shape (Std.HashSet Value × Std.HashSet (Value × List GLit))

def AFGround.shapes (F : AFGround) : Shapes :=
  F.rules.foldl (init := ∅) fun m (r, xs) => (othersOf r.head xs).foldl (init := m) fun m (s, others) =>
    let (heads, conditions) := m.getD s (∅, ∅)
    m.insert s (heads.insert r.head, conditions.insertMany others)

/-- The head of a rule, and its body and aggregates without what comes from the head. So the rules for the heads of one
disjunction become the same. -/
def headOf (shapes : Shapes) (r : GRule) (xs : List ALit) : GHead × List GLit × List ALit :=
  match (othersOf r.head xs).find? fun (s, _) => s.1.all ((shapes.getD s (∅, ∅)).1.contains ·) with
  | none => (.one r.head, r.body, xs)
  | some (s, others) =>
    -- The rule's body has the condition of its own head.
    let own := ((shapes.getD s (∅, ∅)).2.toList.filter fun e => e.1 = r.head).map (·.2)
    let fits := own.filter fun c => c.all (r.body.contains ·)
    let mine := fits.foldl (fun best c => if best.length < c.length then c else best) []
    (.either (canon (((if own.isEmpty then [[]] else own).map fun c => (r.head, canon c)) ++ others.map fun e => (e.1, canon e.2))),
      canon (r.body.filter fun l => !mine.contains l), s.2)

/-- `lit : cond`, for each condition, if this is what the aggregate says. In a rule for `lit` itself, or for what it needs,
it has to be written so. -/
def ALit.asConditionals (x : ALit) : Option (List Conditional) :=
  if x.1 = .pos && x.2.fold = .sum && x.2.least = 0 && x.2.elements.all fun e => e.1 = lessItem || e.1 = oneItem then
    let conds := (othersIn x).map (·.map GLit.asLit)
    match (x.2.elements.filter (·.1 = oneItem)).map (·.2) with
    | [] => some (conds.map (⟨.cmp (.val (.num 0)) .ne (.val (.num 0)), ·⟩))
    | [[l]] => some (conds.map (⟨l.asLit, ·⟩))
    | _ => none
  else none

def aggsOf (xs : List ALit) : List Agg := (xs.filter (·.asConditionals.isNone)).map ALit.asAgg
def condsOf (xs : List ALit) : List Conditional := (xs.filterMap ALit.asConditionals).flatten

/-- A rule without variables, or a weak constraint if its head is a cost. -/
def written (head : GHead) (body : List GLit) (xs : List ALit) : Rule ⊕ Weak :=
  let body := body.map GLit.asLit
  let aggs := aggsOf xs
  let conds := condsOf xs
  match head with
  | .either es => .inl ⟨.either (es.map asElement), body, aggs, conds⟩
  | .one a => match costParts a with
    | some (n, p, ts) => .inr ⟨.val (.num n), .val (.num p), ts.map Value.asTerm, body, aggs, conds⟩
    | none => .inl ⟨.atom a.asTerm, body, aggs, conds⟩

/-- What the bounds of a choice rule out, if they aren't written at the choice. -/
def FCount.asConstraint (c : FCount) (xs : List ALit) : Rule :=
  let guards := (c.lower.toList.map fun v => (Rel.ge, v.asTerm)) ++ c.upper.toList.map fun v => (Rel.le, v.asTerm)
  ⟨.constraint, c.body.map GLit.asLit, ⟨.neg, .count, c.elements.map fun e => asElement (.fn "" [e.1], ⟨.pos, e.1⟩ :: e.2), guards⟩ ::
    aggsOf xs, condsOf xs⟩

/-- It may be what a disjunction says anyway, that the condition of some head holds. -/
def isSomeCond (x : ALit) : Bool := x.1 = .neg && x.2.fold = .count && x.2.least = 1 && x.2.elements.all (·.1 = oneItem)

/-- `a : b` in place of `a : not not b`, which means the same in a head. -/
def GHead.short : GHead → GHead
  | .either es => .either (es.map fun e => (e.1, e.2.map fun l => if l.sign = .nneg then ⟨.pos, l.atom⟩ else l))
  | h => h

/-- With `brief`, constraints that may say again what a disjunction says are left out. With `short`, the conditions of heads
have no `not not`. -/
def AFGround.written (brief short : Bool) (F : AFGround) : Task := Id.run do
  let shapes := F.shapes
  let mut rules : List Rule := []
  let mut weak : List Weak := []
  -- The atoms that may be chosen, for each body.
  let mut open' : Std.HashMap (List GLit × List ALit) (List Value) := ∅
  let mut order : List (List GLit × List ALit) := []
  let mut seen : Std.HashSet (GHead × List GLit × List ALit) := ∅
  for (r, xs) in F.rules do
    if r.free then
      if !open'.contains (r.body, xs) then order := (r.body, xs) :: order
      open' := open'.insert (r.body, xs) (r.head :: open'.getD (r.body, xs) [])
    else
      let key := headOf shapes r xs
      if !seen.contains key then
        seen := seen.insert key
        match Grounding.written (if short then key.1.short else key.1) key.2.1 key.2.2 with
        | .inl r => rules := r :: rules
        | .inr w => weak := w :: weak
  -- Bounds that are about all that a body lets one choose go with that choice.
  let mut bounds : Std.HashMap (List GLit × List ALit) FCount := ∅
  for (c, xs) in F.counts do
    let key := (c.body, xs)
    let atoms := c.elements.map (·.1)
    if c.elements.all (·.2.isEmpty) && !bounds.contains key && canon atoms = canon (open'.getD key []) then
      bounds := bounds.insert key c
    else
      rules := c.asConstraint xs :: rules
  for key in order.reverse do
    let bound := bounds[key]?
    let side (f : FCount → Option Value) : Option Term := (bound.bind f).map Value.asTerm
    rules := ⟨.choice (side (·.lower)) ((open'.getD key []).reverse.map fun a => ⟨a.asTerm, []⟩) (side (·.upper)),
      key.1.map GLit.asLit, aggsOf key.2, condsOf key.2⟩ :: rules
  for (b, xs) in F.forbidden do
    if brief && xs.any isSomeCond then continue
    rules := ⟨.constraint, b.map GLit.asLit, aggsOf xs, condsOf xs⟩ :: rules
  return ⟨rules.reverse, weak.reverse⟩

/-! ## The grounder -/

/-- More atoms than this, or more rounds to find them, are taken to be infinitely many. -/
def mostAtoms : Nat := 1000000
def mostSteps : Nat := 10000

def isOk {α} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- The first of these that the checker accepts as a ground version, and that can be printed. -/
def firstAccepted (T : Task) : List (Unit → Task) → Option Task
  | [] => none
  | make :: others =>
    let Q := Parse.separated (make ())
    if Parse.taskOk Q && isOk (checkTask T Q) then some Q else firstAccepted T others

theorem firstAccepted_spec {T Q : Task} : ∀ {all : List (Unit → Task)}, firstAccepted T all = some Q →
    Parse.taskOk Q = true ∧ checkTask T Q = .ok ()
  | make :: others, h => by
    simp only [firstAccepted] at h
    split at h
    · next hc =>
      rw [Option.some.inj h, Bool.and_eq_true] at hc
      refine ⟨hc.1, ?_⟩
      cases e : checkTask T Q with
      | error => rw [e] at hc; cases hc.2
      | ok => rfl
    · exact firstAccepted_spec h

/-- Ways to write the ground program. What can be left out makes it smaller, but may hide which rules come from one
disjunction. -/
def AFGround.ways (F : AFGround) : List (Unit → Task) :=
  [(true, true), (true, false), (false, true), (false, false)].flatMap fun (brief, short) => [false, true].map fun raw _ =>
    (if raw then F else final false atomRanks F).written brief short

/-- A program without variables that has the same answers. -/
def ground (T : Task) : Except String Task :=
  match guess T.costed [] mostAtoms mostSteps with
  | .error e => .error e
  | .ok g => match groundWith g T.costed with
    | none => .error "the instances that were found don't check"
    | some F => match firstAccepted T F.ways with
      | some Q => .ok Q
      | none => .error "the ground program that was written doesn't check"

/-- **The ground program has the same answers, which cost the same, and the same optimal ones. What is printed reads as just
this program.** -/
theorem ground_sound {T Q : Task} (h : ground T = .ok Q) :
    (∀ I : Model, (T.rules.Stable I ↔ Q.rules.Stable I) ∧ (T.rules.Stable I → ∀ p c, T.Cost I p c ↔ Q.Cost I p c) ∧
      (T.Optimal I ↔ Q.Optimal I)) ∧ Parse.task Q.shown = .ok Q := by
  simp only [ground] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · next hf =>
    rw [Except.ok.inj h] at hf
    obtain ⟨ok, hc⟩ := firstAccepted_spec hf
    exact ⟨checkTask_sound hc, Parse.task_shown ok⟩
  · cases h

end Grounding
