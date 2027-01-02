import Grounding.Textbook
import Grounding.Tidy

/-!
# The same answers by formulas

Papers about clingo say what a program means in another way than `Semantics.lean`: each instance of a rule is a
propositional formula, where a conjunction may have infinitely many parts, and the answers are the stable models of these
formulas. Ferraris defined those by a *reduct*, and Pearce by the logic of *here and there*. This file has both, and proves
that they give the answers that `Semantics.lean` does, for every program and with no conditions.

- `Formula.sat` and `Equilibrium` are Pearce's definition, and `Formula.reduct` and `Ferraris` the other one.
- `FormulaOf` has the formulas of a program. An aggregate is what Ferraris made of it: for each set of elements that doesn't
  satisfy it, if all of these hold, then so does another.
- `Program.stable_iff_equilibrium` and `Program.stable_iff_ferraris` are the theorems.

None of the other files needs this one. It is there so that one needn't trust `Semantics.lean` alone.
-/

namespace Grounding

/-! ## Formulas and their stable models -/

inductive Formula : Type 1 where
  | atom (a : Value)
  | all {ι : Type} (f : ι → Formula)
  | any {ι : Type} (f : ι → Formula)
  | imp (f g : Formula)

namespace Formula

def no : Formula := .any fun e : Empty => e.elim
def not (f : Formula) : Formula := .imp f no
def both (f g : Formula) : Formula := .all fun b : Bool => cond b f g
def either (f g : Formula) : Formula := .any fun b : Bool => cond b f g

/-- As usual, with two truth values. -/
def holds (I : Model) : Formula → Prop
  | .atom a => I a
  | .all f => ∀ i, (f i).holds I
  | .any f => ∃ i, (f i).holds I
  | .imp f g => f.holds I → g.holds I

/-- In the logic of here and there: `S` is what is true here, and `I` what is true there. -/
def sat (S I : Model) : Formula → Prop
  | .atom a => S a
  | .all f => ∀ i, (f i).sat S I
  | .any f => ∃ i, (f i).sat S I
  | .imp f g => (f.sat S I → g.sat S I) ∧ (f.holds I → g.holds I)

open Classical in
/-- Each greatest part that is false in `I` becomes the formula that is always false. -/
noncomputable def reduct (I : Model) : Formula → Formula
  | .atom a => if I a then .atom a else no
  | .all f => if (Formula.all f).holds I then .all fun i => (f i).reduct I else no
  | .any f => if (Formula.any f).holds I then .any fun i => (f i).reduct I else no
  | .imp f g => if (Formula.imp f g).holds I then .imp (f.reduct I) (g.reduct I) else no

end Formula

/-- All of these formulas are true if `I` is both here and there, but not if less is here. -/
structure Equilibrium (Γ : Formula → Prop) (I : Model) : Prop where
  total : ∀ f, Γ f → f.sat I I
  least : ∀ S : Model, (∀ a, S a → I a) → (∀ f, Γ f → f.sat S I) → ∀ a, I a → S a

/-- `I` is a model of the formulas, and no smaller set is one of their reducts. -/
structure Ferraris (Γ : Formula → Prop) (I : Model) : Prop where
  model : ∀ f, Γ f → f.holds I
  least : ∀ S : Model, (∀ a, S a → I a) → (∀ f, Γ f → (f.reduct I).holds S) → ∀ a, I a → S a

namespace Formula

theorem holds_no {I : Model} : ¬ no.holds I := fun ⟨e, _⟩ => e.elim

theorem sat_same {I : Model} (f : Formula) : f.sat I I ↔ f.holds I := by
  induction f with
  | atom => exact Iff.rfl
  | all f ih => exact forall_congr' ih
  | any f ih => exact exists_congr ih
  | imp f g hf hg => simp only [sat, holds, hf, hg, and_self]

theorem holds_of_sat {S I : Model} (hS : ∀ a, S a → I a) {f : Formula} (h : f.sat S I) : f.holds I := by
  induction f with
  | atom => exact hS _ h
  | all f ih => exact fun i => ih i (h i)
  | any f ih => exact h.imp ih
  | imp f g _ _ => exact h.2

theorem holds_reduct {S I : Model} (hS : ∀ a, S a → I a) (f : Formula) : (f.reduct I).holds S ↔ f.sat S I := by
  classical
  have cases : ∀ {f g : Formula}, (g.holds S ↔ f.sat S I) →
      ((if f.holds I then g else no).holds S ↔ f.sat S I) := by
    intro f g h
    by_cases hf : f.holds I
    · rw [ite_eq_left hf]
      exact h
    · rw [ite_eq_right hf]
      exact ⟨fun h => (holds_no h).elim, fun h => absurd (holds_of_sat hS h) hf⟩
  induction f with
  | atom a => exact cases (f := .atom a) (g := .atom a) Iff.rfl
  | all f ih => exact cases (f := .all f) (g := .all fun i => (f i).reduct I) (forall_congr' ih)
  | any f ih => exact cases (f := .any f) (g := .any fun i => (f i).reduct I) (exists_congr ih)
  | imp f g hf hg =>
    by_cases h : (Formula.imp f g).holds I
    · rw [reduct, ite_eq_left h]
      exact (imp_congr hf hg).trans ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
    · rw [reduct, ite_eq_right h]
      exact ⟨fun h => (holds_no h).elim, fun h' => absurd h'.2 h⟩

end Formula

/-- Pearce's definition and that of Ferraris agree. -/
theorem equilibrium_iff_ferraris {Γ : Formula → Prop} {I : Model} : Equilibrium Γ I ↔ Ferraris Γ I := by
  have e : ∀ S : Model, (∀ a, S a → I a) → ((∀ f, Γ f → (f.reduct I).holds S) ↔ ∀ f, Γ f → f.sat S I) :=
    fun S hS => forall_congr' fun f => imp_congr_right fun _ => Formula.holds_reduct hS f
  exact ⟨fun h => ⟨fun f hf => (Formula.sat_same f).1 (h.total f hf), fun S hS hf => h.least S hS ((e S hS).1 hf)⟩,
    fun h => ⟨fun f hf => (Formula.sat_same f).2 (h.model f hf), fun S hS hf => h.least S hS ((e S hS).2 hf)⟩⟩

/-! ## The formulas of a program -/

def GLit.formula : GLit → Formula
  | ⟨.pos, a⟩ => .atom a
  | ⟨.neg, a⟩ => .not (.atom a)
  | ⟨.nneg, a⟩ => .not (.not (.atom a))

def conj (body : List GLit) : Formula := .all fun l : {l // l ∈ body} => l.1.formula

/-- The aggregate meets its guards if just these of its elements hold. -/
def GAgg.meetsIf (x : GAgg) (D : Value → List GLit → Prop) : Prop :=
  ∃ v, x.fold.Gives (fun t => ∃ cond, D t cond) v ∧ ∀ g ∈ x.guards, g.1.holds v g.2 = true

/-- Some of an aggregate's elements with which it doesn't meet its guards. -/
abbrev GAgg.Fails (x : GAgg) : Type :=
  {D : Value → List GLit → Prop // (∀ t cond, D t cond → x.elements t cond) ∧ ¬ x.meetsIf D}

/-- If all of these elements hold, then so does another. -/
def GAgg.positive (x : GAgg) : Formula :=
  .all fun D : x.Fails => .imp
    (.all fun e : {e : Value × List GLit // D.1 e.1 e.2} => conj e.1.2)
    (.any fun e : {e : Value × List GLit // x.elements e.1 e.2 ∧ ¬ D.1 e.1 e.2} => conj e.1.2)

def GAgg.formula (x : GAgg) : Formula :=
  match x.sign with
  | .pos => x.positive
  | .neg => .not x.positive
  | .nneg => .not (.not x.positive)

def bodyFormula (body : List GLit) (xs : List GAgg) : Formula :=
  .both (conj body) (.all fun x : {x // x ∈ xs} => x.1.formula)

/-- There are `n` atoms that are true and have a condition that holds. -/
def Count.reaches (c : Count) (n : Nat) : Formula :=
  .any fun as : {as : List Value // as.Nodup ∧ as.length = n} => .all fun a : {a // a ∈ as.1} =>
    .both (.atom a.1) (.any fun cond : {cond // c.elements a.1 cond} => conj cond.1)

def Count.formula (c : Count) : Formula :=
  .both
    (.all fun v : {v // c.lower = some v} => .any fun n : {n : Nat // Rel.holds .le v.1 (.num n) = true} => c.reaches n.1)
    (.all fun p : {p : Value × Nat // c.upper = some p.1 ∧ ¬ Rel.holds .le (.num p.2) p.1 = true} => .not (c.reaches p.1.2))

/-- What each instance of a rule says. -/
inductive FormulaOf (P : Program) : Formula → Prop where
  | atom {r h σ a body xs} : r ∈ P → r.head = .atom h → a ∈ h.vals σ → body ∈ instances σ r.body →
      AggsOf r σ r.parts xs → FormulaOf P (.imp (bodyFormula body xs) (.atom a))
  | constraint {r σ body xs} : r ∈ P → r.head = .constraint → body ∈ instances σ r.body →
      AggsOf r σ r.parts xs → FormulaOf P (.not (bodyFormula body xs))
  /-- Each atom of a choice may be true or not, if its condition holds. -/
  | choice {r lower es upper e σ lo hi a body cond xs} : r ∈ P → r.head = .choice lower es upper → e ∈ es →
      lo ∈ boundVals σ lower → hi ∈ boundVals σ upper →
      body ∈ instances σ r.body → AggsOf r σ r.parts xs → ElementOf r σ e a cond →
      FormulaOf P (.imp (bodyFormula (body ++ cond) xs) (.either (.atom a) (.not (.atom a))))
  /-- It can't be that a choice's bounds aren't met. -/
  | bounds {r lower es upper σ lo hi body xs} : r ∈ P → r.head = .choice lower es upper →
      lo ∈ boundVals σ lower → hi ∈ boundVals σ upper → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
      FormulaOf P (.not (.both (bodyFormula body xs)
        (.not (Count.formula ⟨body, lo, hi, fun a cond => ∃ e ∈ es, ElementOf r σ e a cond⟩))))
  /-- Some head is true whose condition holds in the answer. -/
  | either {r es σ body xs} : r ∈ P → r.head = .either es → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
      FormulaOf P (.imp (bodyFormula body xs)
        (.any fun h : {h : Value × List GLit // headsOf r σ es h.1 h.2} => .both (conj (h.1.2.map GLit.inAnswer)) (.atom h.1.1)))

/-! ## What they say -/

section
variable {S I : Model} (hS : ∀ a, S a → I a)
include hS

theorem Formula.sat_not {f : Formula} : f.not.sat S I ↔ ¬ f.holds I := by
  refine ⟨fun h hf => holds_no (h.2 hf), fun h => ⟨fun hf => absurd (holds_of_sat hS hf) h, fun hf => absurd hf h⟩⟩

omit hS in
theorem Formula.holds_not {f : Formula} : f.not.holds I ↔ ¬ f.holds I :=
  ⟨fun h hf => holds_no (h hf), fun h hf => absurd hf h⟩

omit hS in
theorem Formula.sat_both {f g : Formula} : (f.both g).sat S I ↔ f.sat S I ∧ g.sat S I :=
  ⟨fun h => ⟨h true, h false⟩, fun h b => match b with | true => h.1 | false => h.2⟩

omit hS in
theorem Formula.sat_either {f g : Formula} : (f.either g).sat S I ↔ f.sat S I ∨ g.sat S I :=
  ⟨fun | ⟨true, h⟩ => .inl h | ⟨false, h⟩ => .inr h, fun h => h.elim (⟨true, ·⟩) (⟨false, ·⟩)⟩

theorem GLit.sat_formula (l : GLit) : l.formula.sat S I ↔ l.holdsAt S I := by
  obtain ⟨_ | _ | _, a⟩ := l
  · exact Iff.rfl
  · exact Formula.sat_not hS
  · exact (Formula.sat_not hS).trans ((not_congr Formula.holds_not).trans Classical.not_not)

theorem sat_conj (body : List GLit) : (conj body).sat S I ↔ HoldsAt S I body :=
  ⟨fun h l hl => (l.sat_formula hS).1 (h ⟨l, hl⟩), fun h l => (l.1.sat_formula hS).2 (h l.1 l.2)⟩

end

theorem holds_conj {I : Model} (body : List GLit) : (conj body).holds I ↔ Holds I body := by
  rw [← Formula.sat_same, sat_conj (fun _ h => h), holdsAt_same]

/-- The elements that hold. -/
def GAgg.holding (x : GAgg) (S I : Model) (t : Value) (cond : List GLit) : Prop := x.elements t cond ∧ HoldsAt S I cond

theorem GAgg.met_iff {x : GAgg} {S I : Model} : x.met S I ↔ x.meetsIf (x.holding S I) := Iff.rfl

theorem GAgg.holds_positive {x : GAgg} {I : Model} : x.positive.holds I ↔ x.met I I := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨⟨e, he, hd⟩, hc⟩ := h ⟨x.holding I I, fun _ _ h => h.1, hn⟩ fun e => (holds_conj _).2 (holdsAt_same.1 e.2.2)
    exact hd ⟨he, holdsAt_same.2 ((holds_conj _).1 hc)⟩
  · rintro h ⟨D, hD, hn⟩ hall
    refine Classical.byContradiction fun hno => hn ?_
    have : D = x.holding I I := by
      funext t cond
      refine propext ⟨fun hd => ⟨hD t cond hd, holdsAt_same.2 ((holds_conj _).1 (hall ⟨(t, cond), hd⟩))⟩, fun hh => ?_⟩
      exact Classical.byContradiction fun hd =>
        hno ⟨⟨(t, cond), hh.1, hd⟩, (holds_conj _).2 (holdsAt_same.1 hh.2)⟩
    exact this ▸ h

/-- An aggregate has to hold both here and there, which is how `GAgg.holds` has it. -/
theorem GAgg.sat_positive {x : GAgg} {S I : Model} (hS : ∀ a, S a → I a) :
    x.positive.sat S I ↔ x.met S I ∧ x.met I I := by
  constructor
  · refine fun h => ⟨Classical.byContradiction fun hn => ?_, holds_positive.1 (Formula.holds_of_sat hS h)⟩
    obtain ⟨⟨e, he, hd⟩, hc⟩ := (h ⟨x.holding S I, fun _ _ h => h.1, hn⟩).1 fun e => (sat_conj hS _).2 e.2.2
    exact hd ⟨he, (sat_conj hS _).1 hc⟩
  · rintro ⟨h, h'⟩ ⟨D, hD, hn⟩
    refine ⟨fun hall => Classical.byContradiction fun hno => hn ?_, holds_positive.2 h' ⟨D, hD, hn⟩⟩
    have : D = x.holding S I := by
      funext t cond
      refine propext ⟨fun hd => ⟨hD t cond hd, (sat_conj hS _).1 (hall ⟨(t, cond), hd⟩)⟩, fun hh => ?_⟩
      exact Classical.byContradiction fun hd => hno ⟨⟨(t, cond), hh.1, hd⟩, (sat_conj hS _).2 hh.2⟩
    exact this ▸ h

theorem GAgg.sat_formula {x : GAgg} {S I : Model} (hS : ∀ a, S a → I a) : x.formula.sat S I ↔ x.holds S I := by
  obtain ⟨s, fold, els, gs⟩ := x
  cases s
  · exact sat_positive hS
  · exact (Formula.sat_not hS).trans (not_congr holds_positive)
  · exact (Formula.sat_not hS).trans ((not_congr (Formula.holds_not.trans (not_congr holds_positive))).trans Classical.not_not)

theorem sat_bodyFormula {S I : Model} (hS : ∀ a, S a → I a) {body : List GLit} {xs : List GAgg} :
    (bodyFormula body xs).sat S I ↔ HoldsAt S I body ∧ ∀ x ∈ xs, x.holds S I :=
  Formula.sat_both.trans (and_congr (sat_conj hS body)
    ⟨fun h x hx => (GAgg.sat_formula hS).1 (h ⟨x, hx⟩), fun h x => (GAgg.sat_formula hS).2 (h x.1 x.2)⟩)

theorem holds_bodyFormula {I : Model} {body : List GLit} {xs : List GAgg} :
    (bodyFormula body xs).holds I ↔ Holds I body ∧ ∀ x ∈ xs, x.holds I I := by
  rw [← Formula.sat_same, sat_bodyFormula (fun _ h => h), holdsAt_same]

theorem Count.holds_reaches {c : Count} {n : Nat} {I : Model} : (c.reaches n).holds I ↔ AtLeast (c.chosen I) n := by
  constructor
  · rintro ⟨⟨as, hd, hn⟩, h⟩
    refine ⟨as, hd, fun a ha => ⟨h ⟨a, ha⟩ true, ?_⟩, hn⟩
    obtain ⟨⟨cond, hc⟩, hh⟩ := h ⟨a, ha⟩ false
    exact ⟨cond, hc, (holds_conj _).1 hh⟩
  · rintro ⟨as, hd, h, hn⟩
    refine ⟨⟨as, hd, hn⟩, fun a b => ?_⟩
    obtain ⟨ha, cond, hc, hh⟩ := h a.1 a.2
    cases b
    · exact ⟨⟨cond, hc⟩, (holds_conj _).2 hh⟩
    · exact ha

theorem Count.holds_formula {c : Count} {I : Model} : c.formula.holds I ↔ c.within I := by
  constructor
  · refine fun h => ⟨fun v hv => ?_, fun v hv n hn => Classical.byContradiction fun hh => ?_⟩
    · obtain ⟨n, hn⟩ := h true ⟨v, hv⟩
      exact ⟨n.1, holds_reaches.1 hn, n.2⟩
    · exact Formula.holds_not.1 (h false ⟨(v, n), hv, hh⟩) (holds_reaches.2 hn)
  · rintro ⟨h1, h2⟩ b
    cases b
    · exact fun p => Formula.holds_not.2 fun h => p.2.2 (h2 _ p.2.1 _ (holds_reaches.1 h))
    · intro v
      obtain ⟨n, hn, hv⟩ := h1 v.1 v.2
      exact ⟨⟨n, hv⟩, holds_reaches.2 hn⟩

/-! ## The theorems -/

theorem closed_here {G : Ground} {I S : Model} :
    Closed G I S ↔ ∀ r, G.rules r → HoldsAt S I r.body → (r.free = true → I r.head) → S r.head := by
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  rw [holdsAt_iff]
  exact ⟨fun h ⟨a, b, c⟩ => h a b c, fun h a b c => h ⟨a, b, c⟩⟩

/-- If `I` is closed and allowed, then the formulas hold here just if what is here is closed under the rules. -/
theorem sat_iff_closed {P : Program} {S I : Model} (hS : ∀ a, S a → I a)
    (heads : ∀ r es σ body xs, r ∈ P → r.head = .either es → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
      Holds I body → (∀ x ∈ xs, x.holds I I) → SomeHead (headsOf r σ es) I I)
    (total : ∀ f, FormulaOf P f → f.holds I) :
    (∀ f, FormulaOf P f → f.sat S I) ↔ Closed (P.ground.read S I) I S := by
  have bodies : ∀ {body : List GLit} {xs : List GAgg}, HoldsAt S I body → (∀ x ∈ xs, GAgg.holds S I x) → Holds I body ∧ ∀ x ∈ xs, GAgg.holds I I x :=
    fun hb hx => ⟨holdsAt_same.1 (hb.mono hS), fun x h => GAgg.holds_whole (hx x h)⟩
  have pick : ∀ {r : Rule} {σ : String → Value} {es : List Element},
      (Formula.any fun h : {h : Value × List GLit // headsOf r σ es h.1 h.2} =>
        .both (conj (h.1.2.map GLit.inAnswer)) (.atom h.1.1)).sat S I ↔ SomeHead (headsOf r σ es) S I := by
    intro r σ es
    constructor
    · rintro ⟨⟨⟨a, cond⟩, hh⟩, h⟩
      have := Formula.sat_both.1 h
      exact ⟨a, cond, hh, holdsAt_inAnswer.1 ((sat_conj hS _).1 this.1), this.2⟩
    · rintro ⟨a, cond, hh, hc, hs⟩
      exact ⟨⟨(a, cond), hh⟩, Formula.sat_both.2 ⟨(sat_conj hS _).2 (holdsAt_inAnswer.2 hc), hs⟩⟩
  rw [closed_here]
  constructor
  · rintro h r ⟨xs, hr, hx⟩ hb hf
    cases hr with
    | atom h1 h2 h3 h4 h5 => exact (h _ (.atom h1 h2 h3 h4 h5)).1 ((sat_bodyFormula hS).2 ⟨hb, hx⟩)
    | choice h1 h2 h3 h4 h5 h6 h7 h8 =>
      refine (Formula.sat_either.1 ((h _ (.choice h1 h2 h3 h4 h5 h6 h7 h8)).1 ((sat_bodyFormula hS).2 ⟨hb, hx⟩))).resolve_right ?_
      exact fun hn => (Formula.sat_not hS).1 hn (hf rfl)
    | either h1 h2 h3 h4 h5 =>
      obtain ⟨hb, hc⟩ := holdsAt_append.1 hb
      have hx' : ∀ x ∈ _, GAgg.holds S I x := fun x h => hx x (List.mem_cons_of_mem _ h)
      obtain ⟨hi, hxi⟩ := bodies hb hx'
      have whole := heads _ _ _ _ _ h1 h2 h3 h4 hi hxi
      have := pick.1 ((h _ (.either h1 h2 h3 h4)).1 ((sat_bodyFormula hS).2 ⟨hb, hx'⟩))
      exact (someHead_iff whole).2 this _ _ h5 (holdsAt_inAnswer.1 hc) (hx _ List.mem_cons_self)
  · intro h f hf
    have tot := total f hf
    cases hf with
    | atom h1 h2 h3 h4 h5 =>
      refine ⟨fun hb => ?_, tot⟩
      obtain ⟨hb, hx⟩ := (sat_bodyFormula hS).1 hb
      exact h ⟨_, false, _⟩ ⟨_, .atom h1 h2 h3 h4 h5, hx⟩ hb (fun h => by cases h)
    | constraint => exact (Formula.sat_not hS).2 (Formula.holds_not.1 tot)
    | bounds => exact (Formula.sat_not hS).2 (Formula.holds_not.1 tot)
    | @choice _ _ _ _ _ _ _ _ a _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
      refine ⟨fun hb => Formula.sat_either.2 ?_, tot⟩
      obtain ⟨hb, hx⟩ := (sat_bodyFormula hS).1 hb
      by_cases hi : I a
      · exact .inl (h ⟨_, true, _⟩ ⟨_, .choice h1 h2 h3 h4 h5 h6 h7 h8, hx⟩ hb fun _ => hi)
      · exact .inr ((Formula.sat_not hS).2 hi)
    | either h1 h2 h3 h4 =>
      refine ⟨fun hb => pick.2 ?_, tot⟩
      obtain ⟨hb, hx⟩ := (sat_bodyFormula hS).1 hb
      obtain ⟨hi, hxi⟩ := bodies hb hx
      refine (someHead_iff (heads _ _ _ _ _ h1 h2 h3 h4 hi hxi)).1 fun a cond hh hc ho => ?_
      refine h ⟨a, false, _⟩ ⟨_, .either h1 h2 h3 h4 hh, ?_⟩ (holdsAt_append.2 ⟨hb, holdsAt_inAnswer.2 hc⟩) (fun h => by cases h)
      exact List.forall_mem_cons.2 ⟨ho, hx⟩

/-- **The answers of a program are the equilibrium models of its formulas.** -/
theorem Program.stable_iff_equilibrium (P : Program) (I : Model) : P.Stable I ↔ Equilibrium (FormulaOf P) I := by
  have self : ∀ a, I a → I a := fun _ h => h
  have pick : ∀ {r : Rule} {σ : String → Value} {es : List Element},
      (Formula.any fun h : {h : Value × List GLit // headsOf r σ es h.1 h.2} =>
        .both (conj (h.1.2.map GLit.inAnswer)) (.atom h.1.1)).holds I ↔ SomeHead (headsOf r σ es) I I := by
    intro r σ es
    constructor
    · rintro ⟨⟨⟨a, cond⟩, hh⟩, h⟩
      exact ⟨a, cond, hh, holdsAt_inAnswer.1 (holdsAt_same.2 ((holds_conj _).1 (h true))), h false⟩
    · rintro ⟨a, cond, hh, hc, hs⟩
      refine ⟨⟨(a, cond), hh⟩, fun b => ?_⟩
      cases b
      · exact hs
      · exact (holds_conj _).2 (holdsAt_same.1 (holdsAt_inAnswer.2 hc))
  constructor
  · intro st
    have closed := closed_here.1 st.closed
    have heads : ∀ r es σ body xs, r ∈ P → r.head = .either es → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
        Holds I body → (∀ x ∈ xs, x.holds I I) → SomeHead (headsOf r σ es) I I := by
      intro r es σ body xs h1 h2 h3 h4 hb hx
      have some_cond : ∃ a cond, headsOf r σ es a cond ∧ Holds I cond := Classical.byContradiction fun hn =>
        st.allowed body ⟨_, .either h1 h2 h3 h4, List.forall_mem_cons.2 ⟨noHead_holds.2 hn, hx⟩⟩ hb
      refine (someHead_self some_cond).1 fun a cond hh hc ho => ?_
      exact closed ⟨a, false, _⟩ ⟨_, .either h1 h2 h3 h4 hh, List.forall_mem_cons.2 ⟨ho, hx⟩⟩
        (holdsAt_append.2 ⟨holdsAt_same.2 hb, holdsAt_inAnswer.2 hc⟩) (fun h => by cases h)
    have total : ∀ f, FormulaOf P f → f.holds I := by
      intro f hf
      cases hf with
      | atom h1 h2 h3 h4 h5 =>
        intro hb
        obtain ⟨hb, hx⟩ := holds_bodyFormula.1 hb
        exact closed ⟨_, false, _⟩ ⟨_, .atom h1 h2 h3 h4 h5, hx⟩ (holdsAt_same.2 hb) (fun h => by cases h)
      | constraint h1 h2 h3 h4 =>
        refine Formula.holds_not.2 fun hb => ?_
        obtain ⟨hb, hx⟩ := holds_bodyFormula.1 hb
        exact st.allowed _ ⟨_, .constraint h1 h2 h3 h4, hx⟩ hb
      | @choice _ _ _ _ _ _ _ _ a _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
        intro _
        by_cases hi : I a
        · exact ⟨true, hi⟩
        · exact ⟨false, Formula.holds_not.2 hi⟩
      | bounds h1 h2 h3 h4 h5 h6 =>
        refine Formula.holds_not.2 fun h => Formula.holds_not.1 (h false) (Count.holds_formula.2 ?_)
        obtain ⟨hb, hx⟩ := holds_bodyFormula.1 (h true)
        exact st.counted _ ⟨_, .choice h1 h2 h3 h4 h5 h6, hx⟩ hb
      | either h1 h2 h3 h4 =>
        intro hb
        obtain ⟨hb, hx⟩ := holds_bodyFormula.1 hb
        exact pick.2 (heads _ _ _ _ _ h1 h2 h3 h4 hb hx)
    exact ⟨fun f hf => (Formula.sat_same f).2 (total f hf),
      fun S hS h => st.least S hS ((sat_iff_closed hS heads total).1 h)⟩
  · intro eq
    have total : ∀ f, FormulaOf P f → f.holds I := fun f hf => (Formula.sat_same f).1 (eq.total f hf)
    have heads : ∀ r es σ body xs, r ∈ P → r.head = .either es → body ∈ instances σ r.body → AggsOf r σ r.parts xs →
        Holds I body → (∀ x ∈ xs, x.holds I I) → SomeHead (headsOf r σ es) I I :=
      fun r es σ body xs h1 h2 h3 h4 hb hx => pick.1 (total _ (.either h1 h2 h3 h4) (holds_bodyFormula.2 ⟨hb, hx⟩))
    refine ⟨(sat_iff_closed self heads total).1 eq.total,
      fun S hS h => eq.least S hS ((sat_iff_closed hS heads total).2 h), ?_, ?_⟩
    · rintro body ⟨xs, hf, hx⟩ hb
      cases hf with
      | constraint h1 h2 h3 h4 => exact Formula.holds_not.1 (total _ (.constraint h1 h2 h3 h4)) (holds_bodyFormula.2 ⟨hb, hx⟩)
      | either h1 h2 h3 h4 =>
        obtain ⟨hn, hx⟩ := List.forall_mem_cons.1 hx
        obtain ⟨a, cond, hh, hc, _⟩ := heads _ _ _ _ _ h1 h2 h3 h4 hb hx
        exact noHead_holds.1 hn ⟨a, cond, hh, hc⟩
    · rintro c ⟨xs, hc, hx⟩ hb
      cases hc with
      | choice h1 h2 h3 h4 h5 h6 =>
        refine Classical.byContradiction fun hn => Formula.holds_not.1 (total _ (.bounds h1 h2 h3 h4 h5 h6)) fun b => ?_
        cases b
        · exact Formula.holds_not.2 fun h => hn (Count.holds_formula.1 h)
        · exact holds_bodyFormula.2 ⟨hb, hx⟩

/-- **They are also the stable models of its formulas by the definition of Ferraris.** -/
theorem Program.stable_iff_ferraris (P : Program) (I : Model) : P.Stable I ↔ Ferraris (FormulaOf P) I :=
  (P.stable_iff_equilibrium I).trans equilibrium_iff_ferraris

end Grounding
