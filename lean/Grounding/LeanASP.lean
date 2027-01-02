import Grounding.Formulas

/-!
# The same answers as in LeanASP

LeanASP is another formalization of answer sets in Lean, by other people: https://github.com/pudumagico/LeanASP, described
in arXiv:2612.15324. This file proves that `Semantics.lean` agrees with it.

The first part has LeanASP's definitions, word for word, as of its commit 0a94fa9240f92027de5a1b71a0a95cbcb5145a49, from
its files `Core.lean`, `Formula.lean`, `HT.lean` and `Disjunctive.lean`. Only comments and instances that aren't needed are
left out. They are under the Apache License 2.0, as this project is. None of LeanASP's proofs are used.

LeanASP's programs are finite and have no variables, so:

- `LeanASP.stable_iff` and `LeanASP.stableD_iff` are about those programs, read as programs of ours.
- `LeanASP.equilibrium_iff` says that `Equilibrium` is the same as LeanASP's `IsEquilibrium`, for any finite list of
  formulas. By `Program.stable_iff_equilibrium`, it gives the answers of every program of ours.
-/

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## From `Core.lean` -/

structure Rule (α : Type) where
  head : α
  pos  : List α := []
  neg  : List α := []
deriving DecidableEq, Repr

abbrev Program α := List (Rule α)
abbrev Interp  α := List α

def Interp.equiv (I J : Interp α) : Bool :=
  I.all (· ∈ J) && J.all (· ∈ I)

def Rule.fires (r : Rule α) (I : Interp α) : Prop :=
  (∀ p ∈ r.pos, p ∈ I) ∧ (∀ n ∈ r.neg, n ∉ I)

instance (r : Rule α) (I : Interp α) : Decidable (r.fires I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def step (P : Program α) (I : Interp α) : Interp α :=
  I ++ ((P.filter (fun r => decide (r.fires I))).map (·.head)).filter (fun a => decide (a ∉ I))

def stepIter (P : Program α) : Nat → Interp α
  | 0     => []
  | n + 1 => step P (stepIter P n)

def Program.atoms (P : Program α) : List α :=
  P.flatMap fun r => r.head :: r.pos ++ r.neg

def leastModel (P : Program α) : Interp α :=
  stepIter P (P.atoms.length + 1)

def reduct (P : Program α) (I : Interp α) : Program α :=
  (P.filter (fun r => decide (∀ n ∈ r.neg, n ∉ I))).map (fun r => { r with neg := [] })

def IsStableModel (P : Program α) (I : Interp α) : Prop :=
  Interp.equiv I (leastModel (reduct P I)) = true

/-! ## From `Formula.lean` -/

inductive Formula (α : Type) where
  | atom : α → Formula α
  | fls  : Formula α
  | neg  : Formula α → Formula α
  | conj : Formula α → Formula α → Formula α
  | disj : Formula α → Formula α → Formula α
  | imp  : Formula α → Formula α → Formula α
  | iff  : Formula α → Formula α → Formula α
deriving Repr, DecidableEq

namespace Formula

def eval (I : Interp α) : Formula α → Bool
  | atom a   => decide (a ∈ I)
  | fls      => false
  | neg φ    => !eval I φ
  | conj φ ψ => eval I φ && eval I ψ
  | disj φ ψ => eval I φ || eval I ψ
  | imp φ ψ  => !eval I φ || eval I ψ
  | iff φ ψ  => eval I φ == eval I ψ

end Formula

/-! ## From `HT.lean` -/

def htEval (H T : Interp α) : Formula α → Bool
  | .atom a   => decide (a ∈ H)
  | .fls      => false
  | .neg φ    => !φ.eval T
  | .conj φ ψ => htEval H T φ && htEval H T ψ
  | .disj φ ψ => htEval H T φ || htEval H T ψ
  | .imp φ ψ  => (!htEval H T φ || htEval H T ψ) && (!φ.eval T || ψ.eval T)
  | .iff φ ψ  => (htEval H T φ == htEval H T ψ) && (φ.eval T == ψ.eval T)

def HTModels (H T : Interp α) (Γ : List (Formula α)) : Prop :=
  ∀ φ ∈ Γ, htEval H T φ = true

def IsEquilibrium (Γ : List (Formula α)) (T : Interp α) : Prop :=
  HTModels T T Γ ∧ ∀ H : Interp α, (∀ x ∈ H, x ∈ T) → HTModels H T Γ → ∀ x ∈ T, x ∈ H

/-! ## From `Disjunctive.lean` -/

structure DRule (α : Type) where
  heads : List α
  pos   : List α := []
  neg   : List α := []
deriving DecidableEq, Repr

abbrev DProgram α := List (DRule α)

def DRule.fires (r : DRule α) (I : Interp α) : Prop :=
  (∀ p ∈ r.pos, p ∈ I) ∧ (∀ n ∈ r.neg, n ∉ I)

def DModels (P : DProgram α) (I : Interp α) : Prop :=
  ∀ r ∈ P, r.fires I → ∃ h ∈ r.heads, h ∈ I

def dreduct (P : DProgram α) (I : Interp α) : DProgram α :=
  (P.filter (fun r => decide (∀ n ∈ r.neg, n ∉ I))).map (fun r => { r with neg := [] })

def IsMinimalModel (P : DProgram α) (I : Interp α) : Prop :=
  DModels P I ∧ ∀ J : Interp α, (∀ x ∈ J, x ∈ I) → DModels P J → ∀ x ∈ I, x ∈ J

def IsStableModelD (P : DProgram α) (I : Interp α) : Prop :=
  IsMinimalModel (dreduct P I) I

/-! End of LeanASP's definitions.

## Formulas -/

open Grounding (Value Model Equilibrium)

/-- A formula of LeanASP as one of ours. -/
def Formula.ours : Formula Value → Grounding.Formula
  | .atom a => .atom a
  | .fls => .no
  | .neg φ => .not φ.ours
  | .conj φ ψ => .both φ.ours ψ.ours
  | .disj φ ψ => .either φ.ours ψ.ours
  | .imp φ ψ => .imp φ.ours ψ.ours
  | .iff φ ψ => .both (.imp φ.ours ψ.ours) (.imp ψ.ours φ.ours)

theorem eval_iff (I : List Value) (φ : Formula Value) : φ.eval I = true ↔ φ.ours.holds (· ∈ I) := by
  induction φ with
  | atom a => simp [Formula.eval, Formula.ours, Grounding.Formula.holds]
  | fls => simp [Formula.eval, Formula.ours, Grounding.Formula.holds_no]
  | neg φ h => simp [Formula.eval, Formula.ours, Grounding.Formula.holds_not, ← h]
  | conj φ ψ h h' =>
    rw [Formula.ours, ← Grounding.Formula.sat_same, Grounding.Formula.sat_both, Grounding.Formula.sat_same,
      Grounding.Formula.sat_same, ← h, ← h']
    simp [Formula.eval]
  | disj φ ψ h h' =>
    rw [Formula.ours, ← Grounding.Formula.sat_same, Grounding.Formula.sat_either, Grounding.Formula.sat_same,
      Grounding.Formula.sat_same, ← h, ← h']
    simp [Formula.eval]
  | imp φ ψ h h' =>
    simp only [Formula.ours, Grounding.Formula.holds, ← h, ← h', Formula.eval]
    cases φ.eval I <;> simp
  | iff φ ψ h h' =>
    rw [Formula.ours, ← Grounding.Formula.sat_same, Grounding.Formula.sat_both, Grounding.Formula.sat_same,
      Grounding.Formula.sat_same]
    simp only [Grounding.Formula.holds, ← h, ← h', Formula.eval]
    cases φ.eval I <;> cases ψ.eval I <;> simp

theorem htEval_iff {H T : List Value} (hH : ∀ a ∈ H, a ∈ T) (φ : Formula Value) :
    htEval H T φ = true ↔ φ.ours.sat (· ∈ H) (· ∈ T) := by
  induction φ with
  | atom a => simp [htEval, Formula.ours, Grounding.Formula.sat]
  | fls => simpa [htEval, Formula.ours] using fun h => Grounding.Formula.holds_no (Grounding.Formula.holds_of_sat hH h)
  | neg φ _ => rw [Formula.ours, Grounding.Formula.sat_not hH, ← eval_iff]; simp [htEval]
  | conj φ ψ h h' => rw [Formula.ours, Grounding.Formula.sat_both, ← h, ← h']; simp [htEval]
  | disj φ ψ h h' => rw [Formula.ours, Grounding.Formula.sat_either, ← h, ← h']; simp [htEval]
  | imp φ ψ h h' =>
    simp only [Formula.ours, Grounding.Formula.sat, ← h, ← h', ← eval_iff, htEval]
    cases htEval H T φ <;> cases φ.eval T <;> simp
  | iff φ ψ h h' =>
    rw [Formula.ours, Grounding.Formula.sat_both]
    simp only [Grounding.Formula.sat, ← h, ← h', ← eval_iff, htEval]
    cases htEval H T φ <;> cases htEval H T ψ <;> cases φ.eval T <;> cases ψ.eval T <;> simp

/-- A smaller set than a list's is that of a list. -/
theorem listed {A : List Value} {S : Model} (h : ∀ a, S a → a ∈ A) : ∃ H : List Value, (· ∈ H) = S := by
  classical
  refine ⟨A.filter fun a => decide (S a), ?_⟩
  funext a
  simpa using h a

/-- **Both definitions of an equilibrium model agree.** -/
theorem equilibrium_iff (Γ : List (Formula Value)) (A : List Value) :
    IsEquilibrium Γ A ↔ Equilibrium (fun f => ∃ φ ∈ Γ, φ.ours = f) (· ∈ A) := by
  have e : ∀ H : List Value, (∀ a ∈ H, a ∈ A) →
      (HTModels H A Γ ↔ ∀ f, (∃ φ ∈ Γ, φ.ours = f) → f.sat (· ∈ H) (· ∈ A)) := by
    intro H hH
    constructor
    · rintro h _ ⟨φ, hφ, rfl⟩
      exact (htEval_iff hH φ).1 (h φ hφ)
    · exact fun h φ hφ => (htEval_iff hH φ).2 (h _ ⟨φ, hφ, rfl⟩)
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨(e A fun _ h => h).1 h, fun S hS hs => ?_⟩
    obtain ⟨H, rfl⟩ := listed hS
    exact h' H hS ((e H hS).2 hs)
  · rintro ⟨h, h'⟩
    exact ⟨(e A fun _ h => h).2 h, fun H hH hs => h' _ hH ((e H hH).1 hs)⟩

/-! ## Programs -/

def body (pos neg : List Value) : List Grounding.Lit :=
  pos.map (fun a => .atom .pos (.val a)) ++ neg.map fun a => .atom .neg (.val a)

/-- A rule of LeanASP as one of ours. -/
def Rule.ours (r : Rule Value) : Grounding.Rule := ⟨.atom (.val r.head), body r.pos r.neg, [], []⟩

def DRule.ours (r : DRule Value) : Grounding.Rule := ⟨.either (r.heads.map fun a => ⟨.val a, []⟩), body r.pos r.neg, [], []⟩

def ground (pos neg : List Value) : List Grounding.GLit := pos.map (⟨.pos, ·⟩) ++ neg.map (⟨.neg, ·⟩)

open Grounding in
theorem mem_instances {σ : String → Value} {pos neg : List Value} {b : List GLit} :
    b ∈ instances σ (body pos neg) ↔ b = ground pos neg := by
  have neg' : ∀ b, b ∈ instances σ (neg.map fun a => .atom .neg (.val a)) ↔ b = neg.map (⟨.neg, ·⟩) := by
    induction neg with
    | nil => simp [instances]
    | cons a as ih => intro b; simp [instances, Lit.instances, Term.vals, ih, eq_comm]
  induction pos generalizing b with
  | nil => exact neg' b
  | cons a as ih =>
    have : body (a :: as) neg = .atom .pos (.val a) :: body as neg := rfl
    rw [this]
    have e : ∀ b, b ∈ instances σ (body as neg) ↔ b = ground as neg := fun b => ih
    simp [instances, Lit.instances, Term.vals, e, eq_comm, ground]

open Grounding in
theorem holdsAt_ground {S I : Model} {pos neg : List Value} :
    HoldsAt S I (ground pos neg) ↔ (∀ p ∈ pos, S p) ∧ ∀ n ∈ neg, ¬ I n := by
  simp only [HoldsAt, ground, List.mem_append, List.mem_map, or_imp, forall_and]
  exact and_congr ⟨fun h p hp => h _ ⟨p, hp, rfl⟩, by rintro h _ ⟨p, hp, rfl⟩; exact h p hp⟩
    ⟨fun h p hp => h _ ⟨p, hp, rfl⟩, by rintro h _ ⟨p, hp, rfl⟩; exact h p hp⟩

/-- What the formulas of these rules say. -/
def Says (rs : List (List Value × List Value × List Value)) (S I : Model) : Prop :=
  ∀ r ∈ rs, ((∀ p ∈ r.2.1, S p) → (∀ n ∈ r.2.2, ¬ I n) → ∃ h ∈ r.1, S h) ∧
    ((∀ p ∈ r.2.1, I p) → (∀ n ∈ r.2.2, ¬ I n) → ∃ h ∈ r.1, I h)

def DRule.parts (r : DRule Value) : List Value × List Value × List Value := (r.heads, r.pos, r.neg)
def Rule.parts (r : Rule Value) : List Value × List Value × List Value := ([r.head], r.pos, r.neg)

open Grounding in
theorem sat_imp {S I : Model} (hS : ∀ a, S a → I a) {pos neg : List Value} {f : Grounding.Formula} {X : Model → Prop}
    (hf : f.sat S I ↔ X S) (hf' : f.holds I ↔ X I) :
    (Grounding.Formula.imp (bodyFormula (ground pos neg) []) f).sat S I ↔
      ((∀ p ∈ pos, S p) → (∀ n ∈ neg, ¬ I n) → X S) ∧ ((∀ p ∈ pos, I p) → (∀ n ∈ neg, ¬ I n) → X I) := by
  rw [Grounding.Formula.sat, sat_bodyFormula hS, holds_bodyFormula, ← holdsAt_same, holdsAt_ground, holdsAt_ground, hf, hf']
  simp only [List.not_mem_nil, false_implies, implies_true, and_true, and_imp]

open Grounding in
theorem headsOf_ours {r : DRule Value} {σ : String → Value} {a : Value} {cond : List GLit} :
    headsOf r.ours σ (r.heads.map fun a => ⟨.val a, []⟩) a cond ↔ a ∈ r.heads ∧ cond = [] := by
  constructor
  · rintro ⟨e, he, τ, _, ha, hc⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    simp only [Term.vals, List.mem_singleton] at ha
    simp only [instances, List.mem_singleton] at hc
    exact ⟨ha ▸ hb, hc⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, σ, fun _ _ => rfl, by simp [Term.vals], by simp [instances]⟩

open Grounding in
theorem sat_heads {S I : Model} (hS : ∀ a, S a → I a) {r : DRule Value} {σ : String → Value} :
    (Grounding.Formula.any fun h : {h : Value × List GLit // headsOf r.ours σ (r.heads.map fun a => ⟨.val a, []⟩) h.1 h.2} =>
      .both (conj (h.1.2.map GLit.inAnswer)) (.atom h.1.1)).sat S I ↔ ∃ h ∈ r.heads, S h := by
  constructor
  · rintro ⟨⟨⟨a, cond⟩, h⟩, hs⟩
    exact ⟨a, (headsOf_ours.1 h).1, (Grounding.Formula.sat_both.1 hs).2⟩
  · rintro ⟨a, ha, hs⟩
    refine ⟨⟨(a, []), headsOf_ours.2 ⟨ha, rfl⟩⟩, Grounding.Formula.sat_both.2 ⟨(sat_conj hS _).2 ?_, hs⟩⟩
    simp [HoldsAt]

open Grounding in
theorem aggs_nil {r : Grounding.Rule} {σ : String → Value} {xs : List GAgg} (h1 : r.aggs = []) (h2 : r.conds = []) :
    AggsOf r σ r.parts xs ↔ xs = [] := by
  have : r.parts = [] := by simp [Grounding.Rule.parts, h1, h2]
  rw [this]
  cases xs <;> simp [AggsOf]

open Grounding in
theorem sat_programD {S I : Model} (hS : ∀ a, S a → I a) (P : DProgram Value) :
    (∀ f, FormulaOf (P.map DRule.ours) f → f.sat S I) ↔ Says (P.map DRule.parts) S I := by
  have same : ∀ a, I a → I a := fun _ h => h
  have rule : ∀ (r : DRule Value) (σ : String → Value), _ ↔ _ := fun r σ => sat_imp hS (pos := r.pos) (neg := r.neg)
    (X := fun S => ∃ h ∈ r.heads, S h) (sat_heads hS (r := r) (σ := σ)) ((Grounding.Formula.sat_same _).symm.trans (sat_heads same))
  constructor
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact (rule r fun _ => .inf).1 (h _ (.either (List.mem_map_of_mem hr) rfl (mem_instances.2 rfl) ((aggs_nil rfl rfl).2 rfl)))
  · intro h f hf
    cases hf with
    | either h1 h2 h3 h4 =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
      cases h2
      rw [mem_instances.1 h3, (aggs_nil rfl rfl).1 h4]
      exact (rule r _).2 (h _ (List.mem_map_of_mem hr))
    | atom h1 h2 | constraint h1 h2 | choice h1 h2 | bounds h1 h2 =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
      cases h2

open Grounding in
theorem sat_program {S I : Model} (hS : ∀ a, S a → I a) (P : Program Value) :
    (∀ f, FormulaOf (P.map Rule.ours) f → f.sat S I) ↔ Says (P.map Rule.parts) S I := by
  have rule : ∀ (r : Rule Value), _ ↔ _ := fun r => sat_imp hS (pos := r.pos) (neg := r.neg) (f := .atom r.head)
    (X := fun S => ∃ h ∈ [r.head], S h) (by simp [Grounding.Formula.sat]) (by simp [Grounding.Formula.holds])
  constructor
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact (rule r).1 (h _ (.atom (σ := fun _ => .inf) (List.mem_map_of_mem hr) rfl (by simp [Term.vals]) (mem_instances.2 rfl)
      ((aggs_nil rfl rfl).2 rfl)))
  · intro h f hf
    cases hf with
    | atom h1 h2 h3 h4 h5 =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
      cases h2
      simp only [Term.vals, List.mem_singleton] at h3
      rw [mem_instances.1 h4, (aggs_nil rfl rfl).1 h5, h3]
      exact (rule r).2 (h _ (List.mem_map_of_mem hr))
    | either h1 h2 | constraint h1 h2 | choice h1 h2 | bounds h1 h2 =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
      cases h2

/-- The least set that has a head of each rule whose body it has, with `not` read in `I`. -/
structure Least (rs : List (List Value × List Value × List Value)) (A : List Value) : Prop where
  closed : ∀ r ∈ rs, (∀ n ∈ r.2.2, n ∉ A) → (∀ p ∈ r.2.1, p ∈ A) → ∃ h ∈ r.1, h ∈ A
  least : ∀ J : List Value, (∀ a ∈ J, a ∈ A) →
    (∀ r ∈ rs, (∀ n ∈ r.2.2, n ∉ A) → (∀ p ∈ r.2.1, p ∈ J) → ∃ h ∈ r.1, h ∈ J) → ∀ a ∈ A, a ∈ J

theorem equilibrium_least {Γ : Grounding.Formula → Prop} {rs : List (List Value × List Value × List Value)} {A : List Value}
    (e : ∀ S : Model, (∀ a, S a → a ∈ A) → ((∀ f, Γ f → f.sat S (· ∈ A)) ↔ Says rs S (· ∈ A))) :
    Equilibrium Γ (· ∈ A) ↔ Least rs A := by
  constructor
  · rintro ⟨h, h'⟩
    have closed := (e _ fun _ h => h).1 h
    refine ⟨fun r hr hn hp => (closed r hr).1 hp hn, fun J hJ hc => h' (· ∈ J) hJ ((e _ hJ).2 fun r hr => ?_)⟩
    exact ⟨fun hp hn => hc r hr hn hp, (closed r hr).2⟩
  · rintro ⟨h, h'⟩
    refine ⟨(e _ fun _ h => h).2 fun r hr => ⟨fun hp hn => h r hr hn hp, fun hp hn => h r hr hn hp⟩, fun S hS hs => ?_⟩
    obtain ⟨J, rfl⟩ := listed hS
    exact h' J hS fun r hr hn hp => ((e _ hS).1 hs r hr).1 hp hn

theorem dmodels_dreduct {P : DProgram Value} {A J : List Value} : DModels (dreduct P A) J ↔
    ∀ r ∈ P.map DRule.parts, (∀ n ∈ r.2.2, n ∉ A) → (∀ p ∈ r.2.1, p ∈ J) → ∃ h ∈ r.1, h ∈ J := by
  simp only [DModels, dreduct, DRule.fires, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro h _ ⟨r, hr, rfl⟩ hn hp
    exact h { r with neg := [] } ⟨r, ⟨hr, hn⟩, rfl⟩ ⟨hp, fun _ h => nomatch h⟩
  · rintro h _ ⟨r, ⟨hr, hn⟩, rfl⟩ hf
    exact h _ ⟨r, hr, rfl⟩ hn hf.1

/-- **On disjunctive programs without variables, our answers are LeanASP's.** -/
theorem stableD_iff (P : DProgram Value) (A : List Value) :
    IsStableModelD P A ↔ Grounding.Program.Stable (P.map DRule.ours) (· ∈ A) := by
  rw [Grounding.Program.stable_iff_equilibrium, equilibrium_least fun S hS => sat_programD hS P]
  exact ⟨fun ⟨h, h'⟩ => ⟨dmodels_dreduct.1 h, fun J hJ hc => h' J hJ (dmodels_dreduct.2 hc)⟩,
    fun ⟨h, h'⟩ => ⟨dmodels_dreduct.2 h, fun J hJ hc => h' J hJ (dmodels_dreduct.1 hc)⟩⟩

/-! ### The least model -/

theorem mem_step {P : Program α} {I : Interp α} {a : α} : a ∈ step P I ↔ a ∈ I ∨ ∃ r ∈ P, r.fires I ∧ r.head = a := by
  simp only [step, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨r, ⟨hr, hf⟩, e⟩, _⟩)
    · exact .inl h
    · exact .inr ⟨r, hr, hf, e⟩
  · rintro (h | ⟨r, hr, hf, e⟩)
    · exact .inl h
    · by_cases ha : a ∈ I
      · exact .inl ha
      · exact .inr ⟨⟨r, ⟨hr, hf⟩, e⟩, ha⟩

/-- Each round derives another atom, or there is nothing left to derive. -/
theorem step_progress (P : Program α) (n : Nat) :
    n + (P.atoms.filter fun a => decide (a ∉ stepIter P n)).length ≤ P.atoms.length ∨
      ∀ a ∈ step P (stepIter P n), a ∈ stepIter P n := by
  induction n with
  | zero => exact .inl (by simpa using List.length_filter_le _ _)
  | succ n ih =>
    by_cases fixed : ∀ a ∈ step P (stepIter P n), a ∈ stepIter P n
    · refine .inr fun a ha => ?_
      have back : ∀ a, a ∈ stepIter P (n + 1) ↔ a ∈ stepIter P n := fun a => ⟨fixed a, fun h => mem_step.2 (.inl h)⟩
      rcases mem_step.1 ha with h | ⟨r, hr, hf, e⟩
      · exact h
      · exact mem_step.2 (.inr ⟨r, hr, ⟨fun p hp => (back p).1 (hf.1 p hp), fun m hm h => hf.2 m hm ((back m).2 h)⟩, e⟩)
    · refine .inl ?_
      have le := ih.resolve_right fixed
      simp only [Classical.not_forall] at fixed
      obtain ⟨a, ha, hn⟩ := fixed
      have inP : a ∈ P.atoms := by
        rcases mem_step.1 ha with h | ⟨r, hr, _, e⟩
        · exact absurd h hn
        · exact List.mem_flatMap.2 ⟨r, hr, by simp [e]⟩
      have less : (P.atoms.filter fun a => decide (a ∉ stepIter P (n + 1))).length <
          (P.atoms.filter fun a => decide (a ∉ stepIter P n)).length := by
        have sub : P.atoms.filter (fun a => decide (a ∉ stepIter P (n + 1))) =
            (P.atoms.filter fun a => decide (a ∉ stepIter P n)).filter fun a => decide (a ∉ stepIter P (n + 1)) := by
          rw [List.filter_filter]
          refine List.filter_congr fun b _ => ?_
          by_cases hb : b ∈ stepIter P n
          · have : b ∈ stepIter P (n + 1) := mem_step.2 (.inl hb)
            simp [hb, this]
          · simp [hb]
        rw [sub]
        exact List.length_filter_lt_length_iff_exists.2 ⟨a, by simp [inP, hn], by have : a ∈ stepIter P (n + 1) := ha; simp [this]⟩
      omega

theorem leastModel_closed (P : Program α) : ∀ a ∈ step P (leastModel P), a ∈ leastModel P :=
  (step_progress P (P.atoms.length + 1)).resolve_left (by omega)

theorem leastModel_least {P : Program α} {J : Interp α}
    (h : ∀ r ∈ P, (∀ p ∈ r.pos, p ∈ J) → r.head ∈ J) : ∀ a ∈ leastModel P, a ∈ J := by
  have : ∀ n, ∀ a ∈ stepIter P n, a ∈ J := by
    intro n
    induction n with
    | zero => simp [stepIter]
    | succ n ih =>
      intro a ha
      rcases mem_step.1 ha with h' | ⟨r, hr, hf, rfl⟩
      · exact ih a h'
      · exact h r hr fun p hp => ih p (hf.1 p hp)
  exact this _

/-- **On normal programs without variables, our answers are LeanASP's.** -/
theorem stable_iff (P : Program Value) (A : List Value) :
    IsStableModel P A ↔ Grounding.Program.Stable (P.map Rule.ours) (· ∈ A) := by
  rw [Grounding.Program.stable_iff_equilibrium, equilibrium_least fun S hS => sat_program hS P]
  have mem : ∀ r, r ∈ reduct P A ↔ ∃ s ∈ P, (∀ n ∈ s.neg, n ∉ A) ∧ { s with neg := [] } = r := by
    simp [reduct, and_assoc]
  have positive : ∀ r ∈ reduct P A, r.neg = [] := by
    intro r hr
    obtain ⟨s, _, _, rfl⟩ := (mem r).1 hr
    rfl
  have models : ∀ J : List Value, (∀ r ∈ reduct P A, (∀ p ∈ r.pos, p ∈ J) → r.head ∈ J) ↔
      ∀ r ∈ P.map Rule.parts, (∀ n ∈ r.2.2, n ∉ A) → (∀ p ∈ r.2.1, p ∈ J) → ∃ h ∈ r.1, h ∈ J := by
    intro J
    constructor
    · intro h x hx hn hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact ⟨r.head, by simp [Rule.parts], h { r with neg := [] } ((mem _).2 ⟨r, hr, hn, rfl⟩) hp⟩
    · intro h x hx hp
      obtain ⟨r, hr, hn, rfl⟩ := (mem x).1 hx
      simpa [Rule.parts] using h _ (List.mem_map_of_mem hr) hn hp
  have own : ∀ r ∈ reduct P A, (∀ p ∈ r.pos, p ∈ leastModel (reduct P A)) → r.head ∈ leastModel (reduct P A) :=
    fun r hr hp => leastModel_closed _ _ (mem_step.2 (.inr ⟨r, hr, ⟨hp, by simp [positive r hr]⟩, rfl⟩))
  have equal : IsStableModel P A ↔ ∀ a, a ∈ A ↔ a ∈ leastModel (reduct P A) := by
    simp only [IsStableModel, Interp.equiv, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  rw [equal]
  constructor
  · intro h
    refine ⟨(models A).1 fun r hr hp => (h _).2 (own r hr fun p hp' => (h p).1 (hp p hp')), fun J _ hc a ha => ?_⟩
    exact leastModel_least ((models J).2 hc) a ((h a).1 ha)
  · rintro ⟨h, h'⟩ a
    have sub := leastModel_least ((models A).2 h)
    exact ⟨h' _ sub ((models _).1 own) a, sub a⟩

end LeanASP
