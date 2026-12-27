import Grounding.Textbook

/-!
# Where an aggregate is read

`AGround.Stable` reads an aggregate without `not` in a smaller set than the answer, too. This matters only if it can
depend on the head of its own rule. `StableBy.lower_iff` shows that all others can be read in the answer alone.
-/

namespace Grounding

/-- What is left of a program's rules, if it is read in a set and in an answer. -/
abbrev Reading := Model → Model → Ground

/-- `AGround.Stable`, for any way to read a program. -/
structure StableBy (R : Reading) (I : Model) : Prop where
  closed : Closed (R I I) I I
  least : ∀ S : Model, (∀ a, S a → I a) → Closed (R S I) I S → ∀ a, I a → S a
  allowed : ∀ body, (R I I).forbidden body → ¬ Holds I body
  counted : ∀ c, (R I I).counts c → Holds I c.body → c.within I

theorem AGround.stable_by {G : AGround} {I : Model} : G.Stable I ↔ StableBy G.read I :=
  ⟨fun h => ⟨h.closed, h.least, h.allowed, h.counted⟩, fun h => ⟨h.closed, h.least, h.allowed, h.counted⟩⟩

/-- `R'` has the rules of `R`, and more if it is read in a set that lacks atoms of a lower rank than the rule's head. This
makes no difference, if what `R` reads has no higher rank than the head. -/
theorem StableBy.lower_iff {R R' : Reading} {rank : Value → Nat} {I : Model}
    (more : ∀ S : Model, (∀ a, S a → I a) → ∀ r, (R S I).rules r → (R' S I).rules r)
    (whole : ∀ S : Model, (∀ a, S a → I a) → ∀ r, (R' S I).rules r → (R' I I).rules r)
    (same : ∀ S : Model, (∀ a, S a → I a) → ∀ r, (∀ a, I a → rank a < rank r.head → S a) →
      (R' S I).rules r → (R S I).rules r)
    (reach : ∀ S T : Model, (∀ a, S a → I a) → (∀ a, T a → I a) → ∀ r,
      (∀ a, rank a ≤ rank r.head → (S a ↔ T a)) → (R S I).rules r → (R T I).rules r)
    (ranked : ∀ (S : Model) r, (R S I).rules r → ∀ a, ⟨.pos, a⟩ ∈ r.body → rank a ≤ rank r.head)
    (forbidden : ∀ b, (R I I).forbidden b ↔ (R' I I).forbidden b) (counts : ∀ c, (R I I).counts c ↔ (R' I I).counts c) :
    StableBy R I ↔ StableBy R' I := by
  constructor
  · intro st
    refine ⟨fun r hr => st.closed r (same I (fun _ h => h) r (fun _ h _ => h) hr), fun S hS cl => ?_,
      fun b h => st.allowed b ((forbidden b).2 h), fun c h => st.counted c ((counts c).2 h)⟩
    exact st.least S hS fun r hr => cl r (more S hS r hr)
  · intro st
    refine ⟨fun r hr => st.closed r (more I (fun _ h => h) r hr), fun S hS cl => ?_,
      fun b h => st.allowed b ((forbidden b).1 h), fun c h => st.counted c ((counts c).1 h)⟩
    -- Of the atoms that `S` lacks, put back those that aren't of the least rank.
    have key : ∀ n, ∀ a, I a → rank a < n → S a := by
      intro n
      induction n with
      | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro a ha hn
        refine (st.least (fun b => I b ∧ (rank b ≤ n → S b)) (fun _ h => h.1) ?_ a ha).2 (by omega)
        intro r hr hp hneg hnn hf
        refine ⟨?_, fun hle => ?_⟩
        · exact st.closed r (whole _ (fun _ h => h.1) r hr) (fun p h => (hp p h).1) hneg hnn hf
        · have low := same _ (fun _ h => h.1) r (fun a h hl => ⟨h, fun _ => ih a h (by omega)⟩) hr
          have := reach _ S (fun _ h => h.1) hS r (fun a hl => ⟨fun h => h.2 (by omega), fun h => ⟨hS a h, fun _ => h⟩⟩) low
          exact cl r this (fun p h => (hp p h).2 (by have := ranked _ r low p h; omega)) hneg hnn hf
    exact fun a ha => key (rank a + 1) a ha (by omega)

end Grounding
