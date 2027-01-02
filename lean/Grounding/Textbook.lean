import Grounding.Semantics

/-!
# Two ways to say what an answer is

`AGround.Stable` says that an answer is closed under the rules, and that no smaller set is. The checker works with
`Ground.Stable` instead: an answer has the atoms that the rules derive. This shows that the two are the same if no
aggregate depends on the head of its own rule. Then it doesn't matter either that aggregates are read in the answer.
`Formulas.lean` compares with the definitions in papers, for all programs.
-/

namespace Grounding

theorem derived_iff_least (G : Ground) (I : Model) :
    (∀ a, I a ↔ Derived G I a) ↔ Closed G I I ∧ ∀ S, Closed G I S → ∀ a, I a → S a := by
  have least : ∀ S, Closed G I S → ∀ a, Derived G I a → S a := by
    intro S hS a h
    induction h with
    | rule r hr _ hn hnn hf ih => exact hS r hr ih hn hnn hf
  have closed : Closed G I (Derived G I) := fun r hr hp hn hnn hf => .rule r hr hp hn hnn hf
  constructor
  · intro h
    refine ⟨fun r hr hp hn hnn hf => (h _).2 (closed r hr (fun a ha => (h a).1 (hp a ha)) hn hnn hf), ?_⟩
    exact fun S hS a ha => least S hS a ((h a).1 ha)
  · rintro ⟨hc, hl⟩ a
    exact ⟨hl _ closed a, least I hc a⟩

/-- No atom depends on one of a higher rank, and none depends through an aggregate on one of its own. -/
def AGround.Ranked (G : AGround) (rank : Value → Nat) : Prop :=
  ∀ r xs, G.rules r xs → (∀ a, ⟨.pos, a⟩ ∈ r.body → rank a ≤ rank r.head) ∧
    ∀ x ∈ xs, ∀ t cond, x.elements t cond → ∀ a, ⟨.pos, a⟩ ∈ cond → rank a < rank r.head

theorem GAgg.met_congr {x : GAgg} {S T I : Model}
    (h : ∀ t cond, x.elements t cond → ∀ a, ⟨.pos, a⟩ ∈ cond → (S a ↔ T a)) : x.met S I ↔ x.met T I := by
  have : (fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt S I) =
      fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt T I := by
    funext t
    refine propext (exists_congr fun cond => and_congr_right fun hc => forall_congr' fun l => forall_congr' fun hl => ?_)
    obtain ⟨s, a⟩ := l
    cases s
    · exact h t cond hc a hl
    · exact Iff.rfl
    · exact Iff.rfl
  simp only [GAgg.met, this]

theorem GAgg.holds_whole {x : GAgg} {S I : Model} (h : x.holds S I) : x.holds I I := by
  simp only [GAgg.holds] at h ⊢
  split at h
  · exact ⟨h.2, h.2⟩
  · exact h
  · exact h

theorem AGround.stable_iff {G : AGround} {rank : Value → Nat} (rk : G.Ranked rank) (I : Model) :
    G.Stable I ↔ (G.read I I).Stable I := by
  constructor
  · intro st
    refine ⟨(derived_iff_least _ I).2 ⟨st.closed, fun S hS => ?_⟩, st.allowed, st.counted⟩
    -- Of the atoms that `S` lacks, take those of the least rank out of `I`.
    have key : ∀ n, ∀ a, I a → rank a < n → S a := by
      intro n
      induction n with
      | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro a ha hn
        have := st.least (fun b => I b ∧ (rank b = n → S b)) (fun _ h => h.1) ?_ a ha
        · by_cases e : rank a = n
          · exact this.2 e
          · exact ih a ha (by omega)
        · rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
          have hr' : (G.read I I).rules r := ⟨xs, hr, fun x h => GAgg.holds_whole (hx x h)⟩
          refine ⟨st.closed r hr' (fun p h => (hp p h).1) hn hnn hf, fun e => ?_⟩
          refine hS r hr' (fun p h => ?_) hn hnn hf
          have := (rk r xs hr).1 p h
          by_cases e' : rank p = n
          · exact (hp p h).2 e'
          · exact ih p (hp p h).1 (by omega)
    exact fun a ha => key (rank a + 1) a ha (by omega)
  · intro st
    obtain ⟨closed, _⟩ := (derived_iff_least _ I).1 st.exact
    refine ⟨closed, fun S hS cl => ?_, st.allowed, st.counted⟩
    have key : ∀ n, ∀ a, I a → rank a < n → S a := by
      intro n
      induction n with
      | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro a ha hn
        have hd := (st.exact a).1 ha
        clear ha
        induction hd with
        | rule r hr _ hneg hnn hf ihp =>
          obtain ⟨xs, hr, hx⟩ := hr
          have rk := rk r xs hr
          refine cl r ⟨xs, hr, fun x h => ?_⟩ (fun p h => ihp p h (by have := rk.1 p h; omega)) hneg hnn hf
          have hh := hx x h
          have e : x.met S I ↔ x.met I I := GAgg.met_congr fun t cond hc p hp =>
            ⟨hS p, fun hi => ih p hi (by have := rk.2 x h t cond hc p hp; omega)⟩
          simp only [GAgg.holds] at hh ⊢
          split at hh
          · exact ⟨e.2 hh.2, hh.2⟩
          · exact hh
          · exact hh
    exact fun a ha => key (rank a + 1) a ha (by omega)

/-- Without aggregates, no rank is needed. -/
theorem AGround.stable_iff_plain {G : AGround} (h : ∀ r xs, G.rules r xs → xs = []) (I : Model) :
    G.Stable I ↔ (G.read I I).Stable I := by
  have same : ∀ S, Closed (G.read S I) I S ↔ Closed (G.read I I) I S := by
    intro S
    refine forall_congr' fun r => imp_congr_left ⟨?_, ?_⟩ <;> rintro ⟨xs, hr, _⟩ <;> refine ⟨xs, hr, ?_⟩ <;>
      simp [h r xs hr]
  constructor
  · intro st
    refine ⟨(derived_iff_least _ I).2 ⟨st.closed, fun S hS a ha => ?_⟩, st.allowed, st.counted⟩
    refine (st.least (fun b => I b ∧ S b) (fun _ h => h.1) ((same _).2 ?_) a ha).2
    exact fun r hr hp hn hnn hf =>
      ⟨st.closed r hr (fun p h => (hp p h).1) hn hnn hf, hS r hr (fun p h => (hp p h).2) hn hnn hf⟩
  · intro st
    obtain ⟨closed, least⟩ := (derived_iff_least _ I).1 st.exact
    exact ⟨closed, fun S _ cl => least S ((same S).1 cl), st.allowed, st.counted⟩

/-! ## Disjunctions -/

/-- Some head whose condition holds is in `S`. -/
def SomeHead (heads : Value → List GLit → Prop) (S I : Model) : Prop := ∃ a cond, heads a cond ∧ Holds I cond ∧ S a

theorem holdsAt_inAnswer {S I : Model} {cond : List GLit} :
    (∀ l ∈ cond.map GLit.inAnswer, l.holdsAt S I) ↔ Holds I cond := by
  simp only [Holds, List.forall_mem_map]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  obtain ⟨_ | _ | _, a⟩ := l <;> exact Iff.rfl

theorem othersGive_met {heads : Value → List GLit → Prop} {a : Value} {S I : Model} :
    (othersGive heads a).met S I ↔ ((∃ b cond, heads b cond ∧ b ≠ a ∧ Holds I cond ∧ S b) → S a) := by
  have tuples : ∀ t, (∃ c, (othersGive heads a).elements t c ∧ ∀ l ∈ c, l.holdsAt S I) ↔
      (t = .fn "" [.num 0] ∧ S a) ∨ (t = .fn "" [.num 1] ∧ ∃ b cond, heads b cond ∧ b ≠ a ∧ Holds I cond ∧ S b) := by
    intro t
    constructor
    · rintro ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, b, cond, hb, hne, rfl⟩, h⟩
      · exact .inl ⟨rfl, h ⟨.pos, a⟩ List.mem_cons_self⟩
      · rw [List.forall_mem_cons] at h
        exact .inr ⟨rfl, b, cond, hb, hne, holdsAt_inAnswer.1 h.2, h.1⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, b, cond, hb, hne, hc, h⟩)
      · exact ⟨_, .inl ⟨rfl, rfl⟩, by simpa [GLit.holdsAt] using h⟩
      · exact ⟨_, .inr ⟨rfl, b, cond, hb, hne, rfl⟩, List.forall_mem_cons.2 ⟨h, holdsAt_inAnswer.2 hc⟩⟩
  simp only [GAgg.met, tuples]
  simp only [othersGive, Fold.Gives, Extreme, List.forall_mem_singleton]
  constructor
  · rintro ⟨v, ⟨hv, hall⟩, hne⟩ hb
    refine Classical.byContradiction fun ha => ?_
    rcases hv with rfl | ⟨t, ⟨_, h⟩ | ⟨rfl, _⟩, hf⟩
    · have := hall _ (.num 1) (.inr ⟨rfl, hb⟩) rfl
      simp [Rel.holds, Value.cmp, Value.kind] at this
      try exact absurd this (by decide)
    · exact ha h
    · cases hf
      simp [Rel.holds] at hne
  · intro h
    by_cases ha : S a
    · refine ⟨.num 0, ⟨.inr ⟨_, .inl ⟨rfl, ha⟩, rfl⟩, ?_⟩, by simp [Rel.holds]⟩
      rintro t w (⟨rfl, _⟩ | ⟨rfl, _⟩) hw <;> cases hw <;> simp [Rel.holds, Value.cmp] <;> decide
    · refine ⟨.sup, ⟨.inl rfl, ?_⟩, by simp [Rel.holds]⟩
      rintro t w (⟨_, h'⟩ | ⟨_, h'⟩) _
      · exact absurd h' ha
      · exact absurd (h h') ha

/-- The rules for the heads of a disjunction say together that some head is in `S`, if one is in the answer `I`. -/
theorem someHead_iff {heads : Value → List GLit → Prop} {S I : Model} (whole : SomeHead heads I I) :
    (∀ a cond, heads a cond → Holds I cond → (othersGive heads a).holds S I → S a) ↔ SomeHead heads S I := by
  have reads : ∀ a, (othersGive heads a).holds S I = ((othersGive heads a).met S I ∧ (othersGive heads a).met I I) :=
    fun _ => rfl
  simp only [reads]
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨a, cond, hh, hc, hi⟩ := whole
    refine hn ⟨a, cond, hh, hc, h a cond hh hc ⟨othersGive_met.2 ?_, othersGive_met.2 fun _ => hi⟩⟩
    rintro ⟨b, cond', hb, _, hc', hs⟩
    exact absurd ⟨b, cond', hb, hc', hs⟩ hn
  · rintro ⟨c, cond, hc, hh, hs⟩ a _ _ _ ⟨h, _⟩
    by_cases e : c = a
    · exact e ▸ hs
    · exact othersGive_met.1 h ⟨c, cond, hc, e, hh, hs⟩

/-- In the answer itself, they say so if some head's condition holds. A constraint is there for when none does. -/
theorem someHead_self {heads : Value → List GLit → Prop} {I : Model} (some_cond : ∃ a cond, heads a cond ∧ Holds I cond) :
    (∀ a cond, heads a cond → Holds I cond → (othersGive heads a).holds I I → I a) ↔ SomeHead heads I I := by
  refine ⟨fun h => Classical.byContradiction fun hn => ?_, fun h => (someHead_iff h).2 h⟩
  obtain ⟨a, cond, hh, hc⟩ := some_cond
  have met : (othersGive heads a).met I I :=
    othersGive_met.2 fun ⟨b, cond', hb, _, hc', hs⟩ => absurd ⟨b, cond', hb, hc', hs⟩ hn
  exact hn ⟨a, cond, hh, hc, h a cond hh hc ⟨met, met⟩⟩

theorem noHead_holds {heads : Value → List GLit → Prop} {S I : Model} :
    (noHead heads).holds S I ↔ ¬ ∃ a cond, heads a cond ∧ Holds I cond := by
  have reads : (noHead heads).holds S I = ¬ (noHead heads).met I I := rfl
  rw [reads]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨v, ⟨hv, _⟩, hg⟩
    rcases hv with rfl | ⟨t, ⟨c, ⟨_, a, ha⟩, h⟩, _⟩
    · have := hg _ List.mem_cons_self
      simp [Rel.holds] at this
    · exact ⟨a, c, ha, fun l hl => by have := h l hl; obtain ⟨_ | _ | _, b⟩ := l <;> exact this⟩
  · rintro ⟨a, c, ha, h⟩
    refine ⟨.num 1, ⟨.inr ⟨_, ⟨c, ⟨rfl, a, ha⟩, fun l hl => ?_⟩, rfl⟩, ?_⟩, by simp [noHead, Rel.holds]⟩
    · have := h l hl
      obtain ⟨_ | _ | _, b⟩ := l <;> exact this
    · rintro t w ⟨_, ⟨rfl, _⟩, _⟩ hw
      cases hw
      decide

end Grounding
