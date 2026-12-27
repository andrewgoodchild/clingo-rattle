import Grounding.Match

/-!
# What a conditional literal means

`Semantics.lean` gives `lit : cond` its meaning by way of an aggregate. This says the same without one.
-/

namespace Grounding

theorem mem_instances_append {τ : String → Value} {l : Lit} : ∀ {ls : List Lit} {body : List GLit},
    body ∈ instances τ (ls ++ [l]) ↔ ∃ xs ∈ instances τ ls, ∃ ys ∈ l.instances τ, body = xs ++ ys
  | [], body => by simp [instances]
  | l' :: ls, body => by
    simp only [List.cons_append, instances, List.mem_flatMap, List.mem_map, mem_instances_append]
    constructor
    · rintro ⟨x, hx, _, ⟨xs, hxs, ys, hys, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, xs, hxs, rfl⟩, ys, hys, by simp⟩
    · rintro ⟨_, ⟨x, hx, xs, hxs, rfl⟩, ys, hys, rfl⟩
      exact ⟨x, hx, _, ⟨xs, hxs, ys, hys, rfl⟩, by simp⟩

theorem valsAll_vars (τ : String → Value) : ∀ vars : List String, Term.valsAll τ (vars.map Term.var) = [vars.map τ]
  | [] => rfl
  | x :: xs => by simp [Term.valsAll, Term.vals, valsAll_vars τ xs]

theorem mem_tuple {τ : String → Value} {k : Int} {vars : List String} {t : Value} :
    t ∈ (Term.fn "" (.val (.num k) :: vars.map Term.var)).vals τ ↔ t = .fn "" (.num k :: vars.map τ) := by
  simp [Term.vals, Term.valsAll, valsAll_vars]

/-- `lit : cond` holds if `lit` does wherever `cond` does, for all values of the variables that are its own. This must
be so in the answer, and in the smaller set that is compared with it. A literal with an interval or a pool holds if one
of its instances does. -/
theorem Conditional.holds_iff {r : Rule} {σ : String → Value} {c : Conditional} {x : GAgg} (h : AggOf r σ c.agg x)
    (S I : Model) : x.holds S I ↔ ∀ M, M = S ∨ M = I → ∀ τ, Agree r.globals σ τ →
      ∀ cond ∈ instances τ c.cond, (∀ l ∈ cond, l.holdsAt M I) → ∃ lit ∈ c.lit.instances τ, ∀ l ∈ lit, l.holdsAt M I := by
  obtain ⟨sign, fold, elements, guards⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Conditional.agg, guardVals, List.mem_singleton] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  have one : ∀ M, (GAgg.mk .pos .all (fun t cond => ∃ e ∈ c.agg.elements, ElementOf r σ e t cond) []).met M I ↔
      ∀ τ, Agree r.globals σ τ → ∀ cond ∈ instances τ c.cond, (∀ l ∈ cond, l.holdsAt M I) →
        ∃ lit ∈ c.lit.instances τ, ∀ l ∈ lit, l.holdsAt M I := by
    intro M
    simp only [GAgg.met, Fold.Gives, List.not_mem_nil, false_implies, implies_true, and_true, exists_eq_left,
      Conditional.agg, List.mem_cons, or_false, exists_eq_or_imp, ElementOf, mem_tuple]
    constructor
    · intro h τ ag cond hc hh
      obtain ⟨body, hb, hh⟩ := h _ ⟨cond, .inl ⟨τ, ag, rfl, hc⟩, hh⟩
      rcases hb with ⟨_, _, e, _⟩ | ⟨υ, _, e, hb⟩
      · simp at e
      · simp only [Value.fn.injEq, List.cons.injEq, true_and] at e
        have same : Agree (varsOf c.cond ++ c.lit.vars) τ υ := fun x hx => List.map_inj_left.1 e x hx
        obtain ⟨xs, _, ys, hy, rfl⟩ := mem_instances_append.1 hb
        exact ⟨ys, by rw [Lit.instances_congr _ (same.mono (by simp +contextual))]; exact hy,
          fun l hl => hh l (List.mem_append_right _ hl)⟩
    · rintro h vs ⟨cond, hc, hh⟩
      rcases hc with ⟨τ, ag, e, hc⟩ | ⟨_, _, e, _⟩
      · simp only [Value.fn.injEq, List.cons.injEq, true_and] at e
        subst e
        obtain ⟨ys, hy, hl⟩ := h τ ag cond hc hh
        exact ⟨cond ++ ys, .inr ⟨τ, ag, rfl, mem_instances_append.2 ⟨cond, hc, ys, hy, rfl⟩⟩,
          fun l hm => (List.mem_append.1 hm).elim (hh l) (hl l)⟩
      · simp at e
  simp only [GAgg.holds]
  constructor
  · rintro ⟨hs, hi⟩ M (rfl | rfl)
    · exact (one _).1 hs
    · exact (one _).1 hi
  · intro h
    exact ⟨(one S).2 (h S (.inl rfl)), (one I).2 (h I (.inr rfl))⟩

end Grounding
