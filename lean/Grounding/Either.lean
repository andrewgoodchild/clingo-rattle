import Grounding.Aggregate

/-!
# Disjunctions, with lists

`othersGive` and `noHead` say what the rules for the heads of a disjunction need. This has both in the one form of
aggregate that the checker knows, for a list of heads.
-/

namespace Grounding

/-- The heads other than `a`, whose conditions are read in the answer. -/
def otherConds (els : List (Value × List GLit)) (a : Value) : List (List GLit) :=
  (els.filter fun e => e.1 ≠ a).map fun e => ⟨.pos, e.1⟩ :: e.2.map GLit.inAnswer

/-- `#sum{1 : a; -1 : b, cond} >= 0`, for each other head. A tuple counts once, however many heads there are. -/
def othersAgg (els : List (Value × List GLit)) (a : Value) : FAgg :=
  ⟨.sum, (.fn "" [.num 1], [⟨.pos, a⟩]) :: (otherConds els a).map fun c => (.fn "" [.num (-1)], c), 0⟩

/-- `#count{1 : cond} >= 1`, for each head's condition. -/
def someCond (els : List (Value × List GLit)) : FAgg :=
  ⟨.count, els.map fun e => (.fn "" [.num 1], e.2), 1⟩

/-- A total over none, one or both of two tuples. -/
theorem sum_of_two {w : Value → Int} {t u : Value} (hne : t ≠ u) {p q : Prop} {all : List Value} (hn : all.Nodup)
    (h : ∀ x, x ∈ all ↔ (x = t ∧ p) ∨ (x = u ∧ q)) [Decidable p] [Decidable q] :
    (all.map w).sum = (if p then w t else 0) + (if q then w u else 0) := by
  have key : ∀ ys : List Value, ys.Nodup → (∀ x, x ∈ all ↔ x ∈ ys) → (all.map w).sum = (ys.map w).sum := by
    intro ys hy he
    exact total_unique ⟨all, hn, fun _ => Iff.rfl, rfl⟩ ⟨ys, hy, fun x => (he x).symm, rfl⟩
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ite_true, ite_false]
  · rw [key [t, u] (by simp [hne]) fun x => by simp [h x, hp, hq]]; simp
  · rw [key [t] (by simp) fun x => by simp [h x, hp, hq]]; simp
  · rw [key [u] (by simp) fun x => by simp [h x, hp, hq]]; simp
  · rw [key [] (by simp) fun x => by simp [h x, hp, hq]]; simp

theorem othersAgg_holds {els : List (Value × List GLit)} {a : Value} {S I : Model} :
    (othersAgg els a).holds S I ↔ ((∃ e ∈ els, e.1 ≠ a ∧ Holds I e.2 ∧ S e.1) → S a) := by
  classical
  have counts : ∀ t, (othersAgg els a).counts S I t ↔
      (t = .fn "" [.num 1] ∧ S a) ∨ (t = .fn "" [.num (-1)] ∧ ∃ e ∈ els, e.1 ≠ a ∧ Holds I e.2 ∧ S e.1) := by
    intro t
    simp only [FAgg.counts, othersAgg, List.mem_cons, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, ⟨rfl, rfl⟩ | ⟨c', hc, rfl, rfl⟩, h⟩
      · exact .inl ⟨rfl, h ⟨.pos, a⟩ List.mem_cons_self⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
        obtain ⟨he, hne⟩ := List.mem_filter.1 he
        have hh := List.forall_mem_cons.1 h
        exact .inr ⟨rfl, e, he, by simpa using hne, holdsAt_inAnswer.1 hh.2, hh.1⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, e, he, hne, hc, h⟩)
      · exact ⟨_, .inl ⟨rfl, rfl⟩, List.forall_mem_singleton.2 h⟩
      · exact ⟨_, .inr ⟨_, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hne⟩, rfl⟩, rfl, rfl⟩,
          List.forall_mem_cons.2 ⟨h, holdsAt_inAnswer.2 hc⟩⟩
  have hne : (.fn "" [.num 1] : Value) ≠ .fn "" [.num (-1)] := by decide
  have w1 : Fold.sum.weight (.fn "" [.num 1]) = 1 := rfl
  have w2 : Fold.sum.weight (.fn "" [.num (-1)]) = -1 := rfl
  constructor
  · rintro ⟨n, ⟨all, hn, hall, rfl⟩, hle⟩ ho
    refine Classical.byContradiction fun ha => ?_
    have e := sum_of_two (w := Fold.sum.weight) hne hn fun x => (hall x).trans (counts x)
    have hle : (0 : Int) ≤ (all.map Fold.sum.weight).sum := hle
    rw [e, w1, w2, ite_eq_right ha, ite_eq_left ho] at hle
    omega
  · intro h
    let ys : List Value := (if S a then [.fn "" [.num 1]] else []) ++
      (if ∃ e ∈ els, e.1 ≠ a ∧ Holds I e.2 ∧ S e.1 then [.fn "" [.num (-1)]] else [])
    have mem : ∀ t, t ∈ ys ↔ (othersAgg els a).counts S I t := by
      intro t
      rw [counts]
      simp only [ys, List.mem_append]
      refine or_congr ?_ ?_ <;> split <;> simp [*]
    have nodup : ys.Nodup := by
      simp only [ys]
      split <;> split <;> simp [hne]
    refine ⟨_, ⟨ys, nodup, mem, rfl⟩, ?_⟩
    have e := sum_of_two (w := Fold.sum.weight) hne nodup fun x => (mem x).trans (counts x)
    show (0 : Int) ≤ (ys.map Fold.sum.weight).sum
    rw [e, w1, w2]
    by_cases ho : ∃ e ∈ els, e.1 ≠ a ∧ Holds I e.2 ∧ S e.1
    · rw [ite_eq_left (h ho), ite_eq_left ho]; omega
    · rw [ite_eq_right ho]; split <;> omega

theorem someCond_holds {els : List (Value × List GLit)} {I : Model} :
    (someCond els).holds I I ↔ ∃ e ∈ els, Holds I e.2 := by
  classical
  have counts : ∀ t, (someCond els).counts I I t ↔ t = .fn "" [.num 1] ∧ ∃ e ∈ els, Holds I e.2 := by
    intro t
    simp only [FAgg.counts, someCond, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, ⟨e, he, rfl, rfl⟩, h⟩
      exact ⟨rfl, e, he, holdsAt_same.1 h⟩
    · rintro ⟨rfl, e, he, h⟩
      exact ⟨_, ⟨e, he, rfl, rfl⟩, holdsAt_same.2 h⟩
  constructor
  · rintro ⟨n, ⟨all, _, hall, rfl⟩, hle⟩
    refine Classical.byContradiction fun hn => ?_
    have : all = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => hn ((counts t).1 ((hall t).1 ht)).2
    subst this
    exact absurd hle (by simp [someCond])
  · intro h
    exact ⟨_, ⟨[.fn "" [.num 1]], by simp, fun t => by rw [counts]; simp [h], rfl⟩, by simp [someCond, Fold.weight]⟩

/-! ### Finding them again -/

def oneItem : Value := .fn "" [.num 1]
def lessItem : Value := .fn "" [.num (-1)]

/-- Whether this says of the head `a` what `othersAgg` does, in any order. -/
def isOthers (a : Value) (x : ALit) : Bool :=
  x.1 = .pos && x.2.fold = .sum && x.2.least = 0 &&
    x.2.elements.all fun e => e.1 = lessItem || (e.1 = oneItem && e.2 = [⟨.pos, a⟩])

/-- The other heads, each with its condition. -/
def othersIn (x : ALit) : List (List GLit) := (x.2.elements.filter fun e => e.1 = lessItem).map (·.2)

/-- A sum of 1 and -1 is at least 0 if having the -1 means having the 1. -/
theorem balance_holds {x : FAgg} (hf : x.fold = .sum) (hl : x.least = 0) (he : ∀ e ∈ x.elements, e.1 = lessItem ∨ e.1 = oneItem)
    (S I : Model) : x.holds S I ↔ (x.counts S I lessItem → x.counts S I oneItem) := by
  classical
  have hne : oneItem ≠ lessItem := by decide
  have counts : ∀ t, x.counts S I t ↔
      (t = oneItem ∧ x.counts S I oneItem) ∨ (t = lessItem ∧ x.counts S I lessItem) := by
    intro t
    constructor
    · rintro ⟨c, hm, hh⟩
      rcases he _ hm with e | e <;> simp only at e <;> subst e
      · exact .inr ⟨rfl, c, hm, hh⟩
      · exact .inl ⟨rfl, c, hm, hh⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
  have w1 : x.fold.weight oneItem = 1 := by rw [hf]; rfl
  have w2 : x.fold.weight lessItem = -1 := by rw [hf]; rfl
  let ys : List Value := (if x.counts S I oneItem then [oneItem] else []) ++
    (if x.counts S I lessItem then [lessItem] else [])
  have mem : ∀ t, t ∈ ys ↔ x.counts S I t := by
    intro t
    rw [counts]
    simp only [ys, List.mem_append]
    by_cases h1 : x.counts S I oneItem <;> by_cases h2 : x.counts S I lessItem <;>
      simp only [h1, h2, ite_true, ite_false, List.mem_singleton, List.not_mem_nil, and_true, and_false]
  have nodup : ys.Nodup := by
    simp only [ys]
    split <;> split <;> simp [hne]
  have e := sum_of_two (w := x.fold.weight) hne nodup fun t => (mem t).trans (counts t)
  rw [w1, w2] at e
  have total : Total x.fold.weight (x.counts S I) (ys.map x.fold.weight).sum := ⟨ys, nodup, mem, rfl⟩
  have : x.holds S I ↔ 0 ≤ (ys.map x.fold.weight).sum :=
    ⟨fun ⟨n, hn, h⟩ => by rw [total_unique hn total, hl] at h; exact h, fun h => ⟨_, total, by rw [hl]; exact h⟩⟩
  rw [this, e]
  by_cases h1 : x.counts S I oneItem <;> by_cases h2 : x.counts S I lessItem <;> simp [h1, h2]

theorem isOthers_holds {a : Value} {x : ALit} (h : isOthers a x = true) (S I : Model) :
    x.2.holds S I ↔ ((∃ c ∈ othersIn x, HoldsAt S I c) → x.2.counts S I oneItem) := by
  simp only [isOthers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨_, hf⟩, hl⟩, he⟩ := h
  have less : x.2.counts S I lessItem ↔ ∃ c ∈ othersIn x, HoldsAt S I c := by
    simp only [FAgg.counts, othersIn, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hm, hh⟩
      exact ⟨c, ⟨_, ⟨hm, rfl⟩, rfl⟩, hh⟩
    · rintro ⟨_, ⟨⟨_, c⟩, ⟨hm, rfl⟩, rfl⟩, hh⟩
      exact ⟨c, hm, hh⟩
  rw [balance_holds hf hl (fun e hm => (he e hm).imp id (·.1)), less]

theorem isOthers_head {a : Value} {x : ALit} (h : isOthers a x = true) {S I : Model} (hc : x.2.counts S I oneItem) : S a := by
  simp only [isOthers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨c, hm, hh⟩ := hc
  rcases h.2 _ hm with e | ⟨_, e⟩
  · exact absurd (show oneItem = lessItem from e) (by decide)
  · simp only at e
    subst e
    exact hh ⟨.pos, a⟩ List.mem_cons_self

/-! ## Conditional literals -/

/-- Puts each `x` under `key x`. -/
def group {α β} [BEq β] [Hashable β] (key : α → β) (xs : List α) : Std.HashMap β (List α) :=
  xs.foldl (fun m x => m.insert (key x) (x :: m.getD (key x) [])) ∅

theorem mem_group {α β} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β] {key : α → β} {xs : List α} {b : β}
    {x : α} : x ∈ (group key xs).getD b [] ↔ x ∈ xs ∧ key x = b := by
  have : ∀ (xs : List α) (m : Std.HashMap β (List α)),
      x ∈ (xs.foldl (fun m x => m.insert (key x) (x :: m.getD (key x) [])) m).getD b [] ↔
        x ∈ m.getD b [] ∨ (x ∈ xs ∧ key x = b) := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro m
      simp only [List.foldl_cons, ih, Std.HashMap.getD_insert, beq_iff_eq]
      split
      · next h =>
        have h := eq_of_beq h
        subst h
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h, h'⟩)
          · exact .inr ⟨.inl rfl, rfl⟩
          · exact .inl h
          · exact .inr ⟨.inr h, h'⟩
        · rintro (h | ⟨rfl | h, h'⟩)
          · exact .inl (.inr h)
          · exact .inl (.inl rfl)
          · exact .inr ⟨h, h'⟩
      · next h =>
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨h, h'⟩)
          · exact .inl h
          · exact .inr ⟨.inr h, h'⟩
        · rintro (h | ⟨rfl | h, h'⟩)
          · exact .inl h
          · exact absurd (by simp [h']) h
          · exact .inr ⟨h, h'⟩
  have := this xs ∅
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or] at this
  exact this

/-- `#sum{1 : c; -1 : d} >= 0`, for each `c` in `met`: if `d` holds, then one of these does. -/
def impliesAgg (d : List GLit) (met : List (List GLit)) : FAgg :=
  ⟨.sum, (lessItem, d) :: met.map (oneItem, ·), 0⟩

theorem impliesAgg_holds {d : List GLit} {met : List (List GLit)} {S I : Model} :
    (impliesAgg d met).holds S I ↔ (HoldsAt S I d → ∃ c ∈ met, HoldsAt S I c) := by
  have hne : oneItem ≠ lessItem := by decide
  rw [balance_holds rfl rfl]
  · simp only [FAgg.counts, impliesAgg, List.mem_cons, List.mem_map, Prod.mk.injEq, hne, hne.symm, false_and, and_false,
      exists_false, or_false, false_or, true_and, exists_eq_right, exists_eq_left]
  · intro e he
    simp only [impliesAgg, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨_, _, rfl⟩
    · exact .inl rfl
    · exact .inr rfl

/-- Without those that ask for all that a shorter one does. -/
def leastOf (cs : List (List GLit)) : List (List GLit) :=
  cs.filter fun c => !cs.any fun c' => decide (c'.length < c.length) && c'.all (c.contains ·)

theorem leastOf_holds {cs : List (List GLit)} {S I : Model} : (∃ c ∈ leastOf cs, HoldsAt S I c) ↔ ∃ c ∈ cs, HoldsAt S I c := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, (List.mem_filter.1 hc).1, h⟩
  · have key : ∀ n, ∀ c ∈ cs, c.length = n → HoldsAt S I c → ∃ c ∈ leastOf cs, HoldsAt S I c := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro c hc hn h
        by_cases hx : (cs.any fun c' => decide (c'.length < c.length) && c'.all (c.contains ·)) = true
        · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hx
          obtain ⟨c', hc', hlt, hs⟩ := hx
          exact ih _ (hn ▸ hlt) c' hc' rfl fun l hl => h l (hs l hl)
        · exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using hx⟩, h⟩
    rintro ⟨c, hc, h⟩
    exact key _ c hc rfl h

/-- What `met` asks for besides `d`. -/
def besides (d : List GLit) (met : List (List GLit)) : List (List GLit) :=
  leastOf (met.map fun c => c.filter fun l => !d.contains l)

theorem besides_holds {d : List GLit} {met : List (List GLit)} {S I : Model} (h : HoldsAt S I d) :
    (∃ c ∈ besides d met, HoldsAt S I c) ↔ ∃ c ∈ met, HoldsAt S I c := by
  have one : ∀ c, HoldsAt S I (c.filter fun l => !d.contains l) ↔ HoldsAt S I c := by
    intro c
    refine ⟨fun hc l hl => ?_, fun hc l hl => hc l (List.mem_filter.1 hl).1⟩
    by_cases hd : l ∈ d
    · exact h l hd
    · exact hc l (List.mem_filter.2 ⟨hl, by simpa using hd⟩)
  rw [besides, leastOf_holds]
  constructor
  · rintro ⟨_, hc, h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc
    exact ⟨c, ‹_›, (one c).1 h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨_, List.mem_map_of_mem hc, (one c).2 h⟩

/-- For the elements of a `Conditional.agg`, what each condition asks for. -/
def implied (els : List (Value × List GLit)) : List FAgg :=
  let m := group (·.1) els
  (tuplesOf els).flatMap fun
    | .fn f (.num k :: vs) =>
      if f = "" ∧ k = 1 then
        let met := (m.getD (.fn "" (.num 0 :: vs)) []).map (·.2)
        (m.getD (.fn f (.num k :: vs)) []).map fun d => impliesAgg d.2 (besides d.2 met)
      else []
    | _ => []

theorem implied_holds {els : List (Value × List GLit)} {S I : Model} : (∀ x ∈ implied els, x.holds S I) ↔
    ∀ vs, (∃ c, (.fn "" (.num 1 :: vs), c) ∈ els ∧ HoldsAt S I c) → ∃ c, (.fn "" (.num 0 :: vs), c) ∈ els ∧ HoldsAt S I c := by
  have under : ∀ t, (∃ c ∈ ((group (·.1) els).getD t []).map (·.2), HoldsAt S I c) ↔ ∃ c, (t, c) ∈ els ∧ HoldsAt S I c := by
    intro t
    simp only [List.mem_map, mem_group]
    constructor
    · rintro ⟨_, ⟨⟨_, c⟩, ⟨hm, rfl⟩, rfl⟩, h⟩
      exact ⟨c, hm, h⟩
    · rintro ⟨c, hm, h⟩
      exact ⟨c, ⟨_, ⟨hm, rfl⟩, rfl⟩, h⟩
  constructor
  · rintro h vs ⟨c, hm, hc⟩
    have hi : impliesAgg c (besides c (((group (·.1) els).getD (.fn "" (.num 0 :: vs)) []).map (·.2))) ∈ implied els := by
      refine List.mem_flatMap.2 ⟨_, mem_tuplesOf.2 ⟨c, hm⟩, ?_⟩
      simp only [and_self, ite_true]
      exact List.mem_map.2 ⟨(_, c), mem_group.2 ⟨hm, rfl⟩, rfl⟩
    have := impliesAgg_holds.1 (h _ hi) hc
    exact (under _).1 ((besides_holds hc).1 this)
  · intro h x hx
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.1 hx
    split at ht
    · next f k vs =>
      split at ht
      · next e =>
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨⟨t, c⟩, hm, rfl⟩ := List.mem_map.1 ht
        obtain ⟨hm, ht⟩ := mem_group.1 hm
        simp only at ht
        subst ht
        exact impliesAgg_holds.2 fun hc => (besides_holds hc).2 ((under _).2 (h _ ⟨c, hm, hc⟩))
      · cases ht
    · cases ht

theorem all_met {sign : Sign} {elements : Value → List GLit → Prop} {els : List (Value × List GLit)} {S I : Model}
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond) :
    (GAgg.mk sign .all elements []).met S I ↔ ∀ x ∈ implied els, x.holds S I := by
  rw [implied_holds]
  simp only [GAgg.met, Fold.Gives, List.not_mem_nil, false_implies, implies_true, and_true]
  have e : ∀ t, (∃ cond, elements t cond ∧ ∀ l ∈ cond, l.holdsAt S I) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond := he
  simp only [e, exists_eq_left]

end Grounding
