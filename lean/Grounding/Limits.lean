import Grounding.Simplify

/-!
# Bounds of a choice, as constraints

If an element of a choice has a condition that isn't settled, then this counts the elements with an aggregate:
`1 { a : c; b } 1.` says the same as `{ a } :- c.`, `{ b }.`, `:- not #count{ a : a, c; b : b } >= 1.` and
`:- #count{ a : a, c; b : b } >= 2.`
-/

namespace Grounding

/-- A tuple of one term. -/
def single (a : Value) : Value := .fn "" [a]

theorem single_inj {a b : Value} (h : single a = single b) : a = b := by
  simpa [single] using h

/-- That at least so many atoms are there with a condition that holds. -/
def FCount.asAgg (c : FCount) (least : Int) : FAgg :=
  ⟨.count, c.elements.map fun e => (single e.1, ⟨.pos, e.1⟩ :: e.2), least⟩

theorem FCount.asAgg_counts {c : FCount} {least : Int} {I : Model} {t : Value} :
    (c.asAgg least).counts I I t ↔ ∃ a, t = single a ∧ c.toCount.chosen I a := by
  simp only [FAgg.counts, asAgg, List.mem_map, Prod.mk.injEq, Count.chosen, toCount]
  constructor
  · rintro ⟨_, ⟨e, he, rfl, rfl⟩, h⟩
    have h := List.forall_mem_cons.1 (holdsAt_same.1 h)
    exact ⟨e.1, rfl, h.1, e.2, he, h.2⟩
  · rintro ⟨a, rfl, ha, cond, he, h⟩
    exact ⟨_, ⟨_, he, rfl, rfl⟩, holdsAt_same.2 (List.forall_mem_cons.2 ⟨ha, h⟩)⟩

theorem sum_of_ones (all : List Value) : (all.map Fold.count.weight).sum = all.length := by
  induction all with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih, Fold.weight, List.length_cons]; omega

theorem FCount.asAgg_holds {c : FCount} {least : Int} {I : Model} :
    (c.asAgg least).holds I I ↔ ∃ n : Nat, AtLeast (c.toCount.chosen I) n ∧ least ≤ n := by
  constructor
  · rintro ⟨n, ⟨all, hn, hall, rfl⟩, hle⟩
    have hle : least ≤ (all.map Fold.count.weight).sum := hle
    rw [sum_of_ones] at hle
    let back : Value → Value := fun | .fn "" [a] => a | v => v
    have single : ∀ t ∈ all, t = Grounding.single (back t) ∧ c.toCount.chosen I (back t) := by
      intro t ht
      obtain ⟨a, rfl, ha⟩ := asAgg_counts.1 ((hall t).1 ht)
      exact ⟨rfl, ha⟩
    refine ⟨all.length, ⟨all.map back, ?_, ?_, by simp⟩, hle⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.1 hn).imp_of_mem fun ht hu hne e => hne ?_
      rw [(single _ ht).1, (single _ hu).1, e]
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      exact (single t ht).2
  · rintro ⟨_, ⟨all, hn, hall, rfl⟩, hle⟩
    refine FAgg.holds_iff.2 ?_
    have hle : (c.asAgg least).least ≤ all.length := hle
    refine Int.le_trans hle ?_
    simp only [FAgg.total]
    rw [show (c.asAgg least).fold = .count from rfl, sum_of_ones]
    refine Int.ofNat_le.2 ?_
    have : (all.map Grounding.single).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.1 hn).imp fun hne e => hne (single_inj e)
    rw [← List.length_map (f := Grounding.single)]
    refine this.length_le_of_subset fun t ht => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    have hc : (c.asAgg least).counts I I (Grounding.single a) := asAgg_counts.2 ⟨a, rfl, hall a ha⟩
    exact List.mem_filter.2 ⟨mem_tuplesOf.2 (hc.imp fun _ h => h.1), by simpa using hc⟩

def isNumber : Option Value → Bool
  | none | some (.num _) => true
  | _ => false

/-- Some condition isn't settled, or this is wanted for `all`. -/
def FCount.isOpen (all : Bool) (c : FCount) : Bool :=
  (all || c.elements.any fun e => !e.2.isEmpty) && isNumber c.lower && isNumber c.upper

/-- What may not hold, for the bounds to be kept. -/
def FCount.limits (c : FCount) : List ALit :=
  (match c.lower with | some (.num n) => [(.neg, c.asAgg n)] | _ => []) ++
    (match c.upper with | some (.num n) => [(.pos, c.asAgg (n + 1))] | _ => [])

theorem num_le {a b : Int} : Rel.holds .le (.num a) (.num b) = true ↔ a ≤ b := by
  show decide (compare a b ≠ .gt) = true ↔ a ≤ b
  rw [decide_eq_true_eq, ne_eq, Int.compare_eq_gt]
  omega

theorem FCount.limits_spec {all : Bool} {c : FCount} (h : c.isOpen all = true) {I : Model} :
    c.toCount.within I ↔ ∀ x ∈ c.limits, ¬ ALit.holds I I x := by
  simp only [isOpen, Bool.and_eq_true] at h
  obtain ⟨⟨_, hl⟩, hu⟩ := h
  simp only [limits, List.forall_mem_append]
  refine and_congr ?_ ?_
  · show (∀ v, c.lower = some v → _) ↔ _
    generalize c.lower = lower at hl
    unfold isNumber at hl
    split at hl
    · simp
    · simp only [Option.some.injEq, forall_eq', List.forall_mem_singleton, ALit.holds, Classical.not_not, asAgg_holds, num_le]
    · cases hl
  · show (∀ v, c.upper = some v → _) ↔ _
    generalize c.upper = upper at hu
    unfold isNumber at hu
    split at hu
    · simp
    · simp only [Option.some.injEq, forall_eq', List.forall_mem_singleton, ALit.holds, and_self, asAgg_holds, num_le, not_exists,
        not_and, Int.not_le]
      exact forall_congr' fun n => forall_congr' fun _ => by omega
    · cases hu

/-- Writes the bounds of choices with open conditions as constraints. -/
def unbind (all : Bool) (F : AFGround) : AFGround :=
  if F.counts.any (·.1.isOpen all) then
    { F with
      forbidden := F.forbidden ++
        (F.counts.filter (·.1.isOpen all)).flatMap fun x => x.1.limits.map fun l => (x.1.body, l :: x.2)
      counts := F.counts.filter (!·.1.isOpen all) }
  else F

theorem unbind_stable (all : Bool) (F : AFGround) (I : Model) : F.Stable I ↔ (unbind all F).Stable I := by
  unfold unbind
  split
  case isFalse => exact Iff.rfl
  let G : AFGround := { F with
    forbidden := F.forbidden ++
      (F.counts.filter (·.1.isOpen all)).flatMap fun x => x.1.limits.map fun l => (x.1.body, l :: x.2)
    counts := F.counts.filter (!·.1.isOpen all) }
  show F.Stable I ↔ G.Stable I
  have rules : ∀ S, Closed (F.read S I) I S ↔ Closed (G.read S I) I S := fun S => Iff.rfl
  have bounds : ((∀ b, (F.read I I).forbidden b → ¬ Holds I b) ∧ ∀ c, (F.read I I).counts c → Holds I c.body → c.within I) ↔
      ((∀ b, (G.read I I).forbidden b → ¬ Holds I b) ∧ ∀ c, (G.read I I).counts c → Holds I c.body → c.within I) := by
    constructor
    · rintro ⟨no, count⟩
      constructor
      · rintro b ⟨xs, hb, hx⟩ hh
        rcases List.mem_append.1 hb with hb | hb
        · exact no b ⟨xs, hb, hx⟩ hh
        · obtain ⟨⟨c, ys⟩, hc, hb⟩ := List.mem_flatMap.1 hb
          obtain ⟨hc, ho⟩ := List.mem_filter.1 hc
          obtain ⟨l, hl, e⟩ := List.mem_map.1 hb
          cases e
          have hx := List.forall_mem_cons.1 hx
          exact (FCount.limits_spec ho).1 (count _ ⟨c, ys, hc, hx.2, rfl⟩ hh) l hl hx.1
      · rintro c ⟨d, xs, hd, hx, rfl⟩ hh
        exact count _ ⟨d, xs, (List.mem_filter.1 hd).1, hx, rfl⟩ hh
    · rintro ⟨no, count⟩
      constructor
      · rintro b ⟨xs, hb, hx⟩ hh
        exact no b ⟨xs, List.mem_append_left _ hb, hx⟩ hh
      · rintro c ⟨d, xs, hd, hx, rfl⟩ hh
        by_cases ho : d.isOpen all = true
        · refine (FCount.limits_spec ho).2 fun l hl hh' => ?_
          refine no d.body ⟨l :: xs, List.mem_append_right _ (List.mem_flatMap.2 ⟨(d, xs), List.mem_filter.2 ⟨hd, ho⟩,
            List.mem_map.2 ⟨l, hl, rfl⟩⟩), List.forall_mem_cons.2 ⟨hh', hx⟩⟩ hh
        · exact count _ ⟨d, xs, List.mem_filter.2 ⟨hd, by simpa using ho⟩, hx, rfl⟩ hh
  constructor
  · intro st
    obtain ⟨h1, h2⟩ := bounds.1 ⟨st.allowed, st.counted⟩
    exact ⟨st.closed, st.least, h1, h2⟩
  · intro st
    obtain ⟨h1, h2⟩ := bounds.2 ⟨st.allowed, st.counted⟩
    exact ⟨st.closed, st.least, h1, h2⟩

end Grounding
