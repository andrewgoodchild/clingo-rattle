import Grounding.Simplify

/-!
# What constraints say together

A choice with bounds that contradict each other, as in `3 {a; b; c} < 3 :- s.`, gives two constraints: with `s`, the count
can't be less than 3, and it can't be 3 or more. Together they forbid `s`, and a grounder writes just that. So this leaves
out a part of a constraint if another constraint rules out that this part is false.
-/

namespace Grounding

/-- None of these holds. -/
def Allowed (I : Model) (xs : List ABody) : Prop := ∀ x ∈ xs, AllMet I I x.2 → ¬ HoldsAt I I x.1

theorem allowed_iff {F : AFGround} {I : Model} : (∀ b, (F.read I I).forbidden b → ¬ Holds I b) ↔ Allowed I F.forbidden :=
  ⟨fun h x hx ha hb => h x.1 ⟨x.2, hx, ha⟩ (holdsAt_same.1 hb), fun h b ⟨xs, hx, ha⟩ hb => h (b, xs) hx ha (holdsAt_same.2 hb)⟩

/-- Only what the constraints forbid together matters. -/
theorem forbidden_stable {F : AFGround} {xs : List ABody} {I : Model} (h : Allowed I F.forbidden ↔ Allowed I xs) :
    F.Stable I ↔ AFGround.Stable { F with forbidden := xs } I := by
  constructor
  · exact fun st => ⟨st.closed, st.least, allowed_iff.2 (h.1 (allowed_iff.1 st.allowed)), st.counted⟩
  · exact fun st => ⟨st.closed, st.least, allowed_iff.2 (h.2 (allowed_iff.1 st.allowed)), st.counted⟩

/-! ## Totals that follow from others -/

/-- Whether `y` holds wherever `x` does, going by the same elements, or by more of them for a count. `Y` has those of `y`. -/
def FAgg.gives (x y : FAgg) (Y : Std.HashSet (Value × List GLit)) : Bool :=
  y.least ≤ x.least && x.fold = y.fold && (x.elements == y.elements || (x.fold = .count && x.elements.all Y.contains))

theorem sum_count : ∀ xs : List Value, (xs.map (Fold.weight .count)).sum = xs.length
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sum_count xs, Fold.weight, List.length_cons]; omega

theorem FAgg.gives_spec {x y : FAgg} (h : x.gives y (Std.HashSet.ofList y.elements) = true) {S I : Model}
    (hx : x.holds S I) : y.holds S I := by
  obtain ⟨f, es, k⟩ := x
  obtain ⟨g, fs, l⟩ := y
  simp only [FAgg.gives, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨⟨hl, rfl⟩, rfl | ⟨rfl, sub⟩⟩ := h
  · obtain ⟨n, hn, hk⟩ := hx
    exact ⟨n, hn, Int.le_trans hl hk⟩
  · obtain ⟨n, ⟨as, hd, hm, rfl⟩, hk⟩ := hx
    obtain ⟨m, hm'⟩ : ∃ m, Total (Fold.weight .count) (FAgg.counts ⟨.count, fs, l⟩ S I) m :=
      ⟨_, (total_iff (nodup_tuplesOf fs) (fun _ ⟨c, h, _⟩ => mem_tuplesOf.2 ⟨c, h⟩) _).2 rfl⟩
    refine ⟨m, hm', ?_⟩
    obtain ⟨bs, _, hb, rfl⟩ := hm'
    have := List.Nodup.length_le_of_subset hd (l₂ := bs) fun t ht => by
      obtain ⟨c, hc, hh⟩ := (hm t).1 ht
      exact (hb t).2 ⟨c, sub _ hc, hh⟩
    simp only [sum_count] at hk ⊢
    omega

/-! ## Leaving out a part -/

/-- The constraints that ask for an aggregate not to hold, by its first element. Nothing is proved of this table. -/
def denials (xs : List ABody) : Std.HashMap (Value × List GLit) (List (ABody × FAgg)) :=
  xs.foldl (fun m x => x.2.foldl (fun m a => match a with
    | (.neg, y) => match y.elements.head? with
      | some e => m.insert e ((x, y) :: m.getD e [])
      | none => m
    | _ => m) m) ∅

/-- Whether `d` forbids that `a` is false where the rest of `x` holds. It does so by asking for `y` not to hold. -/
def spares (X : Std.HashSet ABody) (x : ABody) (a : ALit) (A : Std.HashSet (Value × List GLit)) (d : ABody) (y : FAgg) : Bool :=
  a.1 ≠ .neg && y.gives a.2 A && d.1.all x.1.contains && d.2.all (fun z => z = (.neg, y) || (z ≠ a && x.2.contains z)) &&
    X.contains d

def isSpared (X : Std.HashSet ABody) (by' : Std.HashMap (Value × List GLit) (List (ABody × FAgg))) (x : ABody) (a : ALit) : Bool :=
  a.1 ≠ .neg && a.2.elements.any (fun e => by'.contains e) &&
    let A := Std.HashSet.ofList a.2.elements
    a.2.elements.any fun e => (by'.getD e []).any fun d => spares X x a A d.1 d.2

/-- Leaves out one aggregate, if it can. Another one may have to wait for the next round. -/
def shorten (X : Std.HashSet ABody) (by' : Std.HashMap (Value × List GLit) (List (ABody × FAgg))) (x : ABody) : ABody :=
  match x.2.find? (isSpared X by' x) with
  | some a => (x.1, x.2.filter (· ≠ a))
  | none => x

theorem shorten_allowed {xs : List ABody} {by' : Std.HashMap (Value × List GLit) (List (ABody × FAgg))} {I : Model} :
    Allowed I xs ↔ Allowed I (xs.map (shorten (Std.HashSet.ofList xs) by')) := by
  constructor
  · intro no _ hm ha hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold shorten at ha hb
    split at ha
    · next a hf =>
      rw [hf] at hb
      have hs := List.find?_some hf
      simp only [isSpared, spares, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.contains_iff_mem, Std.HashSet.contains_ofList] at hs
      obtain ⟨_, _, _, ⟨d, y⟩, _, ⟨⟨⟨pos, gives⟩, lits⟩, aggs⟩, hd⟩ := hs
      have rest : ∀ z ∈ x.2, z ≠ a → ALit.holds I I z := fun z hz ne => ha z (List.mem_filter.2 ⟨hz, by simpa using ne⟩)
      by_cases h : a.2.holds I I
      · refine no x hx (fun z hz => ?_) hb
        by_cases e : z = a
        · subst e
          obtain ⟨s, z⟩ := z
          cases s
          · exact ⟨h, h⟩
          · exact absurd rfl pos
          · exact h
        · exact rest z hz e
      · refine no d hd (fun z hz => ?_) fun l hl => hb l (lits l hl)
        rcases aggs z hz with rfl | ⟨ne, hz⟩
        · exact fun hy => h (FAgg.gives_spec gives hy)
        · exact rest z hz ne
    · next hf =>
      rw [hf] at hb
      exact no x hx ha hb
  · intro no x hx ha hb
    refine no _ (List.mem_map_of_mem hx) ?_ ?_ <;> unfold shorten <;> split
    · exact fun z hz => ha z (List.mem_filter.1 hz).1
    · exact ha
    · exact hb
    · exact hb

/-! ## Leaving out a constraint -/

def ABody.size (x : ABody) : Nat := x.1.length + x.2.length

/-- Whether a shorter constraint forbids all that this one does. -/
def isCovered (X : Std.HashSet ABody) (by' : Std.HashMap GLit (List ABody) × Std.HashMap ALit (List ABody)) (x : ABody) : Bool :=
  let covers (y : ABody) := y.size < x.size && y.1.all x.1.contains && y.2.all x.2.contains && X.contains y
  covers ([], []) || x.1.any (fun l => (by'.1.getD l []).any covers) || x.2.any fun a => (by'.2.getD a []).any covers

theorem isCovered_spec {F : List ABody} {by' : Std.HashMap GLit (List ABody) × Std.HashMap ALit (List ABody)} {x : ABody}
    (h : isCovered (Std.HashSet.ofList F) by' x = true) :
    ∃ y ∈ F, y.size < x.size ∧ (∀ l ∈ y.1, l ∈ x.1) ∧ ∀ a ∈ y.2, a ∈ x.2 := by
  simp only [isCovered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with (h | ⟨_, _, y, _, h⟩) | ⟨_, _, y, _, h⟩ <;> exact ⟨_, h.2, h.1.1.1, h.1.1.2, h.1.2⟩

theorem uncovered_allowed {xs : List ABody} {by' : Std.HashMap GLit (List ABody) × Std.HashMap ALit (List ABody)} {I : Model} :
    Allowed I xs ↔ Allowed I (xs.filter fun x => !isCovered (Std.HashSet.ofList xs) by' x) := by
  refine ⟨fun no x hx => no x (List.mem_filter.1 hx).1, fun no => ?_⟩
  have all : ∀ n (x : ABody), x.size < n → x ∈ xs → AllMet I I x.2 → ¬ HoldsAt I I x.1 := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hn hx ha hb
      by_cases h : isCovered (Std.HashSet.ofList xs) by' x = true
      · obtain ⟨y, hy, less, lits, aggs⟩ := isCovered_spec h
        exact ih y (by omega) hy (fun a h => ha a (aggs a h)) fun l h => hb l (lits l h)
      · exact no x (List.mem_filter.2 ⟨hx, by simpa using h⟩) ha hb
  exact fun x => all _ x (Nat.lt_succ_self _)

/-- Shortens the constraints by each other, and leaves out those that say no more than a shorter one. -/
def combine (F : AFGround) : AFGround :=
  let X := Std.HashSet.ofList F.forbidden
  let by' := denials F.forbidden
  let xs := if by'.isEmpty then F.forbidden else F.forbidden.map (shorten X by')
  let Y := Std.HashSet.ofList xs
  let by'' := rarest xs
  { F with forbidden := xs.filter fun x => !isCovered Y by'' x }

theorem combine_stable (F : AFGround) (I : Model) : F.Stable I ↔ (combine F).Stable I := by
  refine forbidden_stable (Iff.trans ?_ uncovered_allowed)
  split
  · exact Iff.rfl
  · exact shorten_allowed

end Grounding
