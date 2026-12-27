import Grounding.Simplify

/-!
# Which aggregates are recursive

Two programs may differ in whether an aggregate could depend on its own rule's head, going by their predicates. This
settles it for the atoms that are left: if all of an aggregate's atoms have a lower rank than the rule's head, then it is
read in the answer alone.
-/

namespace Grounding

/-- The aggregate's positive atoms all pass the test. -/
def FAgg.allPos (x : FAgg) (p : Value → Bool) : Bool :=
  x.elements.all fun e => e.2.all fun l => l.sign ≠ .pos || p l.atom

theorem FAgg.allPos_spec {x : FAgg} {p : Value → Bool} (h : x.allPos p = true) {t : Value} {cond : List GLit}
    (hm : (t, cond) ∈ x.elements) {a : Value} (ha : ⟨.pos, a⟩ ∈ cond) : p a = true := by
  simp only [FAgg.allPos, List.all_eq_true] at h
  simpa using h _ hm _ ha

theorem FAgg.holds_congr {x : FAgg} {S T I : Model} {p : Value → Bool} (h : x.allPos p = true)
    (same : ∀ a, p a = true → (S a ↔ T a)) : x.holds S I ↔ x.holds T I := by
  have : x.counts S I = x.counts T I := by
    funext t
    refine propext (exists_congr fun cond => and_congr_right fun hm => forall_congr' fun l => forall_congr' fun hl => ?_)
    obtain ⟨_ | _ | _, a⟩ := l
    · exact same a (FAgg.allPos_spec h hm hl)
    · exact Iff.rfl
    · exact Iff.rfl
  rw [FAgg.holds, FAgg.holds, this]

def lowerAgg (p : Value → Bool) (x : ALit) : ALit := if x.1 = .pos && x.2.allPos p then (.nneg, x.2) else x

/-- Whether no positive atom of the rule has a higher rank than its head. -/
def rankOk (rank : Value → Nat) (r : GRule × List ALit) : Bool :=
  (r.1.body.all fun l => l.sign ≠ .pos || rank l.atom ≤ rank r.1.head) &&
    r.2.all fun x => x.1 ≠ .pos || x.2.allPos fun a => rank a ≤ rank r.1.head

/-- Marks the aggregates that aren't recursive, if the ranks are right. -/
def AFGround.lower (rank : Value → Nat) (F : AFGround) : AFGround :=
  if F.rules.all (rankOk rank) then
    ⟨F.rules.map fun r => (r.1, canon (r.2.map (lowerAgg fun a => rank a < rank r.1.head))),
      F.forbidden.map fun b => (b.1, canon (b.2.map (lowerAgg fun _ => true))),
      F.counts.map fun c => (c.1, canon (c.2.map (lowerAgg fun _ => true)))⟩
  else F

theorem allMet_lower {S I : Model} {p : Value → Bool} {xs : List ALit} :
    AllMet S I (canon (xs.map (lowerAgg p))) ↔ ∀ x ∈ xs, ALit.holds S I (lowerAgg p x) := by
  simp only [AllMet, mem_canon, List.forall_mem_map]

theorem lowerAgg_of {S I : Model} {p : Value → Bool} {x : ALit} (h : ALit.holds S I x) : ALit.holds S I (lowerAgg p x) := by
  simp only [lowerAgg]
  split
  · next hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [ALit.holds, hp.1] at h
    exact h.2
  · exact h

theorem of_lowerAgg {S I : Model} {p : Value → Bool} (same : ∀ a, p a = true → (S a ↔ I a)) {x : ALit}
    (h : ALit.holds S I (lowerAgg p x)) : ALit.holds S I x := by
  simp only [lowerAgg] at h
  split at h
  · next hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [ALit.holds, hp.1]
    exact ⟨(FAgg.holds_congr hp.2 same).2 h, h⟩
  · exact h

theorem AFGround.lower_stable (rank : Value → Nat) (F : AFGround) (I : Model) : F.Stable I ↔ (F.lower rank).Stable I := by
  simp only [AFGround.lower]
  split
  case isFalse => exact Iff.rfl
  next hok =>
  simp only [List.all_eq_true, rankOk, Bool.and_eq_true] at hok
  have whole : ∀ {p : Value → Bool} {xs : List ALit}, AllMet I I xs ↔ AllMet I I (canon (xs.map (lowerAgg p))) := by
    intro p xs
    rw [allMet_lower]
    exact forall_congr' fun x => forall_congr' fun _ => ⟨lowerAgg_of, of_lowerAgg fun _ _ => Iff.rfl⟩
  refine StableBy.lower_iff (rank := rank) ?_ (fun _ _ _ h => AFGround.read_whole h) ?_ ?_ ?_ ?_ ?_
  · rintro S hS r ⟨xs, hr, hx⟩
    exact ⟨_, List.mem_map.2 ⟨_, hr, rfl⟩, allMet_lower.2 fun x h => lowerAgg_of (hx x h)⟩
  · rintro S hS r low ⟨ys, hr, hy⟩
    obtain ⟨⟨r, xs⟩, hm, e⟩ := List.mem_map.1 hr
    cases e
    refine ⟨xs, hm, fun x h => of_lowerAgg (fun a ha => ⟨hS a, fun hi => low a hi ?_⟩) (allMet_lower.1 hy x h)⟩
    simpa using ha
  · rintro S T hS hT r same ⟨xs, hr, hx⟩
    refine ⟨xs, hr, fun x h => ?_⟩
    have hx := hx x h
    have ok := (hok _ hr).2 x h
    obtain ⟨_ | _ | _, x⟩ := x
    · exact ⟨(FAgg.holds_congr (by simpa using ok) fun a ha => same a (by simpa using ha)).1 hx.1, hx.2⟩
    · exact hx
    · exact hx
  · rintro S r ⟨xs, hr, _⟩ a ha
    simpa using (hok _ hr).1 _ ha
  · intro b
    constructor
    · rintro ⟨xs, hb, hx⟩
      exact ⟨_, List.mem_map.2 ⟨_, hb, rfl⟩, whole.1 hx⟩
    · rintro ⟨ys, hb, hy⟩
      obtain ⟨⟨b, xs⟩, hm, e⟩ := List.mem_map.1 hb
      cases e
      exact ⟨xs, hm, whole.2 hy⟩
  · intro c
    constructor
    · rintro ⟨d, xs, hd, hx, e⟩
      exact ⟨d, _, List.mem_map.2 ⟨_, hd, rfl⟩, whole.1 hx, e⟩
    · rintro ⟨d, ys, hd, hy, e⟩
      obtain ⟨⟨d, xs⟩, hm, e'⟩ := List.mem_map.1 hd
      cases e'
      exact ⟨d, xs, hm, whole.2 hy, e⟩

/-! ## The other way round -/

def raiseAgg (p : Value → Bool) (x : ALit) : ALit := if x.1 = .nneg && x.2.allPos p then (.pos, x.2) else x

theorem lower_raise (p : Value → Bool) (x : ALit) : lowerAgg p (raiseAgg p x) = lowerAgg p x := by
  obtain ⟨s, x⟩ := x
  cases s <;> cases h : x.allPos p <;> simp [raiseAgg, lowerAgg, h]

/-- Reads the aggregates that aren't recursive in the smaller set too, if the ranks are right. Then what they ask for can
be said with literals. -/
def AFGround.raise (rank : Value → Nat) (F : AFGround) : AFGround :=
  if F.rules.all (rankOk rank) then
    ⟨F.rules.map fun r => (r.1, r.2.map (raiseAgg fun a => rank a < rank r.1.head)),
      F.forbidden.map fun b => (b.1, b.2.map (raiseAgg fun _ => true)),
      F.counts.map fun c => (c.1, c.2.map (raiseAgg fun _ => true))⟩
  else F

theorem AFGround.raise_stable (rank : Value → Nat) (F : AFGround) (I : Model) : F.Stable I ↔ (F.raise rank).Stable I := by
  unfold AFGround.raise
  split
  · next h =>
    refine (AFGround.lower_stable rank F I).trans (Iff.trans ?_ (AFGround.lower_stable rank _ I).symm)
    have h' : (F.rules.map fun r => (r.1, r.2.map (raiseAgg fun a => rank a < rank r.1.head))).all (rankOk rank) = true := by
      simp only [List.all_eq_true, List.forall_mem_map] at h ⊢
      intro r hr
      have := h r hr
      simp only [rankOk, Bool.and_eq_true] at this ⊢
      refine ⟨this.1, ?_⟩
      simp only [List.all_eq_true, List.forall_mem_map] at this ⊢
      intro x hx
      simp only [raiseAgg]
      split
      · next hs =>
        simp only [Bool.and_eq_true, FAgg.allPos, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs ⊢
        exact .inr fun e he l hl => (hs.2 e he l hl).imp id Nat.le_of_lt
      · exact this.2 x hx
    simp only [AFGround.lower, h, h', ite_true, List.map_map, Function.comp_def, lower_raise]
  · exact Iff.rfl

end Grounding
