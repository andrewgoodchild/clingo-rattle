import Grounding.Semantics

/-!
# The order of terms

`Value.cmp` puts any two terms in order, and only equal ones are level. `#min` and `#max` rest on this.
-/

namespace Grounding

theorem then_le {x y z x' y' z' : Ordering} (h : x.isLE → y.isLE → z.isLE ∧ (z = .eq → x = .eq ∧ y = .eq))
    (h' : x = .eq → y = .eq → x'.isLE → y'.isLE → z'.isLE) :
    (x.then x').isLE → (y.then y').isLE → (z.then z').isLE := by
  cases x <;> cases y <;> cases z <;> simp_all [Ordering.then, Ordering.isLE]

theorem key_le {α} [Ord α] [Std.TransOrd α] (a b c : α) : (compare a b).isLE → (compare b c).isLE →
    (compare a c).isLE ∧ (compare a c = .eq → compare a b = .eq ∧ compare b c = .eq) := by
  intro h1 h2
  refine ⟨Std.TransCmp.isLE_trans h1 h2, fun h => ?_⟩
  have h3 : (compare c a).isLE := by rw [Std.OrientedCmp.eq_swap (cmp := compare), h]; rfl
  have h4 := Std.TransCmp.isLE_trans h2 h3
  have h5 := Std.TransCmp.isLE_trans h3 h1
  rw [Std.OrientedCmp.eq_swap (cmp := compare)] at h4 h5
  constructor
  · revert h1 h4; cases compare a b <;> simp
  · revert h2 h5; cases compare b c <;> simp

mutual
theorem Value.cmp_eq : ∀ a b : Value, a.cmp b = .eq ↔ a = b
  | .fn f as, b => by
    cases b with
    | fn g bs =>
      simp only [Value.cmp, Ordering.then_eq_eq, Std.LawfulEqCmp.compare_eq_iff_eq, Value.fn.injEq]
      constructor
      · rintro ⟨_, hl, hf, h⟩
        exact ⟨hf, (Value.cmpAll_eq as bs hl).1 h⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, (Value.cmpAll_eq as as rfl).2 rfl⟩
    | _ => simp [Value.cmp, Value.kind]
  | .num a, b => by cases b <;> simp [Value.cmp, Value.kind]
  | .sym a, b => by
    cases b <;> simp [Value.cmp, Value.kind, Ordering.then_eq_eq]
    rintro rfl; rfl
  | .str a, b => by cases b <;> simp [Value.cmp, Value.kind]
  | .inf, b => by cases b <;> simp [Value.cmp, Value.kind]
  | .sup, b => by cases b <;> simp [Value.cmp, Value.kind]
theorem Value.cmpAll_eq : ∀ as bs : List Value, as.length = bs.length → (Value.cmpAll as bs = .eq ↔ as = bs)
  | [], [], _ => by simp [Value.cmpAll]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [Value.cmpAll, Ordering.then_eq_eq, Value.cmp_eq a b, List.cons.injEq,
      Value.cmpAll_eq as bs (by simpa using h)]
end

mutual
theorem Value.cmp_swap : ∀ a b : Value, a.cmp b = (b.cmp a).swap
  | .fn f as, b => by
    cases b with
    | fn g bs =>
      simp only [Value.cmp, Ordering.swap_then, ← Std.OrientedCmp.eq_swap (cmp := compare), ← Value.cmpAll_swap as bs]
    | _ => simp [Value.cmp, Value.kind]; try rfl
  | .num a, b => by
    cases b <;> simp only [Value.cmp, Value.kind] <;> exact Std.OrientedCmp.eq_swap (cmp := compare)
  | .sym a, b => by
    cases b <;> simp only [Value.cmp, Value.kind, Ordering.swap_then, ← Std.OrientedCmp.eq_swap (cmp := compare)]
  | .str a, b => by
    cases b <;> simp only [Value.cmp, Value.kind] <;> exact Std.OrientedCmp.eq_swap (cmp := compare)
  | .inf, b => by
    cases b <;> simp only [Value.cmp, Value.kind] <;> exact Std.OrientedCmp.eq_swap (cmp := compare)
  | .sup, b => by
    cases b <;> simp only [Value.cmp, Value.kind] <;> exact Std.OrientedCmp.eq_swap (cmp := compare)
theorem Value.cmpAll_swap : ∀ as bs : List Value, Value.cmpAll as bs = (Value.cmpAll bs as).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [Value.cmpAll, Ordering.swap_then, ← Value.cmp_swap a b, ← Value.cmpAll_swap as bs]
end

/-- Terms of different kinds are in the order of these. -/
theorem Value.cmp_kind {a b : Value} (h : a.kind ≠ b.kind) : a.cmp b = compare a.kind b.kind := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

theorem Value.kind_le {a b : Value} (h : (a.cmp b).isLE) : a.kind ≤ b.kind := by
  by_cases e : a.kind = b.kind
  · omega
  · rw [Value.cmp_kind e] at h
    simpa [Nat.isLE_compare] using h

private theorem plain {a : Value} (ha : ∀ f as, a ≠ .fn f as) (b c : Value) :
    (a.cmp b).isLE → (b.cmp c).isLE → (a.cmp c).isLE := by
  intro h1 h2
  have k1 := Value.kind_le h1
  have k2 := Value.kind_le h2
  by_cases e : a.kind = c.kind
  · have e' : a.kind = b.kind := by omega
    cases a <;> cases c <;> simp only [Value.kind, reduceCtorEq, Nat.reduceEqDiff] at e <;> cases b <;>
      simp only [Value.kind, reduceCtorEq, Nat.reduceEqDiff] at e' <;> revert h1 h2 <;> simp only [Value.cmp]
    · exact fun _ _ => rfl
    · exact Std.TransCmp.isLE_trans
    · exact then_le (key_le _ _ _) fun _ _ => Std.TransCmp.isLE_trans
    · exact Std.TransCmp.isLE_trans
    · exact absurd rfl (ha _ _)
    · exact fun _ _ => rfl
  · rw [Value.cmp_kind e, Nat.isLE_compare]
    omega

mutual
theorem Value.cmp_trans : ∀ a b c : Value, (a.cmp b).isLE → (b.cmp c).isLE → (a.cmp c).isLE
  | .fn f as, b, c => by
    intro h1 h2
    have k1 := Value.kind_le h1
    have k2 := Value.kind_le h2
    cases c with
    | sup => simp [Value.cmp, Value.kind]; decide
    | fn h cs =>
      cases b with
      | fn g bs =>
        revert h1 h2
        simp only [Value.cmp]
        refine then_le (key_le _ _ _) fun _ _ => then_le (key_le _ _ _) fun l1 l2 => then_le (key_le _ _ _) fun _ _ => ?_
        exact Value.cmpAll_trans as bs cs (Std.LawfulEqCmp.compare_eq_iff_eq.1 l1) (Std.LawfulEqCmp.compare_eq_iff_eq.1 l2)
      | _ => simp [Value.kind] at k1 k2
    | _ => simp only [Value.kind] at k1 k2; omega
  | .num a, b, c => plain (by simp) b c
  | .sym a, b, c => plain (by simp) b c
  | .str a, b, c => plain (by simp) b c
  | .inf, b, c => plain (by simp) b c
  | .sup, b, c => plain (by simp) b c
theorem Value.cmpAll_trans : ∀ as bs cs : List Value, as.length = bs.length → bs.length = cs.length →
    (Value.cmpAll as bs).isLE → (Value.cmpAll bs cs).isLE → (Value.cmpAll as cs).isLE
  | [], _, _, _, _ => by simp [Value.cmpAll]
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [Value.cmpAll]
    refine then_le (fun x y => ⟨Value.cmp_trans a b c x y, fun h => ?_⟩) fun _ _ =>
      Value.cmpAll_trans as bs cs (by simpa using h1) (by simpa using h2)
    -- `a` and `c` are the same, so `b` is between them.
    have e := (Value.cmp_eq a c).1 h
    subst e
    rw [Value.cmp_swap b a] at y ⊢
    revert x y
    cases a.cmp b <;> simp
end

instance : Std.TransCmp Value.cmp where
  eq_swap := Value.cmp_swap _ _
  isLE_trans := Value.cmp_trans _ _ _

instance : Std.LawfulEqCmp Value.cmp where
  compare_self := (Value.cmp_eq _ _).2 rfl
  eq_of_compare := (Value.cmp_eq _ _).1

end Grounding
