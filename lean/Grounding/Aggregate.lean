import Grounding.Order
import Grounding.Simplify

/-!
# From guards to totals

The checker knows one form of aggregate, "the total is at least this much", and its negation. This turns the guards into
that form, and settles what the atoms already known decide.
-/

namespace Grounding

theorem total_unique {w : Value → Int} {T : Value → Prop} {m n : Int} (hm : Total w T m) (hn : Total w T n) : m = n := by
  obtain ⟨as, ha, hma, rfl⟩ := hm
  obtain ⟨bs, hb, hmb, rfl⟩ := hn
  exact sum_congr ha hb fun t _ => (hma t).trans (hmb t).symm

/-! ## Guards -/

/-- `(b, k)` says whether the total is at least `k`. -/
abbrev Least := Bool × Int

def Least.ok (n : Int) (x : Least) : Prop := x.2 ≤ n ↔ x.1 = true

def Rel.negate : Rel → Rel
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le

theorem Rel.holds_negate (rel : Rel) (a b : Value) : rel.negate.holds a b = !rel.holds a b := by
  cases rel <;> simp [Rel.negate, Rel.holds]

/-- The ways to meet a guard, each of which asks for all in it. -/
def Rel.ways (rel : Rel) (v : Value) : List (List Least) :=
  match v with
  | .num k => match rel with
    | .eq => [[(true, k), (false, k + 1)]]
    | .ne => [[(false, k)], [(true, k + 1)]]
    | .lt => [[(false, k)]]
    | .le => [[(false, k + 1)]]
    | .gt => [[(true, k + 1)]]
    | .ge => [[(true, k)]]
  | v => if rel.holds (.num 0) v then [[]] else []

theorem holds_any_num {rel : Rel} {v : Value} (h : ∀ k, v ≠ .num k) (m n : Int) :
    rel.holds (.num m) v = rel.holds (.num n) v := by
  cases v <;> first | exact absurd rfl (h _) | (cases rel <;> first | rfl | simp [Rel.holds])

theorem Rel.ways_spec (rel : Rel) (v : Value) (n : Int) :
    rel.holds (.num n) v = true ↔ ∃ way ∈ rel.ways v, ∀ x ∈ way, Least.ok n x := by
  by_cases h : ∃ k, v = .num k
  · obtain ⟨k, rfl⟩ := h
    cases rel <;>
      simp [Rel.holds, Rel.ways, Least.ok, Value.cmp, Int.compare_eq_lt, Int.compare_eq_gt] <;> omega
  · have h : ∀ k, v ≠ .num k := fun k e => h ⟨k, e⟩
    rw [holds_any_num h n 0]
    cases v <;> first | exact absurd rfl (h _) | (simp only [Rel.ways]; split <;> simp_all)

section Ways
variable {α : Type} (of : Rel → Value → List (List α)) (ok : α → Prop)

def waysAll : List (Rel × Value) → List (List α)
  | [] => [[]]
  | (rel, v) :: gs => (of rel v).flatMap fun x => (waysAll gs).map (x ++ ·)

/-- The ways to make an aggregate with this sign hold. -/
def Sign.ways (sign : Sign) (gs : List (Rel × Value)) : List (List α) :=
  match sign with
  | .neg => gs.flatMap fun g => of g.1.negate g.2
  | _ => waysAll of gs

variable {of ok}

theorem waysAll_spec {v : Value} (h : ∀ rel b, rel.holds v b = true ↔ ∃ way ∈ of rel b, ∀ x ∈ way, ok x) :
    ∀ (gs : List (Rel × Value)),
    (∀ g ∈ gs, g.1.holds v g.2 = true) ↔ ∃ way ∈ waysAll of gs, ∀ x ∈ way, ok x
  | [] => by simp [waysAll]
  | (rel, b) :: gs => by
    rw [List.forall_mem_cons, waysAll_spec h gs, h]
    simp only [waysAll, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨x, hx, ox⟩, y, hy, oy⟩
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, fun z hz => (List.mem_append.1 hz).elim (ox z) (oy z)⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, o⟩
      exact ⟨⟨x, hx, fun z hz => o z (List.mem_append_left _ hz)⟩, y, hy, fun z hz => o z (List.mem_append_right _ hz)⟩

/-- What it comes to in `S` is as its guards and its `not` ask. -/
def GAgg.meets (x : GAgg) (S I : Model) : Prop := x.met S I ↔ x.sign ≠ .neg

theorem GAgg.holds_iff_meets {x : GAgg} {S I : Model} :
    x.holds S I ↔ x.meets I I ∧ (x.sign = .pos → x.meets S I) := by
  obtain ⟨_ | _ | _, _, _, _⟩ := x <;> simp [GAgg.holds, GAgg.meets, and_comm]

theorem GAgg.meets_iff {x : GAgg} {S I : Model} {v : Value}
    (only : ∀ w, x.fold.Gives (fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt S I) w ↔ w = v)
    (h : ∀ rel b, rel.holds v b = true ↔ ∃ way ∈ of rel b, ∀ x ∈ way, ok x) :
    x.meets S I ↔ ∃ way ∈ x.sign.ways of x.guards, ∀ y ∈ way, ok y := by
  have m : x.met S I ↔ ∀ g ∈ x.guards, g.1.holds v g.2 = true := by
    simp only [GAgg.met, only, exists_eq_left]
  simp only [GAgg.meets]
  cases e : x.sign with
  | pos => simp only [m, Sign.ways, waysAll_spec h, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
  | neg =>
    simp only [m, Sign.ways, List.mem_flatMap, ne_eq, not_true_eq_false, iff_false]
    constructor
    · intro hn
      simp only [Classical.not_forall] at hn
      obtain ⟨g, hg, hn⟩ := hn
      have : g.1.negate.holds v g.2 = true := by
        rw [Rel.holds_negate]; simpa using hn
      obtain ⟨way, hw, o⟩ := (h _ _).1 this
      exact ⟨way, ⟨g, hg, hw⟩, o⟩
    · rintro ⟨way, ⟨g, hg, hw⟩, o⟩ all
      have := (h _ _).2 ⟨way, hw, o⟩
      rw [Rel.holds_negate, all g hg] at this
      cases this
  | nneg => simp only [m, Sign.ways, waysAll_spec h, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]

end Ways

/-! ## Totals -/

/-- An aggregate, and whether it holds. -/
abbrev BLit := Bool × FAgg

/-- Each of these is as it says, if it is read in `S`. -/
def MetAt (S I : Model) (xs : List BLit) : Prop := ∀ x ∈ xs, x.2.holds S I ↔ x.1 = true

/-- What the tuples that are sure to count add, and the tuples that may count. -/
def splitSure (sure : List GLit → Bool) (w : Value → Int) (els : List (Value × List GLit)) : Int × List Value :=
  let live := els.filter fun e => w e.1 ≠ 0
  let S := Std.HashSet.ofList ((live.filter fun e => sure e.2).map (·.1))
  ((S.toList.map w).sum, (tuplesOf live).filter fun t => !S.contains t)

open Classical in
theorem splitSure_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {fold : Fold}
    {els : List (Value × List GLit)} {k n : Int} (h : Total fold.weight (FAgg.counts ⟨fold, els, k⟩ S I) n) :
    ∃ p : Value → Bool, n = (splitSure sure fold.weight els).1 +
      (((splitSure sure fold.weight els).2.filter p).map fold.weight).sum := by
  refine ⟨fun t => decide (FAgg.counts ⟨fold, els, k⟩ S I t), ?_⟩
  obtain ⟨all, hd, hm, rfl⟩ := h
  simp only [splitSure]
  generalize hD : Std.HashSet.ofList
    (((els.filter fun e => fold.weight e.1 ≠ 0).filter fun e => sure e.2).map (·.1)) = D
  have memD : ∀ t, t ∈ D → fold.weight t ≠ 0 ∧ FAgg.counts ⟨fold, els, k⟩ S I t := by
    intro t ht
    simp only [← hD, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨⟨t, c⟩, ⟨⟨hm, h0⟩, hc⟩, rfl⟩ := ht
    exact ⟨h0, c, hm, hs c hc⟩
  rw [← List.sum_append, ← List.map_append]
  refine sum_congr hd ?_ fun t h0 => ?_
  · refine List.nodup_append.2 ⟨nodup_toList _, ((nodup_tuplesOf _).filter _).filter _, ?_⟩
    rintro a ha b hb rfl
    simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, Std.HashSet.contains_iff_mem] at hb
    exact hb.1.2 (Std.HashSet.mem_toList.1 ha)
  · simp only [hm, List.mem_append, Std.HashSet.mem_toList, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, Std.HashSet.contains_iff_mem]
    constructor
    · intro ht
      by_cases hD : t ∈ D
      · exact .inl hD
      · obtain ⟨c, hm, hc⟩ := ht
        exact .inr ⟨⟨mem_tuplesOf.2 ⟨c, List.mem_filter.2 ⟨hm, by simpa using h0⟩⟩, hD⟩, c, hm, hc⟩
    · rintro (h | h)
      · exact (memD t h).2
      · exact h.2

/-- Drops what is settled, or gives `none` if one can't be met. -/
def settleWay (fold : Fold) (els : List (Value × List GLit)) (low high : Int) : List Least → Option (List BLit)
  | [] => some []
  | (b, k) :: way => match settleWay fold els low high way with
    | none => none
    | some ys =>
      if k ≤ low then if b then some ys else none
      else if high < k then if b then none else some ys
      else some ((b, ⟨fold, els, k⟩) :: ys)

theorem settleWay_spec {fold : Fold} {els : List (Value × List GLit)} {S I : Model} {low high n : Int}
    (h : ∀ k, Total fold.weight (FAgg.counts ⟨fold, els, k⟩ S I) n) (hl : low ≤ n) (hh : n ≤ high) : ∀ (way : List Least),
    (∀ x ∈ way, Least.ok n x) ↔ ∃ ys, settleWay fold els low high way = some ys ∧ MetAt S I ys
  | [] => by simp [settleWay, MetAt]
  | (b, k) :: way => by
    have one : (FAgg.mk fold els k).holds S I ↔ k ≤ n :=
      ⟨fun ⟨m, hm, hk⟩ => by rw [total_unique hm (h k)] at hk; exact hk, fun hk => ⟨n, h k, hk⟩⟩
    rw [List.forall_mem_cons, settleWay_spec h hl hh way]
    simp only [settleWay, Least.ok]
    cases settleWay fold els low high way with
    | none => simp
    | some ys =>
      simp only [Option.some.injEq, exists_eq_left']
      split
      · have : k ≤ n := by omega
        cases b <;> simp [this]
      split
      · have : ¬ k ≤ n := by omega
        cases b <;> simp [this]
      · simp only [Option.some.injEq, exists_eq_left', MetAt, List.forall_mem_cons, one]

/-- The totals that may be. -/
def totalsOf (sure : List GLit → Bool) (fold : Fold) (els : List (Value × List GLit)) : Option (List Int) :=
  let (base, rest) := splitSure sure fold.weight els
  (sumsOf 100000 (rest.map fold.weight)).map fun all => all.map (base + ·)

theorem totalsOf_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {fold : Fold}
    {els : List (Value × List GLit)} {k n : Int} (h : Total fold.weight (FAgg.counts ⟨fold, els, k⟩ S I) n) {all : List Int}
    (ha : totalsOf sure fold els = some all) : n ∈ all := by
  obtain ⟨p, e⟩ := splitSure_spec hs h
  simp only [totalsOf, Option.map_eq_some_iff] at ha
  obtain ⟨sums, hsums, rfl⟩ := ha
  exact List.mem_map.2 ⟨_, sumsOf_spec p hsums, e.symm⟩

/-- All ways to make a sum or a count with these elements hold. -/
def sumWays (sure : List GLit → Bool) (sign : Sign) (fold : Fold) (els : List (Value × List GLit))
    (guards : List (List (Rel × Value))) : List (List BLit) :=
  let (base, rest) := splitSure sure fold.weight els
  let ws := rest.map fold.weight
  let low := base + lowSum ws
  let high := base + highSum ws
  guards.flatMap fun gs => (sign.ways Rel.ways gs).filterMap (settleWay fold els low high)

theorem FAgg.total_all (fold : Fold) (els : List (Value × List GLit)) (S I : Model) :
    ∃ n, ∀ k, Total fold.weight (FAgg.counts ⟨fold, els, k⟩ S I) n :=
  ⟨FAgg.total ⟨fold, els, 0⟩ S I, fun _ => (total_iff (nodup_tuplesOf els) (fun _ ⟨c, h, _⟩ => mem_tuplesOf.2 ⟨c, h⟩) _).2 rfl⟩

/-- `settleWay` with the bounds that follow from what is sure. -/
theorem settle_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {fold : Fold}
    {els : List (Value × List GLit)} {n : Int} (hn : ∀ k, Total fold.weight (FAgg.counts ⟨fold, els, k⟩ S I) n)
    (way : List Least) : (∀ x ∈ way, Least.ok n x) ↔ ∃ ys, settleWay fold els
      ((splitSure sure fold.weight els).1 + lowSum ((splitSure sure fold.weight els).2.map fold.weight))
      ((splitSure sure fold.weight els).1 + highSum ((splitSure sure fold.weight els).2.map fold.weight)) way = some ys ∧
      MetAt S I ys := by
  obtain ⟨p, e⟩ := splitSure_spec hs (hn 0)
  have range := sum_range p (splitSure sure fold.weight els).2 (w := fold.weight)
  exact settleWay_spec hn (by omega) (by omega) way

def Fold.isSum : Fold → Bool
  | .min | .max | .all => false
  | _ => true

theorem Fold.gives_sum {fold : Fold} (hf : fold.isSum = true) {T : Value → Prop} {n : Int} (h : Total fold.weight T n)
    (v : Value) : fold.Gives T v ↔ v = .num n := by
  have : fold.Gives T v ↔ ∃ n, v = .num n ∧ Total fold.weight T n := by
    cases fold <;> first | exact Iff.rfl | cases hf
  rw [this]
  exact ⟨fun ⟨m, e, hm⟩ => by rw [e, total_unique hm h], fun e => ⟨n, e, h⟩⟩

theorem same_counts {S I : Model} {els : List (Value × List GLit)} {elements : Value → List GLit → Prop} (fold : Fold)
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond) :
    (fun t => ∃ cond, elements t cond ∧ ∀ l ∈ cond, l.holdsAt S I) = FAgg.counts ⟨fold, els, 0⟩ S I := by
  exact funext fun t => propext (he t)

theorem sumWays_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {sign : Sign}
    {fold : Fold} (hf : fold.isSum = true) {els : List (Value × List GLit)} {guards : List (List (Rel × Value))}
    {elements : Value → List GLit → Prop}
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond) :
    (∃ ys ∈ sumWays sure sign fold els guards, MetAt S I ys) ↔
      ∃ gs ∈ guards, (GAgg.mk sign fold elements gs).meets S I := by
  obtain ⟨n, hn⟩ := FAgg.total_all fold els S I
  have holds : ∀ gs, (GAgg.mk sign fold elements gs).meets S I ↔
      ∃ way ∈ sign.ways Rel.ways gs, ∀ y ∈ way, Least.ok n y := fun gs =>
    GAgg.meets_iff (x := ⟨sign, fold, elements, gs⟩) (v := .num n)
      (by simp only [same_counts fold he]; exact Fold.gives_sum hf (hn 0)) fun rel b => Rel.ways_spec rel b n
  simp only [holds, settle_spec hs hn, sumWays, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨ys, ⟨gs, hg, way, hw, h⟩, o⟩
    exact ⟨gs, hg, way, hw, ys, h, o⟩
  · rintro ⟨gs, hg, way, hw, ys, h, o⟩
    exact ⟨ys, ⟨gs, hg, way, hw, h⟩, o⟩

/-! ## The least and the greatest

That `#max` is at least `b` says that some tuple counts whose first term is at least `b`. So this is a `#count` of these
tuples that comes to at least 1. `#min` is the same the other way round. -/

/-- What an aggregate without tuples gives. -/
def emptyOf (isMax : Bool) : Value := if isMax then .inf else .sup

/-- How any first term compares with the best one. -/
def sideOf (isMax : Bool) : Rel := if isMax then .le else .ge

/-- `strict` leaves out the bound itself. -/
def cutRel (isMax strict : Bool) : Rel :=
  match isMax, strict with
  | true, false => .ge | true, true => .gt
  | false, false => .le | false, true => .lt

theorem side_empty (isMax : Bool) (v : Value) : (sideOf isMax).holds (emptyOf isMax) v = true := by
  cases isMax <;> cases v <;> simp [sideOf, emptyOf, Rel.holds, Value.cmp, Value.kind, Nat.compare_eq_ite_lt]

theorem side_refl (isMax : Bool) (v : Value) : (sideOf isMax).holds v v = true := by
  cases isMax <;> simp [sideOf, Rel.holds, (Value.cmp_eq v v).2 rfl]

theorem side_total {isMax : Bool} {a b : Value} (h : ¬ (sideOf isMax).holds a b = true) :
    (sideOf isMax).holds b a = true := by
  revert h
  cases isMax <;> simp only [sideOf, Rel.holds, Bool.false_eq_true, ↓reduceIte, Value.cmp_swap b a] <;> cases a.cmp b <;> simp

theorem side_antisymm {isMax : Bool} {a b : Value} (h : (sideOf isMax).holds a b = true)
    (h' : (sideOf isMax).holds b a = true) : a = b := by
  rw [← Value.cmp_eq]
  revert h h'
  cases isMax <;> simp only [sideOf, Rel.holds, Bool.false_eq_true, ↓reduceIte, Value.cmp_swap b a] <;> cases a.cmp b <;> simp

theorem not_gt {a b : Value} : a.cmp b ≠ .gt ↔ (a.cmp b).isLE := by cases a.cmp b <;> simp

theorem not_lt {a b : Value} : a.cmp b ≠ .lt ↔ (b.cmp a).isLE := by
  rw [Value.cmp_swap b a]; cases a.cmp b <;> simp

theorem side_trans {isMax : Bool} {a b c : Value} (h : (sideOf isMax).holds a b = true)
    (h' : (sideOf isMax).holds b c = true) : (sideOf isMax).holds a c = true := by
  revert h h'
  cases isMax <;> simp only [sideOf, Rel.holds, decide_eq_true_eq, not_gt, not_lt, Bool.false_eq_true, ↓reduceIte]
  · exact fun h h' => Value.cmp_trans _ _ _ h' h
  · exact Value.cmp_trans _ _ _

/-- A strict cut is the opposite of the other side. -/
theorem cut_strict (isMax : Bool) (a b : Value) :
    (cutRel isMax true).holds a b = !(sideOf isMax).holds a b := by
  cases isMax <;> simp [cutRel, sideOf, Rel.holds]

theorem cut_weak (isMax : Bool) (a b : Value) : (cutRel isMax false).holds a b = (sideOf isMax).holds b a := by
  cases isMax <;> simp only [cutRel, sideOf, Rel.holds, Bool.false_eq_true, ↓reduceIte, Value.cmp_swap b a] <;> cases a.cmp b <;> simp

/-- What is better than a term that is good enough is good enough too. -/
theorem cut_mono {isMax strict : Bool} {w v b : Value} (h : (cutRel isMax strict).holds w b = true)
    (h' : (sideOf isMax).holds w v = true) : (cutRel isMax strict).holds v b = true := by
  cases strict
  · rw [cut_weak] at h ⊢
    exact side_trans h h'
  · rw [cut_strict, Bool.not_eq_true'] at h ⊢
    refine Bool.eq_false_iff.2 fun hn => ?_
    rw [side_trans h' hn] at h
    cases h

abbrev Best (isMax : Bool) := Extreme (sideOf isMax) (emptyOf isMax)

theorem best_unique {isMax : Bool} {T : Value → Prop} {v w : Value} (hv : Best isMax T v) (hw : Best isMax T w) :
    v = w := by
  have le : ∀ {v w}, Best isMax T v → Best isMax T w → (sideOf isMax).holds v w = true := by
    rintro v w ⟨rfl | ⟨t, ht, hf⟩, _⟩ hw
    · exact side_empty _ _
    · exact hw.2 t v ht hf
  exact side_antisymm (le hv hw) (le hw hv)

theorem best_of_list (isMax : Bool) (e : Value) : ∀ xs : List Value,
    ∃ v, (v = e ∨ v ∈ xs) ∧ ∀ w ∈ xs, (sideOf isMax).holds w v = true
  | [] => ⟨e, .inl rfl, by simp⟩
  | x :: xs => by
    obtain ⟨v, hv, h⟩ := best_of_list isMax e xs
    by_cases hx : (sideOf isMax).holds x v = true
    · exact ⟨v, hv.imp id (List.mem_cons_of_mem _), List.forall_mem_cons.2 ⟨hx, h⟩⟩
    · exact ⟨x, .inr List.mem_cons_self,
        List.forall_mem_cons.2 ⟨side_refl _ _, fun w hw => side_trans (h w hw) (side_total hx)⟩⟩

open Classical in
theorem best_exists (isMax : Bool) {T : Value → Prop} {all : List Value} (h : ∀ t, T t → t ∈ all) :
    ∃ v, Best isMax T v := by
  obtain ⟨v, hv, hb⟩ := best_of_list isMax (emptyOf isMax) ((all.filter fun t => decide (T t)).filterMap firstOf)
  simp only [List.mem_filterMap, List.mem_filter, decide_eq_true_eq] at hv hb
  exact ⟨v, hv.imp id fun ⟨t, ⟨_, ht⟩, hf⟩ => ⟨t, ht, hf⟩, fun t w ht hf => hb w ⟨t, ⟨h t ht, ht⟩, hf⟩⟩

theorem best_cut {isMax : Bool} {T : Value → Prop} {v : Value} (hv : Best isMax T v) (strict : Bool) (b : Value) :
    (cutRel isMax strict).holds v b = true ↔ (cutRel isMax strict).holds (emptyOf isMax) b = true ∨
      ∃ t w, T t ∧ firstOf t = some w ∧ (cutRel isMax strict).holds w b = true := by
  constructor
  · intro h
    rcases hv.1 with rfl | ⟨t, ht, hf⟩
    · exact .inl h
    · exact .inr ⟨t, v, ht, hf, h⟩
  · rintro (h | ⟨t, w, ht, hf, h⟩)
    · exact cut_mono h (side_empty _ _)
    · exact cut_mono h (hv.2 t w ht hf)

/-- `(b, strict, k)` says whether the best is at least as good as `k`, or better. -/
abbrev Cut := Bool × Bool × Value

def Cut.ok (isMax : Bool) (v : Value) (c : Cut) : Prop := (cutRel isMax c.2.1).holds v c.2.2 = true ↔ c.1 = true

/-- The ways to meet a guard. -/
def Rel.cuts (isMax : Bool) (rel : Rel) (b : Value) : List (List Cut) :=
  match rel, isMax with
  | .eq, _ => [[(true, false, b), (false, true, b)]]
  | .ne, _ => [[(false, false, b)], [(true, true, b)]]
  | .ge, true | .le, false => [[(true, false, b)]]
  | .gt, true | .lt, false => [[(true, true, b)]]
  | .lt, true | .gt, false => [[(false, false, b)]]
  | .le, true | .ge, false => [[(false, true, b)]]

theorem Rel.cuts_spec (isMax : Bool) (v : Value) (rel : Rel) (b : Value) :
    rel.holds v b = true ↔ ∃ way ∈ rel.cuts isMax b, ∀ x ∈ way, Cut.ok isMax v x := by
  have e := Value.cmp_eq v b
  cases h : v.cmp b with
  | eq =>
    cases e.1 h
    cases rel <;> cases isMax <;> simp [Rel.holds, Rel.cuts, Cut.ok, cutRel, h]
  | _ =>
    have n : v ≠ b := fun x => by rw [e.2 x] at h; cases h
    cases rel <;> cases isMax <;> simp [Rel.holds, Rel.cuts, Cut.ok, cutRel, h, n]

/-- The elements that are good enough. -/
def goodEnough (isMax strict : Bool) (b : Value) (els : List (Value × List GLit)) : List (Value × List GLit) :=
  els.filter fun e => (firstOf e.1).any fun w => (cutRel isMax strict).holds w b

/-- What a cut asks of the elements, or `none` if it can't be met. -/
def settleCut (sure : List GLit → Bool) (isMax : Bool) (els : List (Value × List GLit)) (c : Cut) : Option (List BLit) :=
  if (cutRel isMax c.2.1).holds (emptyOf isMax) c.2.2 then if c.1 then some [] else none
  else
    let els := goodEnough isMax c.2.1 c.2.2 els
    let (base, rest) := splitSure sure (Fold.weight .count) els
    let ws := rest.map (Fold.weight .count)
    settleWay .count els (base + lowSum ws) (base + highSum ws) [(c.1, 1)]

theorem total_count {T : Value → Prop} {n : Int} (h : Total (Fold.weight .count) T n) : 1 ≤ n ↔ ∃ t, T t := by
  obtain ⟨all, _, hm, rfl⟩ := h
  have len : ∀ xs : List Value, (xs.map (Fold.weight .count)).sum = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Fold.weight, List.length_cons]; omega
  rw [len]
  cases all with
  | nil => simpa using fun t ht => by simpa using (hm t).2 ht
  | cons x xs => exact ⟨fun _ => ⟨x, (hm x).1 List.mem_cons_self⟩, fun _ => by simp only [List.length_cons]; omega⟩

theorem settleCut_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {isMax : Bool}
    {els : List (Value × List GLit)} {v : Value} {fold : Fold} {k : Int} (hv : Best isMax (FAgg.counts ⟨fold, els, k⟩ S I) v)
    (c : Cut) : Cut.ok isMax v c ↔ ∃ ys, settleCut sure isMax els c = some ys ∧ MetAt S I ys := by
  obtain ⟨holds, strict, b⟩ := c
  simp only [Cut.ok, best_cut hv, settleCut]
  split
  · next h => cases holds <;> simp [h, MetAt]
  · next h =>
    obtain ⟨n, hn⟩ := FAgg.total_all .count (goodEnough isMax strict b els) S I
    rw [← settle_spec hs hn]
    simp only [List.mem_singleton, forall_eq, Least.ok, total_count (hn 0), h, Bool.false_eq_true, false_or]
    refine iff_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨t, w, ⟨cond, hm, hh⟩, hf, hw⟩
      exact ⟨t, cond, List.mem_filter.2 ⟨hm, by simpa [hf] using hw⟩, hh⟩
    · rintro ⟨t, cond, hm, hh⟩
      obtain ⟨hm, hw⟩ := List.mem_filter.1 hm
      obtain ⟨w, hf, hw⟩ := (Option.any_eq_true _ _).1 hw
      exact ⟨t, w, ⟨cond, hm, hh⟩, hf, hw⟩

def settleCuts (sure : List GLit → Bool) (isMax : Bool) (els : List (Value × List GLit)) : List Cut → Option (List BLit)
  | [] => some []
  | c :: cs => match settleCut sure isMax els c, settleCuts sure isMax els cs with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

theorem settleCuts_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {isMax : Bool}
    {els : List (Value × List GLit)} {v : Value} {fold : Fold} {k : Int}
    (hv : Best isMax (FAgg.counts ⟨fold, els, k⟩ S I) v) : ∀ way : List Cut,
    (∀ c ∈ way, Cut.ok isMax v c) ↔ ∃ ys, settleCuts sure isMax els way = some ys ∧ MetAt S I ys
  | [] => by simp [settleCuts, MetAt]
  | c :: cs => by
    rw [List.forall_mem_cons, settleCuts_spec hs hv cs, settleCut_spec hs hv c]
    simp only [settleCuts]
    cases settleCut sure isMax els c <;> cases settleCuts sure isMax els cs <;>
      simp only [reduceCtorEq, false_and, and_false, exists_false, Option.some.injEq, exists_eq_left', MetAt,
        List.forall_mem_append]

def bestWays (sure : List GLit → Bool) (sign : Sign) (isMax : Bool) (els : List (Value × List GLit))
    (guards : List (List (Rel × Value))) : List (List BLit) :=
  guards.flatMap fun gs => (sign.ways (Rel.cuts isMax) gs).filterMap (settleCuts sure isMax els)

theorem bestWays_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {sign : Sign}
    {fold : Fold} {isMax : Bool} (hf : ∀ T v, fold.Gives T v ↔ Best isMax T v) {els : List (Value × List GLit)}
    {guards : List (List (Rel × Value))} {elements : Value → List GLit → Prop}
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond) :
    (∃ ys ∈ bestWays sure sign isMax els guards, MetAt S I ys) ↔
      ∃ gs ∈ guards, (GAgg.mk sign fold elements gs).meets S I := by
  obtain ⟨v, hv⟩ := best_exists isMax (T := FAgg.counts ⟨fold, els, 0⟩ S I) (all := tuplesOf els)
    fun t ⟨c, h, _⟩ => mem_tuplesOf.2 ⟨c, h⟩
  have holds : ∀ gs, (GAgg.mk sign fold elements gs).meets S I ↔
      ∃ way ∈ sign.ways (Rel.cuts isMax) gs, ∀ y ∈ way, Cut.ok isMax v y := fun gs =>
    GAgg.meets_iff (x := ⟨sign, fold, elements, gs⟩) (v := v)
      (by simp only [same_counts fold he, hf]; exact fun w => ⟨fun hw => best_unique hw hv, fun e => e ▸ hv⟩)
      (Rel.cuts_spec isMax v)
  simp only [holds, settleCuts_spec hs hv, bestWays, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨ys, ⟨gs, hg, way, hw, h⟩, o⟩
    exact ⟨gs, hg, way, hw, ys, h, o⟩
  · rintro ⟨gs, hg, way, hw, ys, h, o⟩
    exact ⟨ys, ⟨gs, hg, way, hw, h⟩, o⟩

/-- The terms that may be the best: none that is worse than one that is sure to be there. -/
def bestOf (sure : List GLit → Bool) (isMax : Bool) (els : List (Value × List GLit)) : List Value :=
  let there := (els.filter fun e => sure e.2).filterMap fun e => firstOf e.1
  (Std.HashSet.ofList (emptyOf isMax :: els.filterMap fun e => firstOf e.1)).toList.filter fun v =>
    there.all fun w => (sideOf isMax).holds w v

theorem bestOf_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {isMax : Bool}
    {els : List (Value × List GLit)} {v : Value} {fold : Fold} {k : Int}
    (hv : Best isMax (FAgg.counts ⟨fold, els, k⟩ S I) v) : v ∈ bestOf sure isMax els := by
  simp only [bestOf, List.mem_filter, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem,
    List.mem_cons, List.mem_filterMap, List.all_eq_true]
  constructor
  · rcases hv.1 with h | ⟨t, ⟨c, hm, _⟩, hf⟩
    · exact .inl h
    · exact .inr ⟨_, hm, hf⟩
  · rintro w ⟨⟨t, c⟩, ⟨hm, hc⟩, hf⟩
    exact hv.2 t w ⟨c, hm, hs c hc⟩ hf

/-! ## Any aggregate -/

/-- What an aggregate may come to. -/
def valuesOf (sure : List GLit → Bool) (fold : Fold) (els : List (Value × List GLit)) : Option (List Value) :=
  match fold with
  | .min => some (bestOf sure false els)
  | .max => some (bestOf sure true els)
  | .all => none
  | fold => (totalsOf sure fold els).map fun all => all.map .num

theorem valuesOf_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {fold : Fold}
    {els : List (Value × List GLit)} {k : Int} {v : Value} (h : fold.Gives (FAgg.counts ⟨fold, els, k⟩ S I) v)
    {all : List Value} (ha : valuesOf sure fold els = some all) : v ∈ all := by
  have sum : ∀ {fold : Fold}, (∃ n, v = .num n ∧ Total fold.weight (FAgg.counts ⟨fold, els, k⟩ S I) n) →
      (totalsOf sure fold els).map (fun all => all.map Value.num) = some all → v ∈ all := by
    rintro fold ⟨n, rfl, hn⟩ ha
    obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact List.mem_map_of_mem (totalsOf_spec hs hn hns)
  cases fold with
  | min => cases ha; exact bestOf_spec (isMax := false) hs h
  | max => cases ha; exact bestOf_spec (isMax := true) hs h
  | count => exact sum h ha
  | sum => exact sum h ha
  | sumPlus => exact sum h ha
  | all => cases ha

/-- All ways to make an aggregate with these elements hold. `.all` isn't for this. -/
def aggWays (sure : List GLit → Bool) (sign : Sign) (fold : Fold) (els : List (Value × List GLit))
    (guards : List (List (Rel × Value))) : List (List BLit) :=
  match fold with
  | .min => bestWays sure sign false els guards
  | .max => bestWays sure sign true els guards
  | .all => []
  | fold => sumWays sure sign fold els guards

theorem aggWays_spec {sure : List GLit → Bool} {S I : Model} (hs : ∀ c, sure c = true → HoldsAt S I c) {sign : Sign}
    {fold : Fold} (hf : fold ≠ .all) {els : List (Value × List GLit)} {guards : List (List (Rel × Value))}
    {elements : Value → List GLit → Prop}
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond) :
    (∃ ys ∈ aggWays sure sign fold els guards, MetAt S I ys) ↔
      ∃ gs ∈ guards, (GAgg.mk sign fold elements gs).meets S I := by
  cases fold with
  | min => exact bestWays_spec hs (fun _ _ => Iff.rfl) he
  | max => exact bestWays_spec hs (fun _ _ => Iff.rfl) he
  | count => exact sumWays_spec hs rfl he
  | sum => exact sumWays_spec hs rfl he
  | sumPlus => exact sumWays_spec hs rfl he
  | all => exact absurd rfl hf

/-! ## Which set to read them in -/

/-- Says how each has to hold. An aggregate that may depend on its own rule's head has to be true in a smaller set too. -/
def tag (isSmaller : Bool) (ys : List BLit) : List ALit :=
  ys.map fun y => (if y.1 then if isSmaller then .pos else .nneg else .neg, y.2)

theorem allMet_tag {S I : Model} {ys : List BLit} : AllMet S I (tag false ys) ↔ MetAt I I ys := by
  simp only [AllMet, MetAt, tag, List.forall_mem_map]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  obtain ⟨_ | _, y⟩ := y <;> simp [ALit.holds]

/-- It has no negative numbers. -/
def FAgg.isPositive (x : FAgg) : Bool := x.elements.all fun e => 0 ≤ x.fold.weight e.1

theorem sum_filter_le {w : Value → Int} {p q : Value → Bool} (hpq : ∀ t, p t = true → q t = true) :
    ∀ (ts : List Value), (∀ t ∈ ts, 0 ≤ w t) → ((ts.filter p).map w).sum ≤ ((ts.filter q).map w).sum
  | [], _ => by simp
  | t :: ts, h => by
    have ih := sum_filter_le hpq ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    have := hpq t
    simp only [List.filter_cons]
    cases hp : p t <;> cases hq : q t <;> simp_all <;> omega

theorem FAgg.holds_mono_at {x : FAgg} (hx : x.isPositive = true) {S T I : Model} (hS : ∀ a, S a → T a) (h : x.holds S I) :
    x.holds T I := by
  classical
  rw [FAgg.holds_iff] at h ⊢
  refine Int.le_trans h (sum_filter_le (fun t ht => ?_) _ fun t ht => ?_)
  · simp only [decide_eq_true_eq] at ht ⊢
    obtain ⟨cond, hm, hh⟩ := ht
    exact ⟨cond, hm, hh.mono hS⟩
  · obtain ⟨cond, hm⟩ := mem_tuplesOf.1 ht
    simp only [FAgg.isPositive, List.all_eq_true, decide_eq_true_eq] at hx
    exact hx _ hm

theorem FAgg.holds_mono {x : FAgg} (hx : x.isPositive = true) {S I : Model} (hS : ∀ a, S a → I a) (h : x.holds S I) :
    x.holds I I := FAgg.holds_mono_at hx hS h

theorem allMet_tag_smaller {S I : Model} (hS : ∀ a, S a → I a) {ys : List BLit}
    (hp : (ys.all fun y => y.2.isPositive) = true) : AllMet S I (tag true ys) ↔ MetAt S I ys ∧ MetAt I I ys := by
  simp only [AllMet, MetAt, tag, List.forall_mem_map, ← forall_and]
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  have hp := List.all_eq_true.1 hp y hy
  obtain ⟨_ | _, y⟩ := y
  · simp only [ALit.holds, Bool.false_eq_true, ↓reduceIte, iff_false]
    exact ⟨fun h => ⟨fun h' => h (FAgg.holds_mono hp hS h'), h⟩, fun h => h.2⟩
  · simp [ALit.holds]

/-- The one way to make a recursive aggregate hold, if there is one. With a second way, or with negative numbers, it
might need a smaller set for one reason and the answer for another, so this gives `none`. -/
def smallerWays (fold : Fold) (els : List (Value × List GLit)) (guards : List (List (Rel × Value))) :
    Option (List (List ALit)) :=
  let ways := aggWays (·.isEmpty) .pos fold els guards
  if guards.length ≤ 1 && ways.length ≤ 1 && ways.all (·.all fun y => y.2.isPositive) then some (ways.map (tag true))
  else none

theorem holdsAt_of_isEmpty {S I : Model} (c : List GLit) (h : c.isEmpty = true) : HoldsAt S I c := by
  rw [List.isEmpty_iff.1 h]
  simp [HoldsAt]

theorem eq_of_short {α} {xs : List α} (h : xs.length ≤ 1) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) : x = y := by
  match xs, h with
  | [z], _ => rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]

theorem smallerWays_some {fold : Fold} (hf : fold ≠ .all) {els : List (Value × List GLit)} {guards : List (List (Rel × Value))}
    {all : List (List ALit)} (h : smallerWays fold els guards = some all) {S I : Model}
    {elements : Value → List GLit → Prop}
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond) :
    (∃ gs ∈ guards, (GAgg.mk .pos fold elements gs).meets S I) → ∃ ys, ys ∈ all := by
  intro hg
  simp only [smallerWays] at h
  split at h
  case isFalse => cases h
  cases h
  obtain ⟨ys, hy, _⟩ := (aggWays_spec holdsAt_of_isEmpty hf he).2 hg
  exact ⟨_, List.mem_map_of_mem hy⟩

theorem smallerWays_spec {fold : Fold} (hf : fold ≠ .all) {els : List (Value × List GLit)} {guards : List (List (Rel × Value))}
    {all : List (List ALit)} (h : smallerWays fold els guards = some all) {S I : Model} (hS : ∀ a, S a → I a)
    {elements : Value → List GLit → Prop}
    (he : ∀ t, (∃ cond, elements t cond ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond)
    (he' : ∀ t, (∃ cond, elements t cond ∧ HoldsAt I I cond) ↔ ∃ cond, (t, cond) ∈ els ∧ HoldsAt I I cond) :
    (∃ ys ∈ all, AllMet S I ys) ↔ ∃ gs ∈ guards, (GAgg.mk .pos fold elements gs).holds S I := by
  simp only [smallerWays] at h
  split at h
  case isFalse => cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hg, hw⟩, hp⟩ := hc
  have hp := List.all_eq_true.1 hp
  have one := aggWays_spec (sign := .pos) (fold := fold) (guards := guards) holdsAt_of_isEmpty hf he
  have two := aggWays_spec (sign := .pos) (fold := fold) (guards := guards) holdsAt_of_isEmpty hf he'
  have holds : ∀ gs, (GAgg.mk .pos fold elements gs).holds S I ↔
      (GAgg.mk .pos fold elements gs).meets I I ∧ (GAgg.mk .pos fold elements gs).meets S I := fun gs => by
    simp [GAgg.holds_iff_meets]
  simp only [List.mem_map, holds]
  constructor
  · rintro ⟨_, ⟨ys, hy, rfl⟩, o⟩
    obtain ⟨o1, o2⟩ := (allMet_tag_smaller hS (hp ys hy)).1 o
    obtain ⟨gs, hm, h1⟩ := one.1 ⟨ys, hy, o1⟩
    obtain ⟨gs', hm', h2⟩ := two.1 ⟨ys, hy, o2⟩
    cases eq_of_short hg hm hm'
    exact ⟨gs, hm, h2, h1⟩
  · rintro ⟨gs, hm, h2, h1⟩
    obtain ⟨ys, hy, o1⟩ := one.2 ⟨gs, hm, h1⟩
    obtain ⟨ys', hy', o2⟩ := two.2 ⟨gs, hm, h2⟩
    cases eq_of_short hw hy hy'
    exact ⟨_, ⟨ys, hy, rfl⟩, (allMet_tag_smaller hS (hp ys hy)).2 ⟨o1, o2⟩⟩

end Grounding
