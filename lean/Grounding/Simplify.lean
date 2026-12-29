import Grounding.Finite

/-!
# A normal form for finite ground programs

Grounders simplify what they write by different amounts. So the checker brings both programs to one form: it finds atoms
`K` that are in every answer and `U` that may be in some, removes the literals that these settle, and sorts the rest.
-/

namespace Grounding

/-! ## Bounds on every answer -/

/-- What remains of a body's literal, given atoms `K` that are true and that none but `U` are. -/
inductive Status where
  | true | false | open
deriving DecidableEq

def status (K U : Atoms) (l : GLit) : Status :=
  match l.sign with
  | .neg => if K.contains l.atom then .false else if U.contains l.atom then .open else .true
  | _ => if K.contains l.atom then .true else if U.contains l.atom then .open else .false

/-- Both a set `S` and the answer `I` that it is part of lie between the bounds. -/
structure Span (K U : Atoms) (S I : Model) : Prop where
  low : ∀ a ∈ K, S a
  sub : ∀ a, S a → I a
  high : ∀ a, I a → a ∈ U

theorem Span.whole {K U : Atoms} {S I : Model} (h : Span K U S I) : Span K U I I :=
  ⟨fun a ha => h.sub a (h.low a ha), fun _ h => h, h.high⟩

theorem status_true_at {K U : Atoms} {l : GLit} {S I : Model} (w : Span K U S I)
    (h : status K U l = .true) : l.holdsAt S I := by
  obtain ⟨s, a⟩ := l
  have h1 := w.low a
  have h2 := w.whole.low a
  have h3 := w.high a
  cases s <;> simp only [status] at h <;> split at h <;> try split at h
  all_goals simp_all [GLit.holdsAt, GLit.holds]

theorem status_false_at {K U : Atoms} {l : GLit} {S I : Model} (w : Span K U S I)
    (h : status K U l = .false) : ¬ l.holdsAt S I := by
  obtain ⟨s, a⟩ := l
  have h2 := w.whole.low a
  have h3 := w.high a
  have h4 := w.sub a
  cases s <;> simp only [status] at h <;> split at h <;> try split at h
  all_goals simp_all [GLit.holdsAt, GLit.holds]

/-- No literal of the body is false. -/
def isLive (K U : Atoms) (body : List GLit) : Bool := body.all fun l => status K U l ≠ .false

/-- A rule that shows an atom to be true: all but its positive literals are. -/
def isSure (K U : Atoms) (r : GRule) : Bool :=
  !r.free && r.body.all fun l => l.sign = .pos || status K U l = .true

structure Bounds (F : AFGround) (K U : Atoms) : Prop where
  /-- Between the bounds, all of `K` is in each set that is closed under the rules. -/
  derives : ∀ S I : Model, (∀ a, S a → I a) → (∀ a ∈ K, I a) → (∀ a, I a → a ∈ U) → Closed (F.read S I) I S → ∀ a ∈ K, S a
  bounds : ∀ I : Model, F.Stable I → (∀ a ∈ K, I a) ∧ ∀ a, I a → a ∈ U
  /-- A rule that holds there derives something in `U`. -/
  closed : ∀ S I : Model, Span K U S I → ∀ r xs, (r, xs) ∈ F.rules → AllMet S I xs → HoldsAt S I r.body → r.head ∈ U

def heads (F : AFGround) : Atoms := Std.HashSet.ofList (F.rules.map (·.1.head))

theorem mem_heads {F : AFGround} {r : GRule} {xs : List ALit} (h : (r, xs) ∈ F.rules) : r.head ∈ heads F := by
  simp only [heads, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  exact ⟨_, h, rfl⟩

theorem Bounds.start (F : AFGround) : Bounds F ∅ (heads F) where
  derives := by simp
  bounds := fun I st => ⟨by simp, st.induct (· ∈ heads F) fun _ _ hr _ _ _ => mem_heads hr⟩
  closed := fun _ _ _ _ _ hr _ _ => mem_heads hr

theorem nodup_toList {α} [DecidableEq α] [Hashable α] (s : Std.HashSet α) : s.toList.Nodup :=
  Std.HashSet.distinct_toList.imp fun h => by simpa using h

theorem perm_of_same {α} [DecidableEq α] : ∀ {as bs : List α}, as.Nodup → bs.Nodup → (∀ a, a ∈ as ↔ a ∈ bs) →
    List.Perm as bs
  | [], bs, _, _, h => by
    have : bs = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (h a).2 ha
    rw [this]
  | a :: as, bs, ha, hb, h => by
    rw [List.nodup_cons] at ha
    have hm : a ∈ bs := (h a).1 List.mem_cons_self
    refine ((perm_of_same ha.2 (hb.erase a) fun x => ?_).cons a).trans (List.perm_cons_erase hm).symm
    rw [hb.mem_erase_iff, ← h x, List.mem_cons]
    constructor
    · exact fun hx => ⟨by rintro rfl; exact ha.1 hx, .inr hx⟩
    · exact fun hx => hx.2.resolve_left hx.1

theorem perm_sum : ∀ {as bs : List Int}, List.Perm as bs → as.sum = bs.sum := by
  intro as bs h
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sum_nonzero {w : Value → Int} : ∀ (as : List Value),
    (as.map w).sum = ((as.filter fun a => w a ≠ 0).map w).sum
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons, sum_nonzero as]
    · next h =>
      rw [sum_nonzero as]
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at h
      omega

/-- Only what isn't zero matters to a sum. -/
theorem sum_congr {w : Value → Int} {as bs : List Value} (ha : as.Nodup) (hb : bs.Nodup)
    (h : ∀ t, w t ≠ 0 → (t ∈ as ↔ t ∈ bs)) : (as.map w).sum = (bs.map w).sum := by
  rw [sum_nonzero as, sum_nonzero bs]
  refine perm_sum ((perm_of_same (ha.filter _) (hb.filter _) fun t => ?_).map w)
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(h t h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h t h2).2 h1, h2⟩⟩

/-- The tuples of these elements, each once. -/
def tuplesOf (elements : List (Value × List GLit)) : List Value := (Std.HashSet.ofList (elements.map (·.1))).toList

theorem mem_tuplesOf {elements : List (Value × List GLit)} {t : Value} :
    t ∈ tuplesOf elements ↔ ∃ cond, (t, cond) ∈ elements := by
  simp only [tuplesOf, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨⟨_, c⟩, h, e⟩ => ⟨c, e ▸ h⟩, fun ⟨c, h⟩ => ⟨_, h, rfl⟩⟩

theorem nodup_tuplesOf (elements : List (Value × List GLit)) : (tuplesOf elements).Nodup := nodup_toList _

open Classical in
noncomputable def FAgg.total (x : FAgg) (S I : Model) : Int :=
  (((tuplesOf x.elements).filter fun t => decide (x.counts S I t)).map x.fold.weight).sum

open Classical in
theorem total_iff {w : Value → Int} {T : Value → Prop} {all : List Value} (hd : all.Nodup) (h : ∀ t, T t → t ∈ all)
    (n : Int) : Total w T n ↔ n = ((all.filter fun t => decide (T t)).map w).sum := by
  have mine : ∀ t, t ∈ all.filter (fun t => decide (T t)) ↔ T t := fun t => by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun ht => ⟨h t ht, ht⟩⟩
  constructor
  · rintro ⟨as, ha, hm, rfl⟩
    exact sum_congr ha (hd.filter _) fun t _ => (hm t).trans (mine t).symm
  · rintro rfl
    exact ⟨_, hd.filter _, mine, rfl⟩

theorem FAgg.holds_iff {x : FAgg} {S I : Model} : x.holds S I ↔ x.least ≤ x.total S I := by
  have h := total_iff (w := x.fold.weight) (T := x.counts S I) (nodup_tuplesOf x.elements)
    fun t ⟨c, h, _⟩ => mem_tuplesOf.2 ⟨c, h⟩
  exact ⟨fun ⟨n, hn, hl⟩ => by rw [(h n).1 hn] at hl; exact hl, fun hl => ⟨_, (h _).2 rfl, hl⟩⟩

def lowSum (ws : List Int) : Int := (ws.map (min · 0)).sum
def highSum (ws : List Int) : Int := (ws.map (max · 0)).sum

theorem sum_range {w : Value → Int} (p : Value → Bool) : ∀ (ts : List Value),
    lowSum (ts.map w) ≤ ((ts.filter p).map w).sum ∧ ((ts.filter p).map w).sum ≤ highSum (ts.map w)
  | [] => by simp [lowSum, highSum]
  | t :: ts => by
    have ih := sum_range p ts (w := w)
    simp only [lowSum, highSum, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

theorem FAgg.le_highSum {x : FAgg} {S I : Model} (h : x.holds S I) {p : Value × List GLit → Bool}
    (hp : ∀ e ∈ x.elements, HoldsAt S I e.2 → p e = true) :
    x.least ≤ highSum ((tuplesOf (x.elements.filter p)).map x.fold.weight) := by
  classical
  obtain ⟨n, hn, hl⟩ := h
  rw [total_iff (nodup_tuplesOf (x.elements.filter p)) fun t ⟨c, h, hh⟩ =>
    mem_tuplesOf.2 ⟨c, List.mem_filter.2 ⟨h, hp _ h hh⟩⟩] at hn
  have := (sum_range (w := x.fold.weight) (fun t => decide (x.counts S I t)) (tuplesOf (x.elements.filter p))).2
  omega

/-- What these rules derive, where some have to wait until enough atoms are there for their aggregates. -/
def deriveWith (ready : Atoms → List ALit → Bool) (rules : List (GRule × List ALit)) : Nat → Atoms → Atoms
  | 0, D => D
  | n + 1, D =>
    let D' := derive ((rules.filter fun x => ready D x.2).map (·.1))
    if D'.size = D.size then D' else deriveWith ready rules n D'

/-- After so many rounds, all of them are there. -/
def roundsFor (rules : List (GRule × List ALit)) : Nat := (rules.filter fun x => x.2.any (·.1 = .pos)).length + 1

/-- Whether the aggregates that are read in the smaller set may hold there, if it is part of `D`. -/
def mayHold (K U D : Atoms) (xs : List ALit) : Bool :=
  xs.all fun x => x.1 ≠ .pos || decide (x.2.least ≤ highSum ((tuplesOf (x.2.elements.filter fun e =>
    isLive K U e.2 && e.2.all fun l => l.sign ≠ .pos || D.contains l.atom)).map x.2.fold.weight))

theorem isLive_of {K U : Atoms} {S I : Model} (hK : ∀ a ∈ K, I a) (hS : ∀ a, S a → I a) (hU : ∀ a, I a → a ∈ U)
    {body : List GLit} (hb : HoldsAt S I body) : isLive K U body = true := by
  simp only [isLive, List.all_eq_true, decide_eq_true_eq]
  exact fun l hl hs => status_false_at ⟨hK, fun _ h => h, hU⟩ hs ((hb.mono hS) l hl)

theorem mayHold_of {K U D : Atoms} {S I : Model} (hK : ∀ a ∈ K, I a) (hS : ∀ a, S a → I a) (hU : ∀ a, I a → a ∈ U)
    (hD : ∀ a, S a → a ∈ D) {xs : List ALit} (hx : AllMet S I xs) : mayHold K U D xs = true := by
  simp only [mayHold, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rintro ⟨s, x⟩ hm
  by_cases hs : s = .pos
  · subst hs
    refine .inr (FAgg.le_highSum (hx _ hm).1 fun e _ hh => ?_)
    simp only [isLive_of hK hS hU hh, Bool.true_and, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Std.HashSet.contains_iff_mem]
    rintro ⟨s, a⟩ hl
    by_cases hs : s = .pos
    · subst hs
      exact .inr (hD a (hh _ hl))
    · exact .inl hs
  · exact .inl hs

/-- Better bounds, if they turn out to be. -/
def tighten (F : AFGround) (K U : Atoms) : Atoms × Atoms :=
  let K' := derive (F.plain.filter (isSure K U))
  let U' := deriveWith (mayHold K' U) (F.rules.filter fun x => isLive K' U x.1.body) (roundsFor F.rules) ∅
  if K.toList.all (K'.contains ·) && U'.toList.all (U.contains ·) && K'.toList.all (U'.contains ·) &&
      F.rules.all (fun r => !(isLive K' U r.1.body && fires U' r.1 && mayHold K' U U' r.2) || U'.contains r.1.head) then
    (K', U')
  else (K, U)

theorem Bounds.tighten {F : AFGround} {K U : Atoms} (b : Bounds F K U) :
    Bounds F (tighten F K U).1 (tighten F K U).2 := by
  simp only [Grounding.tighten]
  generalize hK' : derive (F.plain.filter (isSure K U)) = K'
  generalize deriveWith (mayHold K' U) (F.rules.filter fun x => isLive K' U x.1.body) (roundsFor F.rules) ∅ = U'
  split
  case isFalse => exact b
  case isTrue h =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Std.HashSet.contains_iff_mem, Std.HashSet.mem_toList] at h
    obtain ⟨⟨⟨hKK, hUU⟩, hKU⟩, hc⟩ := h
    have sure : ∀ S I : Model, (∀ a, S a → I a) → (∀ a ∈ K, I a) → (∀ a, I a → a ∈ U) → Closed (F.read S I) I S →
        ∀ a ∈ K', S a := by
      intro S I hS hK hU cl
      have w : Span K U S I := ⟨b.derives S I hS hK hU cl, hS, hU⟩
      rw [← hK']
      apply derive_sound
      intro r hr hp
      rw [List.mem_filter] at hr
      obtain ⟨hr, hs⟩ := hr
      simp only [isSure, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_true_eq] at hs
      refine cl r ⟨[], AFGround.mem_plain.1 hr, allMet_nil⟩ hp ?_ ?_ (by simp [hs.1])
      · intro a ha
        exact status_true_at w ((hs.2 _ ha).resolve_left (by simp))
      · intro a ha
        exact status_true_at w ((hs.2 _ ha).resolve_left (by simp))
    have closed : ∀ S I : Model, (∀ a ∈ K', I a) → (∀ a, S a → I a) → (∀ a, I a → a ∈ U) → (∀ a, S a → a ∈ U') →
        ∀ r xs, (r, xs) ∈ F.rules → AllMet S I xs → HoldsAt S I r.body → r.head ∈ U' := by
      intro S I hK hS hU hU' r xs hr hx hb
      rcases hc _ hr with h | h
      · have fire : fires U' r = true := by
          simp only [fires, List.all_eq_true]
          rintro ⟨s, a⟩ hm
          cases s <;> simp [isPos]
          exact hU' a (hb _ hm)
        rw [isLive_of hK hS hU hb, fire, mayHold_of hK hS hU hU' hx] at h
        cases h
      · exact h
    refine ⟨?_, ?_, ?_⟩
    · intro S I hS hK hU
      exact sure S I hS (fun a h => hK a (hKK a h)) (fun a h => hUU a (hU a h))
    · intro I st
      have old := b.bounds I st
      have low : ∀ a ∈ K', I a := sure I I (fun _ h => h) old.1 old.2 st.closed
      exact ⟨low, st.induct (· ∈ U') fun r xs hr hx hb _ =>
        closed _ I low (fun _ h => h.1) old.2 (fun _ h => h.2) r xs hr hx hb⟩
    · intro S I w
      exact closed S I w.whole.low w.sub (fun a h => hUU a (w.high a h)) fun a h => w.high a (w.sub a h)

def tightenAll (F : AFGround) : Nat → Atoms → Atoms → Atoms × Atoms
  | 0, K, U => (K, U)
  | n + 1, K, U =>
    let (K', U') := tighten F K U
    if K'.size = K.size ∧ U'.size = U.size then (K', U') else tightenAll F n K' U'

theorem Bounds.tightenAll {F : AFGround} : ∀ (n : Nat) {K U : Atoms}, Bounds F K U →
    Bounds F (tightenAll F n K U).1 (tightenAll F n K U).2
  | 0, _, _, b => b
  | n + 1, K, U, b => by
    simp only [Grounding.tightenAll]
    split
    · exact b.tighten
    · exact Bounds.tightenAll n b.tighten

/-! ## Removing what is settled -/

/-- Sorts and removes repetitions. Nothing relies on the order, which is that of the hashes. -/
def canon {α} [DecidableEq α] [Hashable α] (xs : List α) : List α :=
  (Std.HashSet.ofList xs).toList.mergeSort fun a b => hash a ≤ hash b

@[simp] theorem mem_canon {α} [DecidableEq α] [Hashable α] {xs : List α} {a : α} : a ∈ canon xs ↔ a ∈ xs := by
  simp [canon]

/-- It asks for an atom and for its absence. -/
def clashes (body : List GLit) : Bool :=
  body.any fun l => l.sign = .neg && (body.contains ⟨.pos, l.atom⟩ || body.contains ⟨.nneg, l.atom⟩)

theorem not_holds_of_clashes {body : List GLit} {S I : Model} (hS : ∀ a, S a → I a) (h : clashes body = true) :
    ¬ HoldsAt S I body := by
  intro hh
  simp only [clashes, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨s, a⟩, hm, rfl, h | h⟩ := h
  · exact hh _ hm (hS a (hh _ h))
  · exact hh _ hm (hh _ h)

/-- The literals that aren't settled, or `none` if they can't all be true. -/
def reduce (K U : Atoms) (body : List GLit) : Option (List GLit) :=
  if isLive K U body && !clashes body then some (canon (body.filter fun l => status K U l = .open)) else none

theorem reduce_none_at {K U : Atoms} {body : List GLit} {S I : Model} (w : Span K U S I)
    (h : reduce K U body = none) : ¬ HoldsAt S I body := by
  simp only [reduce] at h
  split at h
  · cases h
  · next hl =>
    by_cases hc : clashes body = true
    · exact not_holds_of_clashes w.sub hc
    simp only [hc, Bool.not_false, Bool.and_true] at hl
    simp only [isLive, List.all_eq_true, decide_eq_true_eq, Classical.not_forall, Classical.not_not] at hl
    obtain ⟨l, hm, hs⟩ := hl
    exact fun hh => status_false_at w hs (hh l hm)

theorem reduce_none {K U : Atoms} {body : List GLit} {I : Model} (hK : ∀ a ∈ K, I a) (hU : ∀ a, I a → a ∈ U)
    (h : reduce K U body = none) : ¬ Holds I body :=
  fun hh => reduce_none_at ⟨hK, fun _ h => h, hU⟩ h (holdsAt_same.2 hh)

theorem reduce_some {K U : Atoms} {body body' : List GLit} (h : reduce K U body = some body') :
    isLive K U body = true ∧ ∀ l, l ∈ body' ↔ l ∈ body ∧ status K U l = .open := by
  simp only [reduce] at h
  split at h
  · next hl =>
    cases h
    simp only [Bool.and_eq_true] at hl
    exact ⟨hl.1, by simp⟩
  · cases h

theorem settled_true {K U : Atoms} {body : List GLit} {l : GLit} (h : isLive K U body = true) (hl : l ∈ body)
    (ho : status K U l ≠ .open) : status K U l = .true := by
  simp only [isLive, List.all_eq_true, decide_eq_true_eq] at h
  have := h l hl
  cases hs : status K U l <;> simp_all

theorem holds_reduce_at {K U : Atoms} {body body' : List GLit} {S I : Model} (w : Span K U S I)
    (h : reduce K U body = some body') : HoldsAt S I body' ↔ HoldsAt S I body := by
  obtain ⟨hl, hm⟩ := reduce_some h
  constructor
  · intro hh l hb
    by_cases ho : status K U l = .open
    · exact hh l ((hm l).2 ⟨hb, ho⟩)
    · exact status_true_at w (settled_true hl hb ho)
  · intro hh l hb
    exact hh l ((hm l).1 hb).1

theorem holds_reduce {K U : Atoms} {body body' : List GLit} {I : Model} (hK : ∀ a ∈ K, I a)
    (hU : ∀ a, I a → a ∈ U) (h : reduce K U body = some body') : Holds I body' ↔ Holds I body := by
  rw [← holdsAt_same, ← holdsAt_same]
  exact holds_reduce_at ⟨hK, fun _ h => h, hU⟩ h

/-- The number of atoms in the elements. -/
def FCount.size (c : FCount) : Nat := (Std.HashSet.ofList (c.elements.map (·.1))).toList.length

theorem FCount.atLeast_le {c : FCount} {I : Model} {n : Nat} (h : AtLeast (c.toCount.chosen I) n) : n ≤ c.size := by
  obtain ⟨all, hd, hs, rfl⟩ := h
  refine List.Nodup.length_le_of_subset hd fun a ha => ?_
  obtain ⟨_, cond, he, _⟩ := hs a ha
  simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  exact ⟨(a, cond), he, rfl⟩

theorem atLeast_zero (S : Value → Prop) : AtLeast S 0 := ⟨[], by simp, by simp, rfl⟩

/-- The atoms that a choice counts in every answer. -/
def FCount.sure (K : Atoms) (c : FCount) : Nat :=
  (Std.HashSet.ofList ((c.elements.filter fun x => K.contains x.1 && x.2.isEmpty).map (·.1))).toList.length

theorem FCount.atLeast_sure {K : Atoms} {c : FCount} {I : Model} (hK : ∀ a ∈ K, I a) :
    AtLeast (c.toCount.chosen I) (c.sure K) := by
  refine ⟨_, ?_, fun a ha => ?_, rfl⟩
  · exact Std.HashSet.distinct_toList.imp fun h => by simpa using h
  · simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.isEmpty_iff, Std.HashSet.contains_iff_mem] at ha
    obtain ⟨⟨a', cond⟩, ⟨hm, hk, hc⟩, rfl⟩ := ha
    simp only at hc
    subst hc
    exact ⟨hK _ hk, [], hm, by simp [Holds]⟩

def numbersTo (n : Nat) : List Value := (List.range (n + 1)).map fun i : Nat => .num i

theorem mem_numbersTo {n i : Nat} (h : i ≤ n) : Value.num i ∈ numbersTo n := by
  simp only [numbersTo, List.mem_map, List.mem_range]
  exact ⟨i, by omega, rfl⟩

def keepsLower : Option Value → Value → Bool
  | none, _ => true
  | some v, n => Rel.holds .le v n

def keepsUpper : Option Value → Value → Bool
  | none, _ => true
  | some v, n => Rel.holds .le n v

/-- Whether some number of atoms is within the bounds, given that `sure` atoms are there and at most `size` can be. -/
def feasible (sure size : Nat) (lower upper : Option Value) : Bool :=
  keepsUpper upper (.num sure) && (numbersTo size).any fun n => keepsLower lower n && keepsUpper upper n

/-- The bounds, without those that are always kept. -/
def lowerForm (sure : Nat) (lower : Option Value) : Option Value :=
  if keepsLower lower (.num sure) then none else lower

def upperForm (size : Nat) (upper : Option Value) : Option Value :=
  if (numbersTo size).all (keepsUpper upper) then none else upper

/-- `Count.within`, for any set in place of the chosen atoms. -/
def Within (S : Value → Prop) (lower upper : Option Value) : Prop :=
  (∀ v, lower = some v → ∃ n, AtLeast S n ∧ Rel.holds .le v (.num n) = true) ∧
  (∀ v, upper = some v → ∀ n, AtLeast S n → Rel.holds .le (.num n) v = true)

theorem feasible_of_within {S : Value → Prop} {sure size : Nat} (hl : AtLeast S sure)
    (hs : ∀ n, AtLeast S n → n ≤ size) {lower upper : Option Value} (h : Within S lower upper) :
    feasible sure size lower upper = true := by
  have up : ∀ n, AtLeast S n → keepsUpper upper (.num n) = true := by
    intro n hn
    cases upper with
    | none => rfl
    | some v => exact h.2 v rfl n hn
  simp only [feasible, Bool.and_eq_true, List.any_eq_true]
  refine ⟨up _ hl, ?_⟩
  cases lower with
  | none => exact ⟨_, mem_numbersTo (hs _ hl), rfl, up _ hl⟩
  | some v =>
    obtain ⟨n, hn, hv⟩ := h.1 v rfl
    exact ⟨_, mem_numbersTo (hs n hn), hv, up n hn⟩

theorem within_form {S : Value → Prop} {sure size : Nat} (hl : AtLeast S sure)
    (hs : ∀ n, AtLeast S n → n ≤ size) (lower upper : Option Value) :
    Within S lower upper ↔ Within S (lowerForm sure lower) (upperForm size upper) := by
  refine and_congr ?_ ?_
  · simp only [lowerForm]
    split
    · next h =>
      simp only [reduceCtorEq, false_implies, implies_true, iff_true]
      rintro v rfl
      exact ⟨_, hl, h⟩
    · exact Iff.rfl
  · simp only [upperForm]
    split
    · next h =>
      simp only [reduceCtorEq, false_implies, implies_true, iff_true]
      rintro v rfl n hn
      simp only [List.all_eq_true] at h
      exact h _ (mem_numbersTo (hs n hn))
    · exact Iff.rfl

/-- The simplest form of a choice's bounds. -/
inductive CountForm where
  | nothing
  | forbid (body : List GLit)
  | count (c : FCount)

def reduceCount (K U : Atoms) (c : FCount) : CountForm :=
  match reduce K U c.body with
  | none => .nothing
  | some body =>
    let elements := canon (c.elements.filterMap fun (a, cond) => (reduce K U cond).map (a, ·))
    let d : FCount := ⟨body, c.lower, c.upper, elements⟩
    let lower := lowerForm (d.sure K) c.lower
    let upper := upperForm d.size c.upper
    if !feasible (d.sure K) d.size c.lower c.upper then .forbid body
    else if lower = none ∧ upper = none then .nothing
    else .count ⟨body, lower, upper, elements⟩

def CountForm.ok (I : Model) : CountForm → Prop
  | .nothing => True
  | .forbid body => ¬ Holds I body
  | .count c => Holds I c.body → c.toCount.within I

theorem reduceCount_ok {K U : Atoms} {c : FCount} {I : Model} (hK : ∀ a ∈ K, I a) (hU : ∀ a, I a → a ∈ U) :
    (Holds I c.body → c.toCount.within I) ↔ (reduceCount K U c).ok I := by
  simp only [reduceCount]
  split
  · next h => simpa [CountForm.ok] using fun hh => absurd hh (reduce_none hK hU h)
  · next body h =>
    generalize he : canon (c.elements.filterMap fun (a, cond) => (reduce K U cond).map (a, ·)) = elements
    have hbody := holds_reduce hK hU h
    have same : c.toCount.within I ↔ (FCount.toCount ⟨body, c.lower, c.upper, elements⟩).within I := by
      refine Count.within_congr rfl rfl fun a => ?_
      simp only [Count.chosen, FCount.toCount, ← he, mem_canon, List.mem_filterMap, Option.map_eq_some_iff]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨cond, hm, hh⟩
        cases hr : reduce K U cond with
        | none => exact absurd hh (reduce_none hK hU hr)
        | some cond' => exact ⟨cond', ⟨(a, cond), hm, cond', hr, rfl⟩, (holds_reduce hK hU hr).2 hh⟩
      · rintro ⟨cond', ⟨⟨a', cond⟩, hm, x, hr, hx⟩, hh⟩
        cases hx
        exact ⟨cond, hm, (holds_reduce hK hU hr).1 hh⟩
    rw [same, ← hbody]
    clear he same
    have hs : ∀ n, AtLeast ((FCount.toCount ⟨body, c.lower, c.upper, elements⟩).chosen I) n →
        n ≤ (FCount.mk body c.lower c.upper elements).size := fun n h => FCount.atLeast_le h
    have hl := FCount.atLeast_sure (c := ⟨body, c.lower, c.upper, elements⟩) hK
    generalize (FCount.mk body c.lower c.upper elements).size = size at hs ⊢
    generalize (FCount.mk body c.lower c.upper elements).sure K = sure at hl ⊢
    split
    · next hc =>
      simp only [CountForm.ok]
      refine ⟨fun hw hh => ?_, fun hn hh => absurd hh hn⟩
      have hf : feasible sure size c.lower c.upper = true := feasible_of_within hl hs (hw hh)
      rw [hf] at hc
      cases hc
    · split
      · next hn =>
        simp only [CountForm.ok, iff_true]
        intro _
        refine (within_form hl hs c.lower c.upper).2 ?_
        rw [hn.1, hn.2]
        simp [Within]
      · simp only [CountForm.ok]
        exact imp_congr_right fun _ => within_form hl hs c.lower c.upper

/-! ### Aggregates -/

/-- Every sum of some of these numbers, or `none` if there are too many. -/
def slowSums (limit : Nat) : List Int → Option (List Int)
  | [] => some [0]
  | w :: ws => match slowSums limit ws with
    | none => none
    | some all =>
      let more := (Std.HashSet.ofList (all ++ all.map (· + w))).toList
      if more.length ≤ limit then some more else none

theorem slowSums_spec {w : Value → Int} (p : Value → Bool) {limit : Nat} : ∀ {ts : List Value} {all : List Int},
    slowSums limit (ts.map w) = some all → ((ts.filter p).map w).sum ∈ all
  | [], all, h => by
    simp only [List.map_nil, slowSums, Option.some.injEq] at h
    simp [← h]
  | t :: ts, all, h => by
    simp only [List.map_cons, slowSums] at h
    split at h
    · cases h
    next rest hr =>
    split at h
    case isFalse => cases h
    cases h
    have ih := slowSums_spec p hr
    simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_append, List.mem_map,
      List.filter_cons]
    split
    · exact .inr ⟨_, ih, by simp only [List.map_cons, List.sum_cons]; omega⟩
    · exact .inl ih

def sumsOf (limit : Nat) (ws : List Int) : Option (List Int) :=
  match ws with
  | [] => some [0]
  | w :: rest =>
    if rest.all (· = w) then some ((List.range (rest.length + 2)).map fun i : Nat => i * w) else slowSums limit ws

theorem sum_same {w : Value → Int} (p : Value → Bool) (k : Int) : ∀ (ts : List Value), (∀ t ∈ ts, w t = k) →
    ∃ i : Nat, i ≤ ts.length ∧ ((ts.filter p).map w).sum = i * k
  | [], _ => ⟨0, by simp⟩
  | t :: ts, h => by
    obtain ⟨i, hi, e⟩ := sum_same p k ts fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.filter_cons, List.length_cons]
    split
    · refine ⟨i + 1, by omega, ?_⟩
      rw [List.map_cons, List.sum_cons, e, h t List.mem_cons_self]
      rw [Int.natCast_add, Int.add_mul]
      omega
    · exact ⟨i, by omega, e⟩

theorem sumsOf_spec {w : Value → Int} (p : Value → Bool) {limit : Nat} {ts : List Value} {all : List Int}
    (h : sumsOf limit (ts.map w) = some all) : ((ts.filter p).map w).sum ∈ all := by
  cases ts with
  | nil =>
    simp only [List.map_nil, sumsOf, Option.some.injEq] at h
    simp [← h]
  | cons t ts =>
    simp only [List.map_cons, sumsOf] at h
    split at h
    · next hs =>
      cases h
      simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq] at hs
      obtain ⟨i, hi, e⟩ := sum_same (w := w) p (w t) (t :: ts) (by
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · rfl
        · exact hs _ ⟨u, hu, rfl⟩)
      rw [e]
      simp only [List.mem_map, List.mem_range, List.length_map]
      exact ⟨i, by simp only [List.length_cons] at hi; omega, rfl⟩
    · exact slowSums_spec p (ts := t :: ts) h

/-- The least of the sums that is enough, so that equal conditions look the same. -/
def roundUp (sums : Option (List Int)) (high least : Int) : Int :=
  match sums with
  | none => least
  | some all => (all.filter (least ≤ ·)).foldl min high

theorem foldl_min_le : ∀ (xs : List Int) (b : Int), xs.foldl min b ≤ b ∧ ∀ x ∈ xs, xs.foldl min b ≤ x
  | [], b => by simp
  | y :: ys, b => by
    have ih := foldl_min_le ys (min b y)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro x (rfl | hx)
    · omega
    · exact ih.2 x hx

theorem le_foldl_min {l : Int} : ∀ (xs : List Int) (b : Int), l ≤ b → (∀ x ∈ xs, l ≤ x) → l ≤ xs.foldl min b
  | [], _, h, _ => h
  | y :: ys, b, h, hx => by
    have := hx y List.mem_cons_self
    exact le_foldl_min ys _ (by omega) fun x h => hx x (List.mem_cons_of_mem _ h)

theorem roundUp_spec {sums : Option (List Int)} {high least v : Int} (hh : least ≤ high)
    (hv : ∀ all, sums = some all → v ∈ all) : roundUp sums high least ≤ v ↔ least ≤ v := by
  simp only [roundUp]
  split
  · exact Iff.rfl
  · next all =>
    constructor
    · intro h
      have := le_foldl_min (all.filter (least ≤ ·)) high hh fun x hx => by simpa using (List.mem_filter.1 hx).2
      omega
    · intro h
      exact (foldl_min_le _ _).2 v (List.mem_filter.2 ⟨hv all rfl, by simpa using h⟩)

inductive AggForm where
  | settled (holds : Bool)
  | rest (x : FAgg)

/-- Takes out what is settled. -/
def reduceAgg (K U : Atoms) (x : FAgg) : AggForm :=
  let w := x.fold.weight
  let live := x.elements.filterMap fun (t, cond) => if w t = 0 then none else (reduce K U cond).map (t, ·)
  let sure := Std.HashSet.ofList ((live.filter (·.2.isEmpty)).map (·.1))
  let left := canon (live.filter fun e => !sure.contains e.1)
  let least := x.least - (sure.toList.map w).sum
  let ws := (tuplesOf left).map w
  if least ≤ lowSum ws then .settled true
  else if highSum ws < least then .settled false
  else .rest ⟨x.fold, left, roundUp (sumsOf 5000 ws) (highSum ws) least⟩

def AggForm.ok (S I : Model) : AggForm → Prop
  | .settled b => b = true
  | .rest x => x.holds S I

open Classical in
theorem reduceAgg_ok {K U : Atoms} {x : FAgg} {S I : Model} (span : Span K U S I) :
    x.holds S I ↔ (reduceAgg K U x).ok S I := by
  simp only [reduceAgg]
  generalize hw : x.fold.weight = w
  generalize hlive : x.elements.filterMap (fun (t, cond) => if w t = 0 then none else (reduce K U cond).map (t, ·)) = live
  generalize hsure : Std.HashSet.ofList ((live.filter (·.2.isEmpty)).map (·.1)) = sure
  generalize hleft : canon (live.filter fun e => !sure.contains e.1) = left
  have memLive : ∀ t c', (t, c') ∈ live ↔ w t ≠ 0 ∧ ∃ c, (t, c) ∈ x.elements ∧ reduce K U c = some c' := by
    intro t c'
    simp only [← hlive, List.mem_filterMap]
    constructor
    · rintro ⟨⟨t', c⟩, hm, h⟩
      split at h
      · cases h
      · next h0 =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, h, rfl, rfl⟩ := h
        exact ⟨h0, c, hm, h⟩
    · rintro ⟨h0, c, hm, h⟩
      exact ⟨(t, c), hm, by simp [h0, h]⟩
  have memSure : ∀ t, t ∈ sure ↔ (t, []) ∈ live := by
    intro t
    simp only [← hsure, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter, List.isEmpty_iff]
    exact ⟨fun ⟨⟨_, _⟩, ⟨h, e⟩, e'⟩ => by simp only at e e'; subst e e'; exact h, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
  have memLeft : ∀ t c, (t, c) ∈ left ↔ (t, c) ∈ live ∧ t ∉ sure := by
    intro t c
    simp only [← hleft, mem_canon, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, Std.HashSet.contains_iff_mem]
  -- Which tuples count, apart from those that add nothing.
  have counts : ∀ t, w t ≠ 0 → (x.counts S I t ↔ t ∈ sure ∨ ∃ c, (t, c) ∈ left ∧ HoldsAt S I c) := by
    intro t h0
    constructor
    · rintro ⟨c, hm, hh⟩
      cases hr : reduce K U c with
      | none => exact absurd hh (reduce_none_at span hr)
      | some c' =>
        by_cases hs : t ∈ sure
        · exact .inl hs
        · exact .inr ⟨c', (memLeft t c').2 ⟨(memLive t c').2 ⟨h0, c, hm, hr⟩, hs⟩, (holds_reduce_at span hr).2 hh⟩
    · rintro (h | ⟨c', h, hh⟩)
      · obtain ⟨_, c, hm, hr⟩ := (memLive t _).1 ((memSure t).1 h)
        exact ⟨c, hm, (holds_reduce_at span hr).1 (by simp [HoldsAt])⟩
      · obtain ⟨_, c, hm, hr⟩ := (memLive t _).1 ((memLeft t c').1 h).1
        exact ⟨c, hm, (holds_reduce_at span hr).1 hh⟩
  let p : Value → Bool := fun t => decide (∃ c, (t, c) ∈ left ∧ HoldsAt S I c)
  have total : x.total S I = (sure.toList.map w).sum + (((tuplesOf left).filter p).map w).sum := by
    rw [FAgg.total, hw, ← List.sum_append, ← List.map_append]
    refine sum_congr ((nodup_tuplesOf _).filter _) ?_ fun t h0 => ?_
    · refine List.nodup_append.2 ⟨nodup_toList _, (nodup_tuplesOf _).filter _, ?_⟩
      rintro a ha b hb rfl
      obtain ⟨c, h⟩ := mem_tuplesOf.1 (List.mem_filter.1 hb).1
      exact ((memLeft a c).1 h).2 (Std.HashSet.mem_toList.1 ha)
    · simp only [List.mem_filter, List.mem_append, Std.HashSet.mem_toList, decide_eq_true_eq, p, counts t h0]
      constructor
      · rintro ⟨_, h | ⟨c, h, hh⟩⟩
        · exact .inl h
        · exact .inr ⟨mem_tuplesOf.2 ⟨c, h⟩, c, h, hh⟩
      · rintro (h | ⟨_, h⟩)
        · obtain ⟨c, hm, _⟩ := (counts t h0).2 (.inl h)
          exact ⟨mem_tuplesOf.2 ⟨c, hm⟩, .inl h⟩
        · obtain ⟨c, hm, _⟩ := (counts t h0).2 (.inr h)
          exact ⟨mem_tuplesOf.2 ⟨c, hm⟩, .inr h⟩
  have range := sum_range p (tuplesOf left) (w := w)
  have start : x.holds S I ↔ x.least - (sure.toList.map w).sum ≤ (((tuplesOf left).filter p).map w).sum := by
    rw [FAgg.holds_iff, total]
    omega
  rw [start]
  split
  · simp only [AggForm.ok, iff_true]
    omega
  split
  · simp only [AggForm.ok, Bool.false_eq_true, iff_false]
    omega
  · next h _ =>
    simp only [AggForm.ok]
    rw [FAgg.holds_iff]
    have : FAgg.total ⟨x.fold, left, roundUp (sumsOf 5000 ((tuplesOf left).map w)) (highSum ((tuplesOf left).map w))
        (x.least - (sure.toList.map w).sum)⟩ S I = (((tuplesOf left).filter p).map w).sum := by
      simp only [FAgg.total, hw]
      rfl
    rw [this]
    exact (roundUp_spec (by omega) fun all h => sumsOf_spec p h).symm

/-- What an aggregate that is settled to be `b` says. -/
def AggForm.fits (S I : Model) (x : Sign × AggForm) : Prop :=
  match x.1 with
  | .pos => x.2.ok S I ∧ x.2.ok I I
  | .neg => ¬ x.2.ok I I
  | .nneg => x.2.ok I I

/-- The aggregates that aren't settled, or `none` if they can't all be as they should. -/
def reduceAggs (K U : Atoms) (xs : List ALit) : Option (List ALit) :=
  let forms := xs.map fun x => (x.1, reduceAgg K U x.2)
  if forms.any fun | (s, .settled b) => b != (s != .neg) | _ => false then none
  else
    let left := canon (forms.filterMap fun | (s, .rest x) => some (s, x) | _ => none)
    if left.any fun x => x.1 = .neg && (left.contains (.pos, x.2) || left.contains (.nneg, x.2)) then none else some left

theorem reduceAggs_forms {K U : Atoms} {xs : List ALit} {S I : Model} (w : Span K U S I) :
    AllMet S I xs ↔ ∀ f ∈ xs.map (fun x => (x.1, reduceAgg K U x.2)), AggForm.fits S I f := by
  simp only [AllMet, List.forall_mem_map]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  obtain ⟨s, x⟩ := x
  cases s <;> simp only [ALit.holds, AggForm.fits, reduceAgg_ok w, reduceAgg_ok w.whole]

theorem reduceAggs_none {K U : Atoms} {xs : List ALit} {S I : Model} (w : Span K U S I)
    (h : reduceAggs K U xs = none) : ¬ AllMet S I xs := by
  rw [reduceAggs_forms w]
  simp only [reduceAggs] at h
  generalize xs.map (fun x => (x.1, reduceAgg K U x.2)) = forms at h ⊢
  intro all
  split at h
  · next hs =>
    simp only [List.any_eq_true] at hs
    obtain ⟨⟨s, f⟩, hm, hs⟩ := hs
    have := all _ hm
    cases f with
    | rest => cases hs
    | settled b => cases s <;> cases b <;> simp_all [AggForm.ok, AggForm.fits]
  · split at h
    · next hs =>
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, mem_canon,
        List.mem_filterMap] at hs
      obtain ⟨⟨s, x⟩, ⟨⟨s1, f1⟩, h1, e1⟩, rfl, hs⟩ := hs
      cases f1 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      have h1 := all _ h1
      rcases hs with ⟨⟨s2, f2⟩, h2, e2⟩ | ⟨⟨s2, f2⟩, h2, e2⟩ <;>
        cases f2 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e2 <;> obtain ⟨rfl, rfl⟩ := e2
      · exact h1 (all _ h2).2
      · exact h1 (all _ h2)
    · cases h

theorem reduceAggs_some {K U : Atoms} {xs ys : List ALit} {S I : Model} (w : Span K U S I)
    (h : reduceAggs K U xs = some ys) : AllMet S I ys ↔ AllMet S I xs := by
  rw [reduceAggs_forms (xs := xs) w]
  simp only [reduceAggs] at h
  generalize xs.map (fun x => (x.1, reduceAgg K U x.2)) = forms at h ⊢
  split at h
  · cases h
  next hs =>
  split at h
  · cases h
  cases h
  simp only [Bool.not_eq_true, List.any_eq_false] at hs
  simp only [AllMet, mem_canon, List.mem_filterMap]
  constructor
  · rintro all ⟨s, f⟩ hm
    cases f with
    | rest x => exact all (s, x) ⟨_, hm, rfl⟩
    | settled b =>
      have := hs _ hm
      cases s <;> cases b <;> simp_all [AggForm.ok, AggForm.fits]
  · rintro all ⟨s, x⟩ ⟨⟨s', f⟩, hm, e⟩
    cases f <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact all _ hm

/-! ### Programs -/

def factRule (a : Value) : GRule := ⟨a, false, []⟩

def reduceRule (K U : Atoms) (r : GRule) : Option GRule :=
  if K.contains r.head || !U.contains r.head then none else (reduce K U r.body).map (⟨r.head, r.free, ·⟩)

def CountForm.forbidden? : CountForm → Option (List GLit)
  | .forbid body => some body
  | _ => none

def CountForm.count? : CountForm → Option FCount
  | .count c => some c
  | _ => none

/-- Simplifies a part and its aggregates, and leaves it out if either can't hold. -/
def reduceBoth {α β} (K U : Atoms) (f : α → Option β) (x : α × List ALit) : Option (β × List ALit) :=
  match f x.1, reduceAggs K U x.2 with
  | some y, some ys => some (y, ys)
  | _, _ => none

theorem reduceBoth_some {α β} {K U : Atoms} {f : α → Option β} {x : α × List ALit} {y : β} {ys : List ALit} :
    reduceBoth K U f x = some (y, ys) ↔ f x.1 = some y ∧ reduceAggs K U x.2 = some ys := by
  simp only [reduceBoth]
  split <;> simp_all

def simplify (K U : Atoms) (F : AFGround) : AFGround where
  rules := K.toList.map (fun a => (factRule a, [])) ++ F.rules.filterMap (reduceBoth K U (reduceRule K U))
  forbidden := F.forbidden.filterMap (reduceBoth K U (reduce K U)) ++
    F.counts.filterMap (reduceBoth K U fun c => (reduceCount K U c).forbidden?)
  counts := F.counts.filterMap (reduceBoth K U fun c => (reduceCount K U c).count?)

theorem simplify_fact {F : AFGround} {K U : Atoms} {S I : Model} (cl : Closed ((simplify K U F).read S I) I S) :
    ∀ a ∈ K, S a := fun a ha =>
  cl (factRule a) ⟨[], List.mem_append_left _ (List.mem_map.2 ⟨a, Std.HashSet.mem_toList.2 ha, rfl⟩), allMet_nil⟩
    (by simp [factRule]) (by simp [factRule]) (by simp [factRule]) (by simp [factRule])

/-- A rule of the simpler program is a fact, or comes from a rule. -/
theorem simplify_rule {F : AFGround} {K U : Atoms} {n : GRule} {ys : List ALit} (h : (n, ys) ∈ (simplify K U F).rules) :
    (∃ a ∈ K, n = factRule a ∧ ys = []) ∨
      ∃ r xs, (r, xs) ∈ F.rules ∧ reduceRule K U r = some n ∧ reduceAggs K U xs = some ys := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
    cases e
    exact .inl ⟨a, Std.HashSet.mem_toList.1 ha, rfl, rfl⟩
  · obtain ⟨⟨r, xs⟩, hr, e⟩ := List.mem_filterMap.1 h
    exact .inr ⟨r, xs, hr, reduceBoth_some.1 e⟩

/-- The positive, negative and doubly negated literals of a body, as `Closed` has them. -/
theorem holdsAt_iff {S I : Model} {body : List GLit} : HoldsAt S I body ↔
    (∀ a, ⟨.pos, a⟩ ∈ body → S a) ∧ (∀ a, ⟨.neg, a⟩ ∈ body → ¬ I a) ∧ ∀ a, ⟨.nneg, a⟩ ∈ body → I a := by
  constructor
  · exact fun h => ⟨fun a ha => h _ ha, fun a ha => h _ ha, fun a ha => h _ ha⟩
  · rintro ⟨h1, h2, h3⟩ ⟨_ | _ | _, a⟩ hl
    · exact h1 a hl
    · exact h2 a hl
    · exact h3 a hl

theorem closed_iff {F : AFGround} {S I : Model} : Closed (F.read S I) I S ↔
    ∀ r xs, (r, xs) ∈ F.rules → AllMet S I xs → HoldsAt S I r.body → (r.free = true → I r.head) → S r.head := by
  constructor
  · intro cl r xs hr hx hb hf
    obtain ⟨h1, h2, h3⟩ := holdsAt_iff.1 hb
    exact cl r ⟨xs, hr, hx⟩ h1 h2 h3 hf
  · rintro cl r ⟨xs, hr, hx⟩ h1 h2 h3 hf
    exact cl r xs hr hx (holdsAt_iff.2 ⟨h1, h2, h3⟩) hf

theorem simplify_closed {F : AFGround} {K U : Atoms} (b : Bounds F K U) {S I : Model} (w : Span K U S I) :
    Closed (F.read S I) I S ↔ Closed ((simplify K U F).read S I) I S := by
  rw [closed_iff, closed_iff]
  constructor
  · intro cl n ys hn hy hb hf
    rcases simplify_rule hn with ⟨a, ha, rfl, _⟩ | ⟨r, xs, hr, hrr, hx⟩
    · exact w.low a ha
    · simp only [reduceRule] at hrr
      split at hrr
      · cases hrr
      · simp only [Option.map_eq_some_iff] at hrr
        obtain ⟨body, hbody, rfl⟩ := hrr
        exact cl r xs hr ((reduceAggs_some w hx).1 hy) ((holds_reduce_at w hbody).1 hb) hf
  · intro cl r xs hr hx hb hf
    by_cases hk : r.head ∈ K
    · exact w.low _ hk
    cases hbody : reduce K U r.body with
    | none => exact absurd hb (reduce_none_at w hbody)
    | some body =>
      cases ha : reduceAggs K U xs with
      | none => exact absurd hx (reduceAggs_none w ha)
      | some ys =>
        have hrr : reduceRule K U r = some ⟨r.head, r.free, body⟩ := by simp [reduceRule, hk, hbody, b.closed S I w r xs hr hx hb]
        exact cl ⟨r.head, r.free, body⟩ ys
          (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hr, reduceBoth_some.2 ⟨hrr, ha⟩⟩))
          ((reduceAggs_some w ha).2 hx) ((holds_reduce_at w hbody).2 hb) hf

theorem simplify_bounds {F : AFGround} {K U : Atoms} (hKU : ∀ a ∈ K, a ∈ U) {I : Model}
    (st : (simplify K U F).Stable I) : (∀ a ∈ K, I a) ∧ ∀ a, I a → a ∈ U := by
  refine ⟨simplify_fact st.closed, st.induct (· ∈ U) fun n ys hn _ _ _ => ?_⟩
  rcases simplify_rule hn with ⟨a, ha, rfl, _⟩ | ⟨r, xs, hr, hrr, _⟩
  · exact hKU a ha
  · simp only [reduceRule] at hrr
    split at hrr
    · cases hrr
    · next h =>
      simp only [Option.map_eq_some_iff] at hrr
      obtain ⟨body, _, rfl⟩ := hrr
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Std.HashSet.contains_iff_mem] at h
      exact h.2

theorem simplify_stable {F : AFGround} {K U : Atoms} (b : Bounds F K U) (hKU : ∀ a ∈ K, a ∈ U) (I : Model) :
    F.Stable I ↔ (simplify K U F).Stable I := by
  have other : (∀ a ∈ K, I a) → (∀ a, I a → a ∈ U) →
      (((∀ body, (F.read I I).forbidden body → ¬ Holds I body) ∧
          ∀ c, (F.read I I).counts c → Holds I c.body → c.within I) ↔
       ((∀ body, ((simplify K U F).read I I).forbidden body → ¬ Holds I body) ∧
          ∀ c, ((simplify K U F).read I I).counts c → Holds I c.body → c.within I)) := by
    intro hK hU
    have w : Span K U I I := ⟨hK, fun _ h => h, hU⟩
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rintro body ⟨ys, hm, hy⟩
        rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨⟨x, xs⟩, hm, e⟩ := List.mem_filterMap.1 hm <;>
          obtain ⟨hr, hx⟩ := reduceBoth_some.1 e <;> have hx := (reduceAggs_some w hx).1 hy
        · rw [holds_reduce hK hU hr]
          exact h1 x ⟨xs, hm, hx⟩
        · have := (reduceCount_ok hK hU).1 (h2 _ ⟨x, xs, hm, hx, rfl⟩)
          cases hf : reduceCount K U x <;> simp_all [CountForm.forbidden?, CountForm.ok]
      · rintro _ ⟨d, ys, hm, hy, rfl⟩
        obtain ⟨⟨x, xs⟩, hm, e⟩ := List.mem_filterMap.1 hm
        obtain ⟨hr, hx⟩ := reduceBoth_some.1 e
        have hx := (reduceAggs_some w hx).1 hy
        have := (reduceCount_ok hK hU).1 (h2 _ ⟨x, xs, hm, hx, rfl⟩)
        cases hf : reduceCount K U x <;> simp_all [CountForm.count?, CountForm.ok, FCount.toCount]
    · rintro ⟨h1, h2⟩
      have aggs : ∀ {xs : List ALit}, AllMet I I xs → ∃ ys, reduceAggs K U xs = some ys ∧ AllMet I I ys := by
        intro xs hx
        cases ha : reduceAggs K U xs with
        | none => exact absurd hx (reduceAggs_none w ha)
        | some ys => exact ⟨ys, rfl, (reduceAggs_some w ha).2 hx⟩
      constructor
      · rintro body ⟨xs, hm, hx⟩
        obtain ⟨ys, ha, hy⟩ := aggs hx
        cases hr : reduce K U body with
        | none => exact reduce_none hK hU hr
        | some body' =>
          rw [← holds_reduce hK hU hr]
          exact h1 body' ⟨ys, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hm, reduceBoth_some.2 ⟨hr, ha⟩⟩), hy⟩
      · rintro _ ⟨c, xs, hm, hx, rfl⟩
        obtain ⟨ys, ha, hy⟩ := aggs hx
        refine (reduceCount_ok hK hU).2 ?_
        cases hf : reduceCount K U c with
        | nothing => trivial
        | forbid body =>
          exact h1 body ⟨ys, List.mem_append_right _
            (List.mem_filterMap.2 ⟨_, hm, reduceBoth_some.2 ⟨by simp [hf, CountForm.forbidden?], ha⟩⟩), hy⟩
        | count d =>
          exact h2 _ ⟨d, ys, List.mem_filterMap.2 ⟨_, hm, reduceBoth_some.2 ⟨by simp [hf, CountForm.count?], ha⟩⟩,
            hy, rfl⟩
  constructor
  · intro st
    have bd := b.bounds I st
    have o := (other bd.1 bd.2).1 ⟨st.allowed, st.counted⟩
    refine ⟨(simplify_closed b ⟨bd.1, fun _ h => h, bd.2⟩).1 st.closed, fun S hS cl => st.least S hS ?_, o.1, o.2⟩
    exact (simplify_closed b ⟨simplify_fact cl, hS, bd.2⟩).2 cl
  · intro st
    have bd := simplify_bounds hKU st
    have o := (other bd.1 bd.2).2 ⟨st.allowed, st.counted⟩
    refine ⟨(simplify_closed b ⟨bd.1, fun _ h => h, bd.2⟩).2 st.closed, fun S hS cl => st.least S hS ?_, o.1, o.2⟩
    exact (simplify_closed b ⟨b.derives S I hS bd.1 bd.2 cl, hS, bd.2⟩).1 cl

def normalizeOnce (F : AFGround) : AFGround :=
  let (K, U) := tightenAll F (F.rules.length + 1) ∅ (heads F)
  if K.toList.all (U.contains ·) then simplify K U F else F

theorem normalizeOnce_stable (F : AFGround) (I : Model) :
    F.Stable I ↔ (normalizeOnce F).Stable I := by
  simp only [normalizeOnce]
  split
  · next h =>
    simp only [List.all_eq_true, Std.HashSet.mem_toList, Std.HashSet.contains_iff_mem] at h
    exact simplify_stable ((Bounds.start F).tightenAll _) h I
  · exact Iff.rfl

/-- The number of aggregates. While there are some, a second look may settle more. -/
def AFGround.aggCount (F : AFGround) : Nat :=
  let of {α} (n : Nat) (x : α × List ALit) := n + x.2.length
  F.counts.foldl of (F.forbidden.foldl of (F.rules.foldl of 0))

def AFGround.size (F : AFGround) : Nat × Nat × Nat × Nat :=
  (F.aggCount, F.rules.length, F.forbidden.length, F.counts.length)

abbrev ABody := List GLit × List ALit

/-- The constraints by one of their literals, and those without any by one of their aggregates. It is the one that the
fewest constraints have, so that few have to be tried for a rule. Nothing is proved of this table, nor has to be. -/
def rarest (xs : List ABody) : Std.HashMap GLit (List ABody) × Std.HashMap ALit (List ABody) :=
  let least {α} [BEq α] [Hashable α] (n : Std.HashMap α Nat) : List α → Option α
    | [] => none
    | y :: ys => some (ys.foldl (fun a b => if n.getD b 0 < n.getD a 0 then b else a) y)
  let add {α} [BEq α] [Hashable α] (n : Std.HashMap α Nat) (y : α) := n.insert y (n.getD y 0 + 1)
  let lits := xs.foldl (fun n x => x.1.foldl add n) ∅
  let aggs := xs.foldl (fun n x => if x.1.isEmpty then x.2.foldl add n else n) ∅
  xs.foldl (fun m x => match least lits x.1, least aggs x.2 with
    | some l, _ => (m.1.insert l (x :: m.1.getD l []), m.2)
    | none, some a => (m.1, m.2.insert a (x :: m.2.getD a []))
    | none, none => m) (∅, ∅)

/-- Whether a constraint in `X` forbids this body, since all that it needs is there. -/
def isForbidden (X : Std.HashSet ABody) (by' : Std.HashMap GLit (List ABody) × Std.HashMap ALit (List ABody)) (x : ABody) : Bool :=
  let covers (y : ABody) := y.1.all x.1.contains && y.2.all x.2.contains && X.contains y
  X.contains ([], []) || X.contains x || x.1.any (fun l => (by'.1.getD l []).any covers) ||
    x.2.any fun a => (by'.2.getD a []).any covers

theorem isForbidden_spec {F : List ABody} {by' : Std.HashMap GLit (List ABody) × Std.HashMap ALit (List ABody)} {x : ABody}
    (h : isForbidden (Std.HashSet.ofList F) by' x = true) : ∃ y ∈ F, (∀ l ∈ y.1, l ∈ x.1) ∧ ∀ a ∈ y.2, a ∈ x.2 := by
  simp only [isForbidden, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  rcases h with ((h | h) | ⟨_, _, y, _, h⟩) | ⟨_, _, y, _, h⟩
  · exact ⟨_, h, by simp, by simp⟩
  · exact ⟨x, h, fun _ h => h, fun _ h => h⟩
  · exact ⟨y, h.2, h.1.1, h.1.2⟩
  · exact ⟨y, h.2, h.1.1, h.1.2⟩

/-- Leaves out the rules whose bodies a constraint forbids, such as those of a choice with bounds that can't be met. If its
elements have conditions, then the constraint has only a part of such a body. -/
def dropForbidden (F : AFGround) : AFGround :=
  let X := Std.HashSet.ofList F.forbidden
  let by' := rarest F.forbidden
  { F with rules := F.rules.filter fun r => !isForbidden X by' (r.1.body, r.2) }

theorem dropForbidden_stable (F : AFGround) (I : Model) : F.Stable I ↔ (dropForbidden F).Stable I := by
  have rules : (∀ b, (F.read I I).forbidden b → ¬ Holds I b) → ∀ S : Model, (∀ a, S a → I a) →
      (Closed (F.read S I) I S ↔ Closed ((dropForbidden F).read S I) I S) := by
    intro no S hS
    rw [closed_iff, closed_iff]
    constructor
    · exact fun cl r xs hr => cl r xs (List.mem_filter.1 hr).1
    · intro cl r xs hr hx hb
      refine cl r xs (List.mem_filter.2 ⟨hr, ?_⟩) hx hb
      rw [Bool.not_eq_true', ← Bool.not_eq_true]
      intro h
      obtain ⟨y, hy, lits, aggs⟩ := isForbidden_spec h
      exact no y.1 ⟨y.2, hy, fun a ha => allMet_whole hx a (aggs a ha)⟩
        (holdsAt_same.1 fun l hl => hb.mono hS l (lits l hl))
  constructor
  · intro st
    exact ⟨(rules st.allowed I fun _ h => h).1 st.closed,
      fun S hS cl => st.least S hS ((rules st.allowed S hS).2 cl), st.allowed, st.counted⟩
  · intro st
    exact ⟨(rules st.allowed I fun _ h => h).2 st.closed,
      fun S hS cl => st.least S hS ((rules st.allowed S hS).1 cl), st.allowed, st.counted⟩

/-- The rule can fire only where its head is already, so it says nothing. -/
def isIdle (r : GRule) (xs : List ALit) : Bool :=
  r.body.contains ⟨.pos, r.head⟩ || xs.any fun x => x.1 = .pos &&
    highSum ((tuplesOf (x.2.elements.filter fun e => !e.2.contains ⟨.pos, r.head⟩)).map x.2.fold.weight) < x.2.least

theorem isIdle_spec {r : GRule} {xs : List ALit} {S I : Model} (h : isIdle r xs = true) (hx : AllMet S I xs)
    (hb : HoldsAt S I r.body) : S r.head := by
  simp only [isIdle, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨s, x⟩, hm, rfl, h⟩
  · exact hb _ h
  · refine Classical.byContradiction fun no => ?_
    have := FAgg.le_highSum (hx _ hm).1 (p := fun e => !e.2.contains ⟨.pos, r.head⟩) fun e _ hh => by
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      exact fun hc => no (hh _ hc)
    exact absurd h (Int.not_lt.2 this)

def dropIdle (F : AFGround) : AFGround := { F with rules := F.rules.filter fun x => !isIdle x.1 x.2 }

theorem dropIdle_closed {F : AFGround} {S I : Model} : Closed (F.read S I) I S ↔ Closed ((dropIdle F).read S I) I S := by
  rw [closed_iff, closed_iff]
  constructor
  · intro h r xs hr
    exact h r xs (List.mem_filter.1 hr).1
  · intro h r xs hr hx hb hf
    by_cases hi : isIdle r xs = true
    · exact isIdle_spec hi hx hb
    · exact h r xs (List.mem_filter.2 ⟨hr, by simpa using hi⟩) hx hb hf

theorem dropIdle_stable (F : AFGround) (I : Model) : F.Stable I ↔ (dropIdle F).Stable I :=
  ⟨fun st => ⟨dropIdle_closed.1 st.closed, fun S hS cl => st.least S hS (dropIdle_closed.2 cl), st.allowed, st.counted⟩,
    fun st => ⟨dropIdle_closed.2 st.closed, fun S hS cl => st.least S hS (dropIdle_closed.1 cl), st.allowed, st.counted⟩⟩

/-! ## Comparison -/

def sameSet {α} [DecidableEq α] [Hashable α] (xs ys : List α) : Bool :=
  let X := Std.HashSet.ofList xs
  let Y := Std.HashSet.ofList ys
  xs.all (Y.contains ·) && ys.all (X.contains ·)

theorem sameSet_iff {α} [DecidableEq α] [Hashable α] {xs ys : List α} (h : sameSet xs ys = true) (a : α) :
    a ∈ xs ↔ a ∈ ys := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  exact ⟨h.1 a, h.2 a⟩

def same (F G : AFGround) : Bool :=
  sameSet F.rules G.rules && sameSet F.forbidden G.forbidden && sameSet F.counts G.counts

theorem same_stable {F G : AFGround} (h : same F G = true) (I : Model) :
    F.Stable I ↔ G.Stable I := by
  simp only [same, Bool.and_eq_true] at h
  have : F.read = G.read := by
    funext S I
    simp only [AFGround.read, sameSet_iff h.1.1, sameSet_iff h.1.2, sameSet_iff h.2]
  rw [AFGround.Stable, AFGround.Stable, this]

end Grounding
