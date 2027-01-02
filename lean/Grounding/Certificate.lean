import Grounding.Cost
import Std.Tactic.BVDecide.LRAT

/-!
# Certificates that a program has just these answers, or that these are the optimal ones

A certificate has the answers, if there are any. It says what each variable means in terms of the program's atoms. Then it
lists clauses over these variables, each with a reason why it is true in every other answer. If it is about optimal
answers, then a clause may be false in one that costs too much. The rest is an LRAT proof that no assignment satisfies all
of these clauses, which Lean's own checker reads. Nothing in a certificate is trusted.
-/

namespace Grounding.Cert

open Std.Sat Std.Tactic.BVDecide

/-- A sum of the program. Its items are its tuples, in an order that the solver chose. -/
structure Sum where
  fold : Fold
  elements : List (Value × List GLit)
  items : Array Value
deriving Repr, Inhabited

/-- What can be true in an answer. Sums and items have numbers, from 0 on. -/
inductive Thing where
  | atom (a : Value)
  /-- Some condition of the item holds. -/
  | item (sum i : Nat)
  /-- The first `n` items come to at least `least`. -/
  | total (sum n : Nat) (least : Int)
deriving Repr, DecidableEq, Hashable, Inhabited

/-- Something, and whether it is true. -/
abbrev Claim := Thing × Bool

def Sum.counts (s : Sum) (I : Model) (t : Value) : Prop := ∃ cond, (t, cond) ∈ s.elements ∧ Holds I cond

open Classical in
/-- What those of the first `n` items come to that are in `T`. -/
noncomputable def Sum.firstOf (s : Sum) (T : Value → Prop) (n : Nat) : Int :=
  (((s.items.toList.take n).filter fun t => decide (T t)).map s.fold.weight).sum

noncomputable abbrev Sum.first (s : Sum) (I : Model) (n : Nat) : Int := s.firstOf (s.counts I) n

def Thing.holds (sums : Array Sum) (I : Model) : Thing → Prop
  | .atom a => I a
  | .item t i => ∃ v, (sums.getD t default).items[i]? = some v ∧ (sums.getD t default).counts I v
  | .total t n least => least ≤ (sums.getD t default).first I n

def AllHold (sums : Array Sum) (I : Model) (cs : List Claim) : Prop := ∀ c ∈ cs, c.1.holds sums I ↔ c.2 = true

inductive Meaning where
  | one (a : Thing)
  | all (cs : List Claim)
  | never
  /-- At least `least` of the first `first` atoms in this list are true. -/
  | count (list first least : Nat)
deriving Repr, Inhabited

/-- A variable, and whether it is true. -/
abbrev CLit := Nat × Bool

structure Key where
  sums : Array Sum
  lists : Array (Array Value)
  meanings : Array Meaning

/-- Why a clause is true in every answer that isn't listed. -/
inductive Reason where
  | meaning
  | rule
  | constraint
  | bounds
  | count
  /-- When an item of a sum counts. -/
  | item (sum i : Nat)
  /-- How the total of a sum's first items goes on with one more. -/
  | next (sum i : Nat)
  /-- What a sum comes to, given which of its items count. -/
  | total
  /-- These can't all rely on each other. -/
  | loop (group : List Thing)
  /-- It is false only in this answer, which is listed. -/
  | answer (which : Nat)
  /-- An answer in which it is false costs too much. This version of what it costs tells. -/
  | cost (version : Nat)
  /-- Enough literals of a group are true for one of its variables. -/
  | tally
deriving Repr

inductive Goal where
  /-- The program has just these answers. -/
  | all
  /-- This one answer is optimal. -/
  | optimum
  /-- Just these answers are optimal. -/
  | optima
  /-- These are answers, and there may be others, and better ones. -/
  | some
deriving Repr, DecidableEq

/-- Whether the answers are optimal. -/
def Goal.isBest : Goal → Bool
  | .optimum | .optima => true
  | .all | .some => false

/-- The variables after those of the key. -/
structure Tallies where
  groups : Array (List CLit)
  /-- For each variable, that so many literals of a group are true, or more. -/
  outputs : Array (Nat × Nat)
deriving Inhabited

/-- A group whose literals are counted in another way. -/
structure Split where
  /-- Which priority, from 0 on. -/
  level : Nat
  group : Nat
  weight : Int
  /-- Variables which say that at least 1, 2, .. of its literals are true. -/
  outputs : List Nat
deriving Repr, Inhabited

structure Certificate where
  goal : Goal
  /-- The atoms of each answer. -/
  answers : List (List Value)
  key : Key
  tallies : Tallies
  /-- Ways to count what an answer costs. -/
  splits : Array (List Split)
  clauses : List (Reason × List CLit)
  proof : Array LRAT.IntAction

/-! ## What a literal means -/

open Classical in
noncomputable def trueIn (I : Model) (as : List Value) : Nat := as.countP fun a => decide (I a)

def Key.list (k : Key) (l : Nat) : List Value := (k.lists.getD l #[]).toList

def Key.holds (k : Key) (I : Model) (v : Nat) : Prop :=
  match k.meanings[v]? with
  | some (.one a) => a.holds k.sums I
  | some (.all cs) => AllHold k.sums I cs
  | some .never => False
  | some (.count l i j) => j ≤ trueIn I ((k.list l).take i)
  | none => False

def Key.lit (k : Key) (I : Model) (l : CLit) : Prop := k.holds I l.1 ↔ l.2 = true

def flip (l : CLit) : CLit := (l.1, !l.2)

theorem lit_flip {k : Key} {I : Model} {l : CLit} : k.lit I (flip l) ↔ ¬ k.lit I l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Key.lit, flip]

/-- Claims that all hold exactly if the literal is true, if it is of such a form. -/
def Key.claims (k : Key) (l : CLit) : Option (List Claim) :=
  match k.meanings[l.1]?, l.2 with
  | some (.one a), b => some [(a, b)]
  | some (.all cs), true => some cs
  | some (.all [(a, b)]), false => some [(a, !b)]
  | some .never, false => some []
  | _, _ => none

theorem claims_spec {k : Key} {l : CLit} {cs : List Claim} (h : k.claims l = some cs) (I : Model) :
    k.lit I l ↔ AllHold k.sums I cs := by
  obtain ⟨v, b⟩ := l
  simp only [Key.claims] at h
  simp only [Key.lit, Key.holds]
  split at h
  · next hm =>
    cases h
    simp [hm, AllHold]
  · next hm =>
    cases h
    simp [hm]
  · next a c hm =>
    cases h
    simp only [hm, AllHold, List.mem_singleton, forall_eq]
    cases c <;> simp
  · next hm =>
    cases h
    simp [hm, AllHold]
  · cases h

/-- What holds if the clause is false. -/
def Key.known (k : Key) (C : List CLit) : List Claim := C.flatMap fun l => (k.claims (flip l)).getD []

theorem known_spec {k : Key} {I : Model} {C : List CLit} (h : ∀ l ∈ C, ¬ k.lit I l) : AllHold k.sums I (k.known C) := by
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatMap.1 hc
  cases he : k.claims (flip l) with
  | none => simp [he] at hc
  | some cs =>
    simp only [he, Option.getD_some] at hc
    exact (claims_spec he I).1 (lit_flip.2 (h l hl)) c hc

def litClaim (l : GLit) : Claim := (.atom l.atom, l.sign ≠ .neg)

def bodyClaims (body : List GLit) : List Claim := body.map litClaim

theorem litClaim_spec {sums : Array Sum} {I : Model} {l : GLit} :
    ((litClaim l).1.holds sums I ↔ (litClaim l).2 = true) ↔ l.holds I := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp [GLit.holds, litClaim, Thing.holds]

theorem holds_bodyClaims {sums : Array Sum} {I : Model} {body : List GLit} :
    Holds I body ↔ AllHold sums I (bodyClaims body) := by
  simp only [Holds, AllHold, bodyClaims, List.forall_mem_map]
  exact forall_congr' fun l => forall_congr' fun _ => litClaim_spec.symm

/-! ## The program, arranged for lookup -/

/-! ### Sums -/

/-- No two in the list are equal. -/
def distinct {α} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains x && distinct xs (seen.insert x)

theorem distinct_spec {α} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α] : ∀ {xs : List α}
    {seen : Std.HashSet α}, distinct xs seen = true → xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen
  | [], _, _ => by simp
  | x :: xs, seen, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := distinct_spec h.2
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at h2
    refine ⟨List.nodup_cons.2 ⟨fun hx => (h2 x hx).1 rfl, h1⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · intro hm
      rw [Std.HashSet.contains_iff_mem.2 hm] at h
      exact absurd h.1 (by simp)
    · exact (h2 y hy).2

/-- The conditions that need no atom outside `H`. -/
def within (H : Atoms) (elements : List (Value × List GLit)) : List (Value × List GLit) :=
  canon (elements.filter fun e => e.2.all fun l => l.sign ≠ .pos || H.contains l.atom)

theorem counts_within {H : Atoms} {elements : List (Value × List GLit)} {S I : Model} (h : ∀ a, S a → a ∈ H) (t : Value) :
    (∃ cond, (t, cond) ∈ within H elements ∧ HoldsAt S I cond) ↔ ∃ cond, (t, cond) ∈ elements ∧ HoldsAt S I cond := by
  simp only [within, mem_canon, List.mem_filter]
  constructor
  · rintro ⟨cond, ⟨hm, _⟩, hh⟩
    exact ⟨cond, hm, hh⟩
  · rintro ⟨cond, hm, hh⟩
    refine ⟨cond, ⟨hm, ?_⟩, hh⟩
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Std.HashSet.contains_iff_mem]
    rintro ⟨s, a⟩ hl
    cases s
    · exact .inr (h a (hh _ hl))
    · exact .inl (by simp)
    · exact .inl (by simp)

/-- Like `Sum.counts`, with the positive literals read in `S`. -/
def Sum.countsAt (s : Sum) (S I : Model) (t : Value) : Prop := ∃ cond, (t, cond) ∈ s.elements ∧ HoldsAt S I cond

theorem Sum.countsAt_self {s : Sum} {I : Model} : s.countsAt I I = s.counts I := by
  funext t
  simp only [Sum.countsAt, Sum.counts, holdsAt_same]

/-- Like `Thing.holds`, with the positive literals read in `S`. -/
def Thing.holdsAt (sums : Array Sum) (S I : Model) : Thing → Prop
  | .atom a => S a
  | .item t i => ∃ v, (sums.getD t default).items[i]? = some v ∧ (sums.getD t default).countsAt S I v
  | .total t n least => least ≤ (sums.getD t default).firstOf ((sums.getD t default).countsAt S I) n

theorem Thing.holdsAt_self {sums : Array Sum} {I : Model} {c : Thing} : c.holdsAt sums I I ↔ c.holds sums I := by
  cases c <;> simp only [Thing.holdsAt, Thing.holds, Sum.countsAt_self]

/-- The items are the tuples, each once. -/
def Sum.isRight (s : Sum) : Bool :=
  distinct s.items.toList ∅ && let T := Std.HashSet.ofList s.items.toList; s.elements.all fun e => T.contains e.1

open Classical in
theorem Sum.total {s : Sum} (h : s.isRight = true) (S I : Model) :
    Total s.fold.weight (s.countsAt S I) (s.firstOf (s.countsAt S I) s.items.size) := by
  simp only [Sum.isRight, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  refine ⟨_, ((distinct_spec h.1).1.sublist (List.take_sublist ..)).filter _, fun t => ?_, rfl⟩
  rw [← Array.length_toList, List.take_length, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun ht => ⟨h.2 _ ht.choose_spec.1, ht⟩⟩

/-- Which sum has these elements. -/
abbrev SumMap := Std.HashMap (Fold × List (Value × List GLit)) Nat

def sumMap (H : Atoms) (sums : Array Sum) : SumMap :=
  (sums.toList.zipIdx).foldl (fun m (s, t) => m.insert (s.fold, within H s.elements) t) ∅

/-- What an aggregate says, as a claim about a sum. -/
def aggClaim (H : Atoms) (sums : Array Sum) (m : SumMap) (x : ALit) : Option Claim :=
  let els := within H x.2.elements
  match m[(x.2.fold, els)]? with
  | none => none
  | some t => match sums[t]? with
    | none => none
    | some s =>
      if s.isRight && s.fold = x.2.fold && within H s.elements = els then some (.total t s.items.size x.2.least, x.1 ≠ .neg)
      else none

/-- The sum's total says whether the aggregate holds, wherever it is read. -/
theorem aggClaim_at {H : Atoms} {sums : Array Sum} {m : SumMap} {x : ALit} {c : Claim} (h : aggClaim H sums m x = some c)
    {S I : Model} (hS : ∀ a, S a → a ∈ H) : c.2 = decide (x.1 ≠ .neg) ∧ (c.1.holdsAt sums S I ↔ x.2.holds S I) := by
  simp only [aggClaim] at h
  split at h
  · cases h
  next t _ =>
  split at h
  · cases h
  next s hs =>
  split at h
  case isFalse => cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hr, hf⟩, he⟩ := hc
  have e : sums.getD t default = s := by rw [Array.getD_eq_getD_getElem?, hs]; rfl
  have total := s.total hr S I
  have same : s.countsAt S I = x.2.counts S I := funext fun v => propext <|
    (counts_within hS v).symm.trans ((by rw [he]) : _ ↔ _) |>.trans (counts_within hS v)
  rw [same, hf] at total
  have : x.2.holds S I ↔ x.2.least ≤ s.firstOf (x.2.counts S I) s.items.size :=
    ⟨fun ⟨n, hn, hl⟩ => by rw [total_unique hn total] at hl; exact hl, fun hl => ⟨_, total, hl⟩⟩
  exact ⟨rfl, by simp only [Thing.holdsAt, e, same, this]⟩

theorem aggClaim_spec {H : Atoms} {sums : Array Sum} {m : SumMap} {x : ALit} {c : Claim} (h : aggClaim H sums m x = some c)
    {I : Model} (hI : ∀ a, I a → a ∈ H) : (c.1.holds sums I ↔ c.2 = true) ↔ ALit.holds I I x := by
  obtain ⟨h1, h2⟩ := aggClaim_at h (S := I) (I := I) hI
  rw [ALit.holds_self, ← h2, Thing.holdsAt_self, h1, decide_eq_true_eq]

/-- What a part's body and aggregates say, or `none` if the certificate lacks one of the sums. -/
def partClaims (H : Atoms) (sums : Array Sum) (m : SumMap) (body : List GLit) (xs : List ALit) : Option (List Claim) :=
  (allOf (aggClaim H sums m) xs []).map (bodyClaims body ++ ·)

theorem partClaims_spec {H : Atoms} {sums : Array Sum} {m : SumMap} {body : List GLit} {xs : List ALit} {cs : List Claim}
    (h : partClaims H sums m body xs = some cs) {I : Model} (hI : ∀ a, I a → a ∈ H) :
    AllHold sums I cs ↔ Holds I body ∧ AllMet I I xs := by
  simp only [partClaims, Option.map_eq_some_iff] at h
  obtain ⟨ds, hd, rfl⟩ := h
  obtain ⟨_, h2, h3⟩ := allOf_spec hd
  constructor
  · intro h
    refine ⟨holds_bodyClaims.2 fun c hc => h c (List.mem_append_left _ hc), fun x hx => ?_⟩
    obtain ⟨c, hc, e⟩ := h2 x hx
    exact (aggClaim_spec e hI).1 (h c (List.mem_append_right _ hc))
  · rintro ⟨hb, hx⟩ c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact holds_bodyClaims.1 hb c hc
    · obtain ⟨x, hm, e⟩ := (h3 c hc).resolve_left (by simp)
      exact (aggClaim_spec e hI).2 (hx x hm)

/-- The one literal on which it depends whether an item counts, if these are its elements and it is so simple. -/
def onlyOf : List (Value × List GLit) → Option Claim
  | [(_, [l])] => some (litClaim l)
  | _ => none

/-- For each item of a sum, that literal and the item's weight. -/
def Sum.parts (s : Sum) : List (Option Claim × Int) :=
  let elements := group (·.1) s.elements
  s.items.toList.map fun v => (onlyOf (elements.getD v []), s.fold.weight v)

/-- The totals that have to come about without the rule's head. -/
def smallerTotals (H : Atoms) (sums : Array Sum) (m : SumMap) (xs : List ALit) : List Thing :=
  xs.filterMap fun x => if x.1 = .pos then (aggClaim H sums m x).map (·.1) else none

/-- The ways to take the aggregates of a rule apart into those which say that its head is one of a disjunction, and the
rest. A body's `a : c` says the same of the head `a`, but then the certificate may have its sum. -/
def splits (H : Atoms) (sums : Array Sum) (m : SumMap) (a : Value) (xs : List ALit) : List (List ALit × List ALit) :=
  let os := xs.filter (isOthers a)
  if os.isEmpty then [([], xs)] else
    let isApart := fun x => isOthers a x && (aggClaim H sums m x).isNone
    [(os, xs.filter fun x => !isOthers a x), (xs.filter isApart, xs.filter fun x => !isApart x), (os, xs.filter fun x => !isApart x)]

theorem splits_spec {H : Atoms} {sums : Array Sum} {m : SumMap} {a : Value} {xs : List ALit} {p : List ALit × List ALit}
    (h : p ∈ splits H sums m a xs) :
    (∀ x ∈ p.1, x ∈ xs ∧ isOthers a x = true) ∧ (∀ x ∈ p.2, x ∈ xs) ∧ ∀ x ∈ xs, x ∈ p.1 ∨ x ∈ p.2 := by
  simp only [splits] at h
  split at h
  · rw [List.mem_singleton.1 h]
    exact ⟨by simp, fun _ h => h, fun _ h => .inr h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨fun x h => ⟨h.1, ?_⟩, fun x h => h.1, fun x h => ?_⟩
    · exact h.2
    · cases e : isOthers a x <;> simp [h]
    · exact h.2.1
    · cases e : isOthers a x <;> cases e' : (aggClaim H sums m x).isNone <;> simp [h]
    · exact h.2
    · cases e : isOthers a x <;> cases e' : (aggClaim H sums m x).isNone <;> simp [h]

/-- What the rest of a rule says, and for each other head of its disjunction, that and its condition. -/
def eitherOf (H : Atoms) (sums : Array Sum) (m : SumMap) (x : GRule) (p : List ALit × List ALit) :
    Option ((Value × List Claim) × List (List GLit)) :=
  if p.1.isEmpty || x.free then none else (partClaims H sums m x.body p.2).map fun cs => ((x.head, cs), p.1.flatMap othersIn)

/-- What such a part of a rule gives: what the rest says, its `smallerTotals` and the other heads of its disjunction. -/
abbrev Support := Option (List Claim) × List Thing × List (List GLit)

structure Index where
  rules : Std.HashSet (Value × List Claim)
  /-- For the rules of disjunctions, the other heads. -/
  eithers : Std.HashMap (Value × List Claim) (List ((Value × List Claim) × List (List GLit)))
  forbidden : Std.HashSet (List Claim)
  counts : Std.HashMap (List Claim) (List (FCount × List Claim))
  /-- By their heads, for each of their `splits`. -/
  supports : Std.HashMap Value (List (GRule × List Support))
  derived : Atoms
  /-- Each sum's conditions, by their tuples. -/
  conds : Array (Std.HashMap Value (List (Value × List GLit)))
  /-- Each sum's items. -/
  parts : Array (List (Option Claim × Int))

/-- The parts of the program, with what their bodies say. -/
def withClaims {α} (F : AFGround) (k : Key) (body : α → List GLit) (xs : List (α × List ALit)) :
    List (α × Option (List Claim)) :=
  let H := heads F
  let m := sumMap H k.sums
  xs.map fun x => (x.1, partClaims H k.sums m (body x.1) x.2)

theorem mem_withClaims {α} {F : AFGround} {k : Key} {body : α → List GLit} {xs : List (α × List ALit)} {x : α}
    {cs : Option (List Claim)} (h : (x, cs) ∈ withClaims F k body xs) : ∃ ys, (x, ys) ∈ xs ∧
      ∀ ds, cs = some ds → ∀ I : Model, (∀ a, I a → a ∈ heads F) → (AllHold k.sums I ds ↔ Holds I (body x) ∧ AllMet I I ys) := by
  simp only [withClaims, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨x, ys⟩, hm, rfl, rfl⟩ := h
  exact ⟨ys, hm, fun ds hd I hI => partClaims_spec hd hI⟩

def known? {α} (x : α × Option (List Claim)) : Option (α × List Claim) := x.2.map (x.1, ·)

theorem mem_known? {α} {xs : List (α × Option (List Claim))} {x : α} {cs : List Claim}
    (h : (x, cs) ∈ xs.filterMap known?) : (x, some cs) ∈ xs := by
  obtain ⟨⟨y, ds⟩, hm, h⟩ := List.mem_filterMap.1 h
  simp only [known?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, rfl, rfl, rfl⟩ := h
  exact hm

def Index.of (F : AFGround) (k : Key) : Index :=
  let rules := withClaims F k (·.body) F.rules
  { rules := Std.HashSet.ofList (((rules.filterMap known?).filter (!·.1.free)).map fun x => (x.1.head, x.2))
    eithers := 
      let H := heads F
      let m := sumMap H k.sums
      group (·.1) (F.rules.flatMap fun x => (splits H k.sums m x.1.head x.2).filterMap (eitherOf H k.sums m x.1))
    forbidden := Std.HashSet.ofList (((withClaims F k id F.forbidden).filterMap known?).map (·.2))
    counts := group (·.2) ((withClaims F k (·.body) F.counts).filterMap known?)
    supports :=
      let H := heads F
      let m := sumMap H k.sums
      group (·.1.head) (F.rules.map fun x =>
        (x.1, (splits H k.sums m x.1.head x.2).map fun p =>
          (partClaims H k.sums m x.1.body p.2, smallerTotals H k.sums m p.2, p.1.flatMap othersIn)))
    derived := heads F
    conds := k.sums.map fun s => group (·.1) s.elements
    parts := k.sums.map Sum.parts }

/-- Only heads are true in an answer. -/
theorem stable_heads {F : AFGround} {I : Model} (st : F.Stable I) : ∀ a, I a → a ∈ heads F :=
  st.induct (· ∈ heads F) fun _ _ hr _ _ _ => mem_heads hr

/-! ## Reasons -/

/-- If the clause were false, then an atom would be both true and false, or a literal would be true. -/
def meaningOk (k : Key) (C : List CLit) : Bool :=
  let known := k.known C
  let K := Std.HashSet.ofList known
  known.any (fun c => K.contains (c.1, !c.2)) || C.any fun l => match k.claims l with
    | some cs => cs.all K.contains
    | none => false

theorem meaningOk_sound {k : Key} {C : List CLit} (h : meaningOk k C = true) (I : Model) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  have kn := known_spec no
  simp only [meaningOk, Bool.or_eq_true, List.any_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  rcases h with ⟨⟨a, b⟩, h1, h2⟩ | ⟨l, hl, h⟩
  · have h1 := kn _ h1
    have h2 := kn _ h2
    simp only at h1 h2
    rw [h1] at h2
    cases b <;> simp at h2
  · split at h
    · next cs hc =>
      simp only [List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
      exact no l hl ((claims_spec hc I).2 fun c hc => kn c (h c hc))
    · cases h

/-- Whether the clause has a literal that is false only if these hold: claims `cs` for which `p cs`. -/
def anyBody (k : Key) (C : List CLit) (p : List Claim → Bool) : Bool :=
  C.any fun l => match k.claims (flip l) with
    | some cs => p cs
    | none => false

theorem anyBody_spec {k : Key} {C : List CLit} {p : List Claim → Bool} (h : anyBody k C p = true) {I : Model}
    (no : ∀ l ∈ C, ¬ k.lit I l) : ∃ cs, p cs = true ∧ AllHold k.sums I cs := by
  simp only [anyBody, List.any_eq_true] at h
  obtain ⟨l, hl, h⟩ := h
  split at h
  · next cs hc => exact ⟨cs, h, (claims_spec hc I).1 (lit_flip.2 (no l hl))⟩
  · cases h

/-- If the clause were false, then an atom would be true that no rule derives. Rules that need one are left out of `F`,
though a proof may use them. -/
def idleOk (k : Key) (ix : Index) (C : List CLit) : Bool :=
  anyBody k C fun cs => cs.any fun
    | (.atom a, true) => (ix.supports.getD a []).isEmpty
    | _ => false

theorem idleOk_sound {k : Key} {F : AFGround} {C : List CLit} (h : idleOk k (.of F k) C = true) {I : Model}
    (st : F.Stable I) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨cs, h, hc⟩ := anyBody_spec h fun l hl h => no ⟨l, hl, h⟩
  simp only [List.any_eq_true] at h
  obtain ⟨c, hm, h⟩ := h
  split at h
  case h_2 => cases h
  next a =>
  have some : ∀ a, I a → (Index.of F k).supports.getD a [] ≠ [] := by
    refine st.induct _ fun r xs hr _ _ _ e => ?_
    have : (r, _) ∈ (Index.of F k).supports.getD r.head [] := mem_group.2 ⟨List.mem_map.2 ⟨_, hr, rfl⟩, rfl⟩
    rw [e] at this
    cases this
  exact some a (by simpa [Thing.holds] using hc _ hm) (List.isEmpty_iff.1 h)

/-- One of these conditions can't hold, if none of those outside does. -/
def isUnmet (outside : Std.HashSet (List Claim)) (cond : List GLit) : Bool :=
  outside.contains (bodyClaims cond) || cond.any fun l => outside.contains [litClaim l]

theorem isUnmet_spec {sums : Array Sum} {I : Model} {outside : Std.HashSet (List Claim)}
    (out : ∀ cs ∈ outside, ¬ AllHold sums I cs) {cond : List GLit} (h : isUnmet outside cond = true) : ¬ Holds I cond := by
  intro hc
  simp only [isUnmet, Bool.or_eq_true, List.any_eq_true, Std.HashSet.contains_iff_mem] at h
  rcases h with h | ⟨l, hl, h⟩
  · exact out _ h (holds_bodyClaims.1 hc)
  · exact out _ h (List.forall_mem_singleton.2 (litClaim_spec.2 (hc l hl)))

/-- An item's conditions. -/
def condsOf (k : Key) (t i : Nat) : List (List GLit) :=
  let s := k.sums.getD t default
  match s.items[i]? with
  | none => []
  | some v => (s.elements.filter fun e => e.1 = v).map (·.2)

theorem condsOf_spec {k : Key} {t i : Nat} {I : Model} :
    (Thing.item t i).holds k.sums I ↔ ∃ cond ∈ condsOf k t i, Holds I cond := by
  simp only [Thing.holds, condsOf, Sum.counts]
  constructor
  · rintro ⟨v, hv, cond, hm, hh⟩
    simp only [hv, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨cond, ⟨_, ⟨hm, rfl⟩, rfl⟩, hh⟩
  · rintro ⟨cond, hc, hh⟩
    split at hc
    · cases hc
    next v hv =>
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨⟨_, _⟩, ⟨hm, rfl⟩, rfl⟩ := hc
    exact ⟨_, hv, _, hm, hh⟩

/-- What a claim about an item says of its conditions, as claims of which not all hold if this one doesn't. A head of a
disjunction and its condition may be such an item. -/
def unfold (k : Key) : List Claim → List (List Claim)
  | [(.item t i, true)] => (condsOf k t i).map bodyClaims
  | [(.item t i, false)] => match condsOf k t i with
    | [cond] => (bodyClaims cond).map fun c => [(c.1, !c.2)]
    | _ => []
  | _ => []

theorem unfold_spec {k : Key} {I : Model} {cs : List Claim} (no : ¬ AllHold k.sums I cs) :
    ∀ ds ∈ unfold k cs, ¬ AllHold k.sums I ds := by
  intro ds hd h
  unfold unfold at hd
  split at hd
  · next t i =>
    obtain ⟨cond, hc, rfl⟩ := List.mem_map.1 hd
    exact no (List.forall_mem_singleton.2 (iff_of_true (condsOf_spec.2 ⟨cond, hc, holds_bodyClaims.2 h⟩) rfl))
  · next t i =>
    split at hd
    · next cond e =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      have item : (Thing.item t i).holds k.sums I := Classical.byContradiction fun hn =>
        no (List.forall_mem_singleton.2 (iff_of_false hn (by simp)))
      obtain ⟨cond', hm, hh⟩ := condsOf_spec.1 item
      rw [e, List.mem_singleton] at hm
      subst hm
      have h1 := (holds_bodyClaims (sums := k.sums)).1 hh c hc
      have h2 := h _ (List.mem_singleton.2 rfl)
      simp only at h1 h2
      rw [h1] at h2
      cases hb : c.2 <;> simp [hb] at h2
    · cases hd
  · cases hd

/-- What the clause's literals say, which is false if the clause is. -/
def said (k : Key) (C : List CLit) : List (List Claim) :=
  let all := C.filterMap k.claims
  all ++ all.flatMap (unfold k)

theorem said_spec {k : Key} {C : List CLit} {I : Model} (no : ∀ l ∈ C, ¬ k.lit I l) :
    ∀ cs ∈ said k C, ¬ AllHold k.sums I cs := by
  have direct : ∀ cs ∈ C.filterMap k.claims, ¬ AllHold k.sums I cs := by
    intro cs hcs
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.1 hcs
    exact fun h => no l hl ((claims_spec e I).2 h)
  intro cs hcs
  rcases List.mem_append.1 hcs with h | h
  · exact direct cs h
  · obtain ⟨ds, hd, h⟩ := List.mem_flatMap.1 h
    exact unfold_spec (direct ds hd) cs h

/-- The clause has the head and what makes the body false. For a disjunction, it has all the other heads too. -/
def ruleOk (k : Key) (ix : Index) (C : List CLit) : Bool :=
  let outside := Std.HashSet.ofList (said k C)
  anyBody k C fun cs => C.any fun l => match k.claims l with
    | some [(.atom a, true)] => ix.rules.contains (a, cs) || (ix.eithers.getD (a, cs) []).any fun x => x.2.all (isUnmet outside)
    | _ => false

theorem eitherOf_spec {H : Atoms} {sums : Array Sum} {m : SumMap} {x : GRule × List ALit} {p : List ALit × List ALit}
    {a : Value} {cs : List Claim} {conds : List (List GLit)} (hp : p ∈ splits H sums m x.1.head x.2)
    (h : eitherOf H sums m x.1 p = some ((a, cs), conds)) {I : Model} (hI : ∀ a, I a → a ∈ H)
    (hc : AllHold sums I cs) (hn : ∀ c ∈ conds, ¬ Holds I c) :
    x.1.head = a ∧ x.1.free = false ∧ Holds I x.1.body ∧ AllMet I I x.2 := by
  obtain ⟨h1, _, h3⟩ := splits_spec hp
  simp only [eitherOf] at h
  split at h
  · cases h
  next hf =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
  obtain ⟨ds, hd, e⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  obtain ⟨hb, hx⟩ := (partClaims_spec hd hI).1 hc
  refine ⟨rfl, hf.2, hb, fun y hy => ?_⟩
  rcases h3 y hy with hm | hm
  · have ho := (h1 y hm).2
    have hh : y.2.holds I I := (isOthers_holds ho I I).2 fun ⟨c, hc', hc⟩ =>
      absurd (holdsAt_same.1 hc) (hn c (List.mem_flatMap.2 ⟨y, hm, hc'⟩))
    have hs : y.1 = .pos := by simp only [isOthers, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1.1.1
    obtain ⟨_, y⟩ := y
    simp only at hs
    subst hs
    exact ⟨hh, hh⟩
  · exact hx y hm

theorem ruleOk_sound {k : Key} {F : AFGround} {C : List CLit} (h : ruleOk k (.of F k) C = true) {I : Model}
    (st : F.Stable I) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  obtain ⟨cs, h, hc⟩ := anyBody_spec h no
  simp only [List.any_eq_true] at h
  obtain ⟨l, hl, h⟩ := h
  split at h
  · next a ha =>
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    case inr =>
      obtain ⟨⟨_, conds⟩, hm, h⟩ := List.any_eq_true.1 h
      obtain ⟨hm, rfl⟩ := mem_group.1 hm
      obtain ⟨x, hr, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hm
      have : ∀ cs ∈ Std.HashSet.ofList (said k C), ¬ AllHold k.sums I cs := fun cs hcs =>
        said_spec no cs (by rwa [Std.HashSet.mem_ofList, List.contains_iff_mem] at hcs)
      obtain ⟨rfl, hf, hb, hx⟩ := eitherOf_spec hp e (stable_heads st) hc fun c hc => isUnmet_spec this (List.all_eq_true.1 h c hc)
      refine no l hl ((claims_spec ha I).2 ?_)
      have : I x.1.head := st.fire hr hx hb (by simp [hf])
      simpa [AllHold, Thing.holds] using this
    simp only [Index.of, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter,
      Bool.not_eq_true', Prod.mk.injEq] at h
    obtain ⟨⟨r, ds⟩, ⟨hr, hf⟩, rfl, rfl⟩ := h
    obtain ⟨xs, hr, spec⟩ := mem_withClaims (mem_known? hr)
    obtain ⟨hb, hx⟩ := (spec _ rfl I (stable_heads st)).1 hc
    refine no l hl ((claims_spec ha I).2 ?_)
    have : I r.head := st.fire hr hx hb (by simp only at hf; simp [hf])
    simpa [AllHold, Thing.holds] using this
  · cases h

def constraintOk (k : Key) (ix : Index) (C : List CLit) : Bool := anyBody k C ix.forbidden.contains

theorem constraintOk_sound {k : Key} {F : AFGround} {C : List CLit} (h : constraintOk k (.of F k) C = true) {I : Model}
    (st : F.Stable I) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨cs, h, hc⟩ := anyBody_spec h fun l hl h => no ⟨l, hl, h⟩
  simp only [Index.of, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨b, ds⟩, hb, rfl⟩ := h
  obtain ⟨xs, hb, spec⟩ := mem_withClaims (mem_known? hb)
  obtain ⟨hh, hx⟩ := (spec _ rfl I (stable_heads st)).1 hc
  exact st.allowed b ⟨xs, hb, hx⟩ hh

/-- The one literal on which it depends whether an item counts, if it is so simple. -/
def Sum.only (s : Sum) (v : Value) : Option Claim :=
  match s.elements.filter fun e => e.1 = v with
  | [(_, [l])] => some (litClaim l)
  | _ => none

/-- Neither order of the two matters. -/
def isOut (outside : Std.HashSet (List Claim)) (c d : Claim) : Bool := outside.contains [c, d] || outside.contains [d, c]

/-- Each condition of the tuple needs an atom of the group or one that nothing derives, or is false. -/
def isOff (ix : Index) (outside : Std.HashSet (List Claim)) (U : Std.HashSet Thing) (t : Nat) (v : Value) : Bool :=
  match ix.conds[t]? with
  | none => false
  | some m => (m.getD v []).all fun e =>
    e.2.any (fun l => l.sign = .pos && (U.contains (.atom l.atom) || !ix.derived.contains l.atom)) ||
      outside.contains (bodyClaims e.2)

/-- The first `n` items can't come to `least`: that is in the group, or false, or too much for all of them. -/
def isShort (outside : Std.HashSet (List Claim)) (U : Std.HashSet Thing) (t n : Nat) (all least : Int) : Bool :=
  all < least || U.contains (.total t n least) || outside.contains [(.total t n least, true)]

/-- None of the tuple's conditions needs an atom of the group. So it counts without the group if it does with it. -/
def isKept (ix : Index) (U : Std.HashSet Thing) (t : Nat) (v : Value) : Bool :=
  match ix.conds[t]? with
  | none => false
  | some m => (m.getD v []).all fun e => e.2.all fun l => l.sign ≠ .pos || !U.contains (.atom l.atom)

/-- Whether something in the group holds only if something else of the group does, or if a literal of the clause does. An
atom's rules are looked at elsewhere. -/
def thingOk (k : Key) (ix : Index) (outside : Std.HashSet (List Claim)) (U : Std.HashSet Thing) : Thing → Bool
  | .atom _ => true
  | .item t i => match (k.sums.getD t default).items[i]? with
    | none => true
    | some v => isOff ix outside U t v
  | .total _ 0 least => 0 < least
  | .total t (n + 1) least =>
    let s := k.sums.getD t default
    match s.items[n]? with
    | none => false
    | some v =>
      let before := s.items.toList.take n
      let most := highSum (before.map s.fold.weight)
      let rest : Thing := .total t n (least - s.fold.weight v)
      before.all (fun v => 0 ≤ s.fold.weight v || isKept ix U t v) && isShort outside U t n most least &&
        (isShort outside U t n most (least - s.fold.weight v) || U.contains (.item t n) ||
          outside.contains [(.item t n, true)] || isOut outside (.item t n, true) (rest, true) ||
          (match s.only v with
            | some c => outside.contains [c] || isOut outside c (rest, true)
            | none => false) || isOff ix outside U t v)

/-- This head of a disjunction is outside of the group and true, if nothing that the clause says holds. -/
def isTaken (outside : Std.HashSet (List Claim)) (U : Std.HashSet Thing) (cond : List GLit) : Bool :=
  cond.all fun l => outside.contains [(.atom l.atom, l.sign = .neg)] && (l.sign ≠ .pos || !U.contains (.atom l.atom))

/-- This says that one of these other heads is false, which isn't in the group, or that it or its condition is. -/
def isOther (k : Key) (U : Std.HashSet Thing) (conds : List (List GLit)) : Claim → Bool
  | (.atom a, false) => conds.contains [⟨.pos, a⟩] && !U.contains (.atom a)
  | (.item t i, false) => (condsOf k t i).all fun all => conds.any fun cond => cond.all fun l =>
    (bodyClaims all).contains (litClaim l) && (l.sign ≠ .pos || !U.contains (.atom l.atom))
  | _ => false

/-- One of the literals says no more than that the body holds and that other heads are false. -/
def isShifted (k : Key) (said : List (List Claim)) (U : Std.HashSet Thing) (cs : List Claim) (conds : List (List GLit)) : Bool :=
  !conds.isEmpty && said.any fun ds => ds.all fun c => cs.contains c || isOther k U conds c

/-- The clause says that something in the group is false, or that something holds which gives one of them without needing
another. A disjunction gives none if one of its other heads is true. -/
def loopOk (k : Key) (ix : Index) (C : List CLit) (us : List Thing) : Bool :=
  let U := Std.HashSet.ofList us
  let said := said k C
  let outside := Std.HashSet.ofList said
  (anyBody k C fun cs => match cs with
    | [(a, true)] => U.contains a
    | _ => false) &&
  us.all fun u => thingOk k ix outside U u && match u with
    | .atom u => (ix.supports.getD u []).all fun x =>
      x.1.body.any (fun l => l.sign = .pos && U.contains (.atom l.atom)) || x.2.any fun x =>
        x.2.1.any U.contains || x.2.2.any (isTaken outside U) || match x.1 with
        | some cs => outside.contains cs || isShifted k said U cs x.2.2
        | none => false
    | _ => true

theorem Sum.countsAt_mono {s : Sum} {S I : Model} (hS : ∀ a, S a → I a) {v : Value} (h : s.countsAt S I v) : s.counts I v := by
  obtain ⟨cond, hm, hh⟩ := h
  exact ⟨cond, hm, holdsAt_same.1 (hh.mono hS)⟩

theorem sum_filter_mono {w : Value → Int} {p q : Value → Bool} : ∀ ts : List Value,
    (∀ t ∈ ts, (0 ≤ w t ∧ (p t = true → q t = true)) ∨ p t = q t) → ((ts.filter p).map w).sum ≤ ((ts.filter q).map w).sum
  | [], _ => by simp
  | t :: ts, h => by
    have rest := sum_filter_mono ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    have first := h t List.mem_cons_self
    cases hp : p t <;> cases hq : q t <;> simp only [List.filter_cons, hp, hq, ite_true, Bool.false_eq_true, ite_false,
      List.map_cons, List.sum_cons] <;> simp [hp, hq] at first <;> omega

open Classical in
theorem Sum.firstOf_mono {s : Sum} {S T : Value → Prop} (h : ∀ v, S v → T v) {n : Nat}
    (hw : ∀ v ∈ s.items.toList.take n, 0 ≤ s.fold.weight v ∨ (T v → S v)) : s.firstOf S n ≤ s.firstOf T n :=
  sum_filter_mono _ fun t ht => (hw t ht).imp
    (fun h0 => ⟨h0, fun hs => by simp only [decide_eq_true_eq] at hs ⊢; exact h t hs⟩)
    (fun back => by simp only [decide_eq_decide]; exact ⟨h t, back⟩)

open Classical in
theorem Sum.firstOf_le {s : Sum} {S : Value → Prop} {n : Nat} :
    s.firstOf S n ≤ highSum ((s.items.toList.take n).map s.fold.weight) :=
  (sum_range _ _).2

open Classical in
theorem Sum.firstOf_succ {s : Sum} {S : Value → Prop} {n : Nat} {v : Value} (hv : s.items[n]? = some v) :
    s.firstOf S (n + 1) = s.firstOf S n + if S v then s.fold.weight v else 0 := by
  have hv' : s.items.toList[n]? = some v := by simpa using hv
  simp only [Sum.firstOf, List.take_add_one, hv', Option.toList_some, List.filter_append, List.map_append, List.sum_append]
  by_cases hc : S v <;> simp [hc]

theorem Sum.only_holds {sums : Array Sum} {s : Sum} {v : Value} {c : Claim} (h : s.only v = some c) {I : Model}
    (hc : s.counts I v) : c.1.holds sums I ↔ c.2 = true := by
  simp only [Sum.only] at h
  split at h
  · next v' l e =>
    cases h
    obtain ⟨cond, hm, hh⟩ := hc
    have : (v, cond) ∈ s.elements.filter fun e => e.1 = v := by simp [hm]
    rw [e, List.mem_singleton, Prod.mk.injEq] at this
    obtain ⟨_, rfl⟩ := this
    exact litClaim_spec.2 (hh l (by simp))
  · cases h

/-- `S` is what is left of an answer without the group, and the clause is false. -/
structure Without (k : Key) (F : AFGround) (outside : Std.HashSet (List Claim)) (U : Std.HashSet Thing) (S I : Model) :
    Prop where
  sub : ∀ a, S a → I a
  heads : ∀ a, S a → a ∈ heads F
  gone : ∀ a, S a → .atom a ∉ U
  stay : ∀ a, I a → .atom a ∉ U → S a
  out : ∀ cs ∈ outside, ¬ AllHold k.sums I cs

theorem Without.isOff {k : Key} {F : AFGround} {outside : Std.HashSet (List Claim)} {U : Std.HashSet Thing} {S I : Model}
    (w : Without k F outside U S I) {t : Nat} {v : Value} (h : isOff (.of F k) outside U t v = true) :
    ¬ (k.sums.getD t default).countsAt S I v := by
  rintro ⟨cond, hm, hh⟩
  simp only [Cert.isOff, Index.of, Array.getElem?_map] at h
  split at h
  · cases h
  next m hs =>
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨s, hs, rfl⟩ := hs
  rw [Array.getD_eq_getD_getElem?, hs, Option.getD_some] at hm
  have h := List.all_eq_true.1 h (v, cond) (mem_group.2 ⟨hm, rfl⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Std.HashSet.contains_iff_mem,
    Bool.not_eq_true', ← Bool.not_eq_true] at h
  rcases h with ⟨⟨s, a⟩, hl, rfl, h⟩ | h
  · have ha : S a := hh _ hl
    exact h.elim (w.gone a ha) fun h => h (w.heads a ha)
  · exact w.out _ h (holds_bodyClaims.1 (holdsAt_same.1 (hh.mono w.sub)))

theorem Without.isKept {k : Key} {F : AFGround} {outside : Std.HashSet (List Claim)} {U : Std.HashSet Thing} {S I : Model}
    (w : Without k F outside U S I) {t : Nat} {v : Value} (h : isKept (.of F k) U t v = true)
    (hc : (k.sums.getD t default).counts I v) : (k.sums.getD t default).countsAt S I v := by
  obtain ⟨cond, hm, hh⟩ := hc
  simp only [Cert.isKept, Index.of, Array.getElem?_map] at h
  split at h
  · cases h
  next m hs =>
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨s, hs, rfl⟩ := hs
  refine ⟨cond, hm, fun l hl => ?_⟩
  rw [Array.getD_eq_getD_getElem?, hs, Option.getD_some] at hm
  have h := List.all_eq_true.1 (List.all_eq_true.1 h (v, cond) (mem_group.2 ⟨hm, rfl⟩)) l hl
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, Std.HashSet.contains_iff_mem] at h
  have hh := hh l hl
  obtain ⟨_ | _ | _, a⟩ := l
  · exact w.stay a hh (h.resolve_left (by simp))
  · exact hh
  · exact hh

theorem Without.isOut {k : Key} {F : AFGround} {outside : Std.HashSet (List Claim)} {U : Std.HashSet Thing} {S I : Model}
    (w : Without k F outside U S I) {c d : Claim} (h : isOut outside c d = true) (hc : c.1.holds k.sums I ↔ c.2 = true)
    (hd : d.1.holds k.sums I ↔ d.2 = true) : False := by
  simp only [Cert.isOut, Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h
  rcases h with h | h <;> exact w.out _ h (by simp [AllHold, hc, hd])

/-- Nothing of the group holds there. -/
theorem Without.thing {k : Key} {F : AFGround} {outside : Std.HashSet (List Claim)} {U : Std.HashSet Thing} {S I : Model}
    (w : Without k F outside U S I) (ok : ∀ u ∈ U, thingOk k (.of F k) outside U u = true) :
    ∀ u ∈ U, ¬ u.holdsAt k.sums S I := by
  have items : ∀ t i, .item t i ∈ U → ∀ v, (k.sums.getD t default).items[i]? = some v →
      ¬ (k.sums.getD t default).countsAt S I v := by
    intro t i hu v hv
    have h := ok _ hu
    simp only [thingOk, hv] at h
    exact w.isOff h
  have totals : ∀ t n least, .total t n least ∈ U →
      ¬ least ≤ (k.sums.getD t default).firstOf ((k.sums.getD t default).countsAt S I) n := by
    intro t n
    induction n with
    | zero =>
      intro least hu
      have h := ok _ hu
      simp only [thingOk, decide_eq_true_eq] at h
      simp only [Sum.firstOf, List.take_zero, List.filter_nil, List.map_nil, List.sum_nil]
      omega
    | succ n ih =>
      intro least hu
      have h := ok _ hu
      simp only [thingOk] at h
      split at h
      · cases h
      next v hv =>
      generalize hs : k.sums.getD t default = s at h hv ih
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨⟨hw, h1⟩, h2⟩ := h
      have hw : ∀ v ∈ s.items.toList.take n, 0 ≤ s.fold.weight v ∨ (s.counts I v → s.countsAt S I v) :=
        fun v hv => (hw v hv).imp id fun hk hc => hs ▸ w.isKept hk (hs ▸ hc)
      have mono := Sum.firstOf_mono (S := s.countsAt S I) (T := s.counts I) (fun v h => Sum.countsAt_mono w.sub h) hw
      have short : ∀ l, isShort outside U t n (highSum ((s.items.toList.take n).map s.fold.weight)) l = true →
          ¬ l ≤ s.firstOf (s.countsAt S I) n := by
        intro l hl
        simp only [isShort, Bool.or_eq_true, decide_eq_true_eq, Std.HashSet.contains_iff_mem] at hl
        rcases hl with (hl | hl) | hl
        · have := Sum.firstOf_le (s := s) (S := s.countsAt S I) (n := n)
          omega
        · exact ih l hl
        · intro hle
          exact w.out _ hl (by simp only [AllHold, List.mem_singleton, forall_eq, Thing.holds, hs, iff_true]; exact Int.le_trans hle mono)
      have h1 := short _ h1
      rw [Sum.firstOf_succ hv]
      split
      case isFalse => omega
      next hc =>
      intro hle
      have item : (Thing.item t n).holds k.sums I ↔ true = true := by
        simp only [Thing.holds, hs, hv, Option.some.injEq, exists_eq_left', iff_true]
        exact Sum.countsAt_mono w.sub hc
      have rest : (Thing.total t n (least - s.fold.weight v)).holds k.sums I ↔ true = true := by
        simp only [Thing.holds, hs, iff_true]
        exact Int.le_trans (by omega) mono
      simp only [Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h2
      rcases h2 with ((((h2 | h2) | h2) | h2) | h2) | h2
      · exact short _ h2 (by omega)
      · exact items t n h2 v (hs ▸ hv) (hs ▸ hc)
      · exact w.out _ h2 (by simp only [AllHold, List.mem_singleton, forall_eq, item])
      · exact w.isOut h2 item rest
      · split at h2
        · next c hc' =>
          have only := Sum.only_holds (sums := k.sums) hc' (Sum.countsAt_mono w.sub hc)
          simp only [Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h2
          rcases h2 with h2 | h2
          · exact w.out _ h2 (by simp only [AllHold, List.mem_singleton, forall_eq]; exact only)
          · exact w.isOut h2 only rest
        · cases h2
      · exact w.isOff h2 (hs ▸ hc)
  rintro (a | ⟨t, i⟩ | ⟨t, n, least⟩) hu hh
  · exact w.gone a hh hu
  · obtain ⟨v, hv, hh⟩ := hh
    exact items t i hu v hv hh
  · exact totals t n least hu hh

theorem loopOk_sound {k : Key} {F : AFGround} {C : List CLit} {us : List Thing} (h : loopOk k (.of F k) C us = true)
    {I : Model} (st : F.Stable I) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  simp only [loopOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h2 := List.all_eq_true.1 h2
  simp only [Bool.and_eq_true] at h2
  generalize hU : Std.HashSet.ofList us = U at h1 h2
  have mem : ∀ u, u ∈ U ↔ u ∈ us := fun u => by rw [← hU]; simp
  generalize ho : Std.HashSet.ofList (said k C) = outside at h2
  have out : ∀ cs ∈ outside, ¬ AllHold k.sums I cs := by
    intro cs hcs
    rw [← ho, Std.HashSet.mem_ofList, List.contains_iff_mem] at hcs
    exact said_spec no cs hcs
  let S : Model := fun a => I a ∧ .atom a ∉ U
  have w : Without k F outside U S I := ⟨fun _ h => h.1, fun a h => stable_heads st a h.1, fun _ h => h.2, fun _ h hn => ⟨h, hn⟩, out⟩
  have gone := w.thing fun u hu => (h2 u ((mem u).1 hu)).1
  have none : ∀ a, I a → .atom a ∉ U := by
    refine st.induct _ fun r xs hr hx hb _ hu => ?_
    have h := (h2 _ ((mem _).1 hu)).2
    simp only [List.all_eq_true] at h
    have h := h _ (mem_group.2 ⟨List.mem_map.2 ⟨_, hr, rfl⟩, rfl⟩)
    simp only [Bool.or_eq_true, List.any_eq_true (l := r.body), Bool.and_eq_true, decide_eq_true_eq,
      Std.HashSet.contains_iff_mem] at h
    rcases h with ⟨⟨s, a⟩, hl, rfl, ha⟩ | h
    · exact (hb _ hl).2 ha
    obtain ⟨_, hp, h⟩ := List.any_eq_true.1 h
    obtain ⟨⟨os, ys⟩, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, _⟩ := splits_spec hs
    have rest : AllMet S I ys := fun y hy => hx y (h2 y hy)
    have others : ∀ c ∈ os.flatMap othersIn, ¬ HoldsAt S I c := by
      intro c hc hh
      obtain ⟨y, hy, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨hy, ho⟩ := h1 y hy
      have hs : y.1 = .pos := by simp only [isOthers, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1.1.1
      have hm := hx y hy
      simp only [ALit.holds, hs] at hm
      exact (isOthers_head ho ((isOthers_holds ho S I).1 hm.1 ⟨c, hc, hh⟩)).2 hu
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Std.HashSet.contains_iff_mem] at h
    rcases h with (⟨u, hu, hU⟩ | ⟨c, hc, h⟩) | h
    · obtain ⟨x, hm, h⟩ := List.mem_filterMap.1 hu
      split at h
      case isFalse => cases h
      next hs =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      have hh := rest x hm
      simp only [ALit.holds, hs] at hh
      exact gone _ hU ((aggClaim_at hc w.heads).2.2 hh.1)
    · refine others c hc fun l hl => ?_
      have h := List.all_eq_true.1 h l hl
      simp only [Bool.and_eq_true, Bool.or_eq_true, Std.HashSet.contains_iff_mem, decide_eq_true_eq, Bool.not_eq_true',
        ← Bool.not_eq_true] at h
      have h1 := out _ h.1
      obtain ⟨_ | _ | _, b⟩ := l
      all_goals simp [AllHold, Thing.holds] at h1
      · exact ⟨h1, by simpa using h.2⟩
      · exact h1
      · exact h1
    · split at h
      · next ds e =>
        have body := (partClaims_spec e (stable_heads st)).2 ⟨holdsAt_same.1 (hb.mono fun _ h => h.1), allMet_whole rest⟩
        simp only [Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h
        rcases h with h | h
        · exact out _ h body
        · simp only [isShifted, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
            List.contains_iff_mem] at h
          obtain ⟨_, es, hm, h⟩ := h
          refine out es (by rw [← ho, Std.HashSet.mem_ofList, List.contains_iff_mem]; exact hm) fun c hc => ?_
          rcases h c hc with h | h
          · exact body c h
          · unfold isOther at h
            split at h
            · next b =>
              simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true,
                Std.HashSet.contains_iff_mem] at h
              have : ¬ I b := fun hI => others _ h.1 (List.forall_mem_singleton.2 ⟨hI, h.2⟩)
              simpa [Thing.holds] using this
            · next t i =>
              refine iff_of_false (fun hh => ?_) (by simp)
              obtain ⟨all, ha, hh⟩ := condsOf_spec.1 hh
              obtain ⟨cond, hc, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 h all ha)
              refine others cond hc fun l hl => ?_
              have h := List.all_eq_true.1 h l hl
              simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                ← Bool.not_eq_true, Std.HashSet.contains_iff_mem] at h
              have holds := (litClaim_spec (sums := k.sums)).1 ((holds_bodyClaims (sums := k.sums)).1 hh _ h.1)
              obtain ⟨_ | _ | _, b⟩ := l
              · exact ⟨holds, by simpa using h.2⟩
              · exact holds
              · exact holds
            · cases h
      · cases h
  obtain ⟨cs, h, hc⟩ := anyBody_spec h1 no
  split at h
  · next a =>
    rw [Std.HashSet.contains_iff_mem] at h
    have hold : a.holds k.sums I := by simpa [AllHold] using hc
    have e : S = I := funext fun a => propext ⟨fun h => h.1, fun h => ⟨h, none a h⟩⟩
    exact gone a h (by rw [e]; exact Thing.holdsAt_self.2 hold)
  · cases h

/-! ### Counting -/

/-- Bounds of a number, which may contradict each other. -/
structure Range where
  low : Int
  high : Int

def Range.has (r : Range) (n : Nat) : Prop := r.low ≤ n ∧ (n : Int) ≤ r.high

/-- What follows for `n` if `least ≤ n + more` is so, or isn't. -/
def Range.cut (r : Range) (least more : Nat) (holds : Bool) : Range :=
  if holds then ⟨max r.low ((least : Int) - more), r.high⟩ else ⟨r.low, min r.high ((least : Int) - more - 1)⟩

theorem Range.cut_has {r : Range} {n least more : Nat} {b : Bool} (h : r.has n) (hb : least ≤ n + more ↔ b = true) :
    (r.cut least more b).has n := by
  simp only [Range.has] at h
  cases b <;> simp only [Range.cut, Range.has, Bool.false_eq_true, ↓reduceIte, iff_false, iff_true] at hb ⊢ <;> omega

def nextStep (k : Key) (list i : Nat) (a : Value) (more : Bool) (r : Range) (l : CLit) : Range :=
  match k.meanings[l.1]? with
  | some (.count list' i' least) =>
    if list' ≠ list then r
    else if i' = i then r.cut least 0 (!l.2)
    else if i' = i + 1 then r.cut least more.toNat (!l.2)
    else r
  | some (.one a') => if a' = .atom a ∧ l.2 = more then ⟨0, -1⟩ else r
  | _ => r

/-- If the clause is false, how many of the first `i` atoms are true? `more` says whether the next one, `a`, is. -/
def nextRange (k : Key) (C : List CLit) (list i : Nat) (a : Value) (more : Bool) : Range :=
  C.foldl (nextStep k list i a more) ⟨0, i⟩

/-- The clause says how the count of a list's first `i + 1` atoms follows from that of its first `i`. -/
def countOk (k : Key) (C : List CLit) : Bool :=
  C.any fun l => match k.meanings[l.1]? with
    | some (.count list (i + 1) _) => match (k.list list)[i]? with
      | some a => [true, false].all fun more => let r := nextRange k C list i a more; r.high < r.low
      | none => false
    | _ => false

theorem foldl_invariant {α β} {f : β → α → β} {P : β → Prop} : ∀ {xs : List α} {b : β}, P b →
    (∀ b, ∀ x ∈ xs, P b → P (f b x)) → P (xs.foldl f b)
  | [], _, h, _ => h
  | x :: xs, _, h, hs => foldl_invariant (xs := xs) (hs _ x (by simp) h) fun b y hy => hs b y (by simp [hy])

theorem trueIn_le {I : Model} {as : List Value} : trueIn I as ≤ as.length := List.countP_le_length

open Classical in
theorem trueIn_take {I : Model} {as : List Value} {i : Nat} {a : Value} (h : as[i]? = some a) :
    trueIn I (as.take (i + 1)) = trueIn I (as.take i) + (decide (I a)).toNat := by
  simp only [trueIn, List.take_add_one, h, Option.toList_some, List.countP_append, List.countP_singleton]
  by_cases ha : I a <;> simp [ha]

open Classical in
theorem countOk_sound {k : Key} {C : List CLit} (h : countOk k C = true) (I : Model) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  simp only [countOk, List.any_eq_true] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  case h_2 => cases h
  next list i _ _ =>
  split at h
  case h_2 => cases h
  next a ha =>
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have h := h (decide (I a)) (by cases decide (I a) <;> simp)
  have : (nextRange k C list i a (decide (I a))).has (trueIn I ((k.list list).take i)) := by
    refine foldl_invariant (P := fun r : Range => r.has (trueIn I ((k.list list).take i))) ?_ ?_
    · have := trueIn_le (I := I) (as := (k.list list).take i)
      simp only [List.length_take] at this
      simp only [Range.has]
      omega
    · intro r l hl hr
      have hl := no l hl
      obtain ⟨v, b⟩ := l
      simp only [Key.lit, Key.holds] at hl
      simp only [nextStep]
      split
      · next l' i' least hm =>
        simp only [hm] at hl
        split
        · exact hr
        next e =>
        have e : l' = list := Classical.byContradiction e
        subst e
        split
        · next e =>
          subst e
          exact Range.cut_has hr (by cases b <;> simp_all)
        split
        · next e =>
          subst e
          rw [trueIn_take ha] at hl
          exact Range.cut_has hr (by cases b <;> simp_all)
        · exact hr
      · next a' hm =>
        simp only [hm] at hl
        split
        · next e =>
          obtain ⟨rfl, rfl⟩ := e
          simp [Thing.holds] at hl
        · exact hr
      · exact hr
  simp only [Range.has] at this
  omega

/-- The atoms among `all` of which the claims say that they are true, or false. -/
def claimed (all : Std.HashSet Value) (known : List Claim) (b : Bool) : List Value :=
  (Std.HashSet.ofList (known.filterMap fun
    | (.atom a, b') => if b' = b && all.contains a then some a else none
    | _ => none)).toList

/-- Whether a list has just these atoms, each once. -/
def lists (as : List Value) (all : Std.HashSet Value) : Bool :=
  as.length = all.size && as.all all.contains && all.toList.all (Std.HashSet.ofList as).contains

def chosenStep (k : Key) (all : Std.HashSet Value) (r : Range) (l : CLit) : Range :=
  match k.meanings[l.1]? with
  | some (.count list i least) =>
    if i = (k.list list).length ∧ lists (k.list list) all then r.cut least 0 (!l.2) else r
  | _ => r

/-- If the clause is false, how many atoms does the choice have? -/
def chosenRange (k : Key) (C : List CLit) (all : Std.HashSet Value) : Range :=
  let known := k.known C
  C.foldl (chosenStep k all)
    ⟨(claimed all known true).length, all.toList.length - (claimed all known false).length⟩

def boundsOk (k : Key) (ix : Index) (C : List CLit) : Bool :=
  anyBody k C fun cs => (ix.counts.getD cs []).any fun (d, _) =>
    d.elements.all (·.2.isEmpty) &&
      let r := chosenRange k C (Std.HashSet.ofList (d.elements.map (·.1)))
      r.high < r.low || !feasible r.low.toNat r.high.toNat d.lower d.upper

open Classical in
theorem atLeast_iff {I : Model} {S : Value → Prop} {as : List Value} (hd : as.Nodup) (hs : ∀ a, S a ↔ a ∈ as ∧ I a)
    (n : Nat) : AtLeast S n ↔ n ≤ trueIn I as := by
  have e : trueIn I as = (as.filter fun a => decide (I a)).length := List.countP_eq_length_filter
  constructor
  · rintro ⟨all, ha, h, rfl⟩
    rw [e]
    exact ha.length_le_of_subset fun a h' => by simpa using (hs a).1 (h a h')
  · intro h
    refine ⟨(as.filter fun a => decide (I a)).take n, ?_, fun a ha => ?_, ?_⟩
    · exact (hd.filter _).sublist (List.take_sublist ..)
    · exact (hs a).2 (by simpa using List.mem_of_mem_take ha)
    · rw [List.length_take]
      omega

theorem mem_claimed {all : Std.HashSet Value} {known : List Claim} {b : Bool} {a : Value} :
    a ∈ claimed all known b ↔ (.atom a, b) ∈ known ∧ a ∈ all := by
  simp only [claimed, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_filterMap]
  constructor
  · rintro ⟨⟨t, b'⟩, hm, h⟩
    split at h
    · next a' _ e =>
      cases e
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Std.HashSet.contains_iff_mem] at hc
        obtain ⟨rfl, hc⟩ := hc
        exact ⟨hm, hc⟩
      · cases h
    · cases h
  · rintro ⟨h, h'⟩
    exact ⟨_, h, by simp [h']⟩

theorem perm_of_subset : ∀ {as bs : List Value}, as.Nodup → as ⊆ bs → bs.length ≤ as.length → List.Perm as bs
  | [], bs, _, _, h => by
    have : bs = [] := List.length_eq_zero_iff.1 (by simpa using h)
    rw [this]
  | a :: as, bs, hd, hs, h => by
    rw [List.nodup_cons] at hd
    have ha : a ∈ bs := hs (List.mem_cons_self ..)
    refine ((perm_of_subset hd.2 ?_ ?_).cons a).trans (List.perm_cons_erase ha).symm
    · intro x hx
      exact (List.mem_erase_of_ne (by rintro rfl; exact hd.1 hx)).2 (hs (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem ha]
      simp only [List.length_cons] at h
      omega

open Classical in
theorem lists_spec {as : List Value} {all : Std.HashSet Value} (h : lists as all = true) (I : Model) :
    trueIn I as = trueIn I all.toList := by
  simp only [lists, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, Std.HashSet.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have p : List.Perm all.toList as :=
    perm_of_subset (nodup_toList all) h3 (by rw [h1, Std.HashSet.length_toList]; exact Nat.le_refl _)
  exact (p.countP_eq _).symm

open Classical in
theorem chosenRange_spec {k : Key} {C : List CLit} {all : Std.HashSet Value} {I : Model}
    (no : ∀ l ∈ C, ¬ k.lit I l) : (chosenRange k C all).has (trueIn I all.toList) := by
  have kn := known_spec no
  refine foldl_invariant (P := fun r : Range => r.has (trueIn I all.toList)) ?_ ?_
  · have e : trueIn I all.toList = (all.toList.filter fun a => decide (I a)).length := List.countP_eq_length_filter
    have low : (claimed all (k.known C) true).length ≤ trueIn I all.toList := by
      rw [e]
      refine (nodup_toList _).length_le_of_subset fun a ha => ?_
      obtain ⟨h1, h2⟩ := mem_claimed.1 ha
      have := kn _ h1
      simp only [iff_true, Thing.holds] at this
      simp [h2, this]
    have high : (claimed all (k.known C) false ++ all.toList.filter fun a => decide (I a)).length ≤ all.toList.length := by
      refine List.Nodup.length_le_of_subset ?_ fun a ha => ?_
      · refine List.nodup_append.2 ⟨nodup_toList _, (nodup_toList _).filter _, ?_⟩
        rintro a ha b hb rfl
        have := kn _ (mem_claimed.1 ha).1
        simp_all [Thing.holds]
      · rcases List.mem_append.1 ha with ha | ha
        · simpa using (mem_claimed.1 ha).2
        · exact (List.mem_filter.1 ha).1
    rw [List.length_append, ← e] at high
    simp only [Range.has]
    omega
  · intro r l hl hr
    have hl := no l hl
    obtain ⟨v, b⟩ := l
    simp only [Key.lit, Key.holds] at hl
    simp only [chosenStep]
    split
    · next hm =>
      simp only [hm] at hl
      split
      · next e =>
        rw [e.1, List.take_length, lists_spec e.2] at hl
        exact Range.cut_has hr (by cases b <;> simp_all)
      · exact hr
    · exact hr

theorem boundsOk_sound {k : Key} {F : AFGround} {C : List CLit} (h : boundsOk k (.of F k) C = true) {I : Model}
    (st : F.Stable I) : ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  obtain ⟨cs, h, hc⟩ := anyBody_spec h no
  simp only [Index.of, List.any_eq_true, mem_group, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨d, ds⟩, ⟨hd, rfl⟩, he, h⟩ := h
  simp only at he h
  obtain ⟨xs, hd, spec⟩ := mem_withClaims (mem_known? hd)
  obtain ⟨hh, hx⟩ := (spec _ rfl I (stable_heads st)).1 hc
  have within := st.counted _ ⟨d, xs, hd, hx, rfl⟩ hh
  have r := chosenRange_spec (all := Std.HashSet.ofList (d.elements.map (·.1))) no
  have count := atLeast_iff (I := I) (S := d.toCount.chosen I) (nodup_toList (.ofList (d.elements.map (·.1)))) (by
    intro a
    simp only [Count.chosen, FCount.toCount, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem,
      List.mem_map]
    constructor
    · rintro ⟨ha, cond, hm, _⟩
      exact ⟨⟨_, hm, rfl⟩, ha⟩
    · rintro ⟨⟨⟨a, cond⟩, hm, rfl⟩, ha⟩
      have := he _ hm
      simp only at this
      subst this
      exact ⟨ha, [], hm, by simp [Holds]⟩)
  simp only [Range.has] at r
  rcases h with h | h
  · omega
  · have := feasible_of_within (S := d.toCount.chosen I) ((count (chosenRange k C (Std.HashSet.ofList (d.elements.map (·.1)))).low.toNat).2 (by omega))
      (size := (chosenRange k C (Std.HashSet.ofList (d.elements.map (·.1)))).high.toNat)
      (fun n hn => by have := (count n).1 hn; omega) within
    exact absurd (h.symm.trans this) (by simp)

/-! ### Sums of tuples -/

/-- If the clause were false, then an item would count without a condition that holds, or the other way round. -/
def itemOk (k : Key) (C : List CLit) (t i : Nat) : Bool :=
  let s := k.sums.getD t default
  match s.items[i]? with
  | none => false
  | some v =>
    let known := k.known C
    let K := Std.HashSet.ofList known
    let conds := (s.elements.filter fun e => e.1 = v).map fun e => bodyClaims e.2
    if K.contains (.item t i, true) then
      let no := C.filterMap k.claims
      conds.all fun cond => cond.any (fun c => K.contains (c.1, !c.2)) || no.any fun cs => cs.all cond.contains
    else K.contains (.item t i, false) && conds.any fun cond => cond.all K.contains

theorem itemOk_sound {k : Key} {C : List CLit} {t i : Nat} (h : itemOk k C t i = true) (I : Model) :
    ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  have kn := known_spec no
  simp only [itemOk] at h
  split at h
  · cases h
  next v hv =>
  have item : Thing.holds k.sums I (.item t i) ↔ (k.sums.getD t default).counts I v := by
    simp only [Thing.holds, hv, Option.some.injEq, exists_eq_left']
  split at h
  · next hk =>
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hk
    have hk := kn _ hk
    simp only [item, iff_true] at hk
    obtain ⟨cond, hm, hh⟩ := hk
    simp only [List.all_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
      Std.HashSet.contains_ofList, List.contains_iff_mem] at h
    have hh := holds_bodyClaims (sums := k.sums).1 hh
    rcases h _ ⟨_, ⟨hm, rfl⟩, rfl⟩ with ⟨c, hc, h⟩ | ⟨cs, hcs, h⟩
    · have h1 := hh c hc
      have h2 := kn _ h
      simp only at h2
      rw [h1] at h2
      cases c.2 <;> simp at h2
    · obtain ⟨l, hl, e⟩ := List.mem_filterMap.1 hcs
      exact no l hl ((claims_spec e I).2 fun c hc => hh c (h c hc))
  · simp only [Bool.and_eq_true, List.any_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq, List.all_eq_true,
      Std.HashSet.contains_ofList, List.contains_iff_mem] at h
    obtain ⟨hk, _, ⟨⟨_, cond⟩, ⟨hm, rfl⟩, rfl⟩, h⟩ := h
    have hk := kn _ hk
    simp only [item, Bool.false_eq_true, iff_false] at hk
    exact hk ⟨cond, hm, holds_bodyClaims.2 fun c hc => kn c (h c hc)⟩

/-! ### Totals -/

/-- What follows for the total `n` if `least ≤ n + more` is so, or isn't. -/
def Range.cutInt (r : Range) (least more : Int) (holds : Bool) : Range :=
  if holds then ⟨max r.low (least - more), r.high⟩ else ⟨r.low, min r.high (least - more - 1)⟩

/-- What a claim says about the total of the first `i` items, given whether the next one counts. -/
def nextTotalStep (t i : Nat) (only : Option Claim) (weight : Int) (next : Bool) (r : Range) (c : Claim) : Range :=
  match c with
  | (.total t' n least, b) =>
    if t' ≠ t then r
    else if n = i then r.cutInt least 0 b
    else if n = i + 1 then r.cutInt least (if next then weight else 0) b
    else r
  | (.item t' i', b) => if t' = t ∧ i' = i ∧ b ≠ next then ⟨0, -1⟩ else r
  | (.atom a, b) => match only with
    | some (a', b') => if a' = .atom a ∧ (b == b') ≠ next then ⟨0, -1⟩ else r
    | none => r

/-- The clause says how the total of the first `i + 1` items follows from that of the first `i`. -/
def nextTotalOk (k : Key) (C : List CLit) (t i : Nat) : Bool :=
  let s := k.sums.getD t default
  match s.items[i]? with
  | none => false
  | some v =>
    let ws := (s.items.toList.take i).map s.fold.weight
    let known := k.known C
    let start : Range := ⟨lowSum ws, highSum ws⟩
    [true, false].all fun next =>
      let step := nextTotalStep t i (s.only v) (s.fold.weight v) next
      let r := known.foldl step start
      let isOut (r : Range) : Bool := r.high < r.low
      -- Either no total is left, or a literal says only what follows.
      isOut r || C.any fun l => match k.claims l with
        | some cs => cs.all fun c => isOut (step r (c.1, !c.2))
        | none => false

open Classical in
theorem nextTotalOk_sound {k : Key} {C : List CLit} {t i : Nat} (h : nextTotalOk k C t i = true) (I : Model) :
    ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ l ∈ C, ¬ k.lit I l := fun l hl h => no ⟨l, hl, h⟩
  have kn := known_spec no
  simp only [nextTotalOk] at h
  split at h
  · cases h
  next v hv =>
  generalize hs : k.sums.getD t default = s at h hv
  have h := List.all_eq_true.1 h (decide (s.counts I v)) (by cases decide (s.counts I v) <;> simp)
  let has (r : Range) : Prop := r.low ≤ s.first I i ∧ s.first I i ≤ r.high
  have cut : ∀ {r : Range} {least more : Int} {b : Bool}, has r → (least ≤ s.first I i + more ↔ b = true) →
      has (r.cutInt least more b) := by
    intro r least more b hr hb
    simp only [has] at hr
    cases b <;> simp only [Range.cutInt, has, Bool.false_eq_true, ↓reduceIte, iff_false, iff_true] at hb ⊢ <;> omega
  have hv' : s.items.toList[i]? = some v := by simpa using hv
  have next : s.first I (i + 1) = s.first I i + if decide (s.counts I v) = true then s.fold.weight v else 0 := by
    simpa using Sum.firstOf_succ hv
  have only : ∀ {c : Claim}, s.only v = some c → (s.counts I v ↔ (c.1.holds k.sums I ↔ c.2 = true)) := by
    intro c hc
    simp only [Sum.only] at hc
    split at hc
    · next v' l e =>
      cases hc
      have mem : ∀ cond, (v, cond) ∈ s.elements ↔ cond = [l] := by
        intro cond
        have : (v, cond) ∈ s.elements.filter (fun e => e.1 = v) ↔ (v, cond) ∈ s.elements := by simp
        rw [← this, e]
        have hv : (v', [l]) ∈ s.elements.filter (fun e => e.1 = v) := by rw [e]; simp
        have hv : v' = v := by simpa using (List.mem_filter.1 hv).2
        simp [hv]
      rw [litClaim_spec]
      constructor
      · rintro ⟨cond, hm, hh⟩
        rw [mem] at hm
        subst hm
        exact hh l (by simp)
      · exact fun hh => ⟨[l], (mem _).2 rfl, by simpa [Holds] using hh⟩
    · cases hc
  have step : ∀ {r : Range} {c : Claim}, has r → (c.1.holds k.sums I ↔ c.2 = true) →
      has (nextTotalStep t i (s.only v) (s.fold.weight v) (decide (s.counts I v)) r c) := by
    rintro r ⟨c, b⟩ hr hc
    simp only at hc
    simp only [nextTotalStep]
    split
    · next t' n least b e =>
      cases e
      split
      · exact hr
      next e =>
      have e := Classical.not_not.1 e
      subst e
      simp only [Thing.holds, hs] at hc
      split
      · next e =>
        subst e
        exact cut hr (by simpa using hc)
      split
      · next e =>
        subst e
        rw [next] at hc
        exact cut hr hc
      · exact hr
    · next t' i' b e =>
      cases e
      split
      · next e =>
        obtain ⟨rfl, rfl, e⟩ := e
        simp only [Thing.holds, hs, hv, Option.some.injEq, exists_eq_left'] at hc
        refine absurd ?_ e
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact hc.symm
      · exact hr
    · next a b e =>
      cases e
      split
      · next a' b' e =>
        split
        · next e' =>
          obtain ⟨rfl, e'⟩ := e'
          have := only e
          simp only [hc] at this
          refine absurd ?_ e'
          rw [Bool.eq_iff_iff, decide_eq_true_eq, this]
          cases b <;> cases b' <;> simp
        · exact hr
      · exact hr
  have start : has ⟨lowSum ((s.items.toList.take i).map s.fold.weight), highSum ((s.items.toList.take i).map s.fold.weight)⟩ :=
    sum_range (fun t => decide (s.counts I t)) _
  have all := foldl_invariant (P := has) (f := nextTotalStep t i (s.only v) (s.fold.weight v) (decide (s.counts I v)))
    (xs := k.known C) start fun r c hc hr => step hr (kn c hc)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨l, hl, h⟩
  · simp only [has] at all
    omega
  · split at h
    · next cs hcs =>
      refine no l hl ((claims_spec hcs I).2 fun c hc => Classical.byContradiction fun hn => ?_)
      have h := List.all_eq_true.1 h c hc
      simp only [decide_eq_true_eq] at h
      have := step all (c := (c.1, !c.2)) (by cases hb : c.2 <;> simp_all)
      simp only [has] at this
      omega
    · cases h

/-- Whether it is known that the item `i` of the sum `t` counts, or that it doesn't. -/
def says (K : Std.HashSet Claim) (t i : Nat) (only : Option Claim) (b : Bool) : Bool :=
  K.contains (.item t i, b) || match only with
    | some c => K.contains (c.1, c.2 == b)
    | none => false

/-- What the item adds, given what is known. -/
def itemRange (K : Std.HashSet Claim) (t i : Nat) (part : Option Claim × Int) : Range :=
  if says K t i part.1 true then ⟨part.2, part.2⟩
  else if says K t i part.1 false then ⟨0, 0⟩ else ⟨min part.2 0, max part.2 0⟩

def totalStep (t n : Nat) (r : Range) (c : Claim) : Range :=
  match c with
  | (.total t' n' least, b) => if t' = t ∧ n' = n then r.cutInt least 0 b else r
  | _ => r

/-- If the clause is false, then what is known of a sum's items doesn't fit what is said about its total. -/
def totalOk (k : Key) (parts : Array (List (Option Claim × Int))) (C : List CLit) : Bool :=
  let known := k.known C
  let K := Std.HashSet.ofList known
  known.any fun c => match c.1 with
    | .total t n _ => match parts[t]? with
      | some ps => n = ps.length &&
        let rs := ps.zipIdx.map fun p => itemRange K t p.2 p.1
        let r := known.foldl (totalStep t n) ⟨(rs.map (·.low)).sum, (rs.map (·.high)).sum⟩
        r.high < r.low
      | none => false
    | _ => false

theorem onlyOf_spec {s : Sum} {sums : Array Sum} {v : Value} {c : Claim} {I : Model}
    (h : onlyOf ((group (·.1) s.elements).getD v []) = some c) : s.counts I v ↔ (c.1.holds sums I ↔ c.2 = true) := by
  simp only [onlyOf] at h
  split at h
  case h_2 => cases h
  next v' l e =>
  cases h
  have mem : ∀ cond, (v, cond) ∈ s.elements ↔ (v, cond) = (v', [l]) := by
    intro cond
    have := mem_group (key := fun x : Value × List GLit => x.1) (xs := s.elements) (b := v) (x := (v, cond))
    rw [e] at this
    simpa using this.symm
  have hv : v' = v := by
    have := (mem_group (key := fun x : Value × List GLit => x.1) (xs := s.elements) (b := v) (x := (v', [l]))).1
      (by rw [e]; simp)
    exact this.2
  subst hv
  rw [litClaim_spec]
  constructor
  · rintro ⟨cond, hm, hh⟩
    have := (mem cond).1 hm
    simp only [Prod.mk.injEq, true_and] at this
    subst this
    exact hh l (by simp)
  · exact fun hh => ⟨[l], (mem _).2 rfl, by simpa [Holds] using hh⟩

theorem sum_filter {α} {p : α → Bool} {w : α → Int} : ∀ {xs : List α},
    ((xs.filter p).map w).sum = (xs.map fun x => if p x then w x else 0).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_filter (p := p) (w := w) (xs := xs)
    rw [List.filter_cons]
    split <;> simp_all

theorem sum_between {α} {low high f : α → Int} : ∀ {xs : List α}, (∀ x ∈ xs, low x ≤ f x ∧ f x ≤ high x) →
    (xs.map low).sum ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ (xs.map high).sum
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := sum_between fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    omega

open Classical in
theorem totalOk_sound {k : Key} {C : List CLit} (h : totalOk k (k.sums.map Sum.parts) C = true) (I : Model) :
    ∃ l ∈ C, k.lit I l := by
  refine Classical.byContradiction fun no => ?_
  have kn := known_spec (k := k) (I := I) (C := C) fun l hl h => no ⟨l, hl, h⟩
  have inK : ∀ {c : Claim}, (Std.HashSet.ofList (k.known C)).contains c = true → (c.1.holds k.sums I ↔ c.2 = true) := by
    intro c hc
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
    exact kn c hc
  simp only [totalOk, List.any_eq_true] at h
  obtain ⟨⟨c, b⟩, _, h⟩ := h
  split at h
  case h_2 => cases h
  next t n _ _ =>
  split at h
  case h_2 => cases h
  next ps hp =>
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  have hd : k.sums.getD t default = s := by rw [Array.getD_eq_getD_getElem?, hs]; rfl
  have hl : n = s.items.toList.length := by simpa [Sum.parts] using hn
  let has (r : Range) : Prop := r.low ≤ s.first I n ∧ s.first I n ≤ r.high
  have start : has ⟨((s.parts.zipIdx.map fun p => itemRange (.ofList (k.known C)) t p.2 p.1).map (·.low)).sum,
      ((s.parts.zipIdx.map fun p => itemRange (.ofList (k.known C)) t p.2 p.1).map (·.high)).sum⟩ := by
    have total : s.first I n = (s.items.toList.zipIdx.map fun x => if s.counts I x.1 then s.fold.weight x.1 else 0).sum := by
      rw [Sum.first, Sum.firstOf, hl, List.take_length, sum_filter, ← List.zipIdx_map_fst 0 s.items.toList, List.map_map]
      simp [Function.comp_def]
    simp only [has, total, Sum.parts, List.zipIdx_map, List.map_map]
    refine sum_between fun x hx => ?_
    obtain ⟨v, i⟩ := x
    have hv : s.items[i]? = some v := by simpa [List.mem_zipIdx_iff_getElem?] using hx
    have item : Thing.holds k.sums I (.item t i) ↔ s.counts I v := by
      simp only [Thing.holds, hd, hv, Option.some.injEq, exists_eq_left']
    have said : ∀ b, says (.ofList (k.known C)) t i (onlyOf ((group (·.1) s.elements).getD v [])) b = true →
        (s.counts I v ↔ b = true) := by
      intro b hb
      simp only [says] at hb
      rcases Bool.or_eq_true_iff.1 hb with hb | hb
      · exact item.symm.trans (inK hb)
      · split at hb
        · next c hc =>
          rw [onlyOf_spec (sums := k.sums) hc, inK hb]
          cases c.2 <;> cases b <;> simp
        · cases hb
    simp only [Function.comp_apply, itemRange, Prod.map_apply, id_eq]
    split
    · next hb => simp [(said true hb).2 rfl]
    · split
      · next hb => simp [show ¬ s.counts I v by simpa using said false hb]
      · split <;> simp only <;> omega
  have all := foldl_invariant (P := has) (f := totalStep t n) (xs := k.known C) start fun r c hc hr => by
    obtain ⟨c, b⟩ := c
    have hc := kn _ hc
    simp only [totalStep]
    split
    · next t' n' least' b' e =>
      cases e
      split
      · next e =>
        obtain ⟨rfl, rfl⟩ := e
        simp only [Thing.holds, hd] at hc
        simp only [has] at hr
        cases b <;> simp only [Range.cutInt, has, Bool.false_eq_true, ↓reduceIte, iff_false, iff_true] at hc ⊢ <;> omega
      · exact hr
    · exact hr
  simp only [has] at all
  omega

/-! ### Variables that count

Further variables say how many literals of a group are true. A group may have others of these, but only earlier ones. -/

def Tallies.group (t : Tallies) (g : Nat) : List CLit := t.groups.getD g []

open Classical in
/-- Whether a variable is true. A literal that isn't an earlier variable's counts as false. -/
noncomputable def value (k : Key) (t : Tallies) (I : Model) (v : Nat) : Prop :=
  if v < k.meanings.size then k.holds I v else
    match t.outputs[v - k.meanings.size]? with
    | some (g, least) => least ≤ (t.group g).countP fun l => if _ : l.1 < v then decide (value k t I l.1 ↔ l.2 = true) else false
    | none => False
termination_by v

def isTrue (k : Key) (t : Tallies) (I : Model) (l : CLit) : Prop := value k t I l.1 ↔ l.2 = true

theorem isTrue_flip {k : Key} {t : Tallies} {I : Model} {l : CLit} : isTrue k t I (flip l) ↔ ¬ isTrue k t I l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [isTrue, flip]

theorem isTrue_base {k : Key} {t : Tallies} {I : Model} {l : CLit} (h : l.1 < k.meanings.size) :
    isTrue k t I l ↔ k.lit I l := by
  rw [isTrue, value, ite_eq_left h, Key.lit]

/-- The group's literals and the count that this variable is about. -/
def countOf (k : Key) (t : Tallies) (v : Nat) : Option (Nat × Nat) :=
  if v < k.meanings.size then none else
    match t.outputs[v - k.meanings.size]? with
    | some (g, least) => if (t.group g).all fun l => l.1 < v then some (g, least) else none
    | none => none

open Classical in
noncomputable def trueOf (k : Key) (t : Tallies) (I : Model) (ls : List CLit) : Nat := ls.countP fun l => decide (isTrue k t I l)

theorem countOf_spec {k : Key} {t : Tallies} {v g least : Nat} (h : countOf k t v = some (g, least)) (I : Model) :
    value k t I v ↔ least ≤ trueOf k t I (t.group g) := by
  simp only [countOf] at h
  split at h
  · cases h
  next hv =>
  split at h
  case h_2 => cases h
  next g' least' ho =>
  split at h
  case isFalse => cases h
  next ha =>
  cases h
  rw [value, ite_eq_right hv, ho]
  simp only [List.all_eq_true, decide_eq_true_eq] at ha
  refine iff_of_eq (congrArg _ (List.countP_congr fun l hl => ?_))
  simp only [ha l hl, dite_true, decide_eq_true_eq]
  exact Iff.rfl

/-- If the clause is false, then enough literals of a group are true for one of its variables. -/
def tallyOk (k : Key) (t : Tallies) (C : List CLit) : Bool :=
  let S := Std.HashSet.ofList C
  C.any fun l => l.2 && match countOf k t l.1 with
    | some (g, least) => least ≤ (t.group g).countP fun x => S.contains (flip x)
    | none => false

theorem tallyOk_sound {k : Key} {t : Tallies} {C : List CLit} (h : tallyOk k t C = true) (I : Model) :
    ∃ l ∈ C, isTrue k t I l := by
  refine Classical.byContradiction fun no => ?_
  simp only [not_exists, not_and] at no
  simp only [tallyOk, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨v, b⟩, hl, hb, h⟩ := h
  split at h
  case h_2 => cases h
  next g least hc =>
  refine no _ hl ?_
  simp only at hb
  simp only [isTrue, hb, iff_true]
  refine (countOf_spec hc I).2 (Nat.le_trans (of_decide_eq_true h) (List.countP_mono_left fun x _ hx => ?_))
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hx
  simpa [isTrue_flip] using no _ hx

/-! ### Costs

What an answer costs is a sum over atoms. The proof may count some of it in another way: if each literal of a group costs at
least `w`, then `w` is taken from each, and put on each of the group's variables that says that 1, 2, .. of them are true. If
these are all of them, this is the same, and if not, it is less. -/

/-- How much an answer has to cost to be of no interest. -/
structure Limit where
  /-- For each priority, with the highest one first, its costs and what they sum up to at the limit. -/
  levels : List (List (Value × Int) × Int)
  /-- Whether the limit itself is of no interest. -/
  ties : Bool

/-- It costs as much as the limit, or more. -/
def Limit.Beyond (m : Limit) (I : Model) : Prop := reaches m.ties (m.levels.map fun l => (l.2, paid I l.1)) = true

/-- A number, and what is added to it if these variables are true. -/
structure Form where
  base : Int
  terms : List (Nat × Int)
deriving Inhabited

open Classical in
noncomputable def sumOf (f : Nat → Prop) (ts : List (Nat × Int)) : Int := (ts.map fun x => if f x.1 then x.2 else 0).sum

noncomputable def Form.eval (f : Nat → Prop) (e : Form) : Int := e.base + sumOf f e.terms

theorem sumOf_append {f : Nat → Prop} {xs ys : List (Nat × Int)} : sumOf f (xs ++ ys) = sumOf f xs + sumOf f ys := by
  simp [sumOf]

theorem sumOf_cons {f : Nat → Prop} {x : Nat × Int} {ys : List (Nat × Int)} :
    sumOf f (x :: ys) = sumOf f [x] + sumOf f ys := by
  simp [sumOf]

def addAll (es : List Form) : Form := ⟨(es.map (·.base)).sum, es.flatMap (·.terms)⟩

theorem eval_addAll {f : Nat → Prop} : ∀ {es : List Form}, (addAll es).eval f = (es.map (Form.eval f)).sum
  | [] => by simp [addAll, Form.eval, sumOf]
  | e :: es => by
    have ih := eval_addAll (f := f) (es := es)
    simp only [addAll, Form.eval, List.map_cons, List.sum_cons, List.flatMap_cons, sumOf_append] at ih ⊢
    omega

theorem sum_le {α} {f g : α → Int} : ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := sum_le fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Adds up what is about the same variable, if it is in turn. -/
def merge (ts : List (Nat × Int)) : List (Nat × Int) :=
  ts.foldl (fun out x => match out with
    | y :: ys => if y.1 = x.1 then (y.1, y.2 + x.2) :: ys else x :: y :: ys
    | [] => [x]) []

theorem sumOf_merge {f : Nat → Prop} {ts : List (Nat × Int)} : sumOf f (merge ts) = sumOf f ts := by
  have : ∀ (ts out : List (Nat × Int)), sumOf f (ts.foldl (fun out x => match out with
      | y :: ys => if y.1 = x.1 then (y.1, y.2 + x.2) :: ys else x :: y :: ys
      | [] => [x]) out) = sumOf f out + sumOf f ts := by
    intro ts
    induction ts with
    | nil => simp [sumOf]
    | cons x ts ih =>
      intro out
      rw [List.foldl_cons, ih, sumOf_cons (x := x) (ys := ts)]
      cases out with
      | nil => simp [sumOf]
      | cons y ys =>
        simp only
        split
        · next e =>
          rw [sumOf_cons, sumOf_cons (x := y)]
          by_cases hf : f y.1 <;> simp [sumOf, ← e, hf] <;> omega
        · rw [sumOf_cons, sumOf_cons (x := y)]
          omega
  have := this ts []
  rw [show sumOf f [] = 0 by simp [sumOf], Int.zero_add] at this
  exact this

/-- The same, with each variable once and none for nothing. -/
def Form.tidy (e : Form) : Form :=
  ⟨e.base, (merge (e.terms.mergeSort fun x y => x.1 ≤ y.1)).filter (·.2 ≠ 0)⟩

theorem sumOf_filter {f : Nat → Prop} : ∀ {ts : List (Nat × Int)}, sumOf f (ts.filter (·.2 ≠ 0)) = sumOf f ts
  | [] => rfl
  | x :: ts => by
    have ih := sumOf_filter (f := f) (ts := ts)
    rw [List.filter_cons, sumOf_cons (x := x) (ys := ts), ← ih]
    split
    · rw [sumOf_cons]
    · next h =>
      have h : x.2 = 0 := by simpa using h
      simp [sumOf, h]

theorem eval_tidy {f : Nat → Prop} {e : Form} : e.tidy.eval f = e.eval f := by
  have perm := (List.mergeSort_perm e.terms fun x y => decide (x.1 ≤ y.1)).map fun x => by
    classical exact if f x.1 then x.2 else 0
  simp only [Form.eval, Form.tidy, sumOf_filter, sumOf_merge]
  refine congrArg _ ?_
  simp only [sumOf]
  exact perm_sum perm

/-- The variable of each atom that has one. -/
def varsOf (k : Key) : Std.HashMap Value Nat :=
  (k.meanings.toList.zipIdx).foldl (fun m x => match x.1 with
    | .one (.atom a) => m.insert a x.2
    | _ => m) ∅

/-- What an atom costs. One without a variable may be true or not. -/
def itemForm (k : Key) (m : Std.HashMap Value Nat) (x : Value × Int) : Form :=
  match m[x.1]? with
  | some v => match k.meanings[v]? with
    | some (.one (.atom a)) => if a = x.1 then ⟨0, [(v, x.2)]⟩ else ⟨min x.2 0, []⟩
    | _ => ⟨min x.2 0, []⟩
  | none => ⟨min x.2 0, []⟩

open Classical in
theorem itemForm_le {k : Key} {t : Tallies} {m : Std.HashMap Value Nat} {x : Value × Int} (I : Model) :
    (itemForm k m x).eval (value k t I) ≤ if I x.1 then x.2 else 0 := by
  have none : (⟨min x.2 0, []⟩ : Form).eval (value k t I) ≤ if I x.1 then x.2 else 0 := by
    simp only [Form.eval, sumOf, List.map_nil, List.sum_nil]
    split <;> omega
  simp only [itemForm]
  split
  · next v _ =>
    split
    · next a hm =>
      split
      · next e =>
        have hv : v < k.meanings.size := (Array.getElem?_eq_some_iff.1 hm).1
        have : value k t I v ↔ I x.1 := by
          rw [value, ite_eq_left hv, Key.holds, hm]
          simp [Thing.holds, e]
        simp only [Form.eval, sumOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this]
        split <;> omega
      · exact none
    · exact none
  · exact none

/-- What changes: `none` if the variables aren't as they should be. -/
def Split.form (k : Key) (t : Tallies) (s : Split) : Option Form :=
  if 0 ≤ s.weight && s.outputs.zipIdx.all fun x => countOf k t x.1 = some (s.group, x.2 + 1) then
    some (addAll ((t.group s.group).map (fun l => if l.2 then ⟨0, [(l.1, -s.weight)]⟩ else ⟨-s.weight, [(l.1, s.weight)]⟩) ++
      s.outputs.map fun o => ⟨0, [(o, s.weight)]⟩))
  else none

/-- So many of the first numbers are at most `c`, which is no more than `c`. -/
theorem outputs_le {k : Key} {t : Tallies} {I : Model} {g : Nat} {w : Int} (hw : 0 ≤ w) : ∀ {os : List Nat} {n : Nat},
    (∀ x ∈ os.zipIdx n, countOf k t x.1 = some (g, x.2 + 1)) →
      ((os.map fun o => (⟨0, [(o, w)]⟩ : Form)).map (Form.eval (value k t I))).sum ≤
        w * ((trueOf k t I (t.group g) - n : Nat) : Int)
  | [], n, _ => by simpa using Int.mul_nonneg hw (Int.natCast_nonneg _)
  | o :: os, n, h => by
    have h1 := countOf_spec (h (o, n) (by simp)) I
    have ih := outputs_le (I := I) hw (os := os) (n := n + 1) fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, Form.eval, sumOf, List.map_nil, List.sum_nil, h1] at ih ⊢
    split
    · next hc =>
      have : ((trueOf k t I (t.group g) - n : Nat) : Int) = ((trueOf k t I (t.group g) - (n + 1) : Nat) : Int) + 1 := by omega
      rw [this, Int.mul_add]
      omega
    · next hc =>
      have : trueOf k t I (t.group g) - (n + 1) = trueOf k t I (t.group g) - n := by omega
      rw [this] at ih
      omega

theorem inputs_eq {k : Key} {t : Tallies} {I : Model} {w : Int} : ∀ {ls : List CLit},
    ((ls.map fun l => if l.2 then (⟨0, [(l.1, -w)]⟩ : Form) else ⟨-w, [(l.1, w)]⟩).map (Form.eval (value k t I))).sum =
      - (w * (trueOf k t I ls : Int))
  | [] => by simp [trueOf]
  | l :: ls => by
    have ih := inputs_eq (k := k) (t := t) (I := I) (w := w) (ls := ls)
    obtain ⟨v, b⟩ := l
    simp only [List.map_cons, List.sum_cons, ih, trueOf, List.countP_cons, isTrue]
    by_cases hv : value k t I v <;> cases b <;>
      simp [Form.eval, sumOf, hv, Int.mul_add] <;> omega

theorem Split.form_le {k : Key} {t : Tallies} {s : Split} {e : Form} (h : s.form k t = some e) (I : Model) :
    e.eval (value k t I) ≤ 0 := by
  simp only [Split.form] at h
  split at h
  case isFalse => cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have h1 := outputs_le (I := I) hc.1 (n := 0) hc.2
  rw [eval_addAll, List.map_append, List.sum_append, inputs_eq]
  simp only [Nat.sub_zero] at h1
  omega

/-- For each priority of the limit, a form that is no more than what an answer costs. -/
def formsOf (k : Key) (t : Tallies) (vars : Std.HashMap Value Nat) (m : Limit) (ss : List Split) :
    Option (List ((List (Value × Int) × Int) × Form)) :=
  (allOf (fun s : Split => (s.form k t).map (s.level, ·)) ss []).map fun es => m.levels.zipIdx.map fun x =>
    (x.1, (addAll (x.1.1.map (itemForm k vars) ++ (es.filter fun e => e.1 = x.2).map (·.2))).tidy)

structure Below (k : Key) (t : Tallies) (m : Limit) (fs : List ((List (Value × Int) × Int) × Form)) : Prop where
  levels : fs.map (·.1) = m.levels
  le : ∀ x ∈ fs, ∀ I, x.2.eval (value k t I) ≤ paid I x.1.1

theorem sum_nonpos : ∀ {xs : List Int}, (∀ x ∈ xs, x ≤ 0) → xs.sum ≤ 0
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := sum_nonpos fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.sum_cons]
    omega

theorem formsOf_spec {k : Key} {t : Tallies} {vars : Std.HashMap Value Nat} {m : Limit} {ss : List Split}
    {fs : List ((List (Value × Int) × Int) × Form)} (h : formsOf k t vars m ss = some fs) : Below k t m fs := by
  simp only [formsOf, Option.map_eq_some_iff] at h
  obtain ⟨es, he, rfl⟩ := h
  obtain ⟨_, _, h3⟩ := allOf_spec he
  refine ⟨by simp [Function.comp_def, List.zipIdx_map_fst], fun x hx I => ?_⟩
  obtain ⟨⟨l, i⟩, _, rfl⟩ := List.mem_map.1 hx
  rw [eval_tidy, eval_addAll, List.map_append, List.sum_append, List.map_map]
  have h1 : (l.1.map (Form.eval (value k t I) ∘ itemForm k vars)).sum ≤ paid I l.1 :=
    sum_le fun x _ => itemForm_le I
  have h2 : (((es.filter fun e => e.1 = i).map (·.2)).map (Form.eval (value k t I))).sum ≤ 0 := by
    refine sum_nonpos fun y hy => ?_
    simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_apply] at hy
    obtain ⟨e, ⟨he, _⟩, rfl⟩ := hy
    rcases h3 e he with h | ⟨s, _, hs⟩
    · cases h
    · obtain ⟨e', hf, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact Split.form_le hf I
  simp only at h1 h2 ⊢
  omega

/-- What is true if the clause is false. If all of a group is, then so is each of its literals. -/
def knownIf (k : Key) (t : Tallies) (C : List CLit) : List CLit :=
  C.map flip ++ C.flatMap fun l => if l.2 then [] else match countOf k t l.1 with
    | some (g, least) => if (t.group g).length ≤ least then t.group g else []
    | none => []

theorem knownIf_spec {k : Key} {t : Tallies} {I : Model} {C : List CLit} (h : ∀ l ∈ C, ¬ isTrue k t I l) :
    ∀ l ∈ knownIf k t C, isTrue k t I l := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact isTrue_flip.2 (h x hx)
  · obtain ⟨⟨v, b⟩, hx, hl⟩ := List.mem_flatMap.1 hl
    split at hl
    · cases hl
    next hb =>
    split at hl
    case h_2 => cases hl
    next g least hc =>
    split at hl
    case isFalse => cases hl
    next hn =>
    have hv : value k t I v := by
      have := h _ hx
      simp only [isTrue] at this
      cases b <;> simp_all
    have := (countOf_spec hc I).1 hv
    have := List.countP_eq_length.1 (Nat.le_antisymm List.countP_le_length (Nat.le_trans hn this)) l hl
    simpa using this

/-- The least that this can come to, given what is known. -/
def Form.lowest (known : Std.HashSet CLit) (e : Form) : Int :=
  e.base + (e.terms.map fun x => if known.contains (x.1, true) then x.2
    else if x.2 < 0 && !known.contains (x.1, false) then x.2 else 0).sum

theorem Form.lowest_le {k : Key} {t : Tallies} {I : Model} {known : List CLit} (h : ∀ l ∈ known, isTrue k t I l) (e : Form) :
    e.lowest (.ofList known) ≤ e.eval (value k t I) := by
  refine Int.add_le_add_left (sum_le fun x _ => ?_) _
  have known : ∀ b, (Std.HashSet.ofList known).contains (x.1, b) = true → (value k t I x.1 ↔ b = true) := by
    intro b hb
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hb
    exact h _ hb
  split
  · next hb => simp [(known _ hb).2 rfl]
  · split
    · split
      · exact Int.le_refl _
      · next hb _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        omega
    · next hb =>
      split
      · next hI =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and, Bool.not_eq_false] at hb
        by_cases hx : x.2 < 0
        · exact absurd ((known _ (hb hx)).1 hI) (by simp)
        · omega
      · exact Int.le_refl _

def costOk (k : Key) (t : Tallies) (m : Limit) (fs : List ((List (Value × Int) × Int) × Form)) (C : List CLit) : Bool :=
  let known := Std.HashSet.ofList (knownIf k t C)
  reaches m.ties (fs.map fun x => (x.1.2, x.2.lowest known))

theorem costOk_sound {k : Key} {t : Tallies} {m : Limit} {fs : List ((List (Value × Int) × Int) × Form)} {C : List CLit}
    (hf : Below k t m fs) (h : costOk k t m fs C = true) (I : Model) : (∃ l ∈ C, isTrue k t I l) ∨ m.Beyond I := by
  by_cases hC : ∃ l ∈ C, isTrue k t I l
  · exact .inl hC
  have known := knownIf_spec (k := k) (t := t) (I := I) (C := C) fun l hl hn => hC ⟨l, hl, hn⟩
  have := reaches_mono (y := fun x => paid I x.1.1) (fun x hx => Int.le_trans (x.2.lowest_le known) (hf.le x hx I)) h
  refine .inr ?_
  rw [Limit.Beyond, ← hf.levels, List.map_map]
  exact this

/-! ## Answers -/

/-- `I` has just these atoms. -/
def Is (I : Model) (A : List Value) : Prop := ∀ a, I a ↔ a ∈ A

/-- If the clause is false, then each atom that a rule may derive is as this answer has it. -/
def answerOk (k : Key) (F : AFGround) (A : List Value) (C : List CLit) : Bool :=
  let S := Std.HashSet.ofList A
  let H := heads F
  let K := Std.HashSet.ofList (k.known C)
  A.all H.contains && H.toList.all fun a => K.contains (.atom a, S.contains a)

theorem answerOk_sound {k : Key} {F : AFGround} {A : List Value} {C : List CLit} (h : answerOk k F A C = true) {I : Model}
    (st : F.Stable I) : (∃ l ∈ C, k.lit I l) ∨ Is I A := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨no, other⟩ := not_or.1 no
  have kn := known_spec (k := k) (I := I) (C := C) fun l hl h => no ⟨l, hl, h⟩
  simp only [answerOk, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem, Std.HashSet.mem_toList,
    Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  refine other fun a => ?_
  by_cases ha : a ∈ heads F
  · have := kn _ (h.2 a ha)
    simpa [Thing.holds] using this
  · exact ⟨fun hi => absurd (stable_heads st a hi) ha, fun hm => absurd (h.1 a hm) ha⟩

def GLit.within (S : Atoms) (l : GLit) : Bool := S.contains l.atom == (l.sign ≠ .neg : Bool)

theorem within_iff {S : Atoms} {l : GLit} : GLit.within S l = true ↔ l.holds (· ∈ S) := by
  obtain ⟨s, a⟩ := l
  have h : S.contains a = true ↔ a ∈ S := Std.HashSet.contains_iff_mem
  simp only [GLit.within]
  cases hb : S.contains a <;> rw [hb] at h <;> cases s <;> simp_all [GLit.holds]

/-- Whether the body holds, if just the atoms in `S` are true. -/
def holdsIn (S : Atoms) (body : List GLit) : Bool := body.all (GLit.within S)

theorem holdsIn_iff {S : Atoms} {body : List GLit} : holdsIn S body = true ↔ Holds (· ∈ S) body := by
  simp only [holdsIn, List.all_eq_true, Holds, within_iff]

/-- The rule may derive its head, once its positive atoms are derived. -/
def mayFire (S : Atoms) (r : GRule) : Bool :=
  (!r.free || S.contains r.head) && r.body.all fun l => isPos l || GLit.within S l

def countHolds (S : Atoms) (c : FCount) : Bool :=
  !holdsIn S c.body ||
    let n := (Std.HashSet.ofList ((c.elements.filter fun x => S.contains x.1 && holdsIn S x.2).map (·.1))).toList.length
    keepsLower c.lower (.num n) && (numbersTo n).all (keepsUpper c.upper)

theorem mayFire_iff {S : Atoms} {r : GRule} : mayFire S r = true ↔
    (r.free = true → r.head ∈ S) ∧ (∀ a, ⟨.neg, a⟩ ∈ r.body → a ∉ S) ∧ ∀ a, ⟨.nneg, a⟩ ∈ r.body → a ∈ S := by
  simp only [mayFire, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Std.HashSet.contains_iff_mem,
    List.all_eq_true, within_iff]
  refine and_congr ?_ ⟨fun h => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun h l hl => ?_⟩
  · cases r.free <;> simp
  · simpa [isPos, GLit.holds] using h _ ha
  · simpa [isPos, GLit.holds] using h _ ha
  · obtain ⟨s, a⟩ := l
    cases s
    · exact .inl rfl
    · exact .inr (h.1 a hl)
    · exact .inr (h.2 a hl)

theorem fires_iff {S : Atoms} {r : GRule} : fires S r = true ↔ ∀ a, ⟨.pos, a⟩ ∈ r.body → a ∈ S := by
  simp only [fires, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Std.HashSet.contains_iff_mem]
  constructor
  · intro h a ha
    simpa [isPos] using h _ ha
  · rintro h ⟨s, a⟩ hl
    cases s
    · exact .inr (h a hl)
    · exact .inl rfl
    · exact .inl rfl

/-- Whether the aggregate is as it should be, if just the atoms in `S` are true. -/
def metIn (S : Atoms) (x : ALit) : Bool :=
  let T := Std.HashSet.ofList ((x.2.elements.filter fun e => holdsIn S e.2).map (·.1))
  decide (x.2.least ≤ (T.toList.map x.2.fold.weight).sum) == (x.1 ≠ .neg : Bool)

theorem metIn_iff {S : Atoms} {x : ALit} : metIn S x = true ↔ ALit.holds (· ∈ S) (· ∈ S) x := by
  have t : Total x.2.fold.weight (x.2.counts (· ∈ S) (· ∈ S))
      (((Std.HashSet.ofList ((x.2.elements.filter fun e => holdsIn S e.2).map (·.1))).toList.map x.2.fold.weight).sum) := by
    refine ⟨_, nodup_toList _, fun t => ?_, rfl⟩
    simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter,
      holdsIn_iff, ← holdsAt_same]
    exact ⟨fun ⟨⟨_, c⟩, ⟨hm, hh⟩, e⟩ => ⟨c, e ▸ hm, hh⟩, fun ⟨c, hm, hh⟩ => ⟨_, ⟨hm, hh⟩, rfl⟩⟩
  have : x.2.holds (· ∈ S) (· ∈ S) ↔ x.2.least ≤ _ :=
    ⟨fun ⟨n, hn, hl⟩ => by rw [total_unique hn t] at hl; exact hl, fun hl => ⟨_, t, hl⟩⟩
  rw [ALit.holds_self, this]
  simp only [metIn, beq_iff_eq]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]

/-- The parts whose aggregates hold, if just the atoms in `S` are true. -/
def readIn (F : AFGround) (S : Atoms) : FGround where
  rules := (F.rules.filter fun x => x.2.all (metIn S)).map (·.1)
  forbidden := (F.forbidden.filter fun x => x.2.all (metIn S)).map (·.1)
  counts := (F.counts.filter fun x => x.2.all (metIn S)).map (·.1)

theorem mem_readIn {α} {xs : List (α × List ALit)} {S : Atoms} {x : α} :
    x ∈ (xs.filter fun x => x.2.all (metIn S)).map (·.1) ↔ ∃ ys, (x, ys) ∈ xs ∧ AllMet (· ∈ S) (· ∈ S) ys := by
  simp only [List.mem_map, List.mem_filter, List.all_eq_true, metIn_iff, AllMet]
  exact ⟨fun ⟨⟨_, ys⟩, h, e⟩ => ⟨ys, e ▸ h⟩, fun ⟨ys, h⟩ => ⟨_, h, rfl⟩⟩

theorem readIn_eq (F : AFGround) (S : Atoms) : (readIn F S).toGround = F.read (· ∈ S) (· ∈ S) := by
  simp only [FGround.toGround, readIn, AFGround.read, mem_readIn, Ground.mk.injEq, true_and]
  funext c
  exact propext ⟨fun ⟨d, ⟨xs, h, hx⟩, e⟩ => ⟨d, xs, h, hx, e⟩, fun ⟨d, xs, h, hx, e⟩ => ⟨d, ⟨xs, h, hx⟩, e⟩⟩

/-- Whether the condition holds, if the positive literals are read in `D`. -/
def holdsInAt (D S : Atoms) (body : List GLit) : Bool :=
  body.all fun l => if l.sign = .pos then D.contains l.atom else GLit.within S l

theorem holdsInAt_iff {D S : Atoms} {body : List GLit} : holdsInAt D S body = true ↔ HoldsAt (· ∈ D) (· ∈ S) body := by
  simp only [holdsInAt, List.all_eq_true, HoldsAt]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  obtain ⟨_ | _ | _, a⟩ := l
  · simp [GLit.holdsAt]
  · simpa [GLit.holdsAt, GLit.holds] using within_iff (S := S) (l := ⟨.neg, a⟩)
  · simpa [GLit.holdsAt, GLit.holds] using within_iff (S := S) (l := ⟨.nneg, a⟩)

/-- The condition may hold in a set within `S` that has none of `E`. -/
def mayHoldAt (E S : Atoms) (body : List GLit) : Bool :=
  body.all fun l => if l.sign = .pos then S.contains l.atom && !E.contains l.atom else GLit.within S l

/-- What the total is at least, in any set within `S` that has all of `D` and none of `E`. -/
def leastTotal (D E S : Atoms) (x : FAgg) : Int :=
  ((tuplesOf x.elements).map fun t =>
    let w := x.fold.weight t
    if 0 ≤ w then if x.elements.any fun e => e.1 = t && holdsInAt D S e.2 then w else 0
    else if x.elements.any fun e => e.1 = t && mayHoldAt E S e.2 then w else 0).sum

/-- The rule's aggregates hold in each set within `S` that has all of `D` and none of `E`, as far as they have to. -/
def isReady (D E S : Atoms) (xs : List ALit) : Bool :=
  xs.all fun x => x.1 ≠ .pos ||
    if x.2.isPositive then decide (x.2.least ≤
      ((Std.HashSet.ofList ((x.2.elements.filter fun e => holdsInAt D S e.2).map (·.1))).toList.map x.2.fold.weight).sum)
    else decide (x.2.least ≤ leastTotal D E S x.2)

def liveRules (F : AFGround) (S : Atoms) : List (GRule × List ALit) :=
  F.rules.filter fun x => mayFire S x.1 && x.2.all (metIn S)

/-- These atoms as facts. -/
def asFacts (G : List Value) : List (GRule × List ALit) := G.map fun a => (⟨a, false, []⟩, [])

/-- What follows from the atoms in `G` for a closed set within `S` that has none of `E`. -/
def reached (live : List (GRule × List ALit)) (S : Atoms) (G : List Value) (E : Atoms) : Atoms :=
  deriveWith (fun D => isReady D E S) (asFacts G ++ live) (roundsFor live) ∅

/-- The fewest atoms that can't all be true, since they would give one of `E`. -/
def fewestOpen (live : List (GRule × List ALit)) (S D E : Atoms) : Option (List Value) :=
  live.foldl (init := none) fun best x =>
    if !E.contains x.1.head || !isReady D E S x.2 then best
    else
      let need := (x.1.body.filter fun l => isPos l && !D.contains l.atom).map (·.atom)
      if need.isEmpty || need.any E.contains || best.any (·.length ≤ need.length) then best else some need

/-- An atom of `A` to try next. Nothing relies on this choice, but it makes the difference between a few steps and
millions. The first one is an atom that all others follow from, if there is one, as in a saturation. Then it is one of few
that can't all be true. If there is only one of these, then trying it ends at once. -/
def nextAtom (live : List (GRule × List ALit)) (S : Atoms) (A G : List Value) (D E : Atoms) : Option Value :=
  let isOpen (a : Value) := !D.contains a && !E.contains a
  let first := if G.isEmpty && E.isEmpty then
    A.find? fun a => isOpen a && A.all (reached live S [a] E).contains else none
  first <|> ((fewestOpen live S D E).bind (·.find? isOpen)) <|>
    match live.find? fun x => isOpen x.1.head && fires D x.1 with
    | some x => some x.1.head
    | none => A.find? isOpen

/-- Whether each closed set within `S` that has all of `G` and none of `E` has all of `A`. If the rules don't tell, then
this tries both for some atom. The limit is on how deep that goes. -/
def isLeast (live : List (GRule × List ALit)) (S : Atoms) (A : List Value) : Nat → List Value → Atoms → Bool
  | 0, _, _ => false
  | n + 1, G, E =>
    let D := reached live S G E
    if A.all D.contains || E.toList.any D.contains then true
    else match nextAtom live S A G D E with
      | none => false
      | some a => isLeast live S A n G (E.insert a) && isLeast live S A n (a :: G) E

/-- Whether these atoms are an answer. -/
def isAnswer (F : AFGround) (A : List Value) (limit : Nat := 100000) : Bool :=
  let S := Std.HashSet.ofList A
  let G := readIn F S
  let live := liveRules F S
  isLeast live S A limit [] ∅ && live.all (fun x => S.contains x.1.head || !fires S x.1) &&
    G.forbidden.all (fun b => !holdsIn S b) && G.counts.all (countHolds S)

theorem sum_map_le {α} {f g : α → Int} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    have := sum_map_le fun b hb => h b (List.mem_cons_of_mem a hb)
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_filter_eq {α} (f : α → Int) (p : α → Bool) : ∀ l : List α,
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum
  | [] => by simp
  | a :: l => by
    have := sum_filter_eq f p l
    cases h : p a <;> simp [List.filter_cons, h, this]

theorem leastTotal_le {D E S : Atoms} {T : Model} (hD : ∀ a ∈ D, T a) (hE : ∀ a ∈ E, ¬ T a) (hS : ∀ a, T a → a ∈ S)
    (x : FAgg) : leastTotal D E S x ≤ x.total T (· ∈ S) := by
  classical
  simp only [FAgg.total, sum_filter_eq, leastTotal]
  refine sum_map_le fun t _ => ?_
  have sure : (x.elements.any fun e => e.1 = t && holdsInAt D S e.2) = true → x.counts T (· ∈ S) t := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨_, c⟩, hm, rfl, h⟩
    exact ⟨c, hm, (holdsInAt_iff.1 h).mono hD⟩
  have may : x.counts T (· ∈ S) t → (x.elements.any fun e => e.1 = t && mayHoldAt E S e.2) = true := by
    rintro ⟨c, hm, h⟩
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨_, hm, rfl, List.all_eq_true.2 fun l hl => ?_⟩
    have := h l hl
    obtain ⟨_ | _ | _, a⟩ := l
    · have hT : T a := this
      simpa using ⟨hS a hT, fun he => hE a he hT⟩
    · simpa using within_iff.2 (show GLit.holds (· ∈ S) ⟨.neg, a⟩ from this)
    · simpa using within_iff.2 (show GLit.holds (· ∈ S) ⟨.nneg, a⟩ from this)
  by_cases hc : x.counts T (· ∈ S) t
  · simp only [hc, decide_true, ite_true, may hc]
    split
    · split <;> omega
    · exact Int.le_refl _
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    split
    · split
      · next h => exact absurd (sure h) hc
      · exact Int.le_refl _
    · split <;> omega

theorem isReady_spec {D E S : Atoms} {T : Model} {xs : List ALit} (h : isReady D E S xs = true) (hD : ∀ a ∈ D, T a)
    (hE : ∀ a ∈ E, ¬ T a) (hS : ∀ a, T a → a ∈ S) (hx : AllMet (· ∈ S) (· ∈ S) xs) : AllMet T (· ∈ S) xs := by
  rintro ⟨s, x⟩ hm
  have hx := hx _ hm
  have h := List.all_eq_true.1 h _ hm
  cases s with
  | neg => exact hx
  | nneg => exact hx
  | pos =>
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or] at h
    refine ⟨?_, hx.2⟩
    split at h
    · next hp =>
      have : x.holds (· ∈ D) (· ∈ S) := by
        refine ⟨_, ⟨_, nodup_toList _, fun t => ?_, rfl⟩, of_decide_eq_true h⟩
        simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter,
          holdsInAt_iff]
        exact ⟨fun ⟨⟨_, c⟩, ⟨hm, hh⟩, e⟩ => ⟨c, e ▸ hm, hh⟩, fun ⟨c, hm, hh⟩ => ⟨_, ⟨hm, hh⟩, rfl⟩⟩
      exact FAgg.holds_mono_at hp hD this
    · exact FAgg.holds_iff.2 (Int.le_trans (of_decide_eq_true h) (leastTotal_le hD hE hS x))

theorem mem_liveRules {F : AFGround} {S : Atoms} {x : GRule × List ALit} : x ∈ liveRules F S ↔
    x ∈ F.rules ∧ mayFire S x.1 = true ∧ AllMet (· ∈ S) (· ∈ S) x.2 := by
  simp only [liveRules, List.mem_filter, Bool.and_eq_true, List.all_eq_true, metIn_iff, AllMet]

theorem reached_sound {F : AFGround} {E S : Atoms} {T : Model} (hE : ∀ a ∈ E, ¬ T a) (hS : ∀ a, T a → a ∈ S)
    (cl : Closed (F.read T (· ∈ S)) (· ∈ S) T) {G : List Value} (hG : ∀ a ∈ G, T a) : ∀ (n : Nat) {D : Atoms}, (∀ a ∈ D, T a) →
      ∀ a ∈ deriveWith (fun D => isReady D E S) (asFacts G ++ liveRules F S) n D, T a
  | 0, _, hD => hD
  | n + 1, D, hD => by
    have next : ∀ a ∈ derive (((asFacts G ++ liveRules F S).filter fun x => isReady D E S x.2).map (·.1)), T a := by
      refine derive_sound fun r hr hp => ?_
      obtain ⟨⟨_, xs⟩, hm, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hr, ready⟩ := List.mem_filter.1 hm
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨a, ha, e⟩ := List.mem_map.1 hr
        cases e
        exact hG a ha
      obtain ⟨hr, hm, hx⟩ := mem_liveRules.1 hr
      obtain ⟨hf, hn, hnn⟩ := mayFire_iff.1 hm
      exact cl _ ⟨xs, hr, isReady_spec ready hD hE hS hx⟩ hp hn hnn hf
    simp only [deriveWith]
    split
    · exact next
    · exact reached_sound hE hS cl hG n next

theorem isLeast_sound {F : AFGround} {S : Atoms} {T : Model} {A : List Value} (hS : ∀ a, T a → a ∈ S)
    (cl : Closed (F.read T (· ∈ S)) (· ∈ S) T) : ∀ (n : Nat) {G : List Value} {E : Atoms}, (∀ a ∈ G, T a) → (∀ a ∈ E, ¬ T a) →
      isLeast (liveRules F S) S A n G E = true → ∀ a ∈ A, T a
  | 0, _, _, _, _, h => by cases h
  | n + 1, G, E, hG, hE, h => by
    have next := reached_sound hE hS cl hG (roundsFor (liveRules F S)) (D := ∅) (by simp)
    replace next : ∀ a ∈ reached (liveRules F S) S G E, T a := next
    simp only [isLeast] at h
    generalize reached (liveRules F S) S G E = D at h next
    split at h
    · next hh =>
      simp only [Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Std.HashSet.contains_iff_mem,
        Std.HashSet.mem_toList] at hh
      rcases hh with hh | ⟨a, ha, hd⟩
      · exact fun a ha => next a (hh a ha)
      · exact absurd (next a hd) (hE a ha)
    · split at h
      · cases h
      · next a _ =>
        rw [Bool.and_eq_true] at h
        by_cases ha : T a
        · exact isLeast_sound hS cl n (List.forall_mem_cons.2 ⟨ha, hG⟩) hE h.2
        · refine isLeast_sound hS cl n hG (fun b hb => ?_) h.1
          rcases Std.HashSet.mem_insert.1 hb with e | hb
          · exact (beq_iff_eq.1 e) ▸ ha
          · exact hE b hb

theorem isAnswer_sound {F : AFGround} {A : List Value} {limit : Nat} (h : isAnswer F A limit = true) : F.Stable (· ∈ A) := by
  have e : (· ∈ A : Model) = (· ∈ Std.HashSet.ofList A) := by
    funext a
    simp
  rw [e]
  simp only [isAnswer, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  generalize Std.HashSet.ofList A = S at *
  have inS : ∀ a, a ∈ A ↔ a ∈ S := fun a => iff_of_eq (congrFun e a)
  simp only [List.all_eq_true, Std.HashSet.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true'] at h1 h2 h3 h4
  refine ⟨?_, fun T hT cl a ha => ?_, fun b hb hh => ?_, ?_⟩
  · rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
    rcases h2 (r, xs) (mem_liveRules.2 ⟨hr, mayFire_iff.2 ⟨hf, hn, hnn⟩, hx⟩) with h | h
    · exact h
    · rw [fires_iff.2 hp] at h
      cases h
  · exact isLeast_sound hT cl _ (by simp) (by simp) h1 a ((inS a).2 ha)
  · rw [← readIn_eq] at hb
    have := h3 b hb
    rw [holdsIn_iff.2 hh] at this
    cases this
  · rw [← readIn_eq]
    rintro _ ⟨d, hd, rfl⟩ hh
    have h := h4 d hd
    simp only [countHolds, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hu⟩
    · have : holdsIn S d.body = true := holdsIn_iff.2 hh
      rw [this] at h
      cases h
    let as := d.elements.filter fun x => S.contains x.1 && holdsIn S x.2
    have count := atLeast_iff (I := (· ∈ S)) (S := d.toCount.chosen (· ∈ S)) (nodup_toList (.ofList (as.map (·.1)))) (by
      intro a
      simp only [Count.chosen, FCount.toCount, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem,
        List.mem_map, as, List.mem_filter, Bool.and_eq_true, Std.HashSet.contains_iff_mem, holdsIn_iff]
      constructor
      · rintro ⟨ha, cond, hm, hc⟩
        exact ⟨⟨(a, cond), ⟨hm, ha, hc⟩, rfl⟩, ha⟩
      · rintro ⟨⟨⟨a, cond⟩, ⟨hm, _, hc⟩, rfl⟩, ha⟩
        exact ⟨ha, cond, hm, hc⟩)
    have size : trueIn (· ∈ S) (Std.HashSet.ofList (as.map (·.1))).toList = (Std.HashSet.ofList (as.map (·.1))).toList.length := by
      refine List.countP_eq_length.2 fun a ha => ?_
      simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map, as, List.mem_filter,
        Bool.and_eq_true, Std.HashSet.contains_iff_mem] at ha
      obtain ⟨x, ⟨_, hx, _⟩, rfl⟩ := ha
      simpa using hx
    rw [size] at count
    refine ⟨fun v hv => ⟨_, (count _).2 (Nat.le_refl _), ?_⟩, fun v hv n hn => ?_⟩
    · have hv : d.lower = some v := hv
      rw [hv] at hl
      exact hl
    · have hv : d.upper = some v := hv
      rw [hv] at hu
      exact List.all_eq_true.1 hu _ (mem_numbersTo ((count n).1 hn))

/-- For each of these atoms, whether the answer has it. -/
def row (atoms A : List Value) : List Bool :=
  let S := Std.HashSet.ofList A
  atoms.map S.contains

/-! ## The whole certificate -/

/-- Clauses about the key's own variables. -/
def baseOk (k : Key) (F : AFGround) (ix : Index) (answers : Array (List Value)) : Reason × List CLit → Bool
  | (.meaning, C) => meaningOk k C
  | (.rule, C) => ruleOk k ix C || idleOk k ix C
  | (.constraint, C) => constraintOk k ix C || idleOk k ix C
  | (.bounds, C) => boundsOk k ix C || idleOk k ix C
  | (.count, C) => countOk k C
  | (.item t i, C) => itemOk k C t i
  | (.next t i, C) => nextTotalOk k C t i
  | (.total, C) => totalOk k ix.parts C
  | (.loop us, C) => loopOk k ix C us
  | (.answer n, C) => match answers[n]? with
    | some A => answerOk k F A C
    | none => false
  | (.cost _, _) | (.tally, _) => false

theorem baseOk_sound {k : Key} {F : AFGround} {answers : Array (List Value)} : ∀ {c : Reason × List CLit},
    baseOk k F (.of F k) answers c = true → ∀ {I : Model}, F.Stable I →
      (∃ l ∈ c.2, k.lit I l) ∨ ∃ A ∈ answers, Is I A
  | (.meaning, _), h, I, _ => .inl (meaningOk_sound h I)
  | (.rule, _), h, _, st => .inl ((Bool.or_eq_true_iff.1 h).elim (ruleOk_sound · st) (idleOk_sound · st))
  | (.constraint, _), h, _, st => .inl ((Bool.or_eq_true_iff.1 h).elim (constraintOk_sound · st) (idleOk_sound · st))
  | (.bounds, _), h, _, st => .inl ((Bool.or_eq_true_iff.1 h).elim (boundsOk_sound · st) (idleOk_sound · st))
  | (.count, _), h, I, _ => .inl (countOk_sound h I)
  | (.item _ _, _), h, I, _ => .inl (itemOk_sound h I)
  | (.next _ _, _), h, I, _ => .inl (nextTotalOk_sound h I)
  | (.total, _), h, I, _ => .inl (totalOk_sound h I)
  | (.loop _, _), h, _, st => .inl (loopOk_sound h st)
  | (.answer n, _), h, _, st => by
    simp only [baseOk] at h
    split at h
    · next A hA => exact (answerOk_sound h st).imp_right fun h => ⟨A, Array.mem_of_getElem? hA, h⟩
    · cases h
  | (.cost _, _), h, _, _ | (.tally, _), h, _, _ => by cases h

/-- What the limit's priorities are for each version of the costs. -/
abbrev Versions := Array (Option (List ((List (Value × Int) × Int) × Form)))

def clauseOk (k : Key) (t : Tallies) (F : AFGround) (ix : Index) (limit : Option Limit) (versions : Versions)
    (answers : Array (List Value)) (c : Reason × List CLit) : Bool :=
  match c.1 with
  | .cost n => match limit, versions[n]? with
    | some m, some (some fs) => costOk k t m fs c.2
    | _, _ => false
  | .tally => tallyOk k t c.2
  | _ => (c.2.all fun l => l.1 < k.meanings.size) && baseOk k F ix answers c

theorem clauseOk_sound {k : Key} {t : Tallies} {F : AFGround} {limit : Option Limit} {versions : Versions}
    {answers : Array (List Value)} (hv : ∀ m, limit = some m → ∀ (n : Nat) fs, versions[n]? = some (some fs) → Below k t m fs)
    {c : Reason × List CLit} (h : clauseOk k t F (.of F k) limit versions answers c = true) {I : Model}
    (st : F.Stable I) :
    (∃ l ∈ c.2, isTrue k t I l) ∨ (∃ A ∈ answers, Is I A) ∨ ∃ m, limit = some m ∧ m.Beyond I := by
  simp only [clauseOk] at h
  split at h
  · split at h
    · next m fs hs => exact (costOk_sound (hv m rfl _ fs hs) h I).imp_right fun h => .inr ⟨m, rfl, h⟩
    · cases h
  · exact .inl (tallyOk_sound h I)
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases baseOk_sound h.2 st with ⟨l, hl, hi⟩ | hi
    · exact .inl ⟨l, hl, (isTrue_base (h.1 l hl)).2 hi⟩
    · exact .inr (.inl hi)

def Certificate.cnf (c : Certificate) : CNF Nat := ⟨(c.clauses.map fun x => .ofLiterals x.2).toArray⟩

/-- What an answer with these atoms costs. -/
def paidIn (S : Atoms) (items : List (Value × Int)) : Int := (items.map fun x => if S.contains x.1 then x.2 else 0).sum

theorem paidIn_eq (A : List Value) (items : List (Value × Int)) :
    paidIn (.ofList A) items = paid (· ∈ A) items := by
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  by_cases h : x.1 ∈ A <;> simp [h]

/-- The priorities of these atoms, with the highest one first. -/
def prioritiesOf (L : List Value) : List Int :=
  (Std.HashSet.ofList (L.filterMap fun a => (costParts a).map (·.2.1))).toList.mergeSort fun p q => q ≤ p

def sorted : List Int → Bool
  | p :: q :: ps => q < p && sorted (q :: ps)
  | _ => true

theorem sorted_spec : ∀ {ps : List Int}, sorted ps = true → ps.Pairwise (· > ·)
  | [], _ => .nil
  | [_], _ => by simp
  | p :: q :: ps, h => by
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sorted_spec h.2
    refine List.pairwise_cons.2 ⟨fun r hr => ?_, ih⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h.1
    · have := (List.pairwise_cons.1 ih).1 r hr
      omega

/-- What the first answer costs is the limit. It is `none` if the goal isn't about costs, or if there is no answer. -/
def limitOf (L : List Value) (ps : List Int) (c : Certificate) : Option Limit :=
  match c.goal, c.answers with
  | .all, _ | .some, _ | _, [] => none
  | g, A :: _ =>
    let S := Std.HashSet.ofList A
    some ⟨ps.map fun p => let items := itemsAt p L; (items, paidIn S items), g = .optimum⟩

/-- Whether the priorities are in order, and the answers are as the goal has it: one, or some that cost the same. If the
goal is only that these are answers, then there has to be one. -/
def goalOk (L : List Value) (ps : List Int) (limit : Option Limit) (c : Certificate) : Bool :=
  c.goal = .all || c.goal = .some && !c.answers.isEmpty || c.goal.isBest && sorted ps && (L.all fun a => match costParts a with
    | some (_, p, _) => ps.contains p
    | none => true) && match limit with
    | none => false
    | some m => if c.goal = .optimum then c.answers.length = 1 else c.answers.all fun A =>
        let S := Std.HashSet.ofList A
        m.levels.all fun l => paidIn S l.1 = l.2

def Certificate.versions (c : Certificate) : Option Limit → Versions
  | some m => let vars := varsOf c.key; c.splits.map (formsOf c.key c.tallies vars m)
  | none => #[]

theorem Certificate.versions_spec (c : Certificate) {limit : Option Limit} {m : Limit} (h : limit = some m) {n : Nat}
    {fs : List ((List (Value × Int) × Int) × Form)} (hs : (c.versions limit)[n]? = some (some fs)) :
    Below c.key c.tallies m fs := by
  subst h
  simp only [versions, Array.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨_, _, hs⟩ := hs
  exact formsOf_spec hs

/-- The answers of a ground program are those that this certificate lists, each once, and others that cost too much. If the
goal is only that these are answers, then it says nothing about others. -/
def checkGround (F : AFGround) (c : Certificate) : Except String Unit :=
  let ix := Index.of F c.key
  let answers := c.answers.toArray
  let L := (heads F).toList
  let ps := prioritiesOf L
  let limit := limitOf L ps c
  let versions := c.versions limit
  if let some A := c.answers.find? fun A => !isAnswer F A then
    .error s!"this isn't an answer: {(repr A).pretty 160}"
  else if !distinct (c.answers.map (row L)) ∅ then .error "the proof has an answer twice"
  else if !goalOk L ps limit c then .error "the proof's answers don't all cost the same, or there is none"
  else if c.goal = .some then .ok ()
  else if let some x := c.clauses.find? fun x => !clauseOk c.key c.tallies F ix limit versions answers x then
    .error s!"this clause of the proof isn't justified: {(repr x).pretty 160}"
  else if LRAT.check c.proof c.cnf then .ok () else .error "the proof's last part isn't right"

abbrev atomsOf (F : AFGround) : List Value := (heads F).toList

open Classical in
theorem checkGround_sound {F : AFGround} {c : Certificate} (h : checkGround F c = .ok ()) :
    (∀ A ∈ c.answers, F.Stable (· ∈ A)) ∧
    c.answers.Pairwise (fun A B => ¬ ∀ a, a ∈ A ↔ a ∈ B) ∧
    goalOk (atomsOf F) (prioritiesOf (atomsOf F)) (limitOf (atomsOf F) (prioritiesOf (atomsOf F)) c) c = true ∧
    (c.goal ≠ .some → ∀ I : Model, F.Stable I → (∃ A ∈ c.answers, Is I A) ∨
      ∃ m, limitOf (atomsOf F) (prioritiesOf (atomsOf F)) c = some m ∧ m.Beyond I) := by
  simp only [checkGround] at h
  split at h
  · cases h
  next ha =>
  split at h
  · cases h
  next hd =>
  split at h
  · cases h
  next hg =>
  have ha := Option.eq_none_iff_forall_ne_some.2 ha
  simp only [List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false] at ha hd hg
  refine ⟨fun A hA => ?_, ?_, hg, fun hs I st => Classical.byContradiction fun other => ?_⟩
  · exact isAnswer_sound (ha A hA)
  · refine (List.pairwise_map.1 (distinct_spec hd).1).imp fun ne same => ne ?_
    simp only [row]
    refine List.map_congr_left fun a _ => ?_
    rw [Bool.eq_iff_iff]
    simp [same a]
  · rw [if_neg hs] at h
    split at h
    · cases h
    next hc =>
    split at h
    case isFalse => cases h
    next hl =>
    have hc := Option.eq_none_iff_forall_ne_some.2 hc
    simp only [List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false] at hc
    have un := LRAT.check_sound _ _ hl fun v => decide (value c.key c.tallies I v)
    simp only [CNF.eval, Certificate.cnf, Array.all_eq_false', List.mem_toArray, List.mem_map] at un
    obtain ⟨_, ⟨x, hx, rfl⟩, un⟩ := un
    rcases clauseOk_sound (fun m hm n fs => c.versions_spec hm) (hc x hx) st with ⟨l, hl, h⟩ | ⟨A, hA, h⟩ | h
    · simp only [CNF.Clause.eval, CNF.Clause.literals_ofLiterals, List.any_eq_true, not_exists, not_and] at un
      exact un l hl (by
        simp only [isTrue] at h
        cases hb : l.2 <;> simp_all)
    · exact other (.inl ⟨A, by simpa using hA, h⟩)
    · exact other (.inr h)

/-- It never holds, like `never`. -/
def isNever (x : ALit) : Bool := x.1 = .neg && x.2.elements.isEmpty && x.2.least ≤ 0

theorem not_of_isNever {x : ALit} (h : isNever x = true) {S I : Model} : ¬ ALit.holds S I x := by
  obtain ⟨s, fold, els, least⟩ := x
  simp only [isNever, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  exact fun hh => hh ⟨0, ⟨[], by simp, by simp [FAgg.counts], rfl⟩, h⟩

/-- The rules that may hold. Leaving out the others also leaves out what a proof doesn't mention. -/
def alive (F : AFGround) : AFGround := { F with rules := F.rules.filter fun x => !x.2.any isNever }

theorem alive_stable (F : AFGround) (I : Model) : F.Stable I ↔ (alive F).Stable I := by
  have e : F.read = (alive F).read := by
    funext S I
    simp only [AFGround.read, alive, Ground.mk.injEq, and_true]
    funext r
    refine propext ⟨fun ⟨xs, hr, hx⟩ => ⟨xs, List.mem_filter.2 ⟨hr, ?_⟩, hx⟩,
      fun ⟨xs, hr, hx⟩ => ⟨xs, (List.mem_filter.1 hr).1, hx⟩⟩
    simp only [Bool.not_eq_true', List.any_eq_false]
    exact fun x hm h => not_of_isNever h (hx x hm)
  simp only [AFGround.Stable, e]

/-- Checks a certificate that is about the ground program `Q`. The hint has the atoms that `Q` may derive, or more. -/
def checkFor (Q : Program) (c : Certificate) (hint : List Value) : Except String Unit :=
  match guess Q hint with
  | .error e => .error s!"the second program: {e}"
  -- Without `K`, only rules that need an atom which isn't in the hint are left out, and such items of aggregates.
  | .ok g => match groundWith { g with K := ∅ } Q with
    | none => .error "the second program's instances don't check"
    | some F => checkGround (alive F) c

theorem checkFor_sound {Q : Program} {c : Certificate} {hint : List Value} (h : checkFor Q c hint = .ok ()) :
    ∃ F : AFGround, (∀ J, Q.Stable J ↔ F.Stable J) ∧ checkGround F c = .ok () := by
  simp only [checkFor] at h
  split at h
  · cases h
  split at h
  · cases h
  next F₀ hF => exact ⟨alive F₀, fun J => (groundWith_stable hF J).trans (alive_stable F₀ J), h⟩

/-- The atoms of a ground program that its aggregates are about. -/
def counted (P : Program) : List Value :=
  P.flatMap fun r => r.parts.flatMap fun a => a.elements.flatMap fun e => e.cond.flatMap fun
    | .atom _ t => t.vals fun _ => .inf
    | _ => []

/-- Checks a certificate for `P` that is about the ground program `Q`. An aggregate of `Q` may have items that can't count,
since nothing derives their atoms. The certificate may be about the aggregates with or without these. -/
def checkAnswers (P Q : Task) (c : Certificate) : Except String Unit := do
  checkTask P Q
  let heads := groundHeads Q.costed
  match checkFor Q.costed c heads with
  | .ok () => .ok ()
  | .error e => match checkFor Q.costed c (heads ++ counted Q.costed) with
    | .ok () => .ok ()
    | .error _ => .error e

theorem checkAnswers_ground {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) :
    checkTask P Q = .ok () ∧ ∃ F : AFGround, (∀ J, Q.costed.Stable J ↔ F.Stable J) ∧ checkGround F c = .ok () := by
  simp only [checkAnswers, bind, Except.bind] at h
  split at h
  · cases h
  next hc =>
  refine ⟨hc, ?_⟩
  split at h
  · next h1 => exact checkFor_sound h1
  · split at h
    · next h2 => exact checkFor_sound h2
    · cases h

/-- An answer's atoms, without those that stand for costs. -/
def plainAtoms (A : List Value) : List Value := A.filter fun a => !a.isCost

/-- What an answer costs at this priority. -/
def costAt (A : List Value) (p : Int) : Int := ((itemsAt p (Std.HashSet.ofList A).toList).map (·.2)).sum

theorem noCosts_eq (A : List Value) : noCosts (· ∈ A) = (· ∈ plainAtoms A) := by
  funext a
  simp [noCosts, plainAtoms, and_comm]

/-- What the checker shows if it accepts a program, its ground version and a certificate. -/
structure Shown (P : Task) (c : Certificate) : Prop where
  /-- Each answer has a cost at each priority. Without this, "no answer is better" would say less. -/
  costs : ∀ I, P.rules.Stable I → ∀ p, ∃ n, P.Cost I p n
  /-- This is what those cost that it lists. -/
  reported : ∀ A ∈ c.answers, ∀ p, P.Cost (· ∈ plainAtoms A) p (costAt A p)
  /-- The answers that it lists are answers. -/
  answers : ∀ A ∈ c.answers, P.rules.Stable (· ∈ plainAtoms A)
  /-- No two of them are equal. -/
  distinct : c.answers.Pairwise fun A B => ¬ ∀ a, a ∈ plainAtoms A ↔ a ∈ plainAtoms B
  /-- There is no other, if that is the goal. -/
  all : c.goal = .all → ∀ I, P.rules.Stable I → ∃ A ∈ c.answers, Is I (plainAtoms A)
  /-- There is one, and each is optimal, if the goal is about that. -/
  optimal : c.goal.isBest = true → c.answers ≠ [] ∧ ∀ A ∈ c.answers, P.Optimal (· ∈ plainAtoms A)
  /-- There is one, if the goal is only that these are answers. -/
  found : c.goal = .some → c.answers ≠ []
  /-- No other is optimal, if that is the goal. -/
  optima : c.goal = .optima → ∀ I, P.Optimal I → ∃ A ∈ c.answers, Is I (plainAtoms A)

theorem checkAnswers_shown {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) : Shown P c := by
  obtain ⟨hc, F, sameF, h⟩ := checkAnswers_ground h
  obtain ⟨hP, _, same⟩ := checkTask_costed hc
  obtain ⟨h1, h2, h3, h4⟩ := checkGround_sound h
  have toF : ∀ J, P.costed.Stable J ↔ F.Stable J := fun J => (same J).trans (sameF J)
  generalize hL : atomsOf F = L at h3 h4
  generalize hps : prioritiesOf L = ps at h3 h4
  have nodup : L.Nodup := hL ▸ (Std.HashSet.distinct_toList (m := heads F)).imp fun h e => by simp [e] at h
  have inL : ∀ J, P.costed.Stable J → ∀ a, J a → a ∈ L := by
    intro J st a ha
    rw [← hL]
    exact Std.HashSet.mem_toList.2 (stable_heads ((toF J).1 st) a ha)
  -- What an answer costs, which its atoms tell.
  have cost : ∀ J, P.costed.Stable J → ∀ p, P.Cost (noCosts J) p (paid J (itemsAt p L)) := fun J st =>
    Task.cost_paid nodup (inL J st) (Task.stable_noCosts hP st).2
  have full : ∀ I, P.rules.Stable I → P.costed.Stable (P.full I) ∧ noCosts (P.full I) = I := fun I st =>
    Task.full_stable hP st
  have listed : ∀ A ∈ c.answers, P.costed.Stable (· ∈ A) := fun A hA => (toF _).2 (h1 A hA)
  have back : ∀ {I A}, P.rules.Stable I → Is (P.full I) A → Is I (plainAtoms A) := by
    intro I A st h a
    have e : P.full I = (· ∈ A) := funext fun a => propext (h a)
    have := (full I st).2
    rw [e, noCosts_eq] at this
    rw [← this]
  have answers : ∀ A ∈ c.answers, P.rules.Stable (· ∈ plainAtoms A) := fun A hA =>
    noCosts_eq A ▸ (Task.stable_noCosts hP (listed A hA)).1
  -- What follows once there is a limit, which is what the first answer costs.
  have limit : c.goal.isBest = true → ∃ A₀ ∈ c.answers, ps.Pairwise (· > ·) ∧ (∀ J p, p ∉ ps → paid J (itemsAt p L) = 0) ∧
      limitOf L ps c = some ⟨ps.map fun p => (itemsAt p L, paid (· ∈ A₀) (itemsAt p L)), c.goal = .optimum⟩ ∧
      ∀ A ∈ c.answers, ∀ p ∈ ps, paid (· ∈ A) (itemsAt p L) = paid (· ∈ A₀) (itemsAt p L) := by
    intro hg
    have n1 : c.goal ≠ .all := fun e => by simp [e, Goal.isBest] at hg
    have n2 : c.goal ≠ .some := fun e => by simp [e, Goal.isBest] at hg
    simp only [goalOk, n1, n2, hg, decide_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.and_eq_true] at h3
    obtain ⟨⟨h5, h6⟩, h7⟩ := h3
    cases hA : c.answers with
    | nil =>
      have : limitOf L ps c = none := by
        simp only [limitOf, hA]
      rw [this] at h7
      exact absurd h7 (by simp)
    | cons A₀ rest =>
      have e : limitOf L ps c = some ⟨ps.map fun p => (itemsAt p L, paid (· ∈ A₀) (itemsAt p L)), c.goal = .optimum⟩ := by
        simp only [limitOf, hA, paidIn_eq]
      refine ⟨A₀, by simp, sorted_spec h5, ?_, e, ?_⟩
      · intro J p hp
        have : itemsAt p L = [] := by
          refine List.filterMap_eq_nil_iff.2 fun a ha => ?_
          have := List.all_eq_true.1 h6 a ha
          split
          · next n q ts hq =>
            simp only [hq, List.contains_iff_mem] at this
            split
            · next hqp => exact absurd (hqp ▸ this) hp
            · rfl
          · rfl
        simp [this, paid]
      · intro A hA' p hp
        rw [e] at h7
        simp only at h7
        split at h7
        · simp only [hA, List.length_cons, decide_eq_true_eq, Nat.add_eq_right, List.length_eq_zero_iff] at h7
          simp only [h7, List.mem_singleton] at hA'
          rw [hA']
        · rw [← hA] at hA'
          have := List.all_eq_true.1 (List.all_eq_true.1 h7 A hA') _ (List.mem_map_of_mem hp)
          simpa [paidIn_eq] using this
  -- Every answer is one of those listed, or costs as much as they do, or more.
  have reach : c.goal.isBest = true → ∃ A₀ ∈ c.answers, ps.Pairwise (· > ·) ∧ (∀ J p, p ∉ ps → paid J (itemsAt p L) = 0) ∧
      (∀ A ∈ c.answers, ∀ p, paid (· ∈ A) (itemsAt p L) = paid (· ∈ A₀) (itemsAt p L)) ∧
      ∀ J, P.costed.Stable J → (∃ A ∈ c.answers, Is J A) ∨ reaches (c.goal = .optimum)
        (ps.map fun p => (paid (· ∈ A₀) (itemsAt p L), paid J (itemsAt p L))) = true := by
    intro hg
    obtain ⟨A₀, hA₀, h5, h6, h7, h8⟩ := limit hg
    refine ⟨A₀, hA₀, h5, h6, fun A hA p => ?_, fun J st => ?_⟩
    · by_cases hp : p ∈ ps
      · exact h8 A hA p hp
      · rw [h6 _ p hp, h6 _ p hp]
    · refine (h4 (fun e => by simp [e, Goal.isBest] at hg) J ((toF J).1 st)).imp_right ?_
      rintro ⟨m, hm, hb⟩
      rw [h7] at hm
      cases hm
      simpa [Limit.Beyond, List.map_map, Function.comp_def] using hb
  refine ⟨?_, ?_, answers, ?_, ?_, ?_, fun hg => ?_, ?_⟩
  · intro I st p
    obtain ⟨h5, h6⟩ := full I st
    exact ⟨_, h6 ▸ cost _ h5 p⟩
  · intro A hA p
    have := Task.cost_paid (L := (Std.HashSet.ofList A).toList)
      (Std.HashSet.distinct_toList.imp fun h e => by simp [e] at h) (fun a ha => by simpa using ha)
      (Task.stable_noCosts hP (listed A hA)).2 p
    rw [noCosts_eq] at this
    have e : paid (· ∈ A) (itemsAt p (Std.HashSet.ofList A).toList) = costAt A p := by
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 hx
      have ha : a ∈ A := by simpa using ha
      split at h
      · split at h
        · cases h
          simp [ha]
        · cases h
      · cases h
    exact e ▸ this
  · refine h2.imp_of_mem fun {A B} hA hB ne same => ne fun a => ?_
    have e : ∀ A ∈ c.answers, (· ∈ A) = P.full (· ∈ plainAtoms A) := fun A hA =>
      noCosts_eq A ▸ (Task.stable_noCosts hP (listed A hA)).2
    have : (· ∈ plainAtoms A : Model) = (· ∈ plainAtoms B) := funext fun a => propext (same a)
    have := (e A hA).trans ((congrArg P.full this).trans (e B hB).symm)
    exact iff_of_eq (congrFun this a)
  · intro hg I st
    obtain ⟨h5, _⟩ := full I st
    rcases h4 (by simp [hg]) _ ((toF _).1 h5) with ⟨A, hA, h⟩ | ⟨m, hm, _⟩
    · exact ⟨A, hA, back st h⟩
    · simp [limitOf, hg] at hm
  · intro hg
    obtain ⟨A₀, hA₀, h5, h6, h7, h8⟩ := reach hg
    refine ⟨List.ne_nil_of_mem hA₀, fun A hA => ⟨answers A hA, fun I st better => ?_⟩⟩
    obtain ⟨h9, h10⟩ := full I st
    have cI := cost _ h9
    rw [h10] at cI
    have cA := cost _ (listed A hA)
    rw [noCosts_eq] at cA
    rw [Task.better_iff cI cA] at better
    simp only [h7 A hA] at better
    refine reaches_not_less h5 (fun p hp => ?_) ?_ better
    · rw [h6 _ p hp, h6 _ p hp]
    · rcases h8 _ h9 with ⟨B, hB, h⟩ | h
      · have e : P.full I = (· ∈ B) := funext fun a => propext (h a)
        exact reaches_self fun p _ => by rw [e, h7 B hB]
      · cases hgo : c.goal with
        | all => simp [hgo, Goal.isBest] at hg
        | some => simp [hgo, Goal.isBest] at hg
        | optimum => simpa [hgo] using h
        | optima => exact reaches_ties (by simpa [hgo] using h)
  · intro e
    simp [goalOk, hg, e, Goal.isBest] at h3
  · intro hg I ⟨st, best⟩
    obtain ⟨A₀, hA₀, h5, h6, _, h8⟩ := reach (by simp [hg, Goal.isBest])
    obtain ⟨h9, h10⟩ := full I st
    rcases h8 _ h9 with ⟨A, hA, h⟩ | h
    · exact ⟨A, hA, back st h⟩
    · have cI := cost _ h9
      rw [h10] at cI
      have cA := cost _ (listed A₀ hA₀)
      rw [noCosts_eq] at cA
      refine absurd ((Task.better_iff cA cI).2 (reaches_less h5 (fun p hp => ?_) ?_)) (best _ (answers A₀ hA₀))
      · rw [h6 _ p hp, h6 _ p hp]
      · simpa [hg] using h

/-- If a certificate is about all answers, then these are exactly those that it lists, and no two of these are equal. -/
theorem checkAnswers_sound {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) (hg : c.goal = .all) :
    (∀ I : Model, P.rules.Stable I ↔ ∃ A ∈ c.answers, Is I (plainAtoms A)) ∧
      c.answers.Pairwise fun A B => ¬ ∀ a, a ∈ plainAtoms A ↔ a ∈ plainAtoms B := by
  have s := checkAnswers_shown h
  refine ⟨fun I => ⟨s.all hg I, ?_⟩, s.distinct⟩
  rintro ⟨A, hA, e⟩
  rw [show I = (· ∈ plainAtoms A) from funext fun a => propext (e a)]
  exact s.answers A hA

/-- If it lists none, then the program has no answer. -/
theorem checkAnswers_empty {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) (he : c.answers = [])
    (I : Model) : ¬ P.rules.Stable I := by
  intro st
  by_cases hg : c.goal = .all
  · obtain ⟨A, hA, _⟩ := (checkAnswers_shown h).all hg I st
    simp [he] at hA
  · cases hgo : c.goal with
    | all => exact hg hgo
    | some => exact (checkAnswers_shown h).found hgo he
    | optimum | optima => exact ((checkAnswers_shown h).optimal (by simp [hgo, Goal.isBest])).1 he

/-- If it is only about some answers, then there is one, and each that it lists is one. -/
theorem checkAnswers_some {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) (hg : c.goal = .some) :
    c.answers ≠ [] ∧ ∀ A ∈ c.answers, P.rules.Stable (· ∈ plainAtoms A) :=
  ⟨(checkAnswers_shown h).found hg, (checkAnswers_shown h).answers⟩

/-- If it is about one optimal answer, then the program has that answer, and none that is better. -/
theorem checkAnswers_optimum {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) (hg : c.goal.isBest = true) :
    c.answers ≠ [] ∧ ∀ A ∈ c.answers, P.Optimal (· ∈ plainAtoms A) :=
  (checkAnswers_shown h).optimal hg

/-- If it is about all optimal answers, then these are exactly those that it lists. -/
theorem checkAnswers_optima {P Q : Task} {c : Certificate} (h : checkAnswers P Q c = .ok ()) (hg : c.goal = .optima)
    (I : Model) : P.Optimal I ↔ ∃ A ∈ c.answers, Is I (plainAtoms A) := by
  have s := checkAnswers_shown h
  refine ⟨s.optima hg I, ?_⟩
  rintro ⟨A, hA, e⟩
  rw [show I = (· ∈ plainAtoms A) from funext fun a => propext (e a)]
  exact (s.optimal (by simp [hg, Goal.isBest])).2 A hA

end Grounding.Cert
