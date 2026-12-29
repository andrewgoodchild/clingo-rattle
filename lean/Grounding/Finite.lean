import Grounding.Reading

/-!
# Finite ground programs, and why the instances left out don't matter

`Frame` says that a finite list of instances stands for a ground program that may be infinite. It uses two sets:
`J` has every atom that may be true, and `K` has some that must be. An instance may be left out if its body needs an
atom outside `J`, or the absence of one in `K`.
-/

namespace Grounding

abbrev Atoms := Std.HashSet Value

/-- Like `Count`, with a list of elements. -/
structure FCount where
  body : List GLit
  lower : Option Value
  upper : Option Value
  elements : List (Value × List GLit)
deriving Repr, DecidableEq, Hashable

def FCount.toCount (c : FCount) : Count := ⟨c.body, c.lower, c.upper, fun a cond => (a, cond) ∈ c.elements⟩

structure FGround where
  rules : List GRule
  forbidden : List (List GLit)
  counts : List FCount
deriving Repr

def FGround.toGround (F : FGround) : Ground :=
  ⟨(· ∈ F.rules), (· ∈ F.forbidden), fun c => ∃ d ∈ F.counts, d.toCount = c⟩

/-! ## Aggregates -/

/-- The total of these tuples is at least `least`. -/
structure FAgg where
  fold : Fold
  elements : List (Value × List GLit)
  least : Int
deriving Repr, DecidableEq, Hashable

/-- An aggregate, and how it has to hold. Only with `.pos` does it have to hold in the smaller set too. A total that no
rule can add to for its own head's sake needs no more than `.nneg`. -/
abbrev ALit := Sign × FAgg

/-- The body holds with its positive literals read in `S`, and the others in `I`. -/
def HoldsAt (S I : Model) (body : List GLit) : Prop := ∀ l ∈ body, l.holdsAt S I

theorem holdsAt_self {I : Model} : ∀ l : GLit, l.holdsAt I I ↔ l.holds I := by
  rintro ⟨_ | _ | _, a⟩ <;> exact Iff.rfl

theorem holdsAt_same {I : Model} {body : List GLit} : HoldsAt I I body ↔ Holds I body := by
  simp only [HoldsAt, Holds, holdsAt_self]

theorem HoldsAt.mono {S T I : Model} (h : ∀ a, S a → T a) {body : List GLit} (hb : HoldsAt S I body) :
    HoldsAt T I body := by
  rintro ⟨_ | _ | _, a⟩ hl
  · exact h a (hb _ hl)
  · exact hb _ hl
  · exact hb _ hl

/-- Some condition of the tuple holds. -/
def FAgg.counts (x : FAgg) (S I : Model) (t : Value) : Prop := ∃ cond, (t, cond) ∈ x.elements ∧ HoldsAt S I cond

def FAgg.holds (x : FAgg) (S I : Model) : Prop := ∃ n, Total x.fold.weight (x.counts S I) n ∧ x.least ≤ n

def ALit.holds (S I : Model) (x : ALit) : Prop :=
  match x.1 with
  | .pos => x.2.holds S I ∧ x.2.holds I I
  | .neg => ¬ x.2.holds I I
  | .nneg => x.2.holds I I

def AllMet (S I : Model) (xs : List ALit) : Prop := ∀ x ∈ xs, ALit.holds S I x

theorem allMet_whole {S I : Model} {xs : List ALit} (h : AllMet S I xs) : AllMet I I xs := by
  rintro ⟨s, x⟩ hx
  have := h _ hx
  cases s
  · exact ⟨this.2, this.2⟩
  · exact this
  · exact this

theorem allMet_nil {S I : Model} : AllMet S I [] := by simp [AllMet]

/-- In the answer itself, all that matters is whether an aggregate has `not`. -/
theorem ALit.holds_self {I : Model} {x : ALit} : ALit.holds I I x ↔ (x.2.holds I I ↔ x.1 ≠ .neg) := by
  obtain ⟨s, x⟩ := x
  cases s <;> simp [ALit.holds]

/-- Like `AGround`, with lists. -/
structure AFGround where
  rules : List (GRule × List ALit)
  forbidden : List (List GLit × List ALit)
  counts : List (FCount × List ALit)
deriving Repr

/-- The parts whose aggregates hold, without them. -/
def AFGround.read (F : AFGround) (S I : Model) : Ground where
  rules r := ∃ xs, (r, xs) ∈ F.rules ∧ AllMet S I xs
  forbidden b := ∃ xs, (b, xs) ∈ F.forbidden ∧ AllMet S I xs
  counts c := ∃ d xs, (d, xs) ∈ F.counts ∧ AllMet S I xs ∧ d.toCount = c

def AFGround.Stable (F : AFGround) (I : Model) : Prop := StableBy F.read I

theorem AFGround.read_whole {F : AFGround} {S I : Model} {r : GRule} (h : (F.read S I).rules r) :
    (F.read I I).rules r := by
  obtain ⟨xs, hr, hx⟩ := h
  exact ⟨xs, hr, allMet_whole hx⟩

/-- A rule whose body holds in an answer derives its head. -/
theorem AFGround.Stable.fire {F : AFGround} {I : Model} (st : F.Stable I) {r : GRule} {xs : List ALit}
    (hr : (r, xs) ∈ F.rules) (hx : AllMet I I xs) (hb : Holds I r.body) (hf : r.free = true → I r.head) : I r.head :=
  st.closed r ⟨xs, hr, hx⟩ (fun _ h => hb _ h) (fun _ h => hb _ h) (fun _ h => hb _ h) hf

/-- Whatever the heads of all rules have that hold among such atoms, all of an answer has. -/
theorem AFGround.Stable.induct {F : AFGround} {I : Model} (st : F.Stable I) (Q : Value → Prop)
    (step : ∀ r xs, (r, xs) ∈ F.rules → AllMet (fun a => I a ∧ Q a) I xs → HoldsAt (fun a => I a ∧ Q a) I r.body →
      I r.head → Q r.head) : ∀ a, I a → Q a := by
  intro a ha
  refine (st.least (fun a => I a ∧ Q a) (fun _ h => h.1) ?_ a ha).2
  rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
  have hb : HoldsAt (fun a => I a ∧ Q a) I r.body := by
    rintro ⟨_ | _ | _, p⟩ hl
    · exact hp p hl
    · exact hn p hl
    · exact hnn p hl
  have hi : I r.head := st.fire hr (allMet_whole hx) (holdsAt_same.1 (hb.mono fun _ h => h.1)) hf
  exact ⟨hi, step r xs hr hx hb hi⟩

/-- The rules that have no aggregates. -/
def AFGround.plain (F : AFGround) : List GRule := (F.rules.filter (·.2.isEmpty)).map (·.1)

theorem AFGround.mem_plain {F : AFGround} {r : GRule} : r ∈ F.plain ↔ (r, []) ∈ F.rules := by
  simp only [AFGround.plain, List.mem_map, List.mem_filter, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨r, xs⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

/-! ## Counting -/

theorem AtLeast.congr {S T : Value → Prop} (h : ∀ a, S a ↔ T a) (n : Nat) : AtLeast S n ↔ AtLeast T n := by
  simp only [AtLeast, h]

theorem Count.within_congr {c d : Count} {I : Model} (hl : c.lower = d.lower) (hu : c.upper = d.upper)
    (h : ∀ a, c.chosen I a ↔ d.chosen I a) : c.within I ↔ d.within I := by
  simp only [Count.within, hl, hu, AtLeast.congr h]

/-! ## Facts by iteration -/

def isPos (l : GLit) : Bool := l.sign = .pos

def fires (acc : Atoms) (r : GRule) : Bool := r.body.all fun l => !isPos l || acc.contains l.atom

/-- One pass over the rules. It returns those that haven't fired, and the atoms so far. -/
def pass : List GRule → List GRule → Atoms → List GRule × Atoms
  | [], left, acc => (left, acc)
  | r :: rs, left, acc =>
    if fires acc r then pass rs left (acc.insert r.head) else pass rs (r :: left) acc

/-- Those of the rules that fire one after another once these atoms are there, by their numbers and in that order. It is
only a guess, to save passes: `pass` looks at each rule itself. -/
def firing (acc : Atoms) (rules : Array GRule) : Array Nat := Id.run do
  let mut uses : Std.HashMap Value (List Nat) := ∅
  let mut missing : Array Nat := #[]
  let mut queue : Array Nat := #[]
  for r in rules, i in [0:rules.size] do
    let mut count := 0
    for l in r.body do
      if isPos l && !acc.contains l.atom then
        uses := uses.insert l.atom (i :: uses.getD l.atom [])
        count := count + 1
    missing := missing.push count
    if count = 0 then queue := queue.push i
  for k in [0:rules.size] do
    let some i := queue[k]? | break
    let some r := rules[i]? | break
    for j in uses.getD r.head [] do
      let count := missing.getD j 0 - 1
      missing := missing.setIfInBounds j count
      if count = 0 then queue := queue.push j
    uses := uses.erase r.head
  return queue

def inOrder (acc : Atoms) (rs : List GRule) : List GRule :=
  let rules := rs.toArray
  (firing acc rules).toList.filterMap (rules[·]?)

theorem mem_inOrder {acc : Atoms} {rs : List GRule} {r : GRule} (h : r ∈ inOrder acc rs) : r ∈ rs := by
  simp only [inOrder, List.mem_filterMap] at h
  obtain ⟨i, _, h⟩ := h
  exact List.mem_toArray.1 (Array.mem_of_getElem? h)

def closure : Nat → List GRule → Atoms → Atoms
  | 0, _, acc => acc
  | n + 1, rs, acc =>
    let (left, acc') := pass rs [] acc
    if left.length = rs.length then acc' else closure n (inOrder acc' left) acc'

/-- The heads that these rules derive if one ignores their negative literals. -/
def derive (rs : List GRule) : Atoms := closure (rs.length + 1) rs ∅

theorem pass_sound (Q : Value → Prop) (all : List GRule)
    (step : ∀ r ∈ all, (∀ a, ⟨.pos, a⟩ ∈ r.body → Q a) → Q r.head) :
    ∀ rs left acc, (∀ r ∈ rs, r ∈ all) → (∀ r ∈ left, r ∈ all) → (∀ a ∈ acc, Q a) →
      (∀ r ∈ (pass rs left acc).1, r ∈ all) ∧ ∀ a ∈ (pass rs left acc).2, Q a := by
  intro rs
  induction rs with
  | nil => intro left acc _ hl ha; exact ⟨hl, ha⟩
  | cons r rs ih =>
    intro left acc hr hl ha
    have hr' : ∀ x ∈ rs, x ∈ all := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    unfold pass
    split
    · next hf =>
      refine ih left _ hr' hl ?_
      intro a h
      rw [Std.HashSet.mem_insert] at h
      rcases h with h | h
      · rw [beq_iff_eq] at h
        subst h
        refine step r (hr r List.mem_cons_self) ?_
        intro p hp
        simp only [fires, List.all_eq_true] at hf
        have := hf _ hp
        simp [isPos] at this
        exact ha p this
      · exact ha a h
    · refine ih _ acc hr' ?_ ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hr _ List.mem_cons_self
      · exact hl x hx

theorem closure_sound (Q : Value → Prop) (all : List GRule)
    (step : ∀ r ∈ all, (∀ a, ⟨.pos, a⟩ ∈ r.body → Q a) → Q r.head) :
    ∀ n rs acc, (∀ r ∈ rs, r ∈ all) → (∀ a ∈ acc, Q a) → ∀ a ∈ closure n rs acc, Q a := by
  intro n
  induction n with
  | zero => intro rs acc _ ha; exact ha
  | succ n ih =>
    intro rs acc hr ha
    have h := pass_sound Q all step rs [] acc hr (by simp) ha
    simp only [closure]
    split
    · exact h.2
    · exact ih _ _ (fun r hx => h.1 r (mem_inOrder hx)) h.2

/-- What holds for a head whenever it holds for the positive body, holds for all that `derive` finds. -/
theorem derive_sound {rs : List GRule} {Q : Value → Prop}
    (step : ∀ r ∈ rs, (∀ a, ⟨.pos, a⟩ ∈ r.body → Q a) → Q r.head) : ∀ a ∈ derive rs, Q a :=
  closure_sound Q rs step _ _ _ (fun _ h => h) (by simp)

/-! ## The frame -/

/-- The body is false in every model between `K` and `J`. An atom that is read in the answer counts only if its rank is
below `rho`. -/
def blocked (J K : Atoms) (rank : Value → Nat) (rho : Nat) (body : List GLit) : Bool :=
  body.any fun l => match l.sign with
    | .pos => !J.contains l.atom
    | .neg => K.contains l.atom && rank l.atom < rho
    | .nneg => !J.contains l.atom && rank l.atom < rho

theorem blocked_iff {J K : Atoms} {rank : Value → Nat} {rho : Nat} {body : List GLit} :
    blocked J K rank rho body = true ↔
      (∃ a, ⟨.pos, a⟩ ∈ body ∧ a ∉ J) ∨ (∃ a, ⟨.neg, a⟩ ∈ body ∧ a ∈ K ∧ rank a < rho) ∨
        ∃ a, ⟨.nneg, a⟩ ∈ body ∧ a ∉ J ∧ rank a < rho := by
  simp only [blocked, List.any_eq_true]
  constructor
  · rintro ⟨⟨s, a⟩, hm, h⟩
    cases s <;> simp at h
    · exact .inl ⟨a, hm, h⟩
    · exact .inr (.inl ⟨a, hm, h⟩)
    · exact .inr (.inr ⟨a, hm, h⟩)
  · rintro (⟨a, hm, h⟩ | ⟨a, hm, h⟩ | ⟨a, hm, h⟩)
    · exact ⟨_, hm, by simpa using h⟩
    · exact ⟨_, hm, by simpa using h⟩
    · exact ⟨_, hm, by simpa using h⟩

/-- The body can't hold: it needs an atom outside `J`, or the absence of one in `K`. -/
theorem not_holds_of_blocked {J K : Atoms} {rank : Value → Nat} {rho : Nat} {body : List GLit} {I : Model}
    (hK : ∀ a ∈ K, I a) (hJ : ∀ a, I a → a ∈ J) (h : blocked J K rank rho body = true) : ¬ Holds I body := by
  intro hb
  rcases blocked_iff.1 h with ⟨a, hm, ha⟩ | ⟨a, hm, ha, _⟩ | ⟨a, hm, ha, _⟩
  · exact ha (hJ a (hb _ hm))
  · exact hb _ hm (hK a ha)
  · exact ha (hJ a (hb _ hm))

/-- A rule may justify an atom of `K`: it has no `not not`, and its `not`s are about atoms outside `J` with a lower
rank. -/
def settles (J : Atoms) (rank : Value → Nat) (r : GRule) : Bool :=
  !r.free && r.body.all fun l => match l.sign with
    | .pos => true
    | .neg => !J.contains l.atom && rank l.atom < rank r.head
    | .nneg => false

/-- `I` lies between `K` and `J`, as far as atoms of a rank below `rho` go. Of those with this rank, the ones in `S` are
in `J` too. -/
structure Near (J K : Atoms) (rank : Value → Nat) (S I : Model) (rho : Nat) : Prop where
  low : ∀ a ∈ K, rank a < rho → I a
  high : ∀ a, I a → rank a < rho → a ∈ J
  same : ∀ a, S a → rank a ≤ rho → a ∈ J

theorem Near.mono {J K : Atoms} {rank : Value → Nat} {S I : Model} {m n : Nat} (h : Near J K rank S I n) (hm : m ≤ n) :
    Near J K rank S I m :=
  ⟨fun a ha hr => h.low a ha (by omega), fun a ha hr => h.high a ha (by omega), fun a ha hr => h.same a ha (by omega)⟩

/-- All of `I` lies between `K` and `J`. -/
structure Between (J K : Atoms) (I : Model) : Prop where
  low : ∀ a ∈ K, I a
  high : ∀ a, I a → a ∈ J

theorem Between.near {J K : Atoms} {I : Model} (h : Between J K I) (rank : Value → Nat) {S : Model} (hS : ∀ a, S a → I a)
    (rho : Nat) : Near J K rank S I rho :=
  ⟨fun a ha _ => h.low a ha, fun a ha _ => h.high a ha, fun a ha _ => h.high a (hS a ha)⟩

/-- `R` is a way to read a ground program. The instances in `F` match it if `I` lies between `K` and `J` as far as the
aggregates can tell. -/
structure Frame (R : Reading) (F : AFGround) (J K : Atoms) (rank : Value → Nat) (I : Model) : Prop where
  whole : ∀ S : Model, (∀ a, S a → I a) → ∀ r, (R S I).rules r → (R I I).rules r
  sound : ∀ S : Model, (∀ a, S a → I a) → ∀ r, (F.read S I).rules r → Near J K rank S I (rank r.head) →
    Near J K rank I I (rank r.head) → (R S I).rules r
  covers : ∀ S : Model, (∀ a, S a → I a) → Between J K I → ∀ r, (R S I).rules r →
    (F.read S I).rules r ∨ blocked J K rank (rank r.head) r.body = true
  heads : ∀ S : Model, (∀ a, S a → I a) → ∀ r, (R S I).rules r → Near J K rank S I (rank r.head) →
    r.head ∈ J ∨ blocked J K rank (rank r.head) r.body = true
  ranked : ∀ (S : Model) r, (R S I).rules r → ∀ a, ⟨.pos, a⟩ ∈ r.body → rank a ≤ rank r.head
  rankedF : ∀ r ∈ F.rules, ∀ a, ⟨.pos, a⟩ ∈ r.1.body → rank a ≤ rank r.1.head
  closed : ∀ r ∈ F.rules, r.1.head ∈ J
  facts : ∀ a ∈ K, a ∈ derive (F.plain.filter (settles J rank))
  forbiddenSound : Between J K I → ∀ b, (F.read I I).forbidden b → (R I I).forbidden b
  forbiddenCovers : Between J K I → ∀ b, (R I I).forbidden b →
    (F.read I I).forbidden b ∨ ∃ rho, blocked J K rank rho b = true
  countsSound : Between J K I → ∀ d xs, (d, xs) ∈ F.counts → AllMet I I xs →
    ∃ c, (R I I).counts c ∧ c.body = d.body ∧ c.lower = d.lower ∧ c.upper = d.upper ∧
    (∀ x ∈ d.elements, c.elements x.1 x.2) ∧
    (∀ a cond, c.elements a cond → (a, cond) ∈ d.elements ∨ ∃ rho, blocked J K rank rho cond = true)
  countsCovers : Between J K I → ∀ c, (R I I).counts c → (∃ rho, blocked J K rank rho c.body = true) ∨
    ∃ d xs, (d, xs) ∈ F.counts ∧ AllMet I I xs ∧ c.body = d.body ∧ c.lower = d.lower ∧ c.upper = d.upper ∧
      (∀ x ∈ d.elements, c.elements x.1 x.2) ∧
      (∀ a cond, c.elements a cond → (a, cond) ∈ d.elements ∨ ∃ rho, blocked J K rank rho cond = true)

/-- A derivation that also shows that each `not` it uses is about an atom of lower rank. -/
inductive Fact (R : GRule → Prop) (J : Atoms) (rank : Value → Nat) : Value → Prop where
  | rule (r : GRule) : R r → r.free = false →
      (∀ a, ⟨.pos, a⟩ ∈ r.body → Fact R J rank a) →
      (∀ a, ⟨.neg, a⟩ ∈ r.body → a ∉ J ∧ rank a < rank r.head) →
      (∀ a, ⟨.nneg, a⟩ ∉ r.body) →
      Fact R J rank r.head

theorem fact_of_derive {rs : List GRule} {J : Atoms} {rank : Value → Nat} :
    ∀ a ∈ derive (rs.filter (settles J rank)), Fact (· ∈ rs) J rank a := by
  apply derive_sound
  intro r hr hp
  rw [List.mem_filter] at hr
  obtain ⟨hr, hs⟩ := hr
  simp only [settles, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
  refine .rule r hr hs.1 hp ?_ ?_
  · intro a ha
    simpa using hs.2 _ ha
  · intro a ha
    simpa using hs.2 _ ha

/-- An answer of the program that `R` reads lies between `K` and `J`. -/
theorem Frame.between {R : Reading} {F : AFGround} {J K : Atoms} {rank : Value → Nat} {I : Model}
    (fr : Frame R F J K rank I) (st : StableBy R I) : Between J K I := by
  have all : ∀ n, (∀ a ∈ K, rank a < n → I a) ∧ ∀ a, I a → rank a < n → a ∈ J := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      have high : ∀ a, I a → rank a < n + 1 → a ∈ J := by
        intro a ha hn
        have sub : ∀ a, (I a ∧ (rank a ≤ n → a ∈ J)) → I a := fun _ h => h.1
        refine (st.least (fun a => I a ∧ (rank a ≤ n → a ∈ J)) sub ?_ a ha).2 (by omega)
        intro r hr hp hneg hnn hf
        refine ⟨st.closed r (fr.whole _ sub r hr) (fun p h => (hp p h).1) hneg hnn hf, fun hle => ?_⟩
        have near : Near J K rank (fun a => I a ∧ (rank a ≤ n → a ∈ J)) I (rank r.head) :=
          ⟨fun a ha hl => ih.1 a ha (by omega), fun a ha hl => ih.2 a ha (by omega), fun a ha hl => ha.2 (by omega)⟩
        refine (fr.heads _ sub r hr near).resolve_right fun h => ?_
        rcases blocked_iff.1 h with ⟨p, hm, hj⟩ | ⟨p, hm, hk, hl⟩ | ⟨p, hm, hj, hl⟩
        · exact hj ((hp p hm).2 (by have := fr.ranked _ r hr p hm; omega))
        · exact hneg p hm (ih.1 p hk (by omega))
        · exact hj (ih.2 p (hnn p hm) (by omega))
      refine ⟨fun a ha hn => ?_, high⟩
      have hf := fact_of_derive a (fr.facts a ha)
      clear ha
      induction hf with
      | rule r hr hfree _ hneg hnn ihp =>
        have hr := AFGround.mem_plain.1 hr
        have near : Near J K rank I I (rank r.head) :=
          ⟨fun a ha hl => ih.1 a ha (by omega), fun a ha hl => ih.2 a ha (by omega), fun a ha hl => high a ha (by omega)⟩
        refine st.closed r (fr.sound I (fun _ h => h) r ⟨[], hr, allMet_nil⟩ near near) ?_ ?_ ?_ (by simp [hfree])
        · exact fun p hp => ihp p hp (by have := fr.rankedF _ hr p hp; simp only at this; omega)
        · exact fun p hp h => (hneg p hp).1 (ih.2 p h (by have := (hneg p hp).2; omega))
        · exact fun p hp => absurd hp (hnn p)
  exact ⟨fun a ha => (all (rank a + 1)).1 a ha (by omega), fun a ha => (all (rank a + 1)).2 a ha (by omega)⟩

theorem Frame.between_finite {R : Reading} {F : AFGround} {J K : Atoms} {rank : Value → Nat} {I : Model}
    (fr : Frame R F J K rank I) (st : F.Stable I) : Between J K I := by
  have high : ∀ a, I a → a ∈ J := st.induct (· ∈ J) fun r xs hr _ _ _ => fr.closed _ hr
  refine ⟨fun a ha => ?_, high⟩
  have hf := fact_of_derive a (fr.facts a ha)
  clear ha
  induction hf with
  | rule r hr hfree _ hneg hnn ihp =>
    exact st.closed r ⟨[], AFGround.mem_plain.1 hr, allMet_nil⟩ ihp (fun p hp h => (hneg p hp).1 (high p h))
      (fun p hp => absurd hp (hnn p)) (by simp [hfree])

/-- A finite frame of a ground program has the same answers. -/
theorem Frame.stable_iff {R : Reading} {F : AFGround} {J K : Atoms} {rank : Value → Nat} {I : Model}
    (fr : Frame R F J K rank I) : StableBy R I ↔ F.Stable I := by
  have dead : Between J K I → ∀ {body : List GLit} {rho : Nat}, blocked J K rank rho body = true → ¬ Holds I body :=
    fun bt _ _ h => not_holds_of_blocked bt.low bt.high h
  have rules : Between J K I → ∀ S : Model, (∀ a, S a → I a) → (Closed (R S I) I S ↔ Closed (F.read S I) I S) := by
    intro bt S hS
    constructor
    · intro cl r hr
      exact cl r (fr.sound S hS r hr (bt.near rank hS _) (bt.near rank (fun _ h => h) _))
    · intro cl r hr hp hn hnn hf
      rcases fr.covers S hS bt r hr with h | h
      · exact cl r h hp hn hnn hf
      · refine absurd (fun l hl => ?_) (dead bt h)
        obtain ⟨_ | _ | _, a⟩ := l
        · exact hS a (hp a hl)
        · exact hn a hl
        · exact hnn a hl
  -- The bounds count the same atoms.
  have counts : Between J K I → ∀ (c : Count) (d : FCount), c.lower = d.lower →
      c.upper = d.upper → (∀ x ∈ d.elements, c.elements x.1 x.2) →
      (∀ a cond, c.elements a cond → (a, cond) ∈ d.elements ∨ ∃ rho, blocked J K rank rho cond = true) →
      (c.within I ↔ d.toCount.within I) := by
    intro bt c d hl hu h1 h2
    refine Count.within_congr hl hu fun a => ⟨?_, ?_⟩
    · rintro ⟨ha, cond, he, hh⟩
      rcases h2 a cond he with h | ⟨_, h⟩
      · exact ⟨ha, cond, h, hh⟩
      · exact absurd hh (dead bt h)
    · rintro ⟨ha, cond, he, hh⟩
      exact ⟨ha, cond, h1 _ he, hh⟩
  constructor
  · intro st
    have bt := fr.between st
    refine ⟨(rules bt I fun _ h => h).1 st.closed, fun S hS cl => st.least S hS ((rules bt S hS).2 cl),
      fun body h => st.allowed body (fr.forbiddenSound bt body h), ?_⟩
    rintro _ ⟨d, xs, hd, hx, rfl⟩ hh
    obtain ⟨c, hc, hb, hl, hu, h1, h2⟩ := fr.countsSound bt d xs hd hx
    exact (counts bt c d hl hu h1 h2).1 (st.counted c hc (by rw [hb]; exact hh))
  · intro st
    have bt := fr.between_finite st
    refine ⟨(rules bt I fun _ h => h).2 st.closed, fun S hS cl => st.least S hS ((rules bt S hS).1 cl), ?_, ?_⟩
    · intro body h
      rcases fr.forbiddenCovers bt body h with h | ⟨_, h⟩
      · exact st.allowed body h
      · exact dead bt h
    · intro c hc hh
      rcases fr.countsCovers bt c hc with ⟨_, h⟩ | ⟨d, xs, hd, hx, hb, hl, hu, h1, h2⟩
      · exact absurd hh (dead bt h)
      · exact (counts bt c d hl hu h1 h2).2
          (st.counted _ ⟨d, xs, hd, hx, rfl⟩ (by simpa [FCount.toCount, ← hb] using hh))

end Grounding
