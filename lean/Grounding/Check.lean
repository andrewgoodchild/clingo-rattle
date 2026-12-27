import Grounding.Aggregate
import Grounding.Either
import Grounding.Limits
import Grounding.Lower
import Grounding.Tidy
import Grounding.Plan

/-!
# The checker

`groundWith` finds the instances of a program that matter, given a guess of `J`, `K` and ranks, and it returns `none`
if the guess doesn't work. Both programs go through it, and `check` compares the normal forms.
-/

namespace Grounding

/-! ## Ranks of predicates -/

abbrev Pred := String × Nat

def predOf : Value → Pred
  | .sym p => (p, 0)
  | .fn p args => (p, args.length)
  | _ => ("", 0)

mutual
/-- The predicates of the atoms that a term stands for, or `none` if it can stand for something else. -/
def Term.preds : Term → Option (List Pred)
  -- `f()` is just `f`.
  | .val (.fn _ []) => none
  | .val v => some [predOf v]
  | .fn _ [] => none
  | .fn f ts => some [(f, ts.length)]
  | .pool ts => Term.predsAll ts
  | .neg t => match t.preds with
    -- What has no name is no atom.
    | some ps => if ps.all (·.1 ≠ "") then some (ps.map fun p => (flipName p.1, p.2)) else none
    | none => none
  | _ => none
def Term.predsAll : List Term → Option (List Pred)
  | [] => some []
  | t :: ts => match t.preds, Term.predsAll ts with
    | some ps, some qs => some (ps ++ qs)
    | _, _ => none
end

mutual
theorem Term.preds_spec {σ : String → Value} : ∀ (t : Term) {ps : List Pred} {a : Value}, t.preds = some ps →
    a ∈ t.vals σ → predOf a ∈ ps
  | .val v, ps, a, h, ha => by
    simp only [Term.vals, List.mem_singleton] at ha
    unfold Term.preds at h
    split at h <;> simp_all
    simp [← h]
  | .fn f [], ps, a, h, ha => by simp [Term.preds] at h
  | .fn f (t :: ts), ps, a, h, ha => by
    simp only [Term.preds, Option.some.injEq] at h
    simp only [Term.vals, List.mem_map] at ha
    obtain ⟨vs, hvs, rfl⟩ := ha
    simp [← h, predOf, Term.valsAll_length (t :: ts) vs hvs]
  | .pool ts, ps, a, h, ha => by
    simp only [Term.preds] at h
    simp only [Term.vals] at ha
    exact Term.predsAll_spec ts h ha
  | .var _, _, _, h, _ => by simp [Term.preds] at h
  | .bin .., _, _, h, _ => by simp [Term.preds] at h
  | .neg t, ps, a, h, ha => by
    simp only [Term.preds] at h
    split at h
    · next qs hq =>
      split at h
      · next hn =>
        cases h
        simp only [Term.vals, List.mem_filterMap] at ha
        obtain ⟨b, hb, hm⟩ := ha
        have hp := Term.preds_spec t hq hb
        have hn := List.all_eq_true.1 hn _ hp
        refine List.mem_map.2 ⟨_, hp, ?_⟩
        cases b <;> simp [predOf, Value.negate] at hn hm ⊢ <;> subst hm <;> simp [predOf]
      · cases h
    · cases h
  | .compl _, _, _, h, _ => by simp [Term.preds] at h
  | .abs _, _, _, h, _ => by simp [Term.preds] at h
  | .range .., _, _, h, _ => by simp [Term.preds] at h
theorem Term.predsAll_spec {σ : String → Value} : ∀ (ts : List Term) {ps : List Pred} {a : Value},
    Term.predsAll ts = some ps → a ∈ Term.valsAny σ ts → predOf a ∈ ps
  | [], _, _, _, ha => by simp [Term.valsAny] at ha
  | t :: ts, ps, a, h, ha => by
    simp only [Term.predsAll] at h
    split at h
    · next p1 p2 h1 h2 =>
      cases h
      simp only [Term.valsAny, List.mem_append] at ha ⊢
      rcases ha with ha | ha
      · exact .inl (Term.preds_spec t h1 ha)
      · exact .inr (Term.predsAll_spec ts h2 ha)
    · cases h
end

/-- What the checker guesses, and then checks. -/
structure Guess where
  table : Table
  K : Atoms
  rankOf : Pred → Nat

def Guess.rank (g : Guess) (v : Value) : Nat := g.rankOf (predOf v)

/-- The rank of each positive atom is at least `gap` below this one. -/
def ranksUpTo (g : Guess) (gap rho : Nat) (body : List Lit) : Bool :=
  body.all fun l => match l with
    | .atom .pos t => match t.preds with
      | some ps => ps.all fun p => g.rankOf p + gap ≤ rho
      | none => false
    | _ => true

theorem ranksUpTo_spec {g : Guess} {gap rho : Nat} {σ : String → Value} : ∀ (ls : List Lit) {body : List GLit},
    ranksUpTo g gap rho ls = true → body ∈ instances σ ls → ∀ a, ⟨.pos, a⟩ ∈ body → g.rank a + gap ≤ rho
  | [], body, _, hb, a, ha => by
    simp only [instances, List.mem_singleton] at hb
    simp [hb] at ha
  | l :: ls, body, h, hb, a, ha => by
    simp only [ranksUpTo, List.all_cons, Bool.and_eq_true] at h
    simp only [instances, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨x, hx, y, hy, rfl⟩ := hb
    rcases List.mem_append.1 ha with ha | ha
    · cases l with
      | atom s t =>
        simp only [Lit.instances, List.mem_map] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        simp only [List.mem_singleton, GLit.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        have h1 := h.1
        simp only at h1
        split at h1
        · next ps hps =>
          simp only [List.all_eq_true, decide_eq_true_eq] at h1
          exact h1 _ (Term.preds_spec t hps hv)
        · cases h1
      | cmp _ _ _ =>
        simp only [Lit.instances] at hx
        split at hx <;> simp at hx
        subst hx
        cases ha
    · exact ranksUpTo_spec ls h.2 hy a ha

/-! ## Instances of one rule -/

/-- Assignments of the variables `xs` that find every instance of the literals, starting from `s`. -/
def Guess.find (g : Guess) (s : Subst) (ls : List Lit) (xs : List String) : Option (List Subst) :=
  let ss := matchLits g.table (pick ls (orderOf ls (s.map (·.1)))) [s]
  if ss.all fun s => s.binds xs then some ss else none

theorem Guess.find_spec {g : Guess} {s : Subst} {ls : List Lit} {xs : List String} {ss : List Subst}
    (h : g.find s ls xs = some ss) {σ : String → Value} (he : Ext s σ) {body : List GLit}
    (hb : body ∈ instances σ ls) (hJ : ∀ a, ⟨.pos, a⟩ ∈ body → a ∈ g.table.J) :
    ∃ s' ∈ ss, Agree xs σ s'.fn ∧ Ext s' σ := by
  simp only [Guess.find] at h
  split at h
  · next ha =>
    cases h
    simp only [List.all_eq_true] at ha
    obtain ⟨s', hs', he'⟩ := find_complete g.table he hb hJ (orderOf ls (s.map (·.1)))
    exact ⟨s', hs', he'.agree (ha s' hs'), he'⟩
  · cases h

/-- The matching only extends an assignment, but this checks that instead of proving it. -/
def extends' (xs : List String) (s s' : Subst) : Bool := xs.all fun x => s.fn x = s'.fn x

def Guess.blocked (g : Guess) (rho : Nat) (body : List GLit) : Bool :=
  Grounding.blocked g.table.J g.K g.rank rho body

/-- The instances of these literals that aren't blocked. -/
def Guess.bodies (g : Guess) (rho : Nat) (s : Subst) (ls : List Lit) : List (List GLit) :=
  (instances s.fn ls).filter fun b => !g.blocked rho b

/-- No rank is as high as this, or else the rules at the top may fail to use some atoms of `K`. -/
def topRank : Nat := 1000000000

def lowest (g : Guess) (ps : List Pred) : Nat := ps.foldl (fun n p => min n (g.rankOf p)) topRank

theorem lowest_le {g : Guess} : ∀ (ps : List Pred) (n : Nat),
    ps.foldl (fun n p => min n (g.rankOf p)) n ≤ n ∧ ∀ p ∈ ps, ps.foldl (fun n p => min n (g.rankOf p)) n ≤ g.rankOf p
  | [], n => by simp
  | q :: ps, n => by
    simp only [List.foldl_cons]
    have ih := lowest_le (g := g) ps (min n (g.rankOf q))
    refine ⟨by omega, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · exact ih.2 p hp

/-- The elements of a choice, for these values of the rule's variables. -/
def Guess.elements (g : Guess) (rho : Nat) (globals : List String) (s : Subst) :
    List Element → Option (List (Value × List GLit))
  | [] => some []
  | e :: es => do
    let ss ← g.find s e.cond (e.atom.vars ++ varsOf e.cond)
    if !ss.all (extends' globals s) || !s.all (fun p => globals.contains p.1) then none
    else
      let here := ss.flatMap fun s' => (g.bodies rho s' e.cond).flatMap fun c => (e.atom.vals s'.fn).map (·, c)
      let rest ← g.elements rho globals s es
      some (here ++ rest)

/-! ### Aggregates -/

/-- The condition holds in every model between `K` and `J`, as far as ranks below `rho` tell. -/
def Guess.sure (g : Guess) (rho : Nat) (cond : List GLit) : Bool :=
  cond.all fun l => g.rank l.atom < rho && match l.sign with
    | .neg => !g.table.J.contains l.atom
    | _ => g.K.contains l.atom

/-- The variables that an aggregate's elements share with the rest of the rule. -/
def sharedVars (globals : List String) (es : List Element) : List String :=
  es.flatMap fun e => (e.atom.vars ++ varsOf e.cond).filter globals.contains

/-- What an aggregate needs may depend on its own rule's head, if this says so. If it has no `not`, then it is read in a
smaller set too, and so is a conditional literal in any case. -/
def isSmaller (isRec : Agg → Bool) (a : Agg) : Bool := (isRec a || a.fold = .all) && a.sign = .pos

theorem isSmaller_pos {isRec : Agg → Bool} {a : Agg} (h : isSmaller isRec a = true) : a.sign = .pos := by
  simp only [isSmaller, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- What is known of the elements of an aggregate, wherever it is read. -/
def Guess.sureFor (g : Guess) (rho : Nat) (isRec : Agg → Bool) (a : Agg) : List GLit → Bool :=
  if isSmaller isRec a then (·.isEmpty) else g.sure rho

/-- Tries the totals that may be, if the aggregate has to equal a term that isn't known yet. -/
def Guess.assign (g : Guess) (rho : Nat) (isRec : Agg → Bool) (globals : List String) (a : Agg) (s : Subst) : List Subst :=
  match a.sign, a.guards.find? fun x => x.1 = .eq && !s.binds x.2.vars with
  | .pos, some (_, t) =>
    if !s.binds (sharedVars globals a.elements) then [s]
    else match g.elements rho globals s a.elements with
      | none => [s]
      | some els => match valuesOf (g.sureFor rho isRec a) a.fold els with
        | none => [s]
        | some vs => vs.flatMap fun v => matchTerm t v s
  | _, _ => [s]

/-- One round of this, and then the other literals again. -/
def Guess.assignAll (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (ss : List Subst) : List Subst :=
  let ss := r.parts.foldl (fun ss a => ss.flatMap (g.assign rho isRec r.globals a)) ss
  let bound := match ss with | s :: _ => s.map (·.1) | [] => []
  matchLits g.table (pick r.body (orderOf r.body bound)) ss

def Guess.rounds (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (xs : List String) : Nat → List Subst → List Subst
  | 0, ss => ss
  | n + 1, ss => if ss.all fun s => s.binds xs then ss else g.rounds rho isRec r xs n (g.assignAll rho isRec r ss)

/-- Assignments of the variables `xs` that find every instance of the rule's body. -/
def Guess.findRule (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (xs : List String) : Option (List Subst) :=
  let ss := g.rounds rho isRec r xs r.parts.length (matchLits g.table (pick r.body (orderOf r.body [])) [[]])
  if ss.all fun s => s.binds xs then some ss else none

/-- The ways to make these aggregates hold, for these values of the rule's variables. -/
def Guess.aggs (g : Guess) (rho : Nat) (isRec : Agg → Bool) (globals : List String) (s : Subst) :
    List Agg → Option (List (List ALit))
  | [] => some [[]]
  | a :: as => do
    let els ← g.elements rho globals s a.elements
    let rest ← g.aggs rho isRec globals s as
    let guards := guardVals s.fn a.guards
    let here ← if a.fold = .all then
        if a.guards.isEmpty && isSmaller isRec a then some [(implied els).map (.pos, ·)] else none
      else if isSmaller isRec a then smallerWays a.fold els guards
      else some ((aggWays (g.sure rho) a.sign a.fold els guards).map (tag false))
    some (here.flatMap fun x => rest.map (x ++ ·))

/-- It has an aggregate that is read in the answer, where it may be as it should only because of the rule's head. -/
def Rule.isOpen (isRec : Agg → Bool) (r : Rule) : Bool := r.parts.any fun a => isRec a && a.sign ≠ .pos

/-- This never holds. A rule with it derives nothing, but its head still has to be among the atoms that may be true. -/
def never : List ALit := [(.neg, ⟨.count, [], 0⟩)]

theorem not_allMet_never {S I : Model} : ¬ AllMet S I never := by
  intro h
  exact h (.neg, ⟨.count, [], 0⟩) (by simp [never]) ⟨0, ⟨[], by simp, by simp [FAgg.counts], rfl⟩, by simp⟩

def Guess.ways (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (s : Subst) : Option (List (List ALit)) :=
  (g.aggs rho isRec r.globals s r.parts).map fun ways => if r.isOpen isRec then never :: ways else ways

/-! ### Rules -/

/-- The instances of a choice, for these values of its variables. -/
def Guess.choice (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (lower : Option Term) (es : List Element) (upper : Option Term)
    (s : Subst) : Option AFGround :=
  let bodies := g.bodies rho s r.body
  let los := boundVals s.fn lower
  let his := boundVals s.fn upper
  if bodies.isEmpty || los.isEmpty || his.isEmpty then some ⟨[], [], []⟩
  else do
    let ways ← g.ways rho isRec r s
    let elements ← g.elements rho r.globals s es
    some ⟨ways.flatMap fun xs => bodies.flatMap fun b => elements.map fun (a, c) => (⟨a, true, b ++ c⟩, xs), [],
      ways.flatMap fun xs => bodies.flatMap fun b => los.flatMap fun lo => his.map fun hi =>
        (⟨b, lo, hi, elements⟩, xs)⟩

/-- The instances of a disjunction, for these values of its variables: a rule for each head, and a constraint for when no
head's condition holds. -/
def Guess.either (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (es : List Element) (s : Subst) : Option AFGround :=
  let bodies := g.bodies rho s r.body
  if bodies.isEmpty then some ⟨[], [], []⟩
  else do
    let ways ← g.ways rho isRec r s
    let elements ← g.elements rho r.globals s es
    some ⟨ways.flatMap fun xs => bodies.flatMap fun b => elements.map fun (a, c) =>
        (⟨a, false, b ++ c.map GLit.inAnswer⟩, (.pos, othersAgg elements a) :: xs),
      ways.flatMap fun xs => bodies.map fun b => (b, (.neg, someCond elements) :: xs), []⟩

def Guess.atom (g : Guess) (rho : Nat) (isRec : Agg → Bool) (r : Rule) (h : Term) (s : Subst) : Option AFGround :=
  let bodies := g.bodies rho s r.body
  if bodies.isEmpty then some ⟨[], [], []⟩
  else do
    let ways ← g.ways rho isRec r s
    some ⟨ways.flatMap fun xs => bodies.flatMap fun b => (h.vals s.fn).map fun a => (⟨a, false, b⟩, xs), [], []⟩

def Guess.constraint (g : Guess) (r : Rule) (s : Subst) : Option AFGround :=
  let bodies := g.bodies topRank s r.body
  if bodies.isEmpty then some ⟨[], [], []⟩
  else do
    let ways ← g.ways topRank (fun _ => false) r s
    some ⟨[], ways.flatMap fun xs => bodies.map (·, xs), []⟩

def allOf {α β} (f : α → Option β) : List α → List β → Option (List β)
  | [], done => some done.reverse
  | x :: xs, done => match f x with
    | none => none
    | some y => allOf f xs (y :: done)

def collect {α} (f : α → Option AFGround) (xs : List α) : Option AFGround :=
  (allOf f xs []).map fun all => ⟨all.flatMap (·.rules), all.flatMap (·.forbidden), all.flatMap (·.counts)⟩

/-- The conditions of the rule's aggregates are about atoms of no higher rank. -/
def aggsUpTo (g : Guess) (rho : Nat) (r : Rule) : Bool :=
  r.parts.all fun a => a.elements.all fun e => ranksUpTo g 0 rho e.cond

/-- The least rank of an atom that the rule may derive. -/
def Guess.rhoOf (g : Guess) (r : Rule) : Nat :=
  match r.head with
  | .constraint => topRank
  | .atom h => lowest g (h.preds.getD [])
  | .choice _ es _ => lowest g ((Term.predsAll (es.map (·.atom))).getD [])
  | .either es => lowest g ((Term.predsAll (es.map (·.atom))).getD [])

/-- Whether an aggregate may depend on the rule's head: some atom in its conditions doesn't have a lower rank. -/
def Guess.isRec (g : Guess) (r : Rule) (a : Agg) : Bool :=
  match r.head with
  | .constraint => false
  | _ => !a.elements.all fun e => ranksUpTo g 1 (g.rhoOf r) e.cond

def Guess.rule (g : Guess) (r : Rule) : Option AFGround :=
  let rho := g.rhoOf r
  let isRec := g.isRec r
  match r.head with
  | .constraint => do
    let ss ← g.findRule topRank (fun _ => false) r r.globals
    collect (g.constraint r) ss
  | .atom h => do
    let _ ← h.preds
    if !ranksUpTo g 0 rho r.body || !aggsUpTo g rho r then none
    else
      let ss ← g.findRule rho isRec r (h.vars ++ r.globals)
      collect (g.atom rho isRec r h) ss
  | .choice lower es upper => do
    let _ ← Term.predsAll (es.map (·.atom))
    if !ranksUpTo g 0 rho r.body || !es.all (fun e => ranksUpTo g 0 rho e.cond) || !aggsUpTo g rho r then none
    else
      let ss ← g.findRule rho isRec r r.globals
      collect (g.choice rho isRec r lower es upper) ss
  | .either es => do
    let _ ← Term.predsAll (es.map (·.atom))
    -- A head's condition has to be settled before the heads are, which all have the same rank. Clingo reads other
    -- conditions in a way of its own.
    if !ranksUpTo g 0 rho r.body || !es.all (fun e => ranksUpTo g 1 rho e.cond) || !aggsUpTo g rho r ||
        !es.all (fun e => e.atom.isSingle && ranksUpTo g 0 rho [.atom .pos e.atom]) then none
    else
      let ss ← g.findRule rho isRec r r.globals
      collect (g.either rho isRec r es) ss

/-! ## These miss nothing -/

def Guess.near (g : Guess) (S I : Model) (rho : Nat) : Prop := Near g.table.J g.K g.rank S I rho

def Guess.between (g : Guess) (I : Model) : Prop := Between g.table.J g.K I

/-- Each of the rule's aggregates holds, where only those that may depend on the rule's head are read in `S`. -/
def ReadAt (isRec : Agg → Bool) (S I : Model) : List Agg → List GAgg → Prop
  | [], [] => True
  | a :: as, x :: xs => x.holds (if isSmaller isRec a then S else I) I ∧ ReadAt isRec S I as xs
  | _, _ => False

/-- What an instance of the rule needs, with its aggregates read that way. The first one of a disjunction is about its
heads, and is always read in both. -/
def Guess.reads (g : Guess) (r : Rule) (I S : Model) (xs : List GAgg) : Prop :=
  match r.head with
  | .either _ => ∃ y ys, xs = y :: ys ∧ y.sign = .pos ∧ y.holds S I ∧ ReadAt (g.isRec r) S I r.parts ys
  | _ => ReadAt (g.isRec r) S I r.parts xs

/-- `Program.ground`, read that way. -/
def Guess.reading (g : Guess) (P : Program) : Reading := fun S I =>
  { rules := fun x => ∃ r ∈ P, ∃ xs, RuleOf [r] x xs ∧ g.reads r I S xs
    forbidden := (P.ground.read I I).forbidden
    counts := (P.ground.read I I).counts }

/-- What `Frame` asks of the instances of each rule. -/
structure Part (g : Guess) (I : Model) (r : Rule) (F : AFGround) (reads : Model → List GAgg → Prop) : Prop where
  sound : ∀ S : Model, (∀ a, S a → I a) → ∀ x, (F.read S I).rules x → g.near S I (g.rank x.head) →
    g.near I I (g.rank x.head) → ∃ xs, RuleOf [r] x xs ∧ reads S xs
  covers : ∀ S : Model, (∀ a, S a → I a) → g.between I → ∀ x xs, RuleOf [r] x xs → reads S xs →
    (F.read S I).rules x ∨ g.blocked (g.rank x.head) x.body = true
  heads : ∀ S : Model, (∀ a, S a → I a) → ∀ x xs, RuleOf [r] x xs → reads S xs →
    g.near S I (g.rank x.head) → (∃ ys, (x, ys) ∈ F.rules) ∨ g.blocked (g.rank x.head) x.body = true
  ranked : ∀ x xs, RuleOf [r] x xs → (∀ a, ⟨.pos, a⟩ ∈ x.body → g.rank a ≤ g.rank x.head) ∧
    ∀ y ∈ xs, ∀ t cond, y.elements t cond → ∀ a, ⟨.pos, a⟩ ∈ cond → g.rank a ≤ g.rank x.head
  /-- An aggregate that can't depend on the rule's head is the same in `S`. -/
  same : ∀ S : Model, (∀ a, S a → I a) → ∀ x xs, RuleOf [r] x xs → (∀ a, I a → g.rank a < g.rank x.head → S a) →
    reads S xs → ∀ y ∈ xs, y.holds S I
  rankedF : ∀ x ∈ F.rules, ∀ a, ⟨.pos, a⟩ ∈ x.1.body → g.rank a ≤ g.rank x.1.head
  forbiddenSound : g.between I → ∀ b, (F.read I I).forbidden b → ((Program.ground [r]).read I I).forbidden b
  forbiddenCovers : g.between I → ∀ b, ((Program.ground [r]).read I I).forbidden b →
    (F.read I I).forbidden b ∨ ∃ rho, g.blocked rho b = true
  countsSound : g.between I → ∀ d xs, (d, xs) ∈ F.counts → AllMet I I xs →
    ∃ c, ((Program.ground [r]).read I I).counts c ∧ c.body = d.body ∧ c.lower = d.lower ∧ c.upper = d.upper ∧
    (∀ x ∈ d.elements, c.elements x.1 x.2) ∧
    (∀ a cond, c.elements a cond → (a, cond) ∈ d.elements ∨ ∃ rho, g.blocked rho cond = true)
  countsCovers : g.between I → ∀ c, ((Program.ground [r]).read I I).counts c → (∃ rho, g.blocked rho c.body = true) ∨
    ∃ d xs, (d, xs) ∈ F.counts ∧ AllMet I I xs ∧ c.body = d.body ∧ c.lower = d.lower ∧ c.upper = d.upper ∧
      (∀ x ∈ d.elements, c.elements x.1 x.2) ∧
      (∀ a cond, c.elements a cond → (a, cond) ∈ d.elements ∨ ∃ rho, g.blocked rho cond = true)

theorem Guess.blocked_mono {g : Guess} {rho rho' : Nat} (h : rho ≤ rho') {body body' : List GLit}
    (hs : ∀ l ∈ body, l ∈ body') (hb : g.blocked rho body = true) : g.blocked rho' body' = true := by
  simp only [Guess.blocked, blocked_iff] at hb ⊢
  rcases hb with ⟨a, hm, ha⟩ | ⟨a, hm, ha, hl⟩ | ⟨a, hm, ha, hl⟩
  · exact .inl ⟨a, hs _ hm, ha⟩
  · exact .inr (.inl ⟨a, hs _ hm, ha, by omega⟩)
  · exact .inr (.inr ⟨a, hs _ hm, ha, by omega⟩)

theorem Guess.pos_of_not_blocked {g : Guess} {rho : Nat} {body : List GLit} (h : ¬ g.blocked rho body = true) :
    ∀ a, ⟨.pos, a⟩ ∈ body → a ∈ g.table.J := by
  intro a ha
  refine Classical.byContradiction fun hn => h ?_
  exact blocked_iff.2 (.inl ⟨a, ha, hn⟩)

theorem Guess.mem_bodies {g : Guess} {rho : Nat} {s : Subst} {ls : List Lit} {b : List GLit} :
    b ∈ g.bodies rho s ls ↔ b ∈ instances s.fn ls ∧ ¬ g.blocked rho b = true := by
  simp [Guess.bodies]

theorem empty_ext (σ : String → Value) : Ext [] σ := by intro x v h; simp at h

theorem agree_append {xs ys : List String} {σ τ : String → Value} :
    Agree (xs ++ ys) σ τ ↔ Agree xs σ τ ∧ Agree ys σ τ := by
  simp only [Agree, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem agree_trans {xs : List String} {σ τ υ : String → Value} (h : Agree xs σ τ) (h' : Agree xs τ υ) :
    Agree xs σ υ := fun x hx => (h x hx).trans (h' x hx)

theorem extends'_agree {xs : List String} {s s' : Subst} (h : extends' xs s s' = true) : Agree xs s.fn s'.fn := by
  simpa [extends', Agree] using h

theorem lookup_mem {s : Subst} {x : String} {v : Value} (h : s.lookup x = some v) : (x, v) ∈ s := by
  induction s with
  | nil => simp at h
  | cons p s ih =>
    simp only [List.lookup] at h
    split at h
    · next he => simp only [beq_iff_eq] at he; cases h; simp [he]
    · exact List.mem_cons_of_mem _ (ih h)

theorem Guess.elements_spec {g : Guess} {rho : Nat} {r : Rule} {s : Subst} :
    ∀ (es : List Element) {all : List (Value × List GLit)}, g.elements rho r.globals s es = some all →
      (∀ x ∈ all, ∃ e ∈ es, ElementOf r s.fn e x.1 x.2) ∧
      (∀ σ, Ext s σ → ∀ e ∈ es, ∀ a c, ElementOf r σ e a c → (a, c) ∈ all ∨ g.blocked rho c = true)
  | [], all, h => by
    simp only [Guess.elements, Option.some.injEq] at h
    subst h
    simp
  | e :: es, all, h => by
    simp only [Guess.elements, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ss, hss, h⟩ := h
    split at h
    · cases h
    · next hc =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, not_or, Classical.not_not, List.all_eq_true,
        List.contains_iff_mem] at hc
      obtain ⟨hext, hin⟩ := hc
      have ih := Guess.elements_spec es hrest
      constructor
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · simp only [List.mem_flatMap, List.mem_map] at hx
          obtain ⟨s', hs', c, hc, a, ha, rfl⟩ := hx
          exact ⟨e, List.mem_cons_self, s'.fn, extends'_agree (hext s' hs'), ha, (Guess.mem_bodies.1 hc).1⟩
        · obtain ⟨e', he', h⟩ := ih.1 x hx
          exact ⟨e', List.mem_cons_of_mem _ he', h⟩
      · intro σ he e' he' a c hel
        rcases List.mem_cons.1 he' with rfl | he'
        · obtain ⟨τ, hag, ha, hc⟩ := hel
          by_cases hb : g.blocked rho c = true
          · exact .inr hb
          · left
            have hτ : Ext s τ := fun x v hx => by rw [← hag x (hin _ (lookup_mem hx))]; exact he x v hx
            obtain ⟨s', hs', hag', _⟩ := Guess.find_spec hss hτ hc (Guess.pos_of_not_blocked hb)
            have h2 := agree_append.1 hag'
            refine List.mem_append_left _ ?_
            simp only [List.mem_flatMap, List.mem_map]
            refine ⟨s', hs', c, Guess.mem_bodies.2 ⟨?_, hb⟩, a, ?_, rfl⟩
            · rw [← instances_congr _ h2.2]; exact hc
            · rw [← Term.vals_congr _ h2.1]; exact ha
        · rcases ih.2 σ he e' he' a c hel with h | h
          · exact .inl (List.mem_append_right _ h)
          · exact .inr h

theorem ElementOf.congr {r : Rule} {σ σ' : String → Value} (h : Agree r.globals σ σ') {e : Element} {a : Value}
    {c : List GLit} (he : ElementOf r σ e a c) : ElementOf r σ' e a c := by
  obtain ⟨τ, h1, h2, h3⟩ := he
  exact ⟨τ, agree_trans h.symm h1, h2, h3⟩

/-- Only the variables of the element itself matter. -/
theorem ElementOf.congr_shared {r : Rule} {σ σ' : String → Value} {e : Element}
    (h : ∀ x ∈ e.atom.vars ++ varsOf e.cond, x ∈ r.globals → σ x = σ' x) {a : Value} {c : List GLit}
    (he : ElementOf r σ e a c) : ElementOf r σ' e a c := by
  obtain ⟨τ, h1, h2, h3⟩ := he
  let υ : String → Value := fun x => if x ∈ e.atom.vars ++ varsOf e.cond then τ x else σ' x
  have ag : Agree (e.atom.vars ++ varsOf e.cond) τ υ := fun x hx => by
    simp only [υ]
    split
    · rfl
    · contradiction
  have ag := agree_append.1 ag
  refine ⟨υ, fun x hx => ?_, by rw [← Term.vals_congr _ ag.1]; exact h2, by rw [← instances_congr _ ag.2]; exact h3⟩
  simp only [υ]
  split
  · next hv => rw [← h x hv hx, h1 x hx]
  · rfl

theorem guardVals_congr {σ τ : String → Value} : ∀ (gs : List (Rel × Term)), Agree (guardVars gs) σ τ →
    guardVals σ gs = guardVals τ gs
  | [], _ => rfl
  | (rel, t) :: gs, h => by
    have h : Agree (t.vars ++ guardVars gs) σ τ := by simpa [guardVars] using h
    have h := agree_append.1 h
    simp only [guardVals, Term.vals_congr t h.1, guardVals_congr gs h.2]

theorem AggsOf.congr {r : Rule} {σ σ' : String → Value} (h : Agree r.globals σ σ') : ∀ {as : List Agg} {xs : List GAgg},
    (∀ a ∈ as, a ∈ r.parts) → AggsOf r σ as xs → AggsOf r σ' as xs
  | [], [], _, _ => trivial
  | [], _ :: _, _, hx => hx.elim
  | _ :: _, [], _, hx => hx.elim
  | a :: as, x :: xs, hm, ⟨⟨h1, h2, h3, h4⟩, h5⟩ => by
    refine ⟨⟨h1, h2, ?_, ?_⟩, AggsOf.congr h (fun b hb => hm b (List.mem_cons_of_mem _ hb)) h5⟩
    · rw [← guardVals_congr]
      · exact h3
      · refine h.mono fun x hx => ?_
        have : x ∈ r.aggs.flatMap fun a => guardVars a.guards := by
          rcases List.mem_append.1 (hm a List.mem_cons_self) with ha | ha
          · exact List.mem_flatMap.2 ⟨a, ha, hx⟩
          · obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
            cases hx
        simp only [Rule.globals]
        split <;> simp [this]
    · rw [h4]
      funext t cond
      exact propext ⟨fun ⟨e, he, hel⟩ => ⟨e, he, hel.congr h⟩, fun ⟨e, he, hel⟩ => ⟨e, he, hel.congr h.symm⟩⟩

theorem body_globals (r : Rule) : ∀ x ∈ varsOf r.body, x ∈ r.globals := by
  intro x hx
  simp only [Rule.globals]
  split <;> simp [hx]

theorem AggsOf.mem {r : Rule} {σ : String → Value} : ∀ {as : List Agg} {xs : List GAgg}, AggsOf r σ as xs →
    ∀ x ∈ xs, ∃ a ∈ as, AggOf r σ a x
  | [], [], _, _, hx => by cases hx
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | a :: as, y :: xs, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨b, hb, h⟩ := AggsOf.mem h.2 x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem AggsOf.mem' {r : Rule} {σ : String → Value} : ∀ {as : List Agg} {xs : List GAgg}, AggsOf r σ as xs →
    ∀ a ∈ as, ∃ x ∈ xs, AggOf r σ a x
  | [], [], _, _, hx => by cases hx
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | b :: as, y :: xs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, h.1⟩
    · obtain ⟨x, hx, h⟩ := AggsOf.mem' h.2 a ha
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem ReadAt.whole {isRec : Agg → Bool} {S I : Model} : ∀ {as : List Agg} {xs : List GAgg}, ReadAt isRec S I as xs →
    ReadAt isRec I I as xs
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨by rw [ite_self]; exact GAgg.holds_whole h, hs.whole⟩

theorem ReadAt.of_holds {isRec : Agg → Bool} {S I : Model} : ∀ {r : Rule} {σ : String → Value} {as : List Agg}
    {xs : List GAgg}, AggsOf r σ as xs → (∀ x ∈ xs, x.holds S I) → ReadAt isRec S I as xs
  | _, _, [], [], _, _ => trivial
  | _, _, [], _ :: _, h, _ => h.elim
  | _, _, _ :: _, [], h, _ => h.elim
  | _, _, a :: _, x :: _, h, hh => by
    refine ⟨?_, ReadAt.of_holds h.2 fun y hy => hh y (List.mem_cons_of_mem _ hy)⟩
    have := hh x List.mem_cons_self
    split
    · exact this
    · exact GAgg.holds_whole this

theorem ReadAt.holds {isRec : Agg → Bool} {I : Model} : ∀ {as : List Agg} {xs : List GAgg}, ReadAt isRec I I as xs →
    ∀ x ∈ xs, x.holds I I
  | [], [], _, _, hx => by cases hx
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | _ :: _, _ :: _, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h.1
      rwa [ite_self] at this
    · exact h.2.holds x hx

theorem ReadAt.mem {isRec : Agg → Bool} {S I : Model} {r : Rule} {σ : String → Value} : ∀ {as : List Agg}
    {xs : List GAgg}, AggsOf r σ as xs → ReadAt isRec S I as xs →
      ∀ a ∈ as, ∃ x ∈ xs, AggOf r σ a x ∧ x.holds (if isSmaller isRec a then S else I) I
  | [], [], _, _, _, ha => by cases ha
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | b :: as, y :: xs, h, hh, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, h.1, hh.1⟩
    · obtain ⟨x, hx, h⟩ := ReadAt.mem h.2 hh.2 a ha
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- No element that is left out counts. -/
def Guess.Shown (g : Guess) (S I : Model) (rho : Nat) (a : Agg) : Prop :=
  ∀ e ∈ a.elements, ∀ τ c, c ∈ instances τ e.cond → g.blocked rho c = true → ¬ HoldsAt S I c

/-- `S` and `I` are as `K` and `J` say, as far as the rule's aggregates can tell. This leaves out those that are read in the
answer and may depend on the rule's head, since that may not be known to be in `J` yet. -/
structure Sees (g : Guess) (S I : Model) (rho : Nat) (r : Rule) (isRec : Agg → Bool) : Prop where
  sure : ∀ c, g.sure rho c = true → HoldsAt I I c
  shown : ∀ a ∈ r.parts, (a.sign = .pos ∨ isRec a = false) → g.Shown (if isSmaller isRec a then S else I) I rho a

/-- They are so for all of the rule's aggregates. -/
structure SeesAll (g : Guess) (S I : Model) (rho : Nat) (r : Rule) (isRec : Agg → Bool) : Prop where
  sub : ∀ a, S a → I a
  sure : ∀ c, g.sure rho c = true → HoldsAt I I c
  whole : ∀ a ∈ r.parts, g.Shown I I rho a
  smaller : ∀ a ∈ r.parts, isSmaller isRec a = true → g.Shown S I rho a

theorem SeesAll.sees {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : SeesAll g S I rho r isRec) : Sees g S I rho r isRec := by
  refine ⟨h.sure, fun a ha _ => ?_⟩
  split
  · next hs => exact h.smaller a ha hs
  · exact h.whole a ha

theorem Guess.near_sure {g : Guess} {S I : Model} {rho : Nat} (h : g.near S I rho) (c : List GLit)
    (hc : g.sure rho c = true) : HoldsAt I I c := by
  intro l hl
  simp only [Guess.sure, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hc := hc l hl
  obtain ⟨_ | _ | _, a⟩ := l
  · exact h.low a (by simpa using hc.2) hc.1
  · intro ha
    have := h.high a ha hc.1
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Std.HashSet.contains_iff_mem] at hc
    exact hc.2 this
  · exact h.low a (by simpa using hc.2) hc.1

theorem Sees.sureFor {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool} (h : Sees g S I rho r isRec)
    (a : Agg) (c : List GLit) (hc : g.sureFor rho isRec a c = true) : HoldsAt (if isSmaller isRec a then S else I) I c := by
  simp only [Guess.sureFor] at hc
  split at hc
  · exact holdsAt_of_isEmpty c hc
  · next hs => rw [ite_eq_right hs]; exact h.sure c hc

/-- The conditions' atoms have no higher rank, so what is known up to that rank shows them. -/
theorem Guess.near_shown {g : Guess} {S I : Model} {rho : Nat} (h : g.near S I rho) {a : Agg}
    (ha : (a.elements.all fun e => ranksUpTo g 0 rho e.cond) = true) : g.Shown S I rho a := by
  intro e he τ c hc hbl hh
  rcases blocked_iff.1 hbl with ⟨p, hp, hj⟩ | ⟨p, hp, hk, hl⟩ | ⟨p, hp, hj, hl⟩
  · exact hj (h.same p (hh _ hp) (ranksUpTo_spec _ (List.all_eq_true.1 ha e he) hc p hp))
  · exact hh _ hp (h.low p hk hl)
  · exact hj (h.high p (hh _ hp) hl)

theorem Guess.near_shown_below {g : Guess} {S I : Model} {rho : Nat} (h : g.near S I rho) {a : Agg}
    (ha : (a.elements.all fun e => ranksUpTo g 1 rho e.cond) = true) : g.Shown I I rho a := by
  intro e he τ c hc hbl hh
  rcases blocked_iff.1 hbl with ⟨p, hp, hj⟩ | ⟨p, hp, hk, hl⟩ | ⟨p, hp, hj, hl⟩
  · exact hj (h.high p (hh _ hp) (ranksUpTo_spec _ (List.all_eq_true.1 ha e he) hc p hp))
  · exact hh _ hp (h.low p hk hl)
  · exact hj (h.high p (hh _ hp) hl)

theorem Guess.between_shown {g : Guess} {I : Model} (h : g.between I) (rho : Nat) (a : Agg) : g.Shown I I rho a :=
  fun _ _ _ _ _ hbl hh => not_holds_of_blocked h.low h.high hbl (holdsAt_same.1 hh)

theorem SeesAll.of_between {g : Guess} {I : Model} (h : g.between I) (rho : Nat) (r : Rule) (isRec : Agg → Bool) :
    SeesAll g I I rho r isRec :=
  ⟨fun _ h => h, Guess.near_sure (h.near g.rank (fun _ h => h) rho), fun _ _ => g.between_shown h rho _,
    fun _ _ _ => g.between_shown h rho _⟩

/-- For a rule that has a head. -/
theorem Guess.isRec_false {g : Guess} {r : Rule} (hr : r.head ≠ .constraint) {a : Agg} (h : g.isRec r a = false) :
    (a.elements.all fun e => ranksUpTo g 1 (g.rhoOf r) e.cond) = true := by
  cases e : r.head with
  | constraint => exact absurd e hr
  | _ => simpa only [Guess.isRec, e, Bool.not_eq_false'] using h

theorem Sees.of_near {g : Guess} {S I : Model} {r : Rule} (hr : r.head ≠ .constraint) (h : g.near S I (g.rhoOf r))
    (ha : aggsUpTo g (g.rhoOf r) r = true) : Sees g S I (g.rhoOf r) r (g.isRec r) := by
  refine ⟨Guess.near_sure h, fun a hm hs => ?_⟩
  split
  · exact Guess.near_shown h (List.all_eq_true.1 ha a hm)
  · next hn =>
    refine Guess.near_shown_below h (g.isRec_false hr ?_)
    simp only [isSmaller, Bool.and_eq_true, decide_eq_true_eq, not_and] at hn
    rcases hs with hs | hs
    · exact Bool.eq_false_iff.2 fun h => hn (by simp [h]) hs
    · exact hs

theorem SeesAll.of_near {g : Guess} {S I : Model} {r : Rule} (hS : ∀ a, S a → I a) (h : g.near S I (g.rhoOf r))
    (h' : g.near I I (g.rhoOf r)) (ha : aggsUpTo g (g.rhoOf r) r = true) : SeesAll g S I (g.rhoOf r) r (g.isRec r) :=
  ⟨hS, Guess.near_sure h, fun a hm => Guess.near_shown h' (List.all_eq_true.1 ha a hm),
    fun a hm _ => Guess.near_shown h (List.all_eq_true.1 ha a hm)⟩

/-- The elements that this finds count as all do. -/
theorem Guess.Shown.elements {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {a : Agg} (h : g.Shown S I rho a)
    {s : Subst} {els : List (Value × List GLit)} (he : g.elements rho r.globals s a.elements = some els)
    {σ : String → Value} (hs : Ext s σ)
    (hv : ∀ e ∈ a.elements, ∀ x ∈ e.atom.vars ++ varsOf e.cond, x ∈ r.globals → s.fn x = σ x) (t : Value) :
    (∃ cond, (∃ e ∈ a.elements, ElementOf r σ e t cond) ∧ HoldsAt S I cond) ↔
      ∃ cond, (t, cond) ∈ els ∧ HoldsAt S I cond := by
  have spec := Guess.elements_spec _ he
  constructor
  · rintro ⟨cond, ⟨e, hm, hel⟩, hh⟩
    rcases spec.2 σ hs e hm t cond hel with hx | hx
    · exact ⟨cond, hx, hh⟩
    · obtain ⟨τ, _, _, hc⟩ := hel
      exact absurd hh (h e hm τ cond hc hx)
  · rintro ⟨cond, hx, hh⟩
    obtain ⟨e, hm, hel⟩ := spec.1 _ hx
    exact ⟨cond, ⟨e, hm, hel.congr_shared (hv e hm)⟩, hh⟩

theorem ext_fn (s : Subst) : Ext s s.fn := fun x v hx => by simp [Subst.fn, hx]

/-- One of the rule's aggregates. -/
theorem Guess.aggs_cons {g : Guess} {rho : Nat} {isRec : Agg → Bool} {globals : List String} {s : Subst} {a : Agg}
    {as : List Agg} {all : List (List ALit)} (h : g.aggs rho isRec globals s (a :: as) = some all) :
    ∃ els rest here, g.elements rho globals s a.elements = some els ∧ g.aggs rho isRec globals s as = some rest ∧
      (if a.fold = .all then
          if a.guards.isEmpty && isSmaller isRec a then some [(implied els).map (.pos, ·)] else none
        else if isSmaller isRec a then smallerWays a.fold els (guardVals s.fn a.guards)
        else some ((aggWays (g.sure rho) a.sign a.fold els (guardVals s.fn a.guards)).map (tag false))) = some here ∧
      all = here.flatMap fun x => rest.map (x ++ ·) := by
  simp only [Guess.aggs, Option.bind_eq_bind] at h
  obtain ⟨els, hels, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨els, rest, ?_⟩
  split at h
  · next ha =>
    rw [ite_eq_left ha]
    split at h
    · next hs => exact ⟨_, hels, hrest, by rw [ite_eq_left hs], by simpa using h.symm⟩
    · cases h
  next ha =>
  rw [ite_eq_right ha]
  split at h
  · next hs =>
    obtain ⟨here, hhere, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨here, hels, hrest, by rw [ite_eq_left hs]; exact hhere, by simpa using h.symm⟩
  · next hs => exact ⟨_, hels, hrest, by rw [ite_eq_right hs], by simpa using h.symm⟩

theorem Guess.aggs_spec {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : SeesAll g S I rho r isRec) {s : Subst} : ∀ (as : List Agg), (∀ a ∈ as, a ∈ r.parts) →
      ∀ {all : List (List ALit)}, g.aggs rho isRec r.globals s as = some all →
      ((∃ ys ∈ all, AllMet S I ys) ↔ ∃ xs, AggsOf r s.fn as xs ∧ ReadAt isRec S I as xs)
  | [], _, all, ha => by
    simp only [Guess.aggs, Option.some.injEq] at ha
    subst ha
    exact ⟨fun _ => ⟨[], trivial, trivial⟩, fun _ => ⟨[], by simp, by simp [AllMet]⟩⟩
  | a :: as, hm, all, ha => by
    obtain ⟨els, rest, here, hels, hrest, hhere, rfl⟩ := Guess.aggs_cons ha
    have ih := Guess.aggs_spec h as (fun b hb => hm b (List.mem_cons_of_mem _ hb)) hrest
    have hin := hm a List.mem_cons_self
    have one : (∃ ys ∈ here, AllMet S I ys) ↔ ∃ gs ∈ guardVals s.fn a.guards,
        (GAgg.mk a.sign a.fold (fun t cond => ∃ e ∈ a.elements, ElementOf r s.fn e t cond) gs).holds
          (if isSmaller isRec a then S else I) I := by
      have whole := (h.whole a hin).elements hels (ext_fn s) fun _ _ _ _ _ => rfl
      split at hhere
      · next ha =>
        split at hhere
        case isFalse => cases hhere
        next hs =>
        cases hhere
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
        have hsign := isSmaller_pos hs.2
        have small := (h.smaller a hin hs.2).elements hels (ext_fn s) fun _ _ _ _ _ => rfl
        rw [ite_eq_left hs.2, hsign, ‹a.fold = .all›, hs.1]
        simp only [guardVals, List.mem_singleton, exists_eq_left, AllMet, List.forall_mem_map, ALit.holds, GAgg.holds,
          all_met small, all_met whole, forall_and]
      split at hhere
      · next hs =>
        have hsign : a.sign = .pos := by
          simp only [isSmaller, Bool.and_eq_true, decide_eq_true_eq] at hs
          exact hs.2
        rw [ite_eq_left hs, hsign]
        exact smallerWays_spec ‹_› hhere h.sub ((h.smaller a hin hs).elements hels (ext_fn s) fun _ _ _ _ _ => rfl) whole
      · next hs =>
        cases hhere
        rw [ite_eq_right hs]
        have := aggWays_spec h.sure ‹_› (sign := a.sign) (fold := a.fold) (guards := guardVals s.fn a.guards) whole
        simp only [List.mem_map]
        have flat : (∃ ys, (∃ zs ∈ aggWays (g.sure rho) a.sign a.fold els (guardVals s.fn a.guards), tag false zs = ys) ∧
            AllMet S I ys) ↔ ∃ ys ∈ aggWays (g.sure rho) a.sign a.fold els (guardVals s.fn a.guards), MetAt I I ys :=
          ⟨fun ⟨_, ⟨zs, hz, e⟩, o⟩ => ⟨zs, hz, allMet_tag.1 (e ▸ o)⟩, fun ⟨zs, hz, o⟩ => ⟨_, ⟨zs, hz, rfl⟩, allMet_tag.2 o⟩⟩
        rw [flat, this]
        exact exists_congr fun gs => and_congr_right fun _ => by simp only [GAgg.holds_iff_meets, iff_self_and]; exact fun h _ => h
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, o⟩
      obtain ⟨gs, hg, hh⟩ := one.1 ⟨x, hx, fun z hz => o z (List.mem_append_left _ hz)⟩
      obtain ⟨xs, hxs, hhs⟩ := ih.1 ⟨y, hy, fun z hz => o z (List.mem_append_right _ hz)⟩
      exact ⟨_ :: xs, ⟨⟨rfl, rfl, hg, rfl⟩, hxs⟩, hh, hhs⟩
    · rintro ⟨xs, hxs, hh⟩
      cases xs with
      | nil => exact hxs.elim
      | cons x xs =>
        obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hxs
        obtain ⟨sign, fold, elements, guards⟩ := x
        simp only at h1 h2 h3 h4
        subst h1 h2 h4
        obtain ⟨x, hx, ox⟩ := one.2 ⟨_, h3, hh.1⟩
        obtain ⟨y, hy, oy⟩ := ih.2 ⟨xs, h5, hh.2⟩
        exact ⟨_, ⟨x, hx, y, hy, rfl⟩, fun z hz => (List.mem_append.1 hz).elim (ox z) (oy z)⟩

/-- Unless an aggregate can't be told yet, there is a way to make them hold if they do, though it may not hold. -/
theorem Guess.aggs_some {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : Sees g S I rho r isRec) (ho : r.isOpen isRec = false) {s : Subst} : ∀ (as : List Agg), (∀ a ∈ as, a ∈ r.parts) →
      ∀ {all : List (List ALit)}, g.aggs rho isRec r.globals s as = some all →
      (∃ xs, AggsOf r s.fn as xs ∧ ReadAt isRec S I as xs) → ∃ ys, ys ∈ all
  | [], _, all, ha, _ => by
    simp only [Guess.aggs, Option.some.injEq] at ha
    subst ha
    exact ⟨[], by simp⟩
  | a :: as, hm, all, ha, ⟨xs, hxs, hh⟩ => by
    obtain ⟨els, rest, here, hels, hrest, hhere, rfl⟩ := Guess.aggs_cons ha
    have hin := hm a List.mem_cons_self
    cases xs with
    | nil => exact hxs.elim
    | cons x xs =>
      obtain ⟨y, hy⟩ := Guess.aggs_some h ho as (fun b hb => hm b (List.mem_cons_of_mem _ hb)) hrest ⟨xs, hxs.2, hh.2⟩
      obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hxs
      obtain ⟨sign, fold, elements, guards⟩ := x
      simp only at h1 h2 h3 h4
      subst h1 h2 h4
      have hx := hh.1
      have hs : a.sign = .pos ∨ isRec a = false := by
        simp only [Rule.isOpen, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and, Classical.not_not] at ho
        by_cases hr : isRec a = true
        · exact .inl (ho a hin hr)
        · exact .inr (by simpa using hr)
      have shown := (h.shown a hin hs).elements hels (ext_fn s) fun _ _ _ _ _ => rfl
      have here' : ∃ x, x ∈ here := by
        split at hhere
        · split at hhere
          · cases hhere
            exact ⟨_, List.mem_singleton.2 rfl⟩
          · cases hhere
        split at hhere
        · next hs =>
          rw [ite_eq_left hs] at hx shown
          have hsign : a.sign = .pos := by
            simp only [isSmaller, Bool.and_eq_true, decide_eq_true_eq] at hs
            exact hs.2
          rw [hsign] at hx
          exact smallerWays_some ‹_› hhere shown ⟨_, h3, (GAgg.holds_iff_meets.1 hx).2 rfl⟩
        · next hs =>
          cases hhere
          rw [ite_eq_right hs] at hx shown
          obtain ⟨ys, hy, _⟩ := (aggWays_spec h.sure ‹_› shown).2 ⟨_, h3, (GAgg.holds_iff_meets.1 hx).1⟩
          exact ⟨_, List.mem_map_of_mem hy⟩
      obtain ⟨x, hx⟩ := here'
      exact ⟨x ++ y, List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hy⟩⟩

theorem Guess.ways_spec {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : SeesAll g S I rho r isRec) {s : Subst} {all : List (List ALit)} (ha : g.ways rho isRec r s = some all) :
    (∃ ys ∈ all, AllMet S I ys) ↔ ∃ xs, AggsOf r s.fn r.parts xs ∧ ReadAt isRec S I r.parts xs := by
  simp only [Guess.ways, Option.map_eq_some_iff] at ha
  obtain ⟨ways, hw, rfl⟩ := ha
  rw [← Guess.aggs_spec h r.parts (fun _ h => h) hw]
  split
  · simp only [List.mem_cons, exists_eq_or_imp, not_allMet_never, false_or]
  · exact Iff.rfl

theorem Guess.ways_some {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : Sees g S I rho r isRec) {s : Subst} {all : List (List ALit)} (ha : g.ways rho isRec r s = some all)
    (hx : ∃ xs, AggsOf r s.fn r.parts xs ∧ ReadAt isRec S I r.parts xs) : ∃ ys, ys ∈ all := by
  simp only [Guess.ways, Option.map_eq_some_iff] at ha
  obtain ⟨ways, hw, rfl⟩ := ha
  split
  · exact ⟨_, List.mem_cons_self⟩
  · next ho => exact Guess.aggs_some h (by simpa using ho) r.parts (fun _ h => h) hw hx

theorem mem_guardVals {σ : String → Value} : ∀ {gs : List (Rel × Term)} {vs : List (Rel × Value)}, vs ∈ guardVals σ gs →
    ∀ g ∈ gs, ∃ v ∈ g.2.vals σ, (g.1, v) ∈ vs
  | [], _, _, _, hg => by cases hg
  | (rel, t) :: gs, vs, h, g, hg => by
    simp only [guardVals, List.mem_flatMap, List.mem_map] at h
    obtain ⟨v, hv, ws, hw, rfl⟩ := h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨v, hv, List.mem_cons_self⟩
    · obtain ⟨w, h1, h2⟩ := mem_guardVals hw g hg
      exact ⟨w, h1, List.mem_cons_of_mem _ h2⟩

theorem Guess.assign_complete {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : Sees g S I rho r isRec) {a : Agg} (ha : a ∈ r.parts) {σ : String → Value} {x : GAgg} (hx : AggOf r σ a x)
    (hh : x.holds (if isSmaller isRec a then S else I) I) {s : Subst} (hs : Ext s σ) :
    ∃ s' ∈ g.assign rho isRec r.globals a s, Ext s' σ := by
  have here : ∃ s' ∈ [s], Ext s' σ := ⟨s, List.mem_singleton.2 rfl, hs⟩
  simp only [Guess.assign]
  split
  case h_2 => exact here
  next hsign hfind =>
  split
  · exact here
  next hb =>
  split
  · exact here
  next els hels =>
  split
  · exact here
  next vs hvs =>
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hm := List.mem_of_find?_eq_some hfind
  have hq := List.find?_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨v, hv, hvm⟩ := mem_guardVals h3 _ hm
  simp only [GAgg.holds, h1, hsign] at hh
  obtain ⟨n, hn, hg⟩ := hh.1
  have hg := hg _ hvm
  simp only [hq.1, Rel.holds, decide_eq_true_eq] at hg
  subst hg
  have shared := hs.agree hb
  have same : (fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt (if isSmaller isRec a then S else I) I) =
      FAgg.counts ⟨a.fold, els, 0⟩ (if isSmaller isRec a then S else I) I := by
    funext t
    simp only [h4]
    refine propext ((h.shown a ha (.inl hsign)).elements hels hs (fun e he y hy hyg => (shared y ?_).symm) t)
    simp only [sharedVars, List.mem_flatMap, List.mem_filter, List.contains_iff_mem]
    exact ⟨e, he, hy, hyg⟩
  rw [same, h2] at hn
  obtain ⟨s', hs', he'⟩ := matchTerm_complete _ _ s hv hs
  exact ⟨s', List.mem_flatMap.2 ⟨n, valuesOf_spec (h.sureFor a) hn hvs, hs'⟩, he'⟩

theorem Guess.findRule_spec {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool}
    (h : Sees g S I rho r isRec) {xs : List String} {ss : List Subst} (hf : g.findRule rho isRec r xs = some ss) {σ : String → Value} {body : List GLit}
    (hb : body ∈ instances σ r.body) (hJ : ∀ a, ⟨.pos, a⟩ ∈ body → a ∈ g.table.J) {as : List GAgg}
    (ha : AggsOf r σ r.parts as) (hh : ReadAt isRec S I r.parts as) : ∃ s ∈ ss, Agree xs σ s.fn ∧ Ext s σ := by
  have lits : ∀ order ss, (∃ s ∈ ss, Ext s σ) → ∃ s ∈ matchLits g.table (pick r.body order) ss, Ext s σ :=
    fun order ss hs => matchLits_complete _ _ _ (fun l hl => fits_of_instance r.body body hb hJ l (pick_mem l hl)) hs
  have fold : ∀ (bs : List Agg), (∀ b ∈ bs, b ∈ r.parts) → ∀ ss : List Subst, (∃ s ∈ ss, Ext s σ) →
      ∃ s ∈ bs.foldl (fun ss a => ss.flatMap (g.assign rho isRec r.globals a)) ss, Ext s σ := by
    intro bs
    induction bs with
    | nil => exact fun _ _ hs => hs
    | cons b bs ih =>
      rintro hm ss ⟨s, hs, he⟩
      obtain ⟨x, _, hax, hh⟩ := hh.mem ha b (hm b List.mem_cons_self)
      obtain ⟨s', hs', he'⟩ := Guess.assign_complete h (hm b List.mem_cons_self) hax hh he
      exact ih (fun c hc => hm c (List.mem_cons_of_mem _ hc)) _ ⟨s', List.mem_flatMap.2 ⟨s, hs, hs'⟩, he'⟩
  have rounds : ∀ n ss, (∃ s ∈ ss, Ext s σ) → ∃ s ∈ g.rounds rho isRec r xs n ss, Ext s σ := by
    intro n
    induction n with
    | zero => exact fun _ hs => hs
    | succ n ih =>
      intro ss hs
      simp only [Guess.rounds]
      split
      · exact hs
      · exact ih _ (lits _ _ (fold _ (fun _ hb => hb) _ hs))
  simp only [Guess.findRule] at hf
  split at hf
  · next hall =>
    cases hf
    simp only [List.all_eq_true] at hall
    obtain ⟨s, hs, he⟩ := rounds r.parts.length _ (lits (orderOf r.body []) [[]] ⟨[], by simp, empty_ext σ⟩)
    exact ⟨s, hs, he.agree (hall s hs), he⟩
  · cases hf

theorem allOf_spec {α β} {f : α → Option β} : ∀ {xs : List α} {done ys : List β}, allOf f xs done = some ys →
    (∀ y ∈ done, y ∈ ys) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ ∀ y ∈ ys, y ∈ done ∨ ∃ x ∈ xs, f x = some y
  | [], done, ys, h => by
    simp only [allOf, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, done, ys, h => by
    simp only [allOf] at h
    split at h
    · cases h
    next y hy =>
    obtain ⟨h1, h2, h3⟩ := allOf_spec h
    refine ⟨fun z hz => h1 z (List.mem_cons_of_mem _ hz), ?_, fun z hz => ?_⟩
    · exact List.forall_mem_cons.2 ⟨⟨y, h1 y List.mem_cons_self, hy⟩, h2⟩
    · rcases h3 z hz with hz | ⟨x', hx', e⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact .inr ⟨x, List.mem_cons_self, hy⟩
        · exact .inl hz
      · exact .inr ⟨x', List.mem_cons_of_mem _ hx', e⟩

theorem collect_spec {α} {f : α → Option AFGround} {xs : List α} {F : AFGround} (h : collect f xs = some F) :
    (∀ x ∈ xs, ∃ G, f x = some G ∧ (∀ r ∈ G.rules, r ∈ F.rules) ∧ (∀ b ∈ G.forbidden, b ∈ F.forbidden) ∧
      ∀ c ∈ G.counts, c ∈ F.counts) ∧
    (∀ r ∈ F.rules, ∃ x ∈ xs, ∃ G, f x = some G ∧ r ∈ G.rules) ∧
    (∀ b ∈ F.forbidden, ∃ x ∈ xs, ∃ G, f x = some G ∧ b ∈ G.forbidden) ∧
    (∀ c ∈ F.counts, ∃ x ∈ xs, ∃ G, f x = some G ∧ c ∈ G.counts) := by
  simp only [collect, Option.map_eq_some_iff] at h
  obtain ⟨all, hall, rfl⟩ := h
  obtain ⟨_, h2, h3⟩ := allOf_spec hall
  have back : ∀ G ∈ all, ∃ x ∈ xs, f x = some G := fun G hG => (h3 G hG).resolve_left (by simp)
  refine ⟨fun x hx => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨G, hG, e⟩ := h2 x hx
    exact ⟨G, e, fun _ h => List.mem_flatMap.2 ⟨G, hG, h⟩, fun _ h => List.mem_flatMap.2 ⟨G, hG, h⟩,
      fun _ h => List.mem_flatMap.2 ⟨G, hG, h⟩⟩
  all_goals
    obtain ⟨G, hG, h⟩ := List.mem_flatMap.1 hr
    obtain ⟨x, hx, e⟩ := back G hG
    exact ⟨x, hx, G, e, h⟩

theorem mem_predsAll {σ : String → Value} : ∀ (es : List Element) {ps : List Pred},
    Term.predsAll (es.map (·.atom)) = some ps → ∀ e ∈ es, ∀ a ∈ e.atom.vals σ, predOf a ∈ ps
  | [], _, _, _, he, _, _ => by simp at he
  | e :: es, ps, h, e', he, a, ha => by
    simp only [List.map_cons, Term.predsAll] at h
    split at h
    · next p1 p2 h1 h2 =>
      cases h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_append_left _ (Term.preds_spec _ h1 ha)
      · exact List.mem_append_right _ (mem_predsAll es h2 e' he a ha)
    · cases h

theorem lowest_spec {g : Guess} {ps : List Pred} {a : Value} (h : predOf a ∈ ps) : lowest g ps ≤ g.rank a :=
  (lowest_le ps topRank).2 _ h

/-- An instance of the body whose aggregates hold leads to one of the assignments. -/
theorem Guess.reach {g : Guess} {S I : Model} {rho : Nat} {r : Rule} {isRec : Agg → Bool} (h : Sees g S I rho r isRec)
    {vs : List String} {ss : List Subst} (hf : g.findRule rho isRec r (vs ++ r.globals) = some ss) {σ : String → Value}
    {body : List GLit} (hb : body ∈ instances σ r.body) (hk : ¬ g.blocked rho body = true) {as : List GAgg}
    (ha : AggsOf r σ r.parts as) (hh : ReadAt isRec S I r.parts as) :
    ∃ s ∈ ss, Ext s σ ∧ Agree vs σ s.fn ∧ Agree r.globals σ s.fn ∧ body ∈ g.bodies rho s r.body ∧
      ∃ xs, AggsOf r s.fn r.parts xs ∧ ReadAt isRec S I r.parts xs := by
  obtain ⟨s, hs, hag, he⟩ := Guess.findRule_spec h hf hb (Guess.pos_of_not_blocked hk) ha hh
  have hag := agree_append.1 hag
  refine ⟨s, hs, he, hag.1, hag.2, Guess.mem_bodies.2 ⟨?_, hk⟩, as, ha.congr hag.2 fun _ h => h, hh⟩
  rw [← instances_congr _ (hag.2.mono (body_globals r))]
  exact hb

theorem Guess.constraint_spec {g : Guess} {r : Rule} {s : Subst} {G : AFGround} (h : g.constraint r s = some G) :
    G.rules = [] ∧ G.counts = [] ∧
    (∀ x ∈ G.forbidden, x.1 ∈ g.bodies topRank s r.body ∧
      ∃ ways, g.ways topRank (fun _ => false) r s = some ways ∧ x.2 ∈ ways) ∧
    (∀ b ∈ g.bodies topRank s r.body, ∃ ways, g.ways topRank (fun _ => false) r s = some ways ∧
      ∀ ys ∈ ways, (b, ys) ∈ G.forbidden) := by
  simp only [Guess.constraint] at h
  split at h
  · next he =>
    cases h
    simp only [List.isEmpty_iff] at he
    simp [he]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ways, hw, rfl⟩ := h
    refine ⟨rfl, rfl, fun x hx => ?_, fun b hb => ⟨ways, hw, fun ys hy => ?_⟩⟩
    · simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨ys, hy, b, hb, rfl⟩ := hx
      exact ⟨hb, ways, hw, hy⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨ys, hy, b, hb, rfl⟩

theorem Guess.atom_spec {g : Guess} {rho : Nat} {isRec : Agg → Bool} {r : Rule} {t : Term} {s : Subst} {G : AFGround}
    (h : g.atom rho isRec r t s = some G) :
    G.forbidden = [] ∧ G.counts = [] ∧
    (∀ x ∈ G.rules, ∃ b ∈ g.bodies rho s r.body, ∃ a ∈ t.vals s.fn, x.1 = ⟨a, false, b⟩ ∧
      ∃ ways, g.ways rho isRec r s = some ways ∧ x.2 ∈ ways) ∧
    (∀ b ∈ g.bodies rho s r.body, ∃ ways, g.ways rho isRec r s = some ways ∧
      ∀ ys ∈ ways, ∀ a ∈ t.vals s.fn, (⟨a, false, b⟩, ys) ∈ G.rules) := by
  simp only [Guess.atom] at h
  split at h
  · next he =>
    cases h
    simp only [List.isEmpty_iff] at he
    simp [he]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ways, hw, rfl⟩ := h
    refine ⟨rfl, rfl, fun x hx => ?_, fun b hb => ⟨ways, hw, fun ys hy a ha => ?_⟩⟩
    · simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨ys, hy, b, hb, a, ha, rfl⟩ := hx
      exact ⟨b, hb, a, ha, rfl, ways, hw, hy⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨ys, hy, b, hb, a, ha, rfl⟩

theorem Guess.choice_spec {g : Guess} {rho : Nat} {isRec : Agg → Bool} {r : Rule} {lower upper : Option Term} {es : List Element}
    {s : Subst} {G : AFGround} (h : g.choice rho isRec r lower es upper s = some G) :
    G.forbidden = [] ∧
    (∀ x ∈ G.rules, ∃ b ∈ g.bodies rho s r.body, ∃ lo ∈ boundVals s.fn lower, ∃ hi ∈ boundVals s.fn upper,
      (∃ els, g.elements rho r.globals s es = some els ∧ ∃ y ∈ els, x.1 = ⟨y.1, true, b ++ y.2⟩) ∧
      ∃ ways, g.ways rho isRec r s = some ways ∧ x.2 ∈ ways) ∧
    (∀ x ∈ G.counts, ∃ b ∈ g.bodies rho s r.body, ∃ lo ∈ boundVals s.fn lower, ∃ hi ∈ boundVals s.fn upper,
      (∃ els, g.elements rho r.globals s es = some els ∧ x.1 = ⟨b, lo, hi, els⟩) ∧
      ∃ ways, g.ways rho isRec r s = some ways ∧ x.2 ∈ ways) ∧
    (∀ b ∈ g.bodies rho s r.body, ∀ lo ∈ boundVals s.fn lower, ∀ hi ∈ boundVals s.fn upper,
      ∃ els, g.elements rho r.globals s es = some els ∧ ∃ ways, g.ways rho isRec r s = some ways ∧
        ∀ ys ∈ ways, (∀ y ∈ els, (⟨y.1, true, b ++ y.2⟩, ys) ∈ G.rules) ∧ (⟨b, lo, hi, els⟩, ys) ∈ G.counts) := by
  simp only [Guess.choice] at h
  split at h
  · next he =>
    cases h
    refine ⟨rfl, by simp, by simp, ?_⟩
    intro b hb lo hlo hi hhi
    simp only [Bool.or_eq_true, List.isEmpty_iff] at he
    rcases he with (he | he) | he
    · rw [he] at hb; cases hb
    · rw [he] at hlo; cases hlo
    · rw [he] at hhi; cases hhi
  · next hne =>
    simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hne
    obtain ⟨⟨_, hlo⟩, hhi⟩ := hne
    obtain ⟨lo, hlo⟩ := List.exists_mem_of_ne_nil _ hlo
    obtain ⟨hi, hhi⟩ := List.exists_mem_of_ne_nil _ hhi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ways, hw, els, hels, rfl⟩ := h
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨ys, hy, b, hb, y, hy', rfl⟩ := hx
      exact ⟨b, hb, lo, hlo, hi, hhi, ⟨els, hels, y, hy', rfl⟩, ways, hw, hy⟩
    · intro x hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨ys, hy, b, hb, lo, hlo, hi, hhi, rfl⟩ := hx
      exact ⟨b, hb, lo, hlo, hi, hhi, ⟨els, hels, rfl⟩, ways, hw, hy⟩
    · intro b hb lo hlo hi hhi
      refine ⟨els, hels, ways, hw, fun ys hy => ⟨fun y hy' => ?_, ?_⟩⟩
      · simp only [List.mem_flatMap, List.mem_map]
        exact ⟨ys, hy, b, hb, y, hy', rfl⟩
      · simp only [List.mem_flatMap, List.mem_map]
        exact ⟨ys, hy, b, hb, lo, hlo, hi, hhi, rfl⟩

/-- An aggregate's conditions are about atoms of no higher rank. -/
theorem aggsUpTo_spec {g : Guess} {rho : Nat} {r : Rule} (h : aggsUpTo g rho r = true) {σ : String → Value}
    {xs : List GAgg} (hx : AggsOf r σ r.parts xs) :
    ∀ y ∈ xs, ∀ t cond, y.elements t cond → ∀ a, ⟨.pos, a⟩ ∈ cond → g.rank a ≤ rho := by
  intro y hy t cond he a ha
  simp only [aggsUpTo, List.all_eq_true] at h
  obtain ⟨b, hb, _, _, _, e⟩ := hx.mem y hy
  rw [e] at he
  obtain ⟨e, hm, τ, _, _, hc⟩ := he
  exact ranksUpTo_spec _ (h b hb e hm) hc a ha

/-- `S` is as good as `I` for an aggregate whose conditions are about atoms of a lower rank. -/
theorem ReadAt.low {g : Guess} {isRec : Agg → Bool} {rho : Nat} {S I : Model} {r : Rule} {σ : String → Value}
    (hS : ∀ a, S a → I a) (low : ∀ a, I a → g.rank a < rho → S a) : ∀ {as : List Agg} {xs : List GAgg},
    (∀ a ∈ as, isRec a = false → (a.elements.all fun e => ranksUpTo g 1 rho e.cond) = true) →
    AggsOf r σ as xs → ReadAt isRec S I as xs → ∀ x ∈ xs, x.holds S I
  | [], [], _, _, _, _, hx => by cases hx
  | [], _ :: _, _, h, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _ => h.elim
  | a :: as, y :: xs, hb, h, hh, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · have hh := hh.1
      split at hh
      · exact hh
      next hs =>
      obtain ⟨⟨h1, _, _, h4⟩, _⟩ := h
      cases hsign : a.sign with
      | pos =>
        have hr : isRec a = false := by
          simp only [isSmaller, hsign, decide_true, Bool.and_true, Bool.not_eq_true, Bool.or_eq_false_iff] at hs
          exact hs.1
        have below := List.all_eq_true.1 (hb a List.mem_cons_self hr)
        simp only [GAgg.holds, h1, hsign] at hh ⊢
        refine ⟨(GAgg.met_congr fun t cond hc p hp => ?_).2 hh.2, hh.2⟩
        rw [h4] at hc
        obtain ⟨e, he, τ, _, _, hc⟩ := hc
        exact ⟨hS p, fun hi => low p hi (ranksUpTo_spec _ (below e he) hc p hp)⟩
      | neg => simpa only [GAgg.holds, h1, hsign] using hh
      | nneg => simpa only [GAgg.holds, h1, hsign] using hh
    · exact ReadAt.low hS low (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) h.2 hh.2 x hx

theorem Guess.reads_of_ne {g : Guess} {r : Rule} (I : Model) (h : ∀ es, r.head ≠ .either es) :
    g.reads r I = fun S xs => ReadAt (g.isRec r) S I r.parts xs := by
  funext S xs
  unfold Guess.reads
  split
  · next es he => exact absurd he (h es)
  · rfl

theorem Guess.reads_whole {g : Guess} {r : Rule} {S I : Model} {xs : List GAgg} (h : g.reads r I S xs) :
    g.reads r I I xs := by
  unfold Guess.reads at h ⊢
  split at h
  · obtain ⟨y, ys, e, hs, hy, h⟩ := h
    exact ⟨y, ys, e, hs, GAgg.holds_whole hy, h.whole⟩
  · exact h.whole

theorem Guess.reads_of_holds {g : Guess} {r : Rule} {S I : Model} {x : GRule} {xs : List GAgg} (hx : RuleOf [r] x xs)
    (h : ∀ y ∈ xs, y.holds S I) : g.reads r I S xs := by
  unfold Guess.reads
  rcases hx with ⟨hm, hh, _, _, hx⟩ | ⟨hm, hh, _, _, _, _, hx, _⟩ | ⟨hm, hh, _, hx, _⟩ <;>
    simp only [List.mem_singleton] at hm <;> subst hm <;> simp only [hh]
  · exact .of_holds hx h
  · exact .of_holds hx h
  · exact ⟨_, _, rfl, rfl, h _ List.mem_cons_self, .of_holds hx fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem Guess.either_spec {g : Guess} {rho : Nat} {isRec : Agg → Bool} {r : Rule} {es : List Element} {s : Subst}
    {G : AFGround} (h : g.either rho isRec r es s = some G) :
    G.counts = [] ∧
    (∀ x ∈ G.rules, ∃ b ∈ g.bodies rho s r.body, ∃ els, g.elements rho r.globals s es = some els ∧
      ∃ ways, g.ways rho isRec r s = some ways ∧ ∃ y ∈ els, ∃ ys ∈ ways,
        x = (⟨y.1, false, b ++ y.2.map GLit.inAnswer⟩, (.pos, othersAgg els y.1) :: ys)) ∧
    (∀ x ∈ G.forbidden, ∃ b ∈ g.bodies rho s r.body, ∃ els, g.elements rho r.globals s es = some els ∧
      ∃ ways, g.ways rho isRec r s = some ways ∧ ∃ ys ∈ ways, x = (b, (.neg, someCond els) :: ys)) ∧
    (∀ b ∈ g.bodies rho s r.body, ∃ els, g.elements rho r.globals s es = some els ∧
      ∃ ways, g.ways rho isRec r s = some ways ∧ ∀ ys ∈ ways,
        (∀ y ∈ els, (⟨y.1, false, b ++ y.2.map GLit.inAnswer⟩, (.pos, othersAgg els y.1) :: ys) ∈ G.rules) ∧
        (b, (.neg, someCond els) :: ys) ∈ G.forbidden) := by
  simp only [Guess.either] at h
  split at h
  · next he =>
    cases h
    simp only [List.isEmpty_iff] at he
    simp [he]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ways, hw, els, hels, rfl⟩ := h
    refine ⟨rfl, fun x hx => ?_, fun x hx => ?_, fun b hb => ⟨els, hels, ways, hw, fun ys hy => ⟨fun y hy' => ?_, ?_⟩⟩⟩
    · simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨ys, hy, b, hb, y, hy', rfl⟩ := hx
      exact ⟨b, hb, els, hels, ways, hw, y, hy', ys, hy, rfl⟩
    · simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨ys, hy, b, hb, rfl⟩ := hx
      exact ⟨b, hb, els, hels, ways, hw, ys, hy, rfl⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨ys, hy, b, hb, y, hy', rfl⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨ys, hy, b, hb, rfl⟩

theorem Guess.rule_part {g : Guess} {r : Rule} {F : AFGround} (h : g.rule r = some F) (I : Model) :
    Part g I r F (g.reads r I) := by
  simp only [Guess.rule] at h
  split at h
  case h_1 hr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ss, hss, h⟩ := h
    obtain ⟨all, rulesFrom, forbiddenFrom, countsFrom⟩ := collect_spec h
    have noRule : ∀ x xs, ¬ RuleOf [r] x xs := by
      rintro _ _ (⟨hm, hh, _⟩ | ⟨hm, hh, _⟩ | ⟨hm, hh, _⟩) <;> simp only [List.mem_singleton] at hm <;> subst hm <;>
        rw [hr] at hh <;> cases hh
    have noCount : ∀ x xs, ¬ CountOf [r] x xs := by
      rintro _ _ ⟨hm, hh, _⟩
      simp only [List.mem_singleton] at hm; subst hm; rw [hr] at hh; cases hh
    have noRuleF : ∀ x, x ∉ F.rules := by
      intro x hx
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom x hx
      rw [(Guess.constraint_spec hG).1] at hx
      cases hx
    rw [Guess.reads_of_ne I (by rw [hr]; intro _ h; cases h)]
    refine ⟨fun _ _ x ⟨_, hx, _⟩ => absurd hx (noRuleF _), fun _ _ _ x xs hx => absurd hx (noRule _ _),
      fun _ _ x xs hx => absurd hx (noRule _ _), fun x xs hx => absurd hx (noRule _ _),
      fun _ _ x xs hx => absurd hx (noRule _ _), fun x hx => absurd hx (noRuleF _), ?_, ?_, ?_,
      fun _ x ⟨_, hx, _⟩ => absurd hx (noCount _ _)⟩
    · rintro bt b ⟨ys, hb, hy⟩
      obtain ⟨s, _, G, hG, hb⟩ := forbiddenFrom _ hb
      obtain ⟨hb, ways, hw, hm⟩ := (Guess.constraint_spec hG).2.2.1 _ hb
      obtain ⟨xs, hx, hh⟩ := (Guess.ways_spec (.of_between bt _ r _) hw).1 ⟨ys, hm, hy⟩
      exact ⟨xs, .constraint (by simp) hr (Guess.mem_bodies.1 hb).1 hx, hh.holds⟩
    · rintro bt b ⟨xs, hf, hh⟩
      obtain ⟨σ, hb, hx⟩ : ∃ σ, b ∈ instances σ r.body ∧ AggsOf r σ r.parts xs := by
        rcases hf with ⟨hm, _, hb, hx⟩ | ⟨hm, he, _⟩ <;> simp only [List.mem_singleton] at hm <;> subst hm
        · exact ⟨_, hb, hx⟩
        · rw [hr] at he; cases he
      by_cases hk : g.blocked topRank b = true
      · exact .inr ⟨_, hk⟩
      · left
        have sees := SeesAll.of_between bt topRank r fun _ => false
        obtain ⟨s, hs, _, _, _, hb, hw⟩ := Guess.reach (vs := []) sees.sees hss hb hk hx (.of_holds hx hh)
        obtain ⟨G, hG, _, sub, _⟩ := all s hs
        obtain ⟨ways, hways, hin⟩ := (Guess.constraint_spec hG).2.2.2 b hb
        obtain ⟨ys, hy, o⟩ := (Guess.ways_spec sees hways).2 hw
        exact ⟨ys, sub _ (hin ys hy), o⟩
    · intro _ d xs hd
      obtain ⟨s, _, G, hG, hd⟩ := countsFrom _ hd
      rw [(Guess.constraint_spec hG).2.1] at hd
      cases hd
  case h_2 t hr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, hps, h⟩ := h
    split at h
    · cases h
    next hrank =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ss, hss, h⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, not_or, Classical.not_not] at hrank
    obtain ⟨hrank, haggs⟩ := hrank
    obtain ⟨all, rulesFrom, forbiddenFrom, countsFrom⟩ := collect_spec h
    have hne : r.head ≠ .constraint := by rw [hr]; exact Head.noConfusion
    have noForbidden : ∀ x xs, ¬ ForbiddenBy [r] x xs := by
      rintro _ _ (⟨hm, hh, _⟩ | ⟨hm, hh, _⟩) <;> simp only [List.mem_singleton] at hm <;> subst hm <;>
        rw [hr] at hh <;> cases hh
    have noCount : ∀ x xs, ¬ CountOf [r] x xs := by
      rintro _ _ ⟨hm, hh, _⟩
      simp only [List.mem_singleton] at hm; subst hm; rw [hr] at hh; cases hh
    have inv : ∀ x xs, RuleOf [r] x xs → ∃ σ a body, x = ⟨a, false, body⟩ ∧ a ∈ t.vals σ ∧ body ∈ instances σ r.body ∧
        AggsOf r σ r.parts xs := by
      rintro _ _ (⟨hm, hh, ha, hb, hx⟩ | ⟨hm, hh, _⟩ | ⟨hm, hh, _⟩) <;> simp only [List.mem_singleton] at hm <;> subst hm <;>
        rw [hr] at hh <;> cases hh
      exact ⟨_, _, _, rfl, ha, hb, hx⟩
    have low : ∀ {σ a}, a ∈ t.vals σ → g.rhoOf r ≤ g.rank a := fun ha => by
      simp only [Guess.rhoOf, hr, hps, Option.getD_some]
      exact lowest_spec (Term.preds_spec t hps ha)
    -- An instance that isn't blocked leads to an assignment.
    have reach : ∀ {S : Model} {σ a b xs}, Sees g S I (g.rhoOf r) r (g.isRec r) → a ∈ t.vals σ → b ∈ instances σ r.body →
        ¬ g.blocked (g.rhoOf r) b = true → AggsOf r σ r.parts xs → ReadAt (g.isRec r) S I r.parts xs →
        ∃ s ways, g.ways (g.rhoOf r) (g.isRec r) r s = some ways ∧ (∀ ys ∈ ways, (⟨a, false, b⟩, ys) ∈ F.rules) ∧
          ∃ xs, AggsOf r s.fn r.parts xs ∧ ReadAt (g.isRec r) S I r.parts xs := by
      intro S σ a b xs sees ha hb hk hx hh
      obtain ⟨s, hs, _, hag, _, hb, hw⟩ := Guess.reach sees hss hb hk hx hh
      obtain ⟨G, hG, sub, _⟩ := all s hs
      obtain ⟨ways, hways, hin⟩ := (Guess.atom_spec hG).2.2.2 b hb
      exact ⟨s, ways, hways, fun ys hy => sub _ (hin ys hy a (by rw [← Term.vals_congr _ hag]; exact ha)), hw⟩
    rw [Guess.reads_of_ne I (by rw [hr]; intro _ h; cases h)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ x ⟨_, hx, _⟩ => absurd hx (noForbidden _ _), ?_,
      fun _ x ⟨_, hx, _⟩ => absurd hx (noCount _ _)⟩
    · rintro S hS x ⟨ys, hx, hy⟩ near near'
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom _ hx
      obtain ⟨b, hb, a, ha, e, ways, hw, hm⟩ := (Guess.atom_spec hG).2.2.1 _ hx
      simp only at e
      subst e
      have sees := SeesAll.of_near hS (near.mono (low ha)) (near'.mono (low ha)) haggs
      obtain ⟨xs, hx, hh⟩ := (Guess.ways_spec sees hw).1 ⟨ys, hm, hy⟩
      exact ⟨xs, .atom (by simp) hr ha (Guess.mem_bodies.1 hb).1 hx, hh⟩
    · rintro S hS bt x xs hx hh
      obtain ⟨σ, a, b, rfl, ha, hb, hx⟩ := inv x xs hx
      by_cases hk : g.blocked (g.rhoOf r) b = true
      · exact .inr (Guess.blocked_mono (low ha) (fun _ h => h) hk)
      · left
        have sees := SeesAll.of_near hS (bt.near g.rank hS _) (bt.near g.rank (fun _ h => h) _) haggs
        obtain ⟨s, ways, hways, hin, hw⟩ := reach sees.sees ha hb hk hx hh
        obtain ⟨ys, hy, o⟩ := (Guess.ways_spec sees hways).2 hw
        exact ⟨ys, hin ys hy, o⟩
    · rintro S hS x xs hx hh near
      obtain ⟨σ, a, b, rfl, ha, hb, hx⟩ := inv x xs hx
      by_cases hk : g.blocked (g.rhoOf r) b = true
      · exact .inr (Guess.blocked_mono (low ha) (fun _ h => h) hk)
      · left
        have sees := Sees.of_near hne (near.mono (low ha)) haggs
        obtain ⟨s, ways, hways, hin, hw⟩ := reach sees ha hb hk hx hh
        obtain ⟨ys, hy⟩ := Guess.ways_some sees hways hw
        exact ⟨ys, hin ys hy⟩
    · intro x xs hx
      obtain ⟨σ, a, b, rfl, ha, hb, hx⟩ := inv x xs hx
      exact ⟨fun p hp => Nat.le_trans (ranksUpTo_spec _ hrank hb p hp) (low ha),
        fun y hy t cond he p hp => Nat.le_trans (aggsUpTo_spec haggs hx y hy t cond he p hp) (low ha)⟩
    · intro S hS x xs hx hl hh
      obtain ⟨σ, a, b, rfl, ha, hb, hx⟩ := inv x xs hx
      exact hh.low hS (fun p hp hr => hl p hp (Nat.lt_of_lt_of_le hr (low ha)))
        (fun a _ h => g.isRec_false hne h) hx
    · intro x hx p hp
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom _ hx
      obtain ⟨b, hb, a, ha, e, _⟩ := (Guess.atom_spec hG).2.2.1 _ hx
      rw [e] at hp ⊢
      exact Nat.le_trans (ranksUpTo_spec _ hrank (Guess.mem_bodies.1 hb).1 p hp) (low ha)
    · rintro _ b ⟨ys, hb, _⟩
      obtain ⟨s, _, G, hG, hb⟩ := forbiddenFrom _ hb
      rw [(Guess.atom_spec hG).1] at hb
      cases hb
    · intro _ d xs hd
      obtain ⟨s, _, G, hG, hd⟩ := countsFrom _ hd
      rw [(Guess.atom_spec hG).2.1] at hd
      cases hd
  case h_3 lower es upper hr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, hps, h⟩ := h
    split at h
    · cases h
    next hrank =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ss, hss, h⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, not_or, Classical.not_not,
      List.all_eq_true] at hrank
    obtain ⟨⟨hrank, hranks⟩, haggs⟩ := hrank
    obtain ⟨all, rulesFrom, forbiddenFrom, countsFrom⟩ := collect_spec h
    have hne : r.head ≠ .constraint := by rw [hr]; exact Head.noConfusion
    have noForbidden : ∀ x xs, ¬ ForbiddenBy [r] x xs := by
      rintro _ _ (⟨hm, hh, _⟩ | ⟨hm, hh, _⟩) <;> simp only [List.mem_singleton] at hm <;> subst hm <;>
        rw [hr] at hh <;> cases hh
    have bounds : (∀ x ∈ boundVars lower, x ∈ r.globals) ∧ ∀ x ∈ boundVars upper, x ∈ r.globals := by
      simp only [Rule.globals, hr, List.mem_append]
      exact ⟨fun x h => .inl (.inr h), fun x h => .inr h⟩
    have elementRank : ∀ {σ e a c}, e ∈ es → ElementOf r σ e a c → g.rhoOf r ≤ g.rank a := by
      rintro σ e a c he ⟨τ, _, ha, _⟩
      simp only [Guess.rhoOf, hr, hps, Option.getD_some]
      exact lowest_spec (mem_predsAll es hps e he a ha)
    -- An instance of the body leads to such an assignment.
    have reach : ∀ {S : Model} {σ body lo hi xs}, Sees g S I (g.rhoOf r) r (g.isRec r) → body ∈ instances σ r.body →
        ¬ g.blocked (g.rhoOf r) body = true → lo ∈ boundVals σ lower → hi ∈ boundVals σ upper →
        AggsOf r σ r.parts xs → ReadAt (g.isRec r) S I r.parts xs →
        ∃ s, Ext s σ ∧ Agree r.globals σ s.fn ∧ ∃ els, g.elements (g.rhoOf r) r.globals s es = some els ∧
          ∃ ways, g.ways (g.rhoOf r) (g.isRec r) r s = some ways ∧
          (∀ ys ∈ ways, (∀ y ∈ els, (⟨y.1, true, body ++ y.2⟩, ys) ∈ F.rules) ∧ (⟨body, lo, hi, els⟩, ys) ∈ F.counts) ∧
          ∃ xs, AggsOf r s.fn r.parts xs ∧ ReadAt (g.isRec r) S I r.parts xs := by
      intro S σ body lo hi xs sees hb hk hlo hhi hx hh
      obtain ⟨s, hs, he, _, hag, hb, hw⟩ := Guess.reach (vs := []) sees hss hb hk hx hh
      obtain ⟨G, hG, sub1, _, sub3⟩ := all s hs
      obtain ⟨els, hels, ways, hways, hin⟩ := (Guess.choice_spec hG).2.2.2 body hb lo
        (by rw [← boundVals_congr _ (hag.mono bounds.1)]; exact hlo) hi
        (by rw [← boundVals_congr _ (hag.mono bounds.2)]; exact hhi)
      exact ⟨s, he, hag, els, hels, ways, hways,
        fun ys hy => ⟨fun y h => sub1 _ ((hin ys hy).1 y h), sub3 _ (hin ys hy).2⟩, hw⟩
    have inv : ∀ x xs, RuleOf [r] x xs → ∃ e σ lo hi a body cond, x = ⟨a, true, body ++ cond⟩ ∧ e ∈ es ∧
        lo ∈ boundVals σ lower ∧ hi ∈ boundVals σ upper ∧ body ∈ instances σ r.body ∧ AggsOf r σ r.parts xs ∧
        ElementOf r σ e a cond := by
      rintro _ _ (⟨hm, hh, _⟩ | ⟨hm, hh, he, hlo, hhi, hb, hx, hel⟩ | ⟨hm, hh, _⟩) <;> simp only [List.mem_singleton] at hm <;>
        subst hm <;> rw [hr] at hh <;> cases hh
      exact ⟨_, _, _, _, _, _, _, rfl, he, hlo, hhi, hb, hx, hel⟩
    rw [Guess.reads_of_ne I (by rw [hr]; intro _ h; cases h)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ x ⟨_, hx, _⟩ => absurd hx (noForbidden _ _), ?_, ?_⟩
    · rintro S hS x ⟨ys, hx, hy⟩ near near'
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom _ hx
      obtain ⟨b, hb, lo, hlo, hi, hhi, ⟨els, hels, y, hy', e⟩, ways, hw, hm⟩ := (Guess.choice_spec hG).2.1 _ hx
      simp only at e
      subst e
      obtain ⟨e, he, hel⟩ := (Guess.elements_spec es hels).1 y hy'
      have hle := elementRank he hel
      have sees := SeesAll.of_near hS (near.mono hle) (near'.mono hle) haggs
      obtain ⟨xs, hx, hh⟩ := (Guess.ways_spec sees hw).1 ⟨ys, hm, hy⟩
      exact ⟨xs, .choice (by simp) hr he hlo hhi (Guess.mem_bodies.1 hb).1 hx hel, hh⟩
    · rintro S hS bt x xs hx o
      obtain ⟨e, σ, lo, hi, a, body, cond, rfl, he, hlo, hhi, hb, hx, hel⟩ := inv x xs hx
      have hle := elementRank he hel
      by_cases hk : g.blocked (g.rhoOf r) body = true
      · exact .inr (Guess.blocked_mono hle (fun _ h => List.mem_append_left _ h) hk)
      · have sees := SeesAll.of_near hS (bt.near g.rank hS _) (bt.near g.rank (fun _ h => h) _) haggs
        obtain ⟨s, hs, _, els, hels, ways, hways, hin, hw⟩ := reach sees.sees hb hk hlo hhi hx o
        obtain ⟨ys, hy, o⟩ := (Guess.ways_spec sees hways).2 hw
        rcases (Guess.elements_spec es hels).2 σ hs e he a cond hel with h | h
        · exact .inl ⟨ys, (hin ys hy).1 _ h, o⟩
        · exact .inr (Guess.blocked_mono hle (fun _ h => List.mem_append_right _ h) h)
    · rintro S hS x xs hx o near
      obtain ⟨e, σ, lo, hi, a, body, cond, rfl, he, hlo, hhi, hb, hx, hel⟩ := inv x xs hx
      have hle := elementRank he hel
      by_cases hk : g.blocked (g.rhoOf r) body = true
      · exact .inr (Guess.blocked_mono hle (fun _ h => List.mem_append_left _ h) hk)
      · have sees := Sees.of_near hne (near.mono hle) haggs
        obtain ⟨s, hs, _, els, hels, ways, hways, hin, hw⟩ := reach sees hb hk hlo hhi hx o
        obtain ⟨ys, hy⟩ := Guess.ways_some sees hways hw
        rcases (Guess.elements_spec es hels).2 σ hs e he a cond hel with h | h
        · exact .inl ⟨ys, (hin ys hy).1 _ h⟩
        · exact .inr (Guess.blocked_mono hle (fun _ h => List.mem_append_right _ h) h)
    · intro x xs hx
      obtain ⟨e, σ, lo, hi, a, body, cond, rfl, he, hlo, hhi, hb, hx, hel⟩ := inv x xs hx
      have hle := elementRank he hel
      refine ⟨fun p hp => Nat.le_trans ?_ hle,
        fun y hy t cond he p hp => Nat.le_trans (aggsUpTo_spec haggs hx y hy t cond he p hp) hle⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact ranksUpTo_spec _ hrank hb p hp
      · obtain ⟨τ, _, _, hc⟩ := hel
        exact ranksUpTo_spec _ (hranks e he) hc p hp
    · intro S hS x xs hx hl hh
      obtain ⟨e, σ, lo, hi, a, body, cond, rfl, he, hlo, hhi, hb, hx, hel⟩ := inv x xs hx
      exact hh.low hS (fun p hp hr => hl p hp (Nat.lt_of_lt_of_le hr (elementRank he hel)))
        (fun a _ h => g.isRec_false hne h) hx
    · intro x hx p hp
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom _ hx
      obtain ⟨b, hb, _, _, _, _, ⟨els, hels, y, hy, e⟩, _⟩ := (Guess.choice_spec hG).2.1 _ hx
      obtain ⟨e', he, hel⟩ := (Guess.elements_spec es hels).1 y hy
      rw [e] at hp ⊢
      refine Nat.le_trans ?_ (elementRank he hel)
      rcases List.mem_append.1 hp with hp | hp
      · exact ranksUpTo_spec _ hrank (Guess.mem_bodies.1 hb).1 p hp
      · obtain ⟨τ, _, _, hc⟩ := hel
        exact ranksUpTo_spec _ (hranks e' he) hc p hp
    · rintro _ b ⟨ys, hb, _⟩
      obtain ⟨s, _, G, hG, hb⟩ := forbiddenFrom _ hb
      rw [(Guess.choice_spec hG).1] at hb
      cases hb
    · intro bt d ys hd hy
      obtain ⟨s, _, G, hG, hd⟩ := countsFrom _ hd
      obtain ⟨b, hb, lo, hlo, hi, hhi, ⟨els, hels, e⟩, ways, hw, hm⟩ := (Guess.choice_spec hG).2.2.1 _ hd
      simp only at e
      subst e
      obtain ⟨xs, hx, hh⟩ := (Guess.ways_spec (.of_between bt _ r _) hw).1 ⟨ys, hm, hy⟩
      have spec := Guess.elements_spec es hels
      refine ⟨_, ⟨xs, .choice (by simp) hr hlo hhi (Guess.mem_bodies.1 hb).1 hx, hh.holds⟩, rfl, rfl, rfl, spec.1, ?_⟩
      rintro a cond ⟨e, he, hel⟩
      rcases spec.2 s.fn (ext_fn s) e he a cond hel with h | h
      · exact .inl h
      · exact .inr ⟨_, h⟩
    · rintro bt c ⟨xs, ⟨hm, hh, hlo, hhi, hb, hx⟩, o⟩
      simp only [List.mem_singleton] at hm; subst hm; rw [hr] at hh; cases hh
      rename_i r σ lo hi body
      by_cases hk : g.blocked (g.rhoOf r) body = true
      · exact .inl ⟨_, hk⟩
      · right
        have sees := SeesAll.of_between bt (g.rhoOf r) r (g.isRec r)
        obtain ⟨s, hs, hag, els, hels, ways, hways, hin, hw⟩ := reach sees.sees hb hk hlo hhi hx (.of_holds hx o)
        obtain ⟨ys, hy, o⟩ := (Guess.ways_spec sees hways).2 hw
        have spec := Guess.elements_spec es hels
        refine ⟨_, ys, (hin ys hy).2, o, rfl, rfl, rfl, ?_, ?_⟩
        · intro x hx
          obtain ⟨e, he, hel⟩ := spec.1 x hx
          exact ⟨e, he, hel.congr hag.symm⟩
        · rintro a cond ⟨e, he, hel⟩
          rcases spec.2 σ hs e he a cond hel with h | h
          · exact .inl h
          · exact .inr ⟨_, h⟩
  case h_4 es hr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, hps, h⟩ := h
    split at h
    · cases h
    next hrank =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ss, hss, h⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, not_or, Classical.not_not,
      List.all_eq_true, Bool.and_eq_true] at hrank
    obtain ⟨⟨⟨hrank, hconds⟩, haggs⟩, hheads⟩ := hrank
    obtain ⟨all, rulesFrom, forbiddenFrom, countsFrom⟩ := collect_spec h
    have hne : r.head ≠ .constraint := by rw [hr]; exact Head.noConfusion
    have noCount : ∀ x xs, ¬ CountOf [r] x xs := by
      rintro _ _ ⟨hm, hh, _⟩
      simp only [List.mem_singleton] at hm; subst hm; rw [hr] at hh; cases hh
    have rd : ∀ S xs, g.reads r I S xs ↔
        ∃ y ys, xs = y :: ys ∧ y.sign = .pos ∧ y.holds S I ∧ ReadAt (g.isRec r) S I r.parts ys := by
      intro S xs
      simp only [Guess.reads, hr]
    have inv : ∀ x xs, RuleOf [r] x xs → ∃ σ a body cond ys, x = ⟨a, false, body ++ cond.map GLit.inAnswer⟩ ∧
        xs = othersGive (headsOf r σ es) a :: ys ∧ body ∈ instances σ r.body ∧ AggsOf r σ r.parts ys ∧
        headsOf r σ es a cond := by
      rintro _ _ (⟨hm, hh, _⟩ | ⟨hm, hh, _⟩ | ⟨hm, hh, hb, hx, hel⟩) <;> simp only [List.mem_singleton] at hm <;>
        subst hm <;> rw [hr] at hh <;> cases hh
      exact ⟨_, _, _, _, _, rfl, rfl, hb, hx, hel⟩
    -- All heads have the same rank, and their conditions have a lower one.
    have headLow : ∀ {σ a c}, headsOf r σ es a c → g.rhoOf r ≤ g.rank a := by
      rintro σ a c ⟨e, he, τ, _, ha, _⟩
      simp only [Guess.rhoOf, hr, hps, Option.getD_some]
      exact lowest_spec (mem_predsAll es hps e he a ha)
    have headHigh : ∀ {σ a c}, headsOf r σ es a c → g.rank a ≤ g.rhoOf r := by
      rintro σ a c ⟨e, he, τ, _, ha, _⟩
      refine ranksUpTo_spec [.atom .pos e.atom] (hheads e he).2 (σ := τ) (body := [⟨.pos, a⟩]) ?_ a (by simp)
      simp only [instances, Lit.instances, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, [], by simp, rfl⟩
    have condLow : ∀ {σ a c}, headsOf r σ es a c → ∀ p, ⟨.pos, p⟩ ∈ c → g.rank p < g.rhoOf r := by
      rintro σ a c ⟨e, he, τ, _, _, hc⟩ p hp
      exact ranksUpTo_spec _ (hconds e he) hc p hp
    -- A head whose condition can't hold may be left out.
    have dead : ∀ {S : Model} {σ a c}, g.near S I (g.rhoOf r) → headsOf r σ es a c →
        g.blocked (g.rhoOf r) c = true → ¬ Holds I c := by
      intro S σ a c near hel hbl hh
      rcases blocked_iff.1 hbl with ⟨p, hp, hj⟩ | ⟨p, hp, hk, hl⟩ | ⟨p, hp, hj, hl⟩
      · exact hj (near.high p (hh _ hp) (condLow hel p hp))
      · exact hh _ hp (near.low p hk hl)
      · exact hj (near.high p (hh _ hp) hl)
    have deadRule : ∀ {σ a c}, headsOf r σ es a c → g.blocked (g.rhoOf r) c = true →
        g.blocked (g.rhoOf r) (c.map GLit.inAnswer) = true := by
      intro σ a c hel hbl
      rcases blocked_iff.1 hbl with ⟨p, hp, hj⟩ | ⟨p, hp, hk, hl⟩ | ⟨p, hp, hj, hl⟩
      · exact blocked_iff.2 (.inr (.inr ⟨p, List.mem_map.2 ⟨_, hp, rfl⟩, hj, condLow hel p hp⟩))
      · exact blocked_iff.2 (.inr (.inl ⟨p, List.mem_map.2 ⟨_, hp, rfl⟩, hk, hl⟩))
      · exact blocked_iff.2 (.inr (.inr ⟨p, List.mem_map.2 ⟨_, hp, rfl⟩, hj, hl⟩))
    -- So the heads that this finds are as good as all.
    have found : ∀ {S : Model} {s : Subst} {σ els}, g.near S I (g.rhoOf r) → Ext s σ → Agree r.globals σ s.fn →
        g.elements (g.rhoOf r) r.globals s es = some els → ∀ Q : Value → Prop,
        (∃ a c, headsOf r σ es a c ∧ Holds I c ∧ Q a) ↔ ∃ e ∈ els, Holds I e.2 ∧ Q e.1 := by
      intro S s σ els near hs hag hels Q
      have spec := Guess.elements_spec es hels
      constructor
      · rintro ⟨a, c, ⟨e, he, hel⟩, hc, hq⟩
        rcases spec.2 σ hs e he a c hel with h | h
        · exact ⟨_, h, hc, hq⟩
        · exact absurd hc (dead near ⟨e, he, hel⟩ h)
      · rintro ⟨y, hy, hc, hq⟩
        obtain ⟨e, he, hel⟩ := spec.1 y hy
        exact ⟨y.1, y.2, ⟨e, he, hel.congr hag.symm⟩, hc, hq⟩
    have others : ∀ {S : Model} {s : Subst} {σ els}, g.near S I (g.rhoOf r) → Ext s σ → Agree r.globals σ s.fn →
        g.elements (g.rhoOf r) r.globals s es = some els → ∀ a,
        (othersGive (headsOf r σ es) a).holds S I ↔ ALit.holds S I (.pos, othersAgg els a) := by
      intro S s σ els near hs hag hels a
      have each : ∀ T : Model, (othersGive (headsOf r σ es) a).met T I ↔ (othersAgg els a).holds T I := by
        intro T
        rw [othersGive_met, othersAgg_holds]
        refine imp_congr_left ?_
        have := found near hs hag hels fun b => b ≠ a ∧ T b
        constructor
        · rintro ⟨b, c, h1, h2, h3, h4⟩
          obtain ⟨e, h1, h3, h2, h4⟩ := this.1 ⟨b, c, h1, h3, h2, h4⟩
          exact ⟨e, h1, h2, h3, h4⟩
        · rintro ⟨e, h1, h2, h3, h4⟩
          obtain ⟨b, c, h1, h3, h2, h4⟩ := this.2 ⟨e, h1, h3, h2, h4⟩
          exact ⟨b, c, h1, h2, h3, h4⟩
      exact and_congr (each S) (each I)
    have none : ∀ {S : Model} {s : Subst} {σ els}, g.near S I (g.rhoOf r) → Ext s σ → Agree r.globals σ s.fn →
        g.elements (g.rhoOf r) r.globals s es = some els →
        ((noHead (headsOf r σ es)).holds I I ↔ ALit.holds I I (.neg, someCond els)) := by
      intro S s σ els near hs hag hels
      rw [noHead_holds]
      refine not_congr (Iff.trans ?_ someCond_holds.symm)
      simpa using found near hs hag hels fun _ => True
    have reach : ∀ {S : Model} {σ body xs}, Sees g S I (g.rhoOf r) r (g.isRec r) → body ∈ instances σ r.body →
        ¬ g.blocked (g.rhoOf r) body = true → AggsOf r σ r.parts xs → ReadAt (g.isRec r) S I r.parts xs →
        ∃ s, Ext s σ ∧ Agree r.globals σ s.fn ∧ ∃ els, g.elements (g.rhoOf r) r.globals s es = some els ∧
          ∃ ways, g.ways (g.rhoOf r) (g.isRec r) r s = some ways ∧
          (∀ ys ∈ ways, (∀ y ∈ els, (⟨y.1, false, body ++ y.2.map GLit.inAnswer⟩, (.pos, othersAgg els y.1) :: ys) ∈ F.rules) ∧
            (body, (.neg, someCond els) :: ys) ∈ F.forbidden) ∧
          ∃ xs, AggsOf r s.fn r.parts xs ∧ ReadAt (g.isRec r) S I r.parts xs := by
      intro S σ body xs sees hb hk hx hh
      obtain ⟨s, hs, he, _, hag, hb, hw⟩ := Guess.reach (vs := []) sees hss hb hk hx hh
      obtain ⟨G, hG, sub1, sub2, _⟩ := all s hs
      obtain ⟨els, hels, ways, hways, hin⟩ := (Guess.either_spec hG).2.2.2 body hb
      exact ⟨s, he, hag, els, hels, ways, hways, fun ys hy => ⟨fun y h => sub1 _ ((hin ys hy).1 y h), sub2 _ (hin ys hy).2⟩, hw⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ x ⟨_, hx, _⟩ => absurd hx (noCount _ _)⟩
    · rintro S hS x ⟨ys, hx, hy⟩ near near'
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom _ hx
      obtain ⟨b, hb, els, hels, ways, hw, y, hy', zs, hz, e⟩ := (Guess.either_spec hG).2.1 _ hx
      cases e
      obtain ⟨e, he, hel⟩ := (Guess.elements_spec es hels).1 y hy'
      have hel : headsOf r s.fn es y.1 y.2 := ⟨e, he, hel⟩
      have near := near.mono (headLow hel)
      have hy := List.forall_mem_cons.1 hy
      obtain ⟨xs, hx, hh⟩ := (Guess.ways_spec (.of_near hS near (near'.mono (headLow hel)) haggs) hw).1 ⟨zs, hz, hy.2⟩
      exact ⟨_, .either (by simp) hr (Guess.mem_bodies.1 hb).1 hx hel, (rd _ _).2 ⟨_, _, rfl, rfl,
        (others near (ext_fn s) (fun _ _ => rfl) hels _).2 hy.1, hh⟩⟩
    · rintro S hS bt x xs hx o
      obtain ⟨σ, a, body, cond, ys, rfl, rfl, hb, hx, hel⟩ := inv x xs hx
      obtain ⟨_, _, e, _, ho, o⟩ := (rd _ _).1 o
      cases e
      by_cases hk : g.blocked (g.rhoOf r) body = true
      · exact .inr (Guess.blocked_mono (headLow hel) (fun _ h => List.mem_append_left _ h) hk)
      · have near := bt.near g.rank hS (g.rhoOf r)
        have sees := SeesAll.of_near hS near (bt.near g.rank (fun _ h => h) _) haggs
        obtain ⟨s, hs, hag, els, hels, ways, hways, hin, hw⟩ := reach sees.sees hb hk hx o
        obtain ⟨zs, hz, o⟩ := (Guess.ways_spec sees hways).2 hw
        obtain ⟨e, he, hel'⟩ := hel
        rcases (Guess.elements_spec es hels).2 σ hs e he a cond hel' with h | h
        · exact .inl ⟨_, (hin zs hz).1 _ h, List.forall_mem_cons.2 ⟨(others near hs hag hels _).1 ho, o⟩⟩
        · exact .inr (Guess.blocked_mono (headLow ⟨e, he, hel'⟩) (fun _ h => List.mem_append_right _ h)
            (deadRule ⟨e, he, hel'⟩ h))
    · rintro S hS x xs hx o near
      obtain ⟨σ, a, body, cond, ys, rfl, rfl, hb, hx, hel⟩ := inv x xs hx
      obtain ⟨_, _, e, _, ho, o⟩ := (rd _ _).1 o
      cases e
      by_cases hk : g.blocked (g.rhoOf r) body = true
      · exact .inr (Guess.blocked_mono (headLow hel) (fun _ h => List.mem_append_left _ h) hk)
      · have sees := Sees.of_near hne (near.mono (headLow hel)) haggs
        obtain ⟨s, hs, _, els, hels, ways, hways, hin, hw⟩ := reach sees hb hk hx o
        obtain ⟨zs, hz⟩ := Guess.ways_some sees hways hw
        obtain ⟨e, he, hel'⟩ := hel
        rcases (Guess.elements_spec es hels).2 σ hs e he a cond hel' with h | h
        · exact .inl ⟨_, (hin zs hz).1 _ h⟩
        · exact .inr (Guess.blocked_mono (headLow ⟨e, he, hel'⟩) (fun _ h => List.mem_append_right _ h)
            (deadRule ⟨e, he, hel'⟩ h))
    · intro x xs hx
      obtain ⟨σ, a, body, cond, ys, rfl, rfl, hb, hx, hel⟩ := inv x xs hx
      refine ⟨fun p hp => ?_, fun y hy t c hc p hp => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact Nat.le_trans (ranksUpTo_spec _ hrank hb p hp) (headLow hel)
        · obtain ⟨⟨_ | _ | _, _⟩, _, e⟩ := List.mem_map.1 hp <;> cases e
      · rcases List.mem_cons.1 hy with rfl | hy
        · rcases hc with ⟨_, rfl⟩ | ⟨_, b, c', hb', _, rfl⟩
          · cases List.mem_singleton.1 hp
            exact Nat.le_refl _
          · rcases List.mem_cons.1 hp with e | hp
            · cases e
              exact Nat.le_trans (headHigh hb') (headLow hel)
            · obtain ⟨⟨_ | _ | _, _⟩, _, e⟩ := List.mem_map.1 hp <;> cases e
        · exact Nat.le_trans (aggsUpTo_spec haggs hx y hy t c hc p hp) (headLow hel)
    · intro S hS x xs hx hl o
      obtain ⟨σ, a, body, cond, ys, rfl, rfl, hb, hx, hel⟩ := inv x xs hx
      obtain ⟨_, _, e, _, ho, o⟩ := (rd _ _).1 o
      cases e
      exact List.forall_mem_cons.2 ⟨ho, o.low hS (fun p hp h => hl p hp (Nat.lt_of_lt_of_le h (headLow hel)))
        (fun a _ h => g.isRec_false hne h) hx⟩
    · intro x hx p hp
      obtain ⟨s, _, G, hG, hx⟩ := rulesFrom _ hx
      obtain ⟨b, hb, els, hels, _, _, y, hy, _, _, rfl⟩ := (Guess.either_spec hG).2.1 _ hx
      obtain ⟨e, he, hel⟩ := (Guess.elements_spec es hels).1 y hy
      rcases List.mem_append.1 hp with hp | hp
      · exact Nat.le_trans (ranksUpTo_spec _ hrank (Guess.mem_bodies.1 hb).1 p hp) (headLow ⟨e, he, hel⟩)
      · obtain ⟨⟨_ | _ | _, _⟩, _, e⟩ := List.mem_map.1 hp <;> cases e
    · rintro bt b ⟨ys, hb, hy⟩
      obtain ⟨s, _, G, hG, hb⟩ := forbiddenFrom _ hb
      obtain ⟨b, hin, els, hels, ways, hw, zs, hz, e⟩ := (Guess.either_spec hG).2.2.1 _ hb
      cases e
      have hy := List.forall_mem_cons.1 hy
      obtain ⟨xs, hx, hh⟩ := (Guess.ways_spec (.of_between bt _ r _) hw).1 ⟨zs, hz, hy.2⟩
      exact ⟨_, .either (by simp) hr (Guess.mem_bodies.1 hin).1 hx, List.forall_mem_cons.2
        ⟨(none (bt.near g.rank (fun _ h => h) _) (ext_fn s) (fun _ _ => rfl) hels).2 hy.1, hh.holds⟩⟩
    · rintro bt b ⟨xs, hf, hh⟩
      obtain ⟨σ, ys, rfl, hb, hx⟩ : ∃ σ ys, xs = noHead (headsOf r σ es) :: ys ∧ b ∈ instances σ r.body ∧
          AggsOf r σ r.parts ys := by
        rcases hf with ⟨hm, he, _⟩ | ⟨hm, he, hb, hx⟩ <;> simp only [List.mem_singleton] at hm <;> subst hm <;>
          rw [hr] at he <;> cases he
        exact ⟨_, _, rfl, hb, hx⟩
      have hh := List.forall_mem_cons.1 hh
      by_cases hk : g.blocked (g.rhoOf r) b = true
      · exact .inr ⟨_, hk⟩
      · left
        have sees := SeesAll.of_between bt (g.rhoOf r) r (g.isRec r)
        obtain ⟨s, hs, hag, els, hels, ways, hways, hin, hw⟩ := reach sees.sees hb hk hx (.of_holds hx hh.2)
        obtain ⟨zs, hz, o⟩ := (Guess.ways_spec sees hways).2 hw
        exact ⟨_, (hin zs hz).2, List.forall_mem_cons.2
          ⟨(none (bt.near g.rank (fun _ h => h) _) hs hag hels).1 hh.1, o⟩⟩
    · intro _ d xs hd
      obtain ⟨s, _, G, hG, hd⟩ := countsFrom _ hd
      rw [(Guess.either_spec hG).1] at hd
      cases hd

/-! ## A whole program -/

theorem ruleOf_iff {P : Program} {x : GRule} {xs : List GAgg} : RuleOf P x xs ↔ ∃ r ∈ P, RuleOf [r] x xs := by
  constructor
  · rintro (⟨h, a, b, c, d⟩ | ⟨h, a, b, c, d, e, f, g⟩ | ⟨h, a, b, c, d⟩)
    · exact ⟨_, h, .atom (by simp) a b c d⟩
    · exact ⟨_, h, .choice (by simp) a b c d e f g⟩
    · exact ⟨_, h, .either (by simp) a b c d⟩
  · rintro ⟨r, hr, (⟨h, a, b, c, d⟩ | ⟨h, a, b, c, d, e, f, g⟩ | ⟨h, a, b, c, d⟩)⟩ <;>
      simp only [List.mem_singleton] at h <;> subst h
    · exact .atom hr a b c d
    · exact .choice hr a b c d e f g
    · exact .either hr a b c d

theorem forbiddenBy_iff {P : Program} {x : List GLit} {xs : List GAgg} :
    ForbiddenBy P x xs ↔ ∃ r ∈ P, ForbiddenBy [r] x xs := by
  constructor
  · rintro (⟨h, a, b, c⟩ | ⟨h, a, b, c⟩)
    · exact ⟨_, h, .constraint (by simp) a b c⟩
    · exact ⟨_, h, .either (by simp) a b c⟩
  · rintro ⟨r, hr, (⟨h, a, b, c⟩ | ⟨h, a, b, c⟩)⟩ <;> simp only [List.mem_singleton] at h <;> subst h
    · exact .constraint hr a b c
    · exact .either hr a b c

theorem countOf_iff {P : Program} {x : Count} {xs : List GAgg} : CountOf P x xs ↔ ∃ r ∈ P, CountOf [r] x xs := by
  constructor
  · rintro ⟨h, a, b, c, d, e⟩
    exact ⟨_, h, .choice (by simp) a b c d e⟩
  · rintro ⟨r, hr, ⟨h, a, b, c, d, e⟩⟩
    simp only [List.mem_singleton] at h; subst h
    exact .choice hr a b c d e

/-- The instances that matter, or `none` if the guess doesn't work. -/
def groundWith (g : Guess) (P : Program) : Option AFGround :=
  match collect g.rule P with
  | none => none
  | some F =>
    let facts := derive (F.plain.filter (settles g.table.J g.rank))
    if F.rules.all (fun r => g.table.J.contains r.1.head) && g.K.toList.all (facts.contains ·) then some F else none

theorem groundWith_parts {g : Guess} {P : Program} {F : AFGround} (h : groundWith g P = some F) :
    collect g.rule P = some F ∧ (∀ r ∈ F.rules, r.1.head ∈ g.table.J) ∧
      ∀ a ∈ g.K, a ∈ derive (F.plain.filter (settles g.table.J g.rank)) := by
  simp only [groundWith] at h
  split at h
  · cases h
  next F' hc =>
  split at h
  case isFalse => cases h
  case isTrue hd =>
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem, Std.HashSet.mem_toList] at hd
  exact ⟨hc, hd⟩

theorem groundWith_frame {g : Guess} {P : Program} {F : AFGround} (h : groundWith g P = some F) (I : Model) :
    Frame (g.reading P) F g.table.J g.K g.rank I := by
  obtain ⟨hc, hd⟩ := groundWith_parts h
  obtain ⟨all, rulesFrom, forbiddenFrom, countsFrom⟩ := collect_spec hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hd.1, hd.2, ?_, ?_, ?_, ?_⟩
  · rintro S _ x ⟨r, hr, xs, hx, hh⟩
    exact ⟨r, hr, xs, hx, Guess.reads_whole hh⟩
  · rintro S hS x ⟨ys, hx, hy⟩ near near'
    obtain ⟨r, hr, G, hG, hx⟩ := rulesFrom _ hx
    exact ⟨r, hr, (Guess.rule_part hG I).sound S hS x ⟨ys, hx, hy⟩ near near'⟩
  · rintro S hS bt x ⟨r, hr, xs, hx, hh⟩
    obtain ⟨G, hG, s, _, _⟩ := all r hr
    exact ((Guess.rule_part hG I).covers S hS bt x xs hx hh).imp_left fun ⟨ys, hx, hy⟩ => ⟨ys, s _ hx, hy⟩
  · rintro S hS x ⟨r, hr, xs, hx, hh⟩ near
    obtain ⟨G, hG, s, _, _⟩ := all r hr
    exact ((Guess.rule_part hG I).heads S hS x xs hx hh near).imp_left fun ⟨ys, hx⟩ => hd.1 _ (s _ hx)
  · rintro S x ⟨r, hr, xs, hx, _⟩
    obtain ⟨G, hG, _⟩ := all r hr
    exact ((Guess.rule_part hG I).ranked x xs hx).1
  · intro x hx
    obtain ⟨r, hr, G, hG, hx⟩ := rulesFrom _ hx
    exact (Guess.rule_part hG I).rankedF x hx
  · rintro bt x ⟨ys, hx, hy⟩
    obtain ⟨r, hr, G, hG, hx⟩ := forbiddenFrom _ hx
    obtain ⟨xs, hx, hh⟩ := (Guess.rule_part hG I).forbiddenSound bt x ⟨ys, hx, hy⟩
    exact ⟨xs, forbiddenBy_iff.2 ⟨r, hr, hx⟩, hh⟩
  · rintro bt x ⟨xs, hx, hh⟩
    obtain ⟨r, hr, hx⟩ := forbiddenBy_iff.1 hx
    obtain ⟨G, hG, _, s, _⟩ := all r hr
    exact ((Guess.rule_part hG I).forbiddenCovers bt x ⟨xs, hx, hh⟩).imp_left fun ⟨ys, hx, hy⟩ => ⟨ys, s _ hx, hy⟩
  · intro bt d ys hx hy
    obtain ⟨r, hr, G, hG, hx⟩ := countsFrom _ hx
    obtain ⟨c, ⟨xs, hc, hh⟩, h⟩ := (Guess.rule_part hG I).countsSound bt d ys hx hy
    exact ⟨c, ⟨xs, countOf_iff.2 ⟨r, hr, hc⟩, hh⟩, h⟩
  · rintro bt x ⟨xs, hx, hh⟩
    obtain ⟨r, hr, hx⟩ := countOf_iff.1 hx
    obtain ⟨G, hG, _, _, s⟩ := all r hr
    rcases (Guess.rule_part hG I).countsCovers bt x ⟨xs, hx, hh⟩ with h | ⟨d, ys, hd, h⟩
    · exact .inl h
    · exact .inr ⟨d, ys, s _ hd, h⟩

/-- An aggregate that can't depend on its own rule's head may be read in the answer alone. -/
theorem groundWith_reading {g : Guess} {P : Program} {F : AFGround} (h : groundWith g P = some F) (I : Model) :
    P.Stable I ↔ StableBy (g.reading P) I := by
  have part : ∀ r ∈ P, ∃ G, Part g I r G (g.reads r I) := fun r hr => by
    obtain ⟨G, hG, _⟩ := (collect_spec (groundWith_parts h).1).1 r hr
    exact ⟨G, Guess.rule_part hG I⟩
  refine AGround.stable_by.trans (StableBy.lower_iff (rank := g.rank) ?_ (groundWith_frame h I).whole ?_ ?_ ?_
    (fun _ => Iff.rfl) fun _ => Iff.rfl)
  · rintro S _ x ⟨xs, hx, hh⟩
    obtain ⟨r, hr, hx⟩ := ruleOf_iff.1 hx
    exact ⟨r, hr, xs, hx, Guess.reads_of_holds hx hh⟩
  · rintro S hS x low ⟨r, hr, xs, hx, hh⟩
    obtain ⟨G, pt⟩ := part r hr
    exact ⟨xs, ruleOf_iff.2 ⟨r, hr, hx⟩, pt.same S hS x xs hx low hh⟩
  · rintro S T hS hT x same ⟨xs, hx, hh⟩
    refine ⟨xs, hx, fun y hy => ?_⟩
    obtain ⟨r, hr, hx⟩ := ruleOf_iff.1 hx
    obtain ⟨G, pt⟩ := part r hr
    have e : y.met S I ↔ y.met T I := GAgg.met_congr fun t cond hc a ha => same a ((pt.ranked x xs hx).2 y hy t cond hc a ha)
    have := hh y hy
    simp only [GAgg.holds] at this ⊢
    split at this
    · exact ⟨e.1 this.1, this.2⟩
    · exact this
    · exact this
  · rintro S x ⟨xs, hx, _⟩
    obtain ⟨r, hr, hx⟩ := ruleOf_iff.1 hx
    obtain ⟨G, pt⟩ := part r hr
    exact (pt.ranked x xs hx).1

/-- Only the instances that were found matter. -/
theorem groundWith_stable {g : Guess} {P : Program} {F : AFGround} (h : groundWith g P = some F) (I : Model) :
    P.Stable I ↔ F.Stable I :=
  (groundWith_reading h I).trans (groundWith_frame h I).stable_iff

/-- The most rounds of simplifying. More only help if aggregates depend on each other in a longer chain. -/
def mostRounds : Nat := 100

/-- With all aggregates read in the smaller set, except those with one `not`. It is only used to guess ranks. -/
def AFGround.positive (F : AFGround) : AFGround :=
  { F with rules := F.rules.map fun r => (r.1, r.2.map fun x => if x.1 = .nneg then (.pos, x.2) else x) }

/-- Conditions of choices that stay open are counted by aggregates, which may leave more to settle. -/
def settleBounds (all : Bool) (F : AFGround) : AFGround :=
  let G := normalize mostRounds F
  if G.counts.any (·.1.isOpen all) then normalize mostRounds (unbind all G) else G

theorem settleBounds_stable (all : Bool) (F : AFGround) (I : Model) : F.Stable I ↔ (settleBounds all F).Stable I := by
  simp only [settleBounds]
  split
  · exact (normalize_stable _ F I).trans ((unbind_stable _ _ I).trans (normalize_stable _ _ I))
  · exact normalize_stable _ F I

/-- If nothing is allowed, then nothing else matters. -/
def giveUp (F : AFGround) : AFGround :=
  if F.forbidden.contains ([], []) then ⟨[], [([], [])], []⟩ else F

theorem giveUp_stable (F : AFGround) (I : Model) : F.Stable I ↔ (giveUp F).Stable I := by
  unfold giveUp
  split
  · next h =>
    rw [List.contains_iff_mem] at h
    exact iff_of_false (fun st => st.allowed [] ⟨[], h, allMet_nil⟩ (by simp [Holds]))
      fun st => st.allowed [] ⟨[], List.mem_singleton.2 rfl, allMet_nil⟩ (by simp [Holds])
  · exact Iff.rfl

/-- The simplest form that this finds. The ranks are a guess, too. They come as a table, so that they are worked out once. -/
def settled (all : Bool) (ranks : AFGround → Std.HashMap Value Nat) (F : AFGround) : AFGround :=
  let G := settleBounds all F
  if G.aggCount = 0 then G else
    let before := ranks G.positive
    let H := normalize mostRounds (G.raise fun a => before.getD a 0)
    if H.rules.any (·.2.any (·.1 = .pos)) then
      let after := ranks H
      H.lower fun a => after.getD a 0
    else H

theorem settled_stable (all : Bool) (ranks : AFGround → Std.HashMap Value Nat) (F : AFGround) (I : Model) :
    F.Stable I ↔ (settled all ranks F).Stable I := by
  simp only [settled]
  split
  · exact settleBounds_stable all F I
  · have step := ((settleBounds_stable all F I).trans
      (AFGround.raise_stable (fun a => (ranks (settleBounds all F).positive).getD a 0) (settleBounds all F) I)).trans
      (normalize_stable mostRounds ((settleBounds all F).raise (fun a => (ranks (settleBounds all F).positive).getD a 0)) I)
    split
    · exact step.trans (AFGround.lower_stable _ _ I)
    · exact step

/-- What `check` compares, with the bounds of `all` choices as constraints, or only where conditions are open. -/
def final (all : Bool) (ranks : AFGround → Std.HashMap Value Nat) (F : AFGround) : AFGround := giveUp (settled all ranks F)

theorem final_stable (all : Bool) (ranks : AFGround → Std.HashMap Value Nat) (F : AFGround) (I : Model) :
    F.Stable I ↔ (final all ranks F).Stable I :=
  (settled_stable all ranks F I).trans (giveUp_stable _ I)

/-- Whether both programs have the same normal form, for any guesses. One of them may have bounds as constraints for
conditions that only the other one settles. -/
def checkWith (ranks : AFGround → Std.HashMap Value Nat) (g h : Guess) (P Q : Program) : Bool :=
  match groundWith g P, groundWith h Q with
  | some F, some G => [false, true].any fun all => same (final all ranks F) (final all ranks G)
  | _, _ => false

theorem checkWith_sound {ranks : AFGround → Std.HashMap Value Nat} {g h : Guess} {P Q : Program}
    (hc : checkWith ranks g h P Q = true) (I : Model) : P.Stable I ↔ Q.Stable I := by
  simp only [checkWith] at hc
  split at hc
  · next F G hF hG =>
    obtain ⟨all, _, hc⟩ := List.any_eq_true.1 hc
    exact (groundWith_stable hF I).trans <| (final_stable all _ F I).trans <| (same_stable hc I).trans <|
      (final_stable all _ G I).symm.trans (groundWith_stable hG I).symm
  · cases hc

end Grounding
