import Grounding.Certificate

/-!
# Why a program has no answer

A constraint can only rule answers out, and so can the bounds of a choice. So if a program has no answer, then some of
these clash, given its other rules. This checks such a conflict: with these parts there is no answer, and without any one
of them there is. A part is a constraint or the bounds of a choice, for some values of its variables.

Which parts these are is found elsewhere, and isn't trusted. What is accepted is proved in `checkConflict_sound`.
-/

namespace Grounding.Conflict

/-- A rule of the program by its place, and values for some of its variables. -/
structure Part where
  place : Nat
  values : List (String × Term) := []
deriving Repr, Inhabited

/-! ## The program without what can clash -/

/-- `:- p(X), -p(X).`, which clingo adds itself. -/
def isSigns (r : Rule) : Bool :=
  match r with
  | ⟨.constraint, [.atom .pos a, .atom .pos (.neg b)], [], []⟩ => a.vars == b.vars && a.preds.isSome && a.preds == b.preds
  | _ => false

/-- The variables of its bounds are in its body too, so the rule means the same to the rest of it without them. -/
def sharesBounds (r : Rule) (lower upper : Option Term) : Bool :=
  (boundVars lower ++ boundVars upper).all ((varsOf r.body ++ r.aggs.flatMap fun a => guardVars a.guards).contains ·)

/-- Whether it is a part that can be left out. -/
def isPart (r : Rule) : Bool :=
  match r.head with
  | .constraint => !isSigns r
  | .choice lower _ upper => (lower.isSome || upper.isSome) && sharesBounds r lower upper
  | _ => false

/-- The rule without what it rules out, if something else is left. -/
def loose (r : Rule) : Option Rule :=
  if isPart r then
    match r.head with
    | .choice _ es _ => some { r with head := .choice none es none }
    | _ => none
  else some r

/-- Whether these are variables that the whole rule shares, with values that have no variables. -/
def areValues (r : Rule) (values : List (String × Term)) : Bool :=
  values.all fun (x, v) => r.globals.contains x && v.vars.isEmpty

/-- The rule, only for these values of its variables. -/
def narrow (r : Rule) (values : List (String × Term)) : Rule :=
  { r with body := r.body ++ values.map fun (x, v) => .cmp (.var x) .eq v }

/-- The rule that a part stands for. There is none if it isn't a part, or names a variable that the rule doesn't share. -/
def Part.rule (P : Program) (p : Part) : Option Rule :=
  match P[p.place]? with
  | some r => if isPart r && areValues r p.values then some (narrow r p.values) else none
  | none => none

/-- The program with only these of its parts. -/
def only (P : Program) (parts : List Part) : Program := P.filterMap loose ++ parts.filterMap (Part.rule P)

/-! ## It has all answers of the program -/

theorem mem_append_cmp {σ : String → Value} {body : List GLit} {values : List (String × Term)} : ∀ {ls : List Lit},
    body ∈ instances σ (ls ++ values.map fun (x, v) => Lit.cmp (.var x) .eq v) → body ∈ instances σ ls
  | [], h => by
    induction values generalizing body with
    | nil => exact h
    | cons v vs ih =>
      simp only [List.nil_append, List.map_cons, instances, List.mem_flatMap, List.mem_map] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      have := ih (body := y) (by simpa using hy)
      simp only [instances, List.mem_singleton] at this ⊢
      simp only [Lit.instances] at hx
      split at hx
      · simp only [List.mem_singleton] at hx; simp [hx, this]
      · cases hx
  | l :: ls, h => by
    simp only [List.cons_append, instances, List.mem_flatMap, List.mem_map] at h ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact ⟨x, hx, y, mem_append_cmp hy, rfl⟩

theorem ElementOf.of_globals {r s : Rule} (h : ∀ x, x ∈ r.globals ↔ x ∈ s.globals) {σ : String → Value} :
    ElementOf r σ = ElementOf s σ := by
  funext e a c
  have : ∀ τ, Agree r.globals σ τ ↔ Agree s.globals σ τ := fun τ =>
    ⟨fun g x hx => g x ((h x).2 hx), fun g x hx => g x ((h x).1 hx)⟩
  simp only [ElementOf, this]

theorem AggsOf.of_globals {r s : Rule} (h : ∀ x, x ∈ r.globals ↔ x ∈ s.globals) {σ : String → Value} :
    ∀ {as : List Agg} {xs : List GAgg}, AggsOf r σ as xs ↔ AggsOf s σ as xs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: as, x :: xs => by
    simp only [AggsOf, AggOf, ElementOf.of_globals h, AggsOf.of_globals h (as := as)]

theorem narrow_globals {r : Rule} {values : List (String × Term)}
    (h : areValues r values = true) (x : String) :
    x ∈ (narrow r values).globals ↔ x ∈ r.globals := by
  have new : x ∈ varsOf (values.map fun (x, v) => Lit.cmp (.var x) .eq v) → x ∈ r.globals := by
    intro hx
    simp only [varsOf, List.flatMap_map, List.mem_flatMap] at hx
    obtain ⟨⟨y, v⟩, hy, hx⟩ := hx
    have hv := List.all_eq_true.1 h _ hy
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at hv
    simp only [Lit.vars, Term.vars, hv.2, List.append_nil, List.mem_singleton] at hx
    exact hx ▸ hv.1
  have split : x ∈ (narrow r values).globals ↔
      x ∈ r.globals ∨ x ∈ varsOf (values.map fun (x, v) => Lit.cmp (.var x) .eq v) := by
    simp only [Rule.globals, narrow, varsOf, List.flatMap_append]
    split <;> simp only [List.mem_append] <;> grind
  rw [split]
  exact ⟨fun h => h.elim id new, .inl⟩

theorem loose_globals {r : Rule} {lower upper : Option Term} {es : List Element} (e : r.head = .choice lower es upper)
    (h : sharesBounds r lower upper = true) (x : String) :
    x ∈ r.globals ↔ x ∈ ({ r with head := .choice none es none } : Rule).globals := by
  have h : x ∈ boundVars lower ∨ x ∈ boundVars upper → x ∈ varsOf r.body ∨ x ∈ r.aggs.flatMap fun a => guardVars a.guards := by
    intro hx
    have := List.all_eq_true.1 h x (List.mem_append.2 hx)
    simpa using this
  simp only [List.mem_flatMap] at h
  simp only [Rule.globals, e, boundVars, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false]
  exact ⟨fun hx => hx.elim (·.elim id (h <| .inl ·)) (h <| .inr ·), fun hx => .inl (.inl hx)⟩

/-- Each instance of the first rule's body is one of the second's, and all else in them but the head is the same. -/
structure Within (s r : Rule) : Prop where
  globals : ∀ x, x ∈ s.globals ↔ x ∈ r.globals
  parts : s.parts = r.parts
  body : ∀ σ b, b ∈ instances σ s.body → b ∈ instances σ r.body

theorem Within.rfl {r : Rule} : Within r r := ⟨fun _ => Iff.rfl, Eq.refl _, fun _ _ h => h⟩

theorem Within.trans {r s t : Rule} (h : Within r s) (k : Within s t) : Within r t :=
  ⟨fun x => (h.globals x).trans (k.globals x), h.parts.trans k.parts, fun σ b hb => k.body σ b (h.body σ b hb)⟩

theorem Within.aggs {r s : Rule} (h : Within s r) {σ : String → Value} {xs : List GAgg} (hx : AggsOf s σ s.parts xs) :
    AggsOf r σ r.parts xs := h.parts ▸ (AggsOf.of_globals h.globals).1 hx

/-- What makes each answer of `P` one of `Q`: the second rules out nothing that the first doesn't, and derives as much. -/
structure Weaker (P Q : Program) : Prop where
  constraint : ∀ s ∈ Q, s.head = .constraint → ∃ r ∈ P, r.head = .constraint ∧ Within s r
  choice : ∀ s ∈ Q, ∀ l es u, s.head = .choice l es u → l = none ∧ u = none ∨ ∃ r ∈ P, r.head = .choice l es u ∧ Within s r
  other : ∀ s ∈ Q, s.head ≠ .constraint → (∀ l es u, s.head ≠ .choice l es u) → s ∈ P
  choices : ∀ r ∈ P, ∀ l es u, r.head = .choice l es u → ∃ s ∈ Q, ∃ l' u', s.head = .choice l' es u' ∧ Within r s ∧
    (l' = none ∧ u' = none ∨ l' = l ∧ u' = u)
  others : ∀ r ∈ P, r.head ≠ .constraint → (∀ l es u, r.head ≠ .choice l es u) → r ∈ Q

theorem Weaker.stable {P Q : Program} (w : Weaker P Q) {I : Model} (st : P.Stable I) : Q.Stable I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- What is free holds already, and all else was there before.
    rintro g ⟨xs, hg, hx⟩ h1 h2 h3 hf
    cases hg with
    | atom hr e ha hb hxs =>
      exact st.closed _ ⟨xs, .atom (w.other _ hr (by simp [e]) (by simp [e])) e ha hb hxs, hx⟩ h1 h2 h3 hf
    | choice => exact hf rfl
    | either hr e hb hxs hh =>
      exact st.closed _ ⟨_, .either (w.other _ hr (by simp [e]) (by simp [e])) e hb hxs hh, hx⟩ h1 h2 h3 hf
  · intro S hS cl
    refine st.least S hS fun g hg => ?_
    obtain ⟨xs, hg, hx⟩ := hg
    cases hg with
    | atom hr e ha hb hxs => exact cl _ ⟨xs, .atom (w.others _ hr (by simp [e]) (by simp [e])) e ha hb hxs, hx⟩
    | either hr e hb hxs hh => exact cl _ ⟨_, .either (w.others _ hr (by simp [e]) (by simp [e])) e hb hxs hh, hx⟩
    | @choice r lower es upper e σ lo hi a body cond _ hr eh he hlo hhi hb hxs hel =>
      obtain ⟨s, hs, l', u', e', wi, hlu⟩ := w.choices r hr _ _ _ eh
      have hel : ElementOf s σ e a cond := ElementOf.of_globals wi.globals ▸ hel
      rcases hlu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cl _ ⟨xs, .choice (lo := none) (hi := none) hs e' he (by simp [boundVals]) (by simp [boundVals])
          (wi.body _ _ hb) (wi.aggs hxs) hel, hx⟩
      · exact cl _ ⟨xs, .choice hs e' he hlo hhi (wi.body _ _ hb) (wi.aggs hxs) hel, hx⟩
  · rintro body ⟨xs, hg, hx⟩ hb
    cases hg with
    | constraint hs e hi hxs =>
      obtain ⟨r, hr, er, wi⟩ := w.constraint _ hs e
      exact st.allowed body ⟨xs, .constraint hr er (wi.body _ _ hi) (wi.aggs hxs), hx⟩ hb
    | either hs e hi hxs => exact st.allowed body ⟨_, .either (w.other _ hs (by simp [e]) (by simp [e])) e hi hxs, hx⟩ hb
  · rintro c ⟨xs, hg, hx⟩ hb
    cases hg with
    | choice hs e hlo hhi hi hxs =>
      rcases w.choice _ hs _ _ _ e with ⟨rfl, rfl⟩ | ⟨r, hr, er, wi⟩
      · simp only [boundVals, List.mem_singleton] at hlo hhi
        subst hlo hhi
        exact ⟨fun v h => (by cases h), fun v h => (by cases h)⟩
      · have := st.counted _ ⟨xs, .choice hr er hlo hhi (wi.body _ _ hi) (wi.aggs hxs), hx⟩ hb
        rw [← ElementOf.of_globals wi.globals] at this
        exact this

theorem narrow_within {r : Rule} {values : List (String × Term)}
    (h : areValues r values = true) : Within (narrow r values) r :=
  ⟨narrow_globals h, rfl, fun _ _ hb => mem_append_cmp hb⟩

/-- Where a part's rule comes from. -/
theorem Part.rule_spec {P : Program} {p : Part} {s : Rule} (h : p.rule P = some s) :
    ∃ r ∈ P, isPart r = true ∧ s.head = r.head ∧ Within s r := by
  simp only [Part.rule] at h
  split at h
  · next r hr =>
    split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      cases h
      exact ⟨r, List.mem_of_getElem? hr, hc.1, rfl, narrow_within hc.2⟩
    · cases h
  · cases h

/-- What is left of a rule without its part. -/
theorem loose_spec {r s : Rule} (h : loose r = some s) :
    s = r ∨ ∃ l es u, r.head = .choice l es u ∧ s.head = .choice none es none ∧ Within r s := by
  simp only [loose] at h
  split at h
  · next hp =>
    split at h
    · next l es u e =>
      cases h
      simp only [isPart, e, Bool.and_eq_true] at hp
      exact .inr ⟨l, es, u, e, rfl, loose_globals e hp.2, rfl, fun _ _ hb => hb⟩
    · cases h
  · exact .inl (Option.some.inj h).symm

/-- Only a constraint leaves nothing. -/
theorem loose_some {r : Rule} (h : r.head ≠ .constraint) : ∃ s, loose r = some s := by
  simp only [loose]
  split
  · next hp =>
    split
    · exact ⟨_, rfl⟩
    · next hn =>
      cases e : r.head with
      | constraint => exact (h e).elim
      | choice => exact (hn _ _ _ e).elim
      | _ => simp [isPart, e] at hp
  · exact ⟨_, rfl⟩

theorem mem_only {P : Program} {parts : List Part} {s : Rule} :
    s ∈ only P parts ↔ (∃ r ∈ P, loose r = some s) ∨ ∃ p ∈ parts, p.rule P = some s := by
  simp [only, List.mem_filterMap]

/-- A rule that only some parts keep is one without bounds, or had them in the program. -/
theorem only_weaker (P : Program) (parts : List Part) : Weaker P (only P parts) where
  constraint s hs e := by
    rcases mem_only.1 hs with ⟨r, hr, h⟩ | ⟨p, _, h⟩
    · rcases loose_spec h with rfl | ⟨_, _, _, _, e', _⟩
      · exact ⟨s, hr, e, .rfl⟩
      · rw [e] at e'; cases e'
    · obtain ⟨r, hr, _, hh, wi⟩ := Part.rule_spec h
      exact ⟨r, hr, hh ▸ e, wi⟩
  choice s hs l es u e := by
    rcases mem_only.1 hs with ⟨r, hr, h⟩ | ⟨p, _, h⟩
    · rcases loose_spec h with rfl | ⟨_, _, _, _, e', _⟩
      · exact .inr ⟨s, hr, e, .rfl⟩
      · rw [e] at e'; cases e'; exact .inl ⟨rfl, rfl⟩
    · obtain ⟨r, hr, _, hh, wi⟩ := Part.rule_spec h
      exact .inr ⟨r, hr, hh ▸ e, wi⟩
  other s hs hc hn := by
    rcases mem_only.1 hs with ⟨r, hr, h⟩ | ⟨p, _, h⟩
    · rcases loose_spec h with rfl | ⟨_, _, _, _, e', _⟩
      · exact hr
      · exact (hn _ _ _ e').elim
    · obtain ⟨r, _, hp, hh, _⟩ := Part.rule_spec h
      rw [hh] at hc hn
      cases e : r.head with
      | constraint => exact (hc e).elim
      | choice => exact (hn _ _ _ e).elim
      | _ => simp [isPart, e] at hp
  choices r hr l es u e := by
    obtain ⟨s, hs⟩ := loose_some (r := r) (by simp [e])
    refine ⟨s, mem_only.2 (.inl ⟨r, hr, hs⟩), ?_⟩
    rcases loose_spec hs with rfl | ⟨_, _, _, e1, e', wi⟩
    · exact ⟨l, u, e, .rfl, .inr ⟨rfl, rfl⟩⟩
    · rw [e] at e1; cases e1; exact ⟨none, none, e', wi, .inl ⟨rfl, rfl⟩⟩
  others r hr hc hn := by
    obtain ⟨s, hs⟩ := loose_some hc
    rcases loose_spec hs with rfl | ⟨_, _, _, e, _⟩
    · exact mem_only.2 (.inl ⟨s, hr, hs⟩)
    · exact (hn _ _ _ e).elim

/-- **Each answer of a program is one of the program with only some of its parts.** -/
theorem only_stable {P : Program} {parts : List Part} {I : Model} (st : P.Stable I) : (only P parts).Stable I :=
  (only_weaker P parts).stable st

/-- **The fewer parts, the more answers.** -/
theorem only_mono {P : Program} {ps qs : List Part} (sub : ∀ q ∈ qs, q ∈ ps) {I : Model} (st : (only P ps).Stable I) :
    (only P qs).Stable I := by
  have up : ∀ s ∈ only P qs, s ∈ only P ps := fun s hs => by
    rcases mem_only.1 hs with h | ⟨q, hq, h⟩
    · exact mem_only.2 (.inl h)
    · exact mem_only.2 (.inr ⟨q, sub q hq, h⟩)
  have w : Weaker (only P ps) (only P qs) := {
    constraint := fun s hs e => ⟨s, up s hs, e, .rfl⟩
    choice := fun s hs l es u e => .inr ⟨s, up s hs, e, .rfl⟩
    other := fun s hs _ _ => up s hs
    choices := by
      intro s hs l es u e
      rcases mem_only.1 hs with h | ⟨p, _, h⟩
      · exact ⟨s, mem_only.2 (.inl h), l, u, e, .rfl, .inr ⟨rfl, rfl⟩⟩
      · -- The choice without its bounds is there anyway.
        obtain ⟨r, hr, _, hh, wi⟩ := Part.rule_spec h
        rw [hh] at e
        obtain ⟨t, ht, l', u', e', wi', hlu⟩ := (only_weaker P qs).choices r hr l es u e
        exact ⟨t, ht, l', u', e', wi.trans wi', hlu⟩
    others := by
      intro s hs hc hn
      rcases mem_only.1 hs with h | ⟨p, _, h⟩
      · exact mem_only.2 (.inl h)
      · have hs := (only_weaker P ps).other s hs hc hn
        exact (only_weaker P qs).others s hs hc hn }
  exact w.stable st

/-! ## The checker -/

/-- What shows that a program has the answers that it is said to have: its ground version, and a certificate. -/
structure Evidence where
  ground : Task
  certificate : Cert.Certificate

/-- The program with only these parts. Costs don't matter to whether there is an answer. -/
def task (T : Task) (parts : List Part) : Task := ⟨only T.rules parts, []⟩

/-- There is no answer with these parts. -/
def checkClash (T : Task) (parts : List Part) (e : Evidence) : Except String Unit := do
  if !e.certificate.answers.isEmpty then throw "there is an answer"
  Cert.checkAnswers (task T parts) e.ground e.certificate

/-- There is an answer with these parts, and this is one. -/
def checkFits (T : Task) (parts : List Part) (e : Evidence) : Except String (List Value) := do
  match e.certificate.answers with
  | [] => throw "there is no answer"
  | A :: _ =>
    Cert.checkAnswers (task T parts) e.ground e.certificate
    return Cert.plainAtoms A

/-- **If these parts clash, then the program has no answer,** and neither has the program with only these parts. -/
theorem checkClash_sound {T : Task} {parts : List Part} {e : Evidence} (h : checkClash T parts e = .ok ()) (I : Model) :
    ¬ T.rules.Stable I ∧ ¬ (only T.rules parts).Stable I := by
  simp only [checkClash, bind, Except.bind] at h
  split at h
  · cases h
  next hn =>
  have empty : e.certificate.answers = [] := by
    cases ha : e.certificate.answers with
    | nil => rfl
    | cons => simp [ha] at hn
  have none := Cert.checkAnswers_empty h empty I
  exact ⟨fun st => none (only_stable st), none⟩

/-- **The answer that is shown is one of the program with only these parts.** -/
theorem checkFits_sound {T : Task} {parts : List Part} {e : Evidence} {A : List Value} (h : checkFits T parts e = .ok A) :
    (only T.rules parts).Stable (· ∈ A) := by
  simp only [checkFits] at h
  split at h
  · cases h
  next B Bs hB =>
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next hc =>
  cases h
  exact (Cert.checkAnswers_shown hc).answers B (by rw [hB]; exact List.mem_cons_self)

/-- An answer for each part that is left out, as long as the evidence lasts. -/
def checkEach (T : Task) (parts : List Part) : Nat → List Evidence → Except String (List (List Value))
  | _, [] => .ok []
  | n, e :: es => do
    let A ← checkFits T (parts.eraseIdx n) e
    return A :: (← checkEach T parts (n + 1) es)

theorem checkEach_sound {T : Task} {parts : List Part} : ∀ {es : List Evidence} {n : Nat} {all : List (List Value)},
    checkEach T parts n es = .ok all → all.length = es.length ∧
      ∀ i A, all[i]? = some A → (only T.rules (parts.eraseIdx (n + i))).Stable (· ∈ A)
  | [], n, all, h => by cases h; simp
  | e :: es, n, all, h => by
    simp only [checkEach, bind, Except.bind] at h
    split at h
    · cases h
    next A hA =>
    split at h
    · cases h
    next rest hr =>
    cases h
    have ih := checkEach_sound hr
    refine ⟨by simp [ih.1], fun i B hB => ?_⟩
    cases i with
    | zero => cases hB; exact checkFits_sound hA
    | succ i =>
      have := ih.2 i B (by simpa using hB)
      rwa [show n + (i + 1) = n + 1 + i by omega]

/-- Checks a smallest conflict, and gives an answer for each part that is left out. -/
def checkConflict (T : Task) (parts : List Part) (whole : Evidence) (each : List Evidence) :
    Except String (List (List Value)) := do
  checkClash T parts whole
  if each.length ≠ parts.length then throw "some part has no evidence that it is needed"
  checkEach T parts 0 each

/-- **The program has no answer, and with only these parts it has none either. Without any one of them, it has the answer
that is shown, so each selection that lacks one of them has an answer, too.** -/
theorem checkConflict_sound {T : Task} {parts : List Part} {whole : Evidence} {each : List Evidence}
    {all : List (List Value)} (h : checkConflict T parts whole each = .ok all) :
    (∀ I : Model, ¬ T.rules.Stable I) ∧ (∀ I : Model, ¬ (only T.rules parts).Stable I) ∧ all.length = parts.length ∧
      (∀ i A, all[i]? = some A → (only T.rules (parts.eraseIdx i)).Stable (· ∈ A)) ∧
      ∀ fewer : List Part, (∀ p ∈ fewer, p ∈ parts) → (∃ p ∈ parts, p ∉ fewer) → ∃ I : Model, (only T.rules fewer).Stable I := by
  simp only [checkConflict, bind, Except.bind] at h
  split at h
  · cases h
  next hw =>
  split at h
  · cases h
  next hl =>
  have e := checkEach_sound h
  have len : all.length = parts.length := by
    rw [e.1]
    refine Classical.byContradiction fun hn => ?_
    simp [hn] at hl
  have each : ∀ i A, all[i]? = some A → (only T.rules (parts.eraseIdx i)).Stable (· ∈ A) :=
    fun i A hA => by simpa using e.2 i A hA
  refine ⟨fun I => (checkClash_sound hw I).1, fun I => (checkClash_sound hw I).2, len, each, ?_⟩
  rintro fewer sub ⟨p, hp, hn⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hA := List.getElem?_eq_getElem (l := all) (i := i) (by omega)
  refine ⟨_, only_mono (fun q hq => ?_) (each i _ hA)⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (sub q hq)
  exact List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, fun e => hn (by subst e; exact hq), rfl⟩

end Grounding.Conflict
