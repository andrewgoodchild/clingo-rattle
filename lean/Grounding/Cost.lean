import Grounding.Guess

/-!
# Costs as atoms

The checker turns `:~ body. [W@P,T]` into the rule `#cost(W,P,T) :- body.`, so that all that it knows of rules applies.
This shows that the answers with these atoms are the answers of the program, each with just what it pays.
-/

namespace Grounding

/-- No program can write this name, and `isPlain` checks that it doesn't have it. -/
def costName : String := "#cost"

def costAtom (n p : Int) (ts : List Value) : Value := .fn costName (.num n :: .num p :: ts)

def Value.isCost (a : Value) : Bool := (predOf a).1 == costName

theorem isCost_costAtom (n p : Int) (ts : List Value) : (costAtom n p ts).isCost = true := by
  simp [costAtom, Value.isCost, predOf]

/-- To add 0 leaves out what isn't a number. -/
def Weak.rule (w : Weak) : Rule :=
  ⟨.atom (.fn costName (.bin .add w.weight (.val (.num 0)) :: .bin .add w.priority (.val (.num 0)) :: w.tuple)),
    w.body, w.aggs, w.conds⟩

def Task.costed (T : Task) : Program := T.rules ++ T.weak.map Weak.rule

/-! ## Atoms that aren't costs -/

def Term.isPlain (t : Term) : Bool :=
  match t.preds with
  | some ps => ps.all fun p => p.1 != costName
  | none => false

def Lit.isPlain : Lit → Bool
  | .atom _ t => t.isPlain
  | .cmp .. => true

def Agg.isPlain (a : Agg) : Bool := a.elements.all fun e => e.cond.all Lit.isPlain

def Rule.isPlain (r : Rule) : Bool :=
  r.body.all Lit.isPlain && r.parts.all Agg.isPlain && match r.head with
    | .constraint => true
    | .atom t => t.isPlain
    | .choice _ es _ | .either es => es.all fun e => e.atom.isPlain && e.cond.all Lit.isPlain

def Task.isPlain (T : Task) : Bool := T.rules.all Rule.isPlain && T.weak.all fun w => w.constraint.isPlain

abbrev PlainBody (body : List GLit) : Prop := ∀ l ∈ body, l.atom.isCost = false

abbrev PlainAggs (xs : List GAgg) : Prop := ∀ x ∈ xs, ∀ t cond, x.elements t cond → PlainBody cond

theorem Term.isPlain_spec {t : Term} (h : t.isPlain = true) {σ : String → Value} {a : Value} (ha : a ∈ t.vals σ) :
    a.isCost = false := by
  simp only [Term.isPlain] at h
  split at h
  · next ps hps =>
    simpa [Value.isCost] using List.all_eq_true.1 h _ (Term.preds_spec t hps ha)
  · cases h

theorem plain_body {σ : String → Value} : ∀ (ls : List Lit) {body : List GLit}, ls.all Lit.isPlain = true →
    body ∈ instances σ ls → PlainBody body
  | [], body, _, hb => by
    simp only [instances, List.mem_singleton] at hb
    simp [hb, PlainBody]
  | l :: ls, body, h, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [instances, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨x, hx, y, hy, rfl⟩ := hb
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · cases l with
      | atom s t =>
        simp only [Lit.instances, List.mem_map] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        simp only [List.mem_singleton] at hg
        exact hg ▸ Term.isPlain_spec h.1 hv
      | cmp _ _ _ =>
        simp only [Lit.instances] at hx
        split at hx <;> simp at hx
        subst hx
        cases hg
    · exact plain_body ls h.2 hy g hg

theorem plain_aggs {r : Rule} {σ : String → Value} : ∀ {as : List Agg} {xs : List GAgg}, as.all Agg.isPlain = true →
    AggsOf r σ as xs → PlainAggs xs
  | [], [], _, _ => by simp [PlainAggs]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | a :: as, x :: xs, hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    intro y hy t cond hc
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [h.1.2.2.2] at hc
      obtain ⟨e, he, τ, _, _, hc⟩ := hc
      exact plain_body _ (List.all_eq_true.1 hp.1 e he) hc
    · exact plain_aggs hp.2 h.2 y hy t cond hc

/-! ## Models that differ only in costs -/

abbrev Same (I J : Model) : Prop := ∀ a, a.isCost = false → (I a ↔ J a)

theorem Same.symm {I J : Model} (h : Same I J) : Same J I := fun a ha => (h a ha).symm

theorem Same.lit {S S' I I' : Model} (hS : Same S S') (hI : Same I I') {l : GLit} (hl : l.atom.isCost = false) :
    l.holdsAt S I ↔ l.holdsAt S' I' := by
  obtain ⟨_ | _ | _, a⟩ := l
  · exact hS a hl
  · exact not_congr (hI a hl)
  · exact hI a hl

theorem Same.body {I J : Model} (h : Same I J) {body : List GLit} (hb : PlainBody body) : Holds I body ↔ Holds J body := by
  refine forall_congr' fun l => imp_congr_right fun hl => ?_
  obtain ⟨_ | _ | _, a⟩ := l
  · exact h a (hb _ hl)
  · exact not_congr (h a (hb _ hl))
  · exact h a (hb _ hl)

theorem Same.met {S S' I I' : Model} (hS : Same S S') (hI : Same I I') {x : GAgg}
    (hx : ∀ t cond, x.elements t cond → PlainBody cond) : x.met S I ↔ x.met S' I' := by
  have : (fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt S I) =
      fun t => ∃ cond, x.elements t cond ∧ ∀ l ∈ cond, l.holdsAt S' I' := by
    funext t
    refine propext (exists_congr fun cond => and_congr_right fun hc => ?_)
    exact forall_congr' fun l => imp_congr_right fun hl => hS.lit hI (hx t cond hc l hl)
  simp only [GAgg.met, this]

theorem Same.aggs {S S' I I' : Model} (hS : Same S S') (hI : Same I I') {xs : List GAgg} (hx : PlainAggs xs) :
    (∀ x ∈ xs, x.holds S I) ↔ ∀ x ∈ xs, x.holds S' I' := by
  refine forall_congr' fun x => imp_congr_right fun hm => ?_
  simp only [GAgg.holds]
  split
  · exact and_congr (hS.met hI (hx x hm)) (hI.met hI (hx x hm))
  · exact not_congr (hI.met hI (hx x hm))
  · exact hI.met hI (hx x hm)

theorem Same.within {I J : Model} (h : Same I J) {c : Count}
    (hc : ∀ a cond, c.elements a cond → a.isCost = false ∧ PlainBody cond) : c.within I ↔ c.within J := by
  have : c.chosen I = c.chosen J := by
    funext a
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨ha, cond, he, hh⟩
    · exact ⟨(h a (hc a cond he).1).1 ha, cond, he, (h.body (hc a cond he).2).1 hh⟩
    · exact ⟨(h a (hc a cond he).1).2 ha, cond, he, (h.body (hc a cond he).2).2 hh⟩
  simp only [Count.within, this]

/-! ## Ground programs with costs -/

/-- `C` has the parts of `G`, which know nothing of costs, and a rule for each instance in `W` of a weak constraint. -/
structure Adds (G C : AGround) (W : Value → List GLit → List GAgg → Prop) : Prop where
  rules : ∀ r xs, C.rules r xs ↔ G.rules r xs ∨ r.free = false ∧ W r.head r.body xs
  forbidden : C.forbidden = G.forbidden
  counts : C.counts = G.counts
  plainRule : ∀ r xs, G.rules r xs → r.head.isCost = false ∧ PlainBody r.body ∧ PlainAggs xs
  plainForbidden : ∀ b xs, G.forbidden b xs → PlainBody b ∧ PlainAggs xs
  plainCount : ∀ c xs, G.counts c xs → PlainBody c.body ∧ PlainAggs xs ∧
    ∀ a cond, c.elements a cond → a.isCost = false ∧ PlainBody cond
  cost : ∀ a b xs, W a b xs → a.isCost = true ∧ PlainBody b ∧ PlainAggs xs

def Paid (W : Value → List GLit → List GAgg → Prop) (I : Model) (a : Value) : Prop :=
  ∃ b xs, W a b xs ∧ Holds I b ∧ ∀ x ∈ xs, x.holds I I

/-- `I` with what it pays. -/
def withCosts (W : Value → List GLit → List GAgg → Prop) (I : Model) : Model :=
  fun a => a.isCost = false ∧ I a ∨ Paid W I a

def noCosts (J : Model) : Model := fun a => a.isCost = false ∧ J a

theorem same_noCosts (J : Model) : Same (noCosts J) J := fun a ha => by simp [noCosts, ha]

namespace Adds
variable {G C : AGround} {W : Value → List GLit → List GAgg → Prop}

theorem same_withCosts (h : Adds G C W) (I : Model) : Same (withCosts W I) I := by
  intro a ha
  refine ⟨?_, fun hI => .inl ⟨ha, hI⟩⟩
  rintro (⟨_, hI⟩ | ⟨b, xs, hw, _⟩)
  · exact hI
  · rw [(h.cost a b xs hw).1] at ha
    cases ha

theorem paid_congr (h : Adds G C W) {I J : Model} (s : Same I J) {a : Value} : Paid W I a ↔ Paid W J a :=
  exists_congr fun b => exists_congr fun xs => and_congr_right fun hw =>
    and_congr (s.body (h.cost a b xs hw).2.1) (s.aggs s (h.cost a b xs hw).2.2)

theorem rest (h : Adds G C W) {I J : Model} (s : Same I J) :
    ((∀ b, (G.read I I).forbidden b → ¬ Holds I b) ↔ ∀ b, (C.read J J).forbidden b → ¬ Holds J b) ∧
    ((∀ c, (G.read I I).counts c → Holds I c.body → c.within I) ↔
      ∀ c, (C.read J J).counts c → Holds J c.body → c.within J) := by
  constructor
  · refine forall_congr' fun b => ?_
    simp only [AGround.read, h.forbidden, forall_exists_index, and_imp]
    refine forall_congr' fun xs => forall_congr' fun hb => ?_
    obtain ⟨h1, h2⟩ := h.plainForbidden b xs hb
    rw [s.aggs s h2, s.body h1]
  · refine forall_congr' fun c => ?_
    simp only [AGround.read, h.counts, forall_exists_index, and_imp]
    refine forall_congr' fun xs => forall_congr' fun hc => ?_
    obtain ⟨h1, h2, h3⟩ := h.plainCount c xs hc
    rw [s.aggs s h2, s.body h1, s.within h3]

theorem plain (h : Adds G C W) {I : Model} (st : G.Stable I) (a : Value) (ha : I a) : a.isCost = false :=
  (st.least (noCosts I) (fun _ h => h.2) (by
    rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
    obtain ⟨h1, h2, h3⟩ := h.plainRule r xs hr
    exact ⟨h1, st.closed r ⟨xs, hr, ((same_noCosts I).aggs (fun _ _ => Iff.rfl) h3).1 hx⟩
      (fun a ha => (hp a ha).2) hn hnn hf⟩) a ha).1

theorem stable_withCosts (h : Adds G C W) {I : Model} (st : G.Stable I) : C.Stable (withCosts W I) := by
  have s := h.same_withCosts I
  have low : ∀ {r xs}, G.rules r xs → r.head.isCost = false ∧ PlainBody r.body ∧ PlainAggs xs := @fun r xs => h.plainRule r xs
  refine ⟨?_, ?_, (h.rest s.symm).1.1 st.allowed, (h.rest s.symm).2.1 st.counted⟩
  · rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
    rcases (h.rules r xs).1 hr with hr | ⟨_, hw⟩
    · obtain ⟨h1, h2, h3⟩ := low hr
      exact .inl ⟨h1, st.closed r ⟨xs, hr, (s.aggs s h3).1 hx⟩ (fun a ha => (s a (h2 _ ha)).1 (hp a ha))
        (fun a ha hI => hn a ha ((s a (h2 _ ha)).2 hI)) (fun a ha => (s a (h2 _ ha)).1 (hnn a ha))
        fun hfr => (s _ h1).1 (hf hfr)⟩
    · obtain ⟨_, h2, h3⟩ := h.cost _ _ _ hw
      refine .inr ⟨r.body, xs, hw, (s.body h2).1 ?_, (s.aggs s h3).1 hx⟩
      rintro ⟨_ | _ | _, a⟩ hl
      · exact hp a hl
      · exact hn a hl
      · exact hnn a hl
  · intro S hS hc a ha
    -- All but the costs is in `S`, as `I` is the least.
    have all : ∀ a, I a → S a := by
      intro a ha
      refine (st.least (noCosts S) (fun a h => (s a h.1).1 (hS a h.2)) ?_ a ha).2
      rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
      obtain ⟨h1, h2, h3⟩ := low hr
      exact ⟨h1, hc r ⟨xs, (h.rules r xs).2 (.inl hr), ((same_noCosts S).aggs s.symm h3).1 hx⟩ (fun a ha => (hp a ha).2)
        (fun a ha hI => hn a ha ((s a (h2 _ ha)).1 hI)) (fun a ha => (s a (h2 _ ha)).2 (hnn a ha))
        fun hfr => (s _ h1).2 (hf hfr)⟩
    rcases ha with ⟨_, ha⟩ | ⟨b, xs, hw, hb, hx⟩
    · exact all a ha
    · obtain ⟨_, h2, h3⟩ := h.cost _ _ _ hw
      have sS : Same I S := fun a ha => ⟨all a, fun h => (s a ha).1 (hS a h)⟩
      exact hc ⟨a, false, b⟩ ⟨xs, (h.rules _ xs).2 (.inr ⟨rfl, hw⟩), (sS.aggs s.symm h3).1 hx⟩
        (fun a ha => all a (hb _ ha)) (fun a ha hI => hb _ ha ((s a (h2 _ ha)).1 hI))
        (fun a ha => (s a (h2 _ ha)).2 (hb _ ha)) (by simp)

theorem holds_both {S I : Model} {xs : List GAgg} (h : ∀ x ∈ xs, x.holds S I) : ∀ x ∈ xs, x.holds I I := by
  intro x hx
  have := h x hx
  simp only [GAgg.holds] at this ⊢
  split at this <;> simp_all

theorem stable_noCosts (h : Adds G C W) {J : Model} (st : C.Stable J) :
    G.Stable (noCosts J) ∧ ∀ a, J a ↔ withCosts W (noCosts J) a := by
  have s := same_noCosts J
  refine ⟨⟨?_, ?_, (h.rest s).1.2 st.allowed, (h.rest s).2.2 st.counted⟩, fun a => ⟨?_, ?_⟩⟩
  · rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
    obtain ⟨h1, h2, h3⟩ := h.plainRule r xs hr
    exact ⟨h1, st.closed r ⟨xs, (h.rules r xs).2 (.inl hr), (s.aggs s h3).1 hx⟩ (fun a ha => (hp a ha).2)
      (fun a ha hJ => hn a ha ⟨h2 _ ha, hJ⟩) (fun a ha => (hnn a ha).2) fun hfr => (hf hfr).2⟩
  · intro S hS hc a ha
    have := st.least (fun a => S a ∨ a.isCost = true ∧ J a) (fun a h => h.elim (fun h => (hS a h).2) (·.2)) ?_ a ha.2
    · exact this.elim id fun h => absurd h.1 (by simp [ha.1])
    rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
    have hp' : ∀ a, ⟨.pos, a⟩ ∈ r.body → J a := fun a ha => (hp a ha).elim (fun h => (hS a h).2) (·.2)
    rcases (h.rules r xs).1 hr with hr | ⟨hfr, hw⟩
    · obtain ⟨h1, h2, h3⟩ := h.plainRule r xs hr
      have sS : Same (fun a => S a ∨ a.isCost = true ∧ J a) S := fun a ha => by simp [ha]
      exact .inl (hc r ⟨xs, hr, (sS.aggs s.symm h3).1 hx⟩ (fun a ha => (sS a (h2 _ ha)).1 (hp a ha))
        (fun a ha hJ => hn a ha hJ.2) (fun a ha => ⟨h2 _ ha, hnn a ha⟩) fun hfr => ⟨h1, hf hfr⟩)
    · exact .inr ⟨(h.cost _ _ _ hw).1, st.closed r ⟨xs, hr, holds_both hx⟩ hp' hn hnn hf⟩
  · intro ha
    refine st.least (fun a => J a ∧ withCosts W (noCosts J) a) (fun _ h => h.1) ?_ a ha |>.2
    rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
    have hJ := st.closed r ⟨xs, hr, holds_both hx⟩ (fun a ha => (hp a ha).1) hn hnn hf
    refine ⟨hJ, ?_⟩
    rcases (h.rules r xs).1 hr with hr | ⟨_, hw⟩
    · exact .inl ⟨(h.plainRule r xs hr).1, (h.plainRule r xs hr).1, hJ⟩
    · obtain ⟨_, h2, h3⟩ := h.cost _ _ _ hw
      refine .inr ⟨r.body, xs, hw, (s.body h2).2 ?_, (s.aggs s h3).2 (holds_both hx)⟩
      rintro ⟨_ | _ | _, a⟩ hl
      · exact (hp a hl).1
      · exact hn a hl
      · exact hnn a hl
  · rintro (⟨_, ha⟩ | ⟨b, xs, hw, hb, hx⟩)
    · exact ha.2
    · obtain ⟨_, h2, h3⟩ := h.cost _ _ _ hw
      have hb := (s.body h2).1 hb
      exact st.closed ⟨a, false, b⟩ ⟨xs, (h.rules _ xs).2 (.inr ⟨rfl, hw⟩), (s.aggs s h3).1 hx⟩
        (fun a ha => hb _ ha) (fun a ha => hb _ ha) (fun a ha => hb _ ha) (by simp)

end Adds

/-! ## Programs with costs -/

theorem AggsOf.same_vars {r r' : Rule} (h : r.globals = r'.globals) {σ : String → Value} :
    ∀ {as : List Agg} {xs : List GAgg}, AggsOf r σ as xs ↔ AggsOf r' σ as xs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: as, x :: xs => by
    simp only [AggsOf, AggOf, ElementOf, h]
    exact and_congr_right fun _ => AggsOf.same_vars h

/-- The instances of the weak constraints, with their costs as atoms. -/
def Task.instances (T : Task) (a : Value) (body : List GLit) (xs : List GAgg) : Prop :=
  ∃ w ∈ T.weak, ∃ σ n p ts, a = costAtom n p ts ∧ .num n ∈ w.weight.vals σ ∧ .num p ∈ w.priority.vals σ ∧
    ts ∈ Term.valsAll σ w.tuple ∧ body ∈ Grounding.instances σ w.body ∧ AggsOf w.constraint σ w.constraint.parts xs

theorem Task.paid_iff {T : Task} {I : Model} {a : Value} :
    Paid T.instances I a ↔ ∃ n p ts, a = costAtom n p ts ∧ T.Pays I n p ts := by
  constructor
  · rintro ⟨b, xs, ⟨w, hw, σ, n, p, ts, rfl, h1, h2, h3, h4, h5⟩, hb, hx⟩
    exact ⟨n, p, ts, rfl, .weak hw h1 h2 h3 h4 h5 hb hx⟩
  · rintro ⟨n, p, ts, rfl, ⟨hw, h1, h2, h3, h4, h5, hb, hx⟩⟩
    exact ⟨_, _, ⟨_, hw, _, n, p, ts, rfl, h1, h2, h3, h4, h5⟩, hb, hx⟩

theorem costAtom_inj {n p n' p' : Int} {ts ts' : List Value} :
    costAtom n p ts = costAtom n' p' ts' ↔ n = n' ∧ p = p' ∧ ts = ts' := by
  simp [costAtom]

theorem mem_add_zero {σ : String → Value} {t : Term} {v : Value} :
    v ∈ (Term.bin .add t (.val (.num 0))).vals σ ↔ ∃ n, v = .num n ∧ .num n ∈ t.vals σ := by
  simp only [Term.vals, List.mem_flatMap, List.mem_filterMap, List.mem_singleton]
  constructor
  · rintro ⟨x, hx, _, rfl, h⟩
    cases x <;> simp [Op.apply, Op.int] at h
    exact ⟨_, h.symm, hx⟩
  · rintro ⟨n, rfl, h⟩
    exact ⟨.num n, h, _, rfl, by simp [Op.apply, Op.int]⟩

theorem mem_costHead {σ : String → Value} {w : Weak} {a : Value} :
    a ∈ (Term.fn costName (.bin .add w.weight (.val (.num 0)) :: .bin .add w.priority (.val (.num 0)) :: w.tuple)).vals σ ↔
      ∃ n p ts, a = costAtom n p ts ∧ .num n ∈ w.weight.vals σ ∧ .num p ∈ w.priority.vals σ ∧
        ts ∈ Term.valsAll σ w.tuple := by
  rw [Term.vals]
  simp only [Term.valsAll, List.mem_map, List.mem_flatMap, mem_add_zero]
  constructor
  · rintro ⟨_, ⟨_, ⟨n, rfl, hn⟩, _, ⟨_, ⟨p, rfl, hp⟩, ts, hts, rfl⟩, rfl⟩, rfl⟩
    exact ⟨n, p, ts, rfl, hn, hp, hts⟩
  · rintro ⟨n, p, ts, rfl, hn, hp, hts⟩
    exact ⟨_, ⟨_, ⟨n, rfl, hn⟩, _, ⟨_, ⟨p, rfl, hp⟩, ts, hts, rfl⟩, rfl⟩, rfl⟩

theorem plain_head {es : List Element}
    (h : ∀ e ∈ es, e.atom.isPlain = true ∧ ∀ l ∈ e.cond, l.isPlain = true) {r : Rule} {σ : String → Value}
    {a : Value} {cond : List GLit}
    (hel : headsOf r σ es a cond) : a.isCost = false ∧ PlainBody (cond.map GLit.inAnswer) := by
  obtain ⟨e, he, τ, _, ha, hc⟩ := hel
  refine ⟨Term.isPlain_spec (h _ he).1 ha, List.forall_mem_map.2 fun l hl => ?_⟩
  have := plain_body _ (List.all_eq_true.2 (h _ he).2) hc l hl
  obtain ⟨_ | _ | _, _⟩ := l <;> exact this

theorem Task.adds {T : Task} (h : T.isPlain = true) : Adds T.rules.ground T.costed.ground T.instances := by
  simp only [Task.isPlain, Bool.and_eq_true, List.all_eq_true] at h
  have cases_mem : ∀ {r}, r ∈ T.costed → r ∈ T.rules ∨ ∃ w ∈ T.weak, w.rule = r := by
    intro r hr
    simpa [Task.costed] using hr
  have old : ∀ {r}, r ∈ T.rules → r ∈ T.costed := fun hr => List.mem_append_left _ hr
  have globals : ∀ w : Weak, w.rule.globals = w.constraint.globals := fun _ => rfl
  have parts : ∀ {r : Rule}, r.isPlain = true → r.body.all Lit.isPlain = true ∧ r.parts.all Agg.isPlain = true := by
    intro r hr
    simp only [Rule.isPlain, Bool.and_eq_true] at hr
    exact hr.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r xs
    constructor
    · intro hr
      cases hr with
      | atom hr hh ha hb hx =>
        rcases cases_mem hr with hr | ⟨w, hw, rfl⟩
        · exact .inl (.atom hr hh ha hb hx)
        · cases hh
          obtain ⟨n, p, ts, rfl, h1, h2, h3⟩ := mem_costHead.1 ha
          exact .inr ⟨rfl, w, hw, _, n, p, ts, rfl, h1, h2, h3, hb, (AggsOf.same_vars (globals w)).1 hx⟩
      | choice hr hh he hl hu hb hx hc =>
        rcases cases_mem hr with hr | ⟨w, hw, rfl⟩
        · exact .inl (.choice hr hh he hl hu hb hx hc)
        · cases hh
      | either hr hh hb hx hel =>
        rcases cases_mem hr with hr | ⟨w, hw, rfl⟩
        · exact .inl (.either hr hh hb hx hel)
        · cases hh
    · rintro (hr | ⟨hf, w, hw, σ, n, p, ts, ha, h1, h2, h3, hb, hx⟩)
      · cases hr with
        | atom hr hh ha hb hx => exact .atom (old hr) hh ha hb hx
        | choice hr hh he hl hu hb hx hc => exact .choice (old hr) hh he hl hu hb hx hc
        | either hr hh hb hx hel => exact .either (old hr) hh hb hx hel
      · obtain ⟨a, f, b⟩ := r
        cases hf
        exact .atom (r := w.rule) (List.mem_append_right _ (List.mem_map_of_mem hw)) rfl
          (mem_costHead.2 ⟨n, p, ts, ha, h1, h2, h3⟩) hb ((AggsOf.same_vars (globals w)).2 hx)
  · funext b xs
    refine propext ⟨?_, ?_⟩ <;> rintro (⟨hr, hh, hb, hx⟩ | ⟨hr, hh, hb, hx⟩)
    · rcases cases_mem hr with hr | ⟨w, _, rfl⟩
      · exact .constraint hr hh hb hx
      · cases hh
    · rcases cases_mem hr with hr | ⟨w, _, rfl⟩
      · exact .either hr hh hb hx
      · cases hh
    · exact .constraint (old hr) hh hb hx
    · exact .either (old hr) hh hb hx
  · funext c xs
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨hr, hh, hl, hu, hb, hx⟩
    · rcases cases_mem hr with hr | ⟨w, _, rfl⟩
      · exact .choice hr hh hl hu hb hx
      · cases hh
    · exact .choice (old hr) hh hl hu hb hx
  · intro r xs hr
    cases hr with
    | atom hr hh ha hb hx =>
      have hp := h.1 _ hr
      obtain ⟨h1, h2⟩ := parts hp
      simp only [Rule.isPlain, hh, Bool.and_eq_true] at hp
      exact ⟨Term.isPlain_spec hp.2 ha, plain_body _ h1 hb, plain_aggs h2 hx⟩
    | choice hr hh he hl hu hb hx hc =>
      have hp := h.1 _ hr
      obtain ⟨h1, h2⟩ := parts hp
      simp only [Rule.isPlain, hh, Bool.and_eq_true, List.all_eq_true] at hp
      obtain ⟨τ, _, ha, hc⟩ := hc
      refine ⟨Term.isPlain_spec (hp.2 _ he).1 ha, fun l hl => ?_, plain_aggs h2 hx⟩
      rcases List.mem_append.1 hl with hl | hl
      · exact plain_body _ h1 hb l hl
      · exact plain_body _ (List.all_eq_true.2 (hp.2 _ he).2) hc l hl
    | either hr hh hb hx hel =>
      have hp := h.1 _ hr
      obtain ⟨h1, h2⟩ := parts hp
      simp only [Rule.isPlain, hh, Bool.and_eq_true, List.all_eq_true] at hp
      refine ⟨(plain_head hp.2 hel).1, fun l hl => ?_, List.forall_mem_cons.2 ⟨?_, plain_aggs h2 hx⟩⟩
      · rcases List.mem_append.1 hl with hl | hl
        · exact plain_body _ h1 hb l hl
        · exact (plain_head hp.2 hel).2 l hl
      · rintro t c (⟨_, rfl⟩ | ⟨_, b, c', hb', _, rfl⟩)
        · exact List.forall_mem_singleton.2 (plain_head hp.2 hel).1
        · exact List.forall_mem_cons.2 (plain_head hp.2 hb')
  · rintro b xs (⟨hr, hh, hb, hx⟩ | ⟨hr, hh, hb, hx⟩)
    · obtain ⟨h1, h2⟩ := parts (h.1 _ hr)
      exact ⟨plain_body _ h1 hb, plain_aggs h2 hx⟩
    · have hp := h.1 _ hr
      obtain ⟨h1, h2⟩ := parts hp
      simp only [Rule.isPlain, hh, Bool.and_eq_true, List.all_eq_true] at hp
      refine ⟨plain_body _ h1 hb, List.forall_mem_cons.2 ⟨?_, plain_aggs h2 hx⟩⟩
      rintro t c ⟨_, a, e, he, τ, _, _, hc⟩
      exact plain_body _ (List.all_eq_true.2 (hp.2 _ he).2) hc
  · rintro c xs ⟨hr, hh, hl, hu, hb, hx⟩
    have hp := h.1 _ hr
    obtain ⟨h1, h2⟩ := parts hp
    simp only [Rule.isPlain, hh, Bool.and_eq_true, List.all_eq_true] at hp
    refine ⟨plain_body _ h1 hb, plain_aggs h2 hx, ?_⟩
    rintro a cond ⟨e, he, τ, _, ha, hc⟩
    exact ⟨Term.isPlain_spec (hp.2 _ he).1 ha, plain_body _ (List.all_eq_true.2 (hp.2 _ he).2) hc⟩
  · rintro a b xs ⟨w, hw, σ, n, p, ts, rfl, _, _, _, hb, hx⟩
    obtain ⟨h1, h2⟩ := parts (h.2 _ hw)
    exact ⟨isCost_costAtom n p ts, plain_body _ h1 hb, plain_aggs h2 hx⟩

/-- `I` with an atom for each cost that it pays. -/
def Task.full (T : Task) (I : Model) : Model := withCosts T.instances I

theorem Task.full_cost {T : Task} {I : Model} {n p : Int} {ts : List Value} :
    T.full I (costAtom n p ts) ↔ T.Pays I n p ts := by
  simp only [Task.full, withCosts, isCost_costAtom, Bool.true_eq_false, false_and, false_or, Task.paid_iff,
    costAtom_inj]
  exact ⟨fun ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩ => h, fun h => ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩⟩

theorem Task.full_stable {T : Task} (h : T.isPlain = true) {I : Model} (st : T.rules.Stable I) :
    T.costed.Stable (T.full I) ∧ noCosts (T.full I) = I := by
  have ad := Task.adds h
  refine ⟨ad.stable_withCosts st, funext fun a => propext ⟨fun ha => (ad.same_withCosts I a ha.1).1 ha.2, fun ha => ?_⟩⟩
  have := ad.plain st a ha
  exact ⟨this, (ad.same_withCosts I a this).2 ha⟩

theorem Task.stable_noCosts {T : Task} (h : T.isPlain = true) {J : Model} (st : T.costed.Stable J) :
    T.rules.Stable (noCosts J) ∧ J = T.full (noCosts J) :=
  let ⟨h1, h2⟩ := (Task.adds h).stable_noCosts st
  ⟨h1, funext fun a => propext (h2 a)⟩

/-! ## Two programs -/

/-- They have the same answers, and each pays the same. -/
structure Task.Same (T U : Task) : Prop where
  stable : ∀ I, T.rules.Stable I ↔ U.rules.Stable I
  pays : ∀ I, T.rules.Stable I → ∀ n p ts, T.Pays I n p ts ↔ U.Pays I n p ts

theorem Task.same_of_costed {T U : Task} (hT : T.isPlain = true) (hU : U.isPlain = true)
    (h : ∀ J, T.costed.Stable J ↔ U.costed.Stable J) : T.Same U := by
  have one : ∀ {T U : Task}, T.isPlain = true → U.isPlain = true → (∀ J, T.costed.Stable J ↔ U.costed.Stable J) →
      ∀ I, T.rules.Stable I → U.rules.Stable I ∧ T.full I = U.full I := by
    intro T U hT hU h I st
    obtain ⟨h1, h2⟩ := Task.full_stable hT st
    obtain ⟨h3, h4⟩ := Task.stable_noCosts hU ((h _).1 h1)
    rw [h2] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨fun I => ⟨fun st => (one hT hU h I st).1, fun st => (one hU hT (fun J => (h J).symm) I st).1⟩, ?_⟩
  intro I st n p ts
  rw [← Task.full_cost, ← Task.full_cost, (one hT hU h I st).2]

theorem Task.Same.cost {T U : Task} (h : T.Same U) {I : Model} (st : T.rules.Stable I) {p c : Int} :
    T.Cost I p c ↔ U.Cost I p c := by
  simp only [Task.Cost, h.pays I st]

theorem Task.Same.optimal {T U : Task} (h : T.Same U) (I : Model) : T.Optimal I ↔ U.Optimal I := by
  have better : ∀ {I J}, T.rules.Stable I → T.rules.Stable J → (T.Better I J ↔ U.Better I J) := by
    intro I J hI hJ
    simp only [Task.Better, h.cost hI, h.cost hJ]
  constructor
  · exact fun ⟨st, best⟩ => ⟨(h.stable I).1 st, fun J hJ hb =>
      best J ((h.stable J).2 hJ) ((better ((h.stable J).2 hJ) st).2 hb)⟩
  · exact fun ⟨st, best⟩ => ⟨(h.stable I).2 st, fun J hJ hb =>
      best J ((h.stable J).1 hJ) ((better hJ ((h.stable I).2 st)).1 hb)⟩

/-- Checks that both programs have the same answers, and that each costs the same in both. -/
def checkTask (T U : Task) : Except String Unit :=
  if T.isPlain && U.isPlain then check T.costed U.costed
  else .error "an atom of a program isn't written as a name with arguments"

theorem checkTask_costed {T U : Task} (h : checkTask T U = .ok ()) :
    T.isPlain = true ∧ U.isPlain = true ∧ ∀ J, T.costed.Stable J ↔ U.costed.Stable J := by
  simp only [checkTask] at h
  split at h
  · next hp =>
    simp only [Bool.and_eq_true] at hp
    exact ⟨hp.1, hp.2, check_sound h⟩
  · cases h

/-- If the checker accepts two programs, then they have the same answers, which cost the same, and the same optimal ones. -/
theorem checkTask_sound {T U : Task} (h : checkTask T U = .ok ()) (I : Model) :
    (T.rules.Stable I ↔ U.rules.Stable I) ∧ (T.rules.Stable I → ∀ p c, T.Cost I p c ↔ U.Cost I p c) ∧
      (T.Optimal I ↔ U.Optimal I) := by
  obtain ⟨h1, h2, h3⟩ := checkTask_costed h
  have same := Task.same_of_costed h1 h2 h3
  exact ⟨same.stable I, fun st _ _ => same.cost st, same.optimal I⟩

/-! ## Sums of costs -/

/-- The weight, the priority and the tuple of a cost. -/
def costParts : Value → Option (Int × Int × List Value)
  | .fn f (.num n :: .num p :: ts) => if f = costName then some (n, p, ts) else none
  | _ => none

theorem costParts_iff {a : Value} {n p : Int} {ts : List Value} : costParts a = some (n, p, ts) ↔ a = costAtom n p ts := by
  constructor
  · intro h
    unfold costParts at h
    split at h
    · split at h
      · next hf =>
        cases h
        rw [hf, costAtom]
      · cases h
    · cases h
  · rintro rfl
    simp [costAtom, costParts]

/-- The costs at the priority `p` among these atoms, with their weights. -/
def itemsAt (p : Int) (L : List Value) : List (Value × Int) :=
  L.filterMap fun a => match costParts a with
    | some (n, q, _) => if q = p then some (a, n) else none
    | none => none

open Classical in
noncomputable def paid (J : Model) (items : List (Value × Int)) : Int :=
  (items.map fun x => if J x.1 then x.2 else 0).sum

theorem Task.cost_paid {T : Task} {J : Model} {L : List Value} (hL : L.Nodup) (hJ : ∀ a, J a → a ∈ L)
    (e : J = T.full (noCosts J)) (p : Int) : T.Cost (noCosts J) p (paid J (itemsAt p L)) := by
  classical
  let pick (a : Value) : Option (Int × List Value) := match costParts a with
    | some (n, q, ts) => if q = p ∧ J a then some (n, ts) else none
    | none => none
  have pick_iff : ∀ {a n ts}, pick a = some (n, ts) ↔ a = costAtom n p ts ∧ J a := by
    intro a n ts
    simp only [pick]
    constructor
    · intro h
      split at h
      · next hc =>
        split at h
        · next hq =>
          cases h
          exact ⟨hq.1 ▸ costParts_iff.1 hc, hq.2⟩
        · cases h
      · cases h
    · rintro ⟨rfl, h⟩
      rw [costParts_iff.2 rfl]
      simp [h]
  refine ⟨L.filterMap pick, ?_, ?_, ?_⟩
  · refine List.pairwise_filterMap.2 (hL.imp ?_)
    rintro a a' ne ⟨n, ts⟩ hb ⟨n', ts'⟩ hb' he
    cases he
    exact ne ((pick_iff.1 hb).1.trans (pick_iff.1 hb').1.symm)
  · rintro ⟨n, ts⟩
    have : J (costAtom n p ts) ↔ T.Pays (noCosts J) n p ts := by
      have := T.full_cost (I := noCosts J) (n := n) (p := p) (ts := ts)
      rwa [← e] at this
    simp only [List.mem_filterMap, pick_iff, ← this]
    exact ⟨fun ⟨a, _, h, hj⟩ => h ▸ hj, fun h => ⟨_, hJ _ h, rfl, h⟩⟩
  · clear hL hJ e pick_iff
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [itemsAt, paid] at ih
      simp only [itemsAt, paid, List.filterMap_cons, pick]
      cases hc : costParts a with
      | none => simpa [hc] using ih
      | some x =>
        obtain ⟨n, q, ts⟩ := x
        by_cases hq : q = p <;> by_cases hj : J a <;> simp [hq, hj, ih, pick]

theorem Task.cost_unique {T : Task} {I : Model} {p a b : Int} (ha : T.Cost I p a) (hb : T.Cost I p b) : a = b := by
  obtain ⟨as, h1, h2, rfl⟩ := ha
  obtain ⟨bs, h3, h4, rfl⟩ := hb
  exact perm_sum ((perm_of_same h1 h3 fun x => (h2 x).trans (h4 x).symm).map _)

/-! ## Comparison by priority -/

/-- `b` before `x`, for each priority, with the highest one first: whether `x` is more than `b`, or as much if `ties`. -/
def reaches (ties : Bool) : List (Int × Int) → Bool
  | [] => ties
  | (b, x) :: rest => b < x || (b == x && reaches ties rest)

theorem reaches_mono {α} {ties : Bool} {b x y : α → Int} : ∀ {ls : List α}, (∀ l ∈ ls, x l ≤ y l) →
    reaches ties (ls.map fun l => (b l, x l)) = true → reaches ties (ls.map fun l => (b l, y l)) = true
  | [], _, h => h
  | l :: ls, hle, h => by
    simp only [List.map_cons, reaches, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    have h1 := hle l (by simp)
    rcases h with h | ⟨h, h2⟩
    · exact .inl (by omega)
    · have := reaches_mono (fun l hl => hle l (List.mem_cons_of_mem _ hl)) h2
      by_cases he : b l = y l
      · exact .inr ⟨he, this⟩
      · exact .inl (by omega)

theorem reaches_ties {α} {b x : α → Int} : ∀ {ls : List α},
    reaches false (ls.map fun l => (b l, x l)) = true → reaches true (ls.map fun l => (b l, x l)) = true
  | [], h => by simp [reaches] at h
  | l :: ls, h => by
    simp only [List.map_cons, reaches, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp_right fun h => ⟨h.1, reaches_ties h.2⟩

theorem reaches_self {α} {b x : α → Int} : ∀ {ls : List α}, (∀ l ∈ ls, b l = x l) →
    reaches true (ls.map fun l => (b l, x l)) = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.map_cons, reaches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact .inr ⟨h l (by simp), reaches_self fun l hl => h l (List.mem_cons_of_mem _ hl)⟩

/-- `x` is less than `b` at some priority, and the same at each higher one. -/
def Less (x b : Int → Int) : Prop := ∃ p, x p < b p ∧ ∀ q, p < q → x q = b q

theorem reaches_not_less {b x : Int → Int} : ∀ {ps : List Int}, ps.Pairwise (· > ·) → (∀ p, p ∉ ps → b p = x p) →
    reaches true (ps.map fun p => (b p, x p)) = true → ¬ Less x b
  | [], _, off, _, ⟨p, h, _⟩ => by
    have := off p (by simp)
    omega
  | p :: ps, sorted, off, h, less => by
    simp only [List.map_cons, reaches, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 sorted
    rcases h with h | ⟨h, hr⟩
    · obtain ⟨q, hq, up⟩ := less
      by_cases hpq : q < p
      · have := up p hpq
        omega
      · by_cases he : q = p
        · subst he
          omega
        · have := off q (by
            simp only [List.mem_cons, not_or]
            exact ⟨he, fun hm => by have := h1 q hm; omega⟩)
          omega
    · refine reaches_not_less h2 (fun q hq => ?_) hr less
      by_cases he : q = p
      · exact he ▸ h
      · exact off q (by simp [he, hq])

theorem reaches_less {b x : Int → Int} : ∀ {ps : List Int}, ps.Pairwise (· > ·) → (∀ p, p ∉ ps → b p = x p) →
    reaches false (ps.map fun p => (b p, x p)) = true → Less b x
  | [], _, _, h => by simp [reaches] at h
  | p :: ps, sorted, off, h => by
    simp only [List.map_cons, reaches, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 sorted
    rcases h with h | ⟨h, hr⟩
    · refine ⟨p, h, fun q hq => off q ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, fun hm => by have := h1 q hm; omega⟩
    · refine reaches_less h2 (fun q hq => ?_) hr
      by_cases he : q = p
      · exact he ▸ h
      · exact off q (by simp [he, hq])

theorem Task.better_iff {T : Task} {I J : Model} {f g : Int → Int} (hI : ∀ p, T.Cost I p (f p))
    (hJ : ∀ p, T.Cost J p (g p)) : T.Better I J ↔ Less f g := by
  constructor
  · rintro ⟨p, ⟨a, b, ha, hb, h⟩, up⟩
    refine ⟨p, by rw [Task.cost_unique (hI p) ha, Task.cost_unique (hJ p) hb]; exact h, fun q hq => ?_⟩
    obtain ⟨c, h1, h2⟩ := up q hq
    rw [Task.cost_unique (hI q) h1, Task.cost_unique (hJ q) h2]
  · rintro ⟨p, h, up⟩
    exact ⟨p, ⟨_, _, hI p, hJ p, h⟩, fun q hq => ⟨_, hI q, up q hq ▸ hJ q⟩⟩

end Grounding
