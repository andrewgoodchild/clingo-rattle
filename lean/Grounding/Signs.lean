import Grounding.Check
import Std.Data.String.ToNat

/-!
# Negated atoms

`-p(X)` is an atom of its own, and no answer has both this and `p(X)`. The parser adds a constraint that says so for each
predicate that needs one. `Program.Stable.not_both` proves that these are enough.
-/

namespace Grounding

def varName (i : Nat) : String := s!"X{i}"

/-- `X1, X2, ..`, `n` of them, from the number `i` on. -/
def varsFrom (i : Nat) : Nat → List Term
  | 0 => []
  | n + 1 => .var (varName i) :: varsFrom (i + 1) n

/-- `p(X1,X2)`, or just `p`. -/
def general (q : Pred) : Term := if q.2 = 0 then .val (.sym q.1) else .fn q.1 (varsFrom 1 q.2)

/-- `:- p(X1,X2), -p(X1,X2).` -/
def conflict (q : Pred) : Rule := ⟨.constraint, [.atom .pos (general q), .atom .pos (.neg (general q))], [], []⟩

def areVarsFrom (i : Nat) : List Term → Bool
  | [] => true
  | .var x :: ts => x = varName i && areVarsFrom (i + 1) ts
  | _ => false

def isGeneral (q : Pred) : Term → Bool
  | .val (.sym s) => q = (s, 0)
  | .fn f ts => q = (f, ts.length) && !ts.isEmpty && areVarsFrom 1 ts
  | _ => false

def isConflict (q : Pred) : Rule → Bool
  | ⟨.constraint, [.atom .pos a, .atom .pos (.neg b)], [], []⟩ => isGeneral q a && isGeneral q b
  | _ => false

def Head.atoms : Head → List Term
  | .constraint => []
  | .atom t => [t]
  | .choice _ es _ | .either es => es.map (·.atom)

def Head.preds (h : Head) : Option (List Pred) := Term.predsAll h.atoms

/-- Whether the name is that of a negated term, as `flipName` counts. -/
def isSigned (s : String) : Bool := (s.toList.takeWhile (· = '-')).length % 2 = 1

/-- The predicates that heads give both with and without a sign, as they are without it. -/
def bothSigns (P : Program) : List Pred :=
  let all := Std.HashSet.ofList (P.flatMap fun r => r.head.preds.getD [])
  all.toList.filter fun q => !isSigned q.1 && all.contains (flipName q.1, q.2)

/-- Those without a constraint. -/
def missing (P : Program) : List Pred := (bothSigns P).filter fun q => !P.any (isConflict q)

def separatesSigns (P : Program) : Bool := P.all (fun r => r.head.preds.any fun ps => ps.all (·.1 ≠ "")) && (missing P).isEmpty

/-! ## No answer has both -/

theorem areVarsFrom_eq : ∀ {ts : List Term} {i : Nat}, areVarsFrom i ts = true → ts = varsFrom i ts.length
  | [], _, _ => rfl
  | .var x :: ts, i, h => by
    simp only [areVarsFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.length_cons, varsFrom, ← areVarsFrom_eq h.2, h.1]
  | .val _ :: _, _, h | .fn _ _ :: _, _, h | .bin .. :: _, _, h | .neg _ :: _, _, h | .compl _ :: _, _, h
  | .abs _ :: _, _, h | .range .. :: _, _, h | .pool _ :: _, _, h => by simp [areVarsFrom] at h

theorem isGeneral_eq {q : Pred} {t : Term} (h : isGeneral q t = true) : t = general q := by
  unfold isGeneral at h
  split at h
  · simp only [decide_eq_true_eq] at h
    subst h
    simp [general]
  · next f ts =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨rfl, hn⟩, ha⟩ := h
    simp only [general, List.length_eq_zero_iff, hn, ite_false]
    rw [← areVarsFrom_eq ha]
  · cases h

theorem isConflict_eq {q : Pred} {r : Rule} (h : isConflict q r = true) : r = conflict q := by
  unfold isConflict at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rw [isGeneral_eq h.1, isGeneral_eq h.2, conflict]
  · cases h

/-- Gives the variables these values. -/
def valuesFrom (vs : List Value) (x : String) : Value :=
  ((List.range vs.length).find? fun i => varName (i + 1) = x).elim .inf fun i => vs.getD i .inf

theorem name_inj {i j : Nat} (h : varName i = varName j) : i = j := by
  have h : "X" ++ toString i = "X" ++ toString j := h
  have h := (String.append_right_inj _).1 h
  exact Nat.repr_inj.1 h

theorem valuesFrom_get {vs : List Value} {i : Nat} (h : i < vs.length) : valuesFrom vs (varName (i + 1)) = vs[i] := by
  have hf : (List.range vs.length).find? (fun j => varName (j + 1) = varName (i + 1)) = some i := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp, List.mem_range.2 h, fun j hj => ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro e
    have := name_inj e
    omega
  simp [valuesFrom, hf, h]

theorem varsFrom_vals {vs : List Value} : ∀ (n i : Nat), i + n = vs.length →
    vs.drop i ∈ Term.valsAll (valuesFrom vs) (varsFrom (i + 1) n)
  | 0, i, h => by simp [varsFrom, Term.valsAll, List.drop_eq_nil_of_le (show vs.length ≤ i by omega)]
  | n + 1, i, h => by
    have hi : i < vs.length := by omega
    simp only [varsFrom, Term.valsAll, Term.vals, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map]
    exact ⟨vs.drop (i + 1), varsFrom_vals n (i + 1) (by omega), by rw [valuesFrom_get hi, List.drop_eq_getElem_cons hi]⟩

/-- Every atom is an instance of the general one. -/
theorem general_vals {f : String} {vs : List Value} (h : vs ≠ []) :
    ∃ σ, Value.fn f vs ∈ (general (f, vs.length)).vals σ := by
  refine ⟨valuesFrom vs, ?_⟩
  simp only [general, List.length_eq_zero_iff, h, ite_false, Term.vals, List.mem_map]
  exact ⟨vs, by simpa using varsFrom_vals (vs := vs) vs.length 0 (by omega), rfl⟩

mutual
/-- No atom has parentheses with nothing in them. -/
theorem Term.preds_args {σ : String → Value} : ∀ (t : Term) {ps : List Pred} {a : Value}, t.preds = some ps →
    a ∈ t.vals σ → ∀ f, a ≠ .fn f []
  | .val v, ps, a, h, ha => by
    simp only [Term.vals, List.mem_singleton] at ha
    rintro f rfl
    subst ha
    simp [Term.preds] at h
  | .fn f [], ps, a, h, ha => by simp [Term.preds] at h
  | .fn f (t :: ts), ps, a, h, ha => by
    simp only [Term.vals, List.mem_map] at ha
    obtain ⟨vs, hvs, rfl⟩ := ha
    have := Term.valsAll_length (t :: ts) vs hvs
    rintro g e
    simp only [Value.fn.injEq] at e
    simp [e.2] at this
  | .pool ts, ps, a, h, ha => by
    simp only [Term.preds] at h
    simp only [Term.vals] at ha
    exact Term.predsAll_args ts h ha
  | .neg t, ps, a, h, ha => by
    simp only [Term.preds] at h
    split at h
    · next qs hq =>
      simp only [Term.vals, List.mem_filterMap] at ha
      obtain ⟨b, hb, hm⟩ := ha
      have := Term.preds_args t hq hb
      rintro f rfl
      cases b <;> simp [Value.negate] at hm
      next g vs => exact this g (by rw [hm.2])
    · cases h
  | .var _, _, _, h, _ => by simp [Term.preds] at h
  | .bin .., _, _, h, _ => by simp [Term.preds] at h
  | .compl _, _, _, h, _ => by simp [Term.preds] at h
  | .abs _, _, _, h, _ => by simp [Term.preds] at h
  | .range .., _, _, h, _ => by simp [Term.preds] at h
theorem Term.predsAll_args {σ : String → Value} : ∀ (ts : List Term) {ps : List Pred} {a : Value},
    Term.predsAll ts = some ps → a ∈ Term.valsAny σ ts → ∀ f, a ≠ .fn f []
  | [], _, _, _, ha => by simp [Term.valsAny] at ha
  | t :: ts, ps, a, h, ha => by
    simp only [Term.predsAll] at h
    split at h
    · next p1 p2 h1 h2 =>
      simp only [Term.valsAny, List.mem_append] at ha
      rcases ha with ha | ha
      · exact Term.preds_args t h1 ha
      · exact Term.predsAll_args ts h2 ha
    · cases h
end

theorem mem_valsAny {σ : String → Value} {a : Value} {t : Term} (ha : a ∈ t.vals σ) :
    ∀ {ts : List Term}, t ∈ ts → a ∈ Term.valsAny σ ts
  | u :: ts, h => by
    simp only [Term.valsAny, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ha
    · exact .inr (mem_valsAny ha h)

/-- Each atom of an answer is a value of some head. -/
theorem Program.Stable.head {P : Program} {I : Model} (st : P.Stable I) {a : Value} (ha : I a) :
    ∃ r ∈ P, ∃ σ, ∃ t ∈ r.head.atoms, a ∈ t.vals σ := by
  refine (st.least (fun a => I a ∧ ∃ r ∈ P, ∃ σ, ∃ t ∈ r.head.atoms, a ∈ t.vals σ) (fun _ h => h.1) ?_ a ha).2
  rintro r ⟨xs, hr, hx⟩ hp hn hnn hf
  have hx' : ∀ x ∈ xs, x.holds I I := fun x hm => by
    have h := hx x hm
    simp only [GAgg.holds] at h ⊢
    split at h
    · exact ⟨h.2, h.2⟩
    · exact h
    · exact h
  refine ⟨st.closed r ⟨xs, hr, hx'⟩ (fun a h => (hp a h).1) hn hnn hf, ?_⟩
  cases hr with
  | atom hr hh ha _ _ => exact ⟨_, hr, _, _, by simp [hh, Head.atoms], ha⟩
  | choice hr hh he _ _ _ _ hc =>
    obtain ⟨τ, _, ha, _⟩ := hc
    exact ⟨_, hr, τ, _, by rw [hh]; exact List.mem_map.2 ⟨_, he, rfl⟩, ha⟩
  | either hr hh _ _ hc =>
    obtain ⟨e, he, τ, _, ha, _⟩ := hc
    exact ⟨_, hr, τ, _, by rw [hh]; exact List.mem_map.2 ⟨_, he, rfl⟩, ha⟩

theorem isSigned_flip (s : String) : isSigned (flipName s) = !isSigned s := by
  have count : ∀ n : Nat, decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := fun n => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  simp only [flipName, isSigned]
  split
  · next h =>
    cases hs : s.toList with
    | nil => simp [hs] at h
    | cons c cs =>
      rw [hs] at h
      by_cases hc : c = '-'
      · subst hc
        simp only [String.toList_ofList, List.drop_succ_cons, List.drop_zero, List.takeWhile_cons, decide_true, if_true,
          List.length_cons, count, Bool.not_not]
      · simp [hc] at h
  · simp only [String.toList_ofList, List.takeWhile_cons, decide_true, if_true, List.length_cons, count]

/-- What `separatesSigns` gives for a predicate that heads give both with and without a sign. -/
theorem conflict_mem {P : Program} (h : separatesSigns P = true) {q : Pred} (hs : isSigned q.1 = false)
    (h1 : ∃ r ∈ P, ∃ ps, r.head.preds = some ps ∧ q ∈ ps)
    (h2 : ∃ r ∈ P, ∃ ps, r.head.preds = some ps ∧ (flipName q.1, q.2) ∈ ps) : conflict q ∈ P := by
  have mem : ∀ {q : Pred}, (∃ r ∈ P, ∃ ps, r.head.preds = some ps ∧ q ∈ ps) → q ∈ P.flatMap fun r => r.head.preds.getD [] :=
    fun ⟨r, hr, ps, hp, hq⟩ => List.mem_flatMap.2 ⟨r, hr, by rw [hp]; exact hq⟩
  simp only [separatesSigns, missing, Bool.and_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true',
    Bool.not_eq_false] at h
  have hq := h.2 q (by
    simp only [bothSigns, List.mem_filter, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, Std.HashSet.contains_ofList,
      List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨mem h1, hs, mem h2⟩)
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.1 hq
  exact isConflict_eq hc ▸ hr

/-- No answer has both `a` and `-a`. -/
theorem Program.Stable.not_both {P : Program} (h : separatesSigns P = true) {I : Model} (st : P.Stable I) {a b : Value}
    (hab : a.negate = some b) (ha : I a) : ¬ I b := by
  intro hb
  have pred : ∀ {a}, I a → (∀ f, a ≠ .fn f []) ∧ (predOf a).1 ≠ "" ∧
      ∃ r ∈ P, ∃ ps, r.head.preds = some ps ∧ predOf a ∈ ps := by
    intro a ha
    obtain ⟨r, hr, σ, t, ht, hv⟩ := st.head ha
    simp only [separatesSigns, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨ps, hp, hn⟩ := (Option.any_eq_true _ _).1 (h.1 r hr)
    have hm := Term.predsAll_spec _ hp (mem_valsAny hv ht)
    exact ⟨Term.predsAll_args _ hp (mem_valsAny hv ht), by simpa using List.all_eq_true.1 hn _ hm, r, hr, ps, hp, hm⟩
  -- One of them has no sign, and the constraint is about that.
  have both : ∀ {a b : Value}, a.negate = some b → I a → I b → isSigned (predOf a).1 = false → False := by
    intro a b hab ha hb hs
    obtain ⟨ha1, ha2, ha3⟩ := pred ha
    obtain ⟨_, _, hb3⟩ := pred hb
    have hp : predOf b = (flipName (predOf a).1, (predOf a).2) := by
      cases a <;> simp [Value.negate] at hab <;> subst hab <;> simp [predOf] at ha2 ⊢
    rw [hp] at hb3
    have hm := conflict_mem h hs ha3 hb3
    obtain ⟨σ, hv⟩ : ∃ σ, a ∈ (general (predOf a)).vals σ := by
      cases a with
      | sym s => exact ⟨fun _ => .inf, by simp [general, predOf, Term.vals]⟩
      | fn f vs => exact general_vals fun e => ha1 f (by rw [e])
      | _ => simp [predOf] at ha2
    refine st.allowed [⟨.pos, a⟩, ⟨.pos, b⟩] ⟨[], .constraint (σ := σ) hm rfl ?_ trivial, by simp⟩ ?_
    · simp only [conflict, instances, Lit.instances, List.mem_flatMap, List.mem_map, List.mem_singleton]
      refine ⟨[⟨.pos, a⟩], ⟨a, hv, rfl⟩, [⟨.pos, b⟩], ⟨[⟨.pos, b⟩], ⟨b, ?_, rfl⟩, [], rfl, rfl⟩, rfl⟩
      simp only [Term.vals, List.mem_filterMap]
      exact ⟨a, hv, hab⟩
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ha
      · exact hb
  have hba := Value.negate_negate hab
  cases hs : isSigned (predOf a).1 with
  | false => exact both hab ha hb hs
  | true =>
    refine both hba hb ha ?_
    have ha2 := (pred ha).2.1
    cases a <;> simp [Value.negate] at hab <;> subst hab <;> simp [predOf] at ha2 hs ⊢ <;> simp [isSigned_flip, hs]

end Grounding
