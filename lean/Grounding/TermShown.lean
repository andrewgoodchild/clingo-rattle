import Grounding.Parse

/-!
# Shown terms are read as they were
-/

namespace Grounding.Parse

/-- What can come after a term: nothing that goes on with it. -/
def Stops : List Token → Prop
  | .mark m :: _ => binary m = none ∧ m ≠ .dots ∧ m ≠ .lpar
  | _ => True

def NoParen : List Token → Prop
  | .mark m :: _ => m ≠ .lpar
  | _ => True

theorem Stops.noParen {rest : List Token} (h : Stops rest) : NoParen rest := by
  unfold Stops at h
  unfold NoParen
  split at h
  · exact h.2.2
  · trivial

/-- What a term starts with. -/
def starts : Token → Bool
  | .num _ | .name _ | .var _ | .str _ | .directive .inf | .directive .sup => true
  | .mark m => m = .minus || m = .compl || m = .lpar || m = .bar
  | _ => false

theorem wrap_starts {t : Term} (h : ¬ t.isCompound = true → ∃ a as, t.toks = a :: as ∧ starts a = true) :
    ∃ a as, wrap t t.toks = a :: as ∧ starts a = true := by
  unfold wrap
  split
  · exact ⟨_, _, rfl, by decide⟩
  · rename_i hc; exact h hc

/-- The first token, for a term that needs no parentheses. -/
theorem simple_starts {t : Term} (h : wellFormed t = true) (hc : ¬ t.isCompound = true) :
    ∃ a as, t.toks = a :: as ∧ starts a = true ∧ a ≠ .mark .minus ∧ a ≠ .mark .compl := by
  cases t with
  | val v =>
    cases v with
    | num n =>
      simp only [Term.isCompound, decide_eq_true_eq] at hc
      exact ⟨.num n.natAbs, [], by simp [Term.toks, hc], rfl, by simp, by simp⟩
    | sym s =>
      by_cases hs : s = ""
      · exact ⟨.mark .lpar, [.mark .rpar], by simp [Term.toks, nameToks, hs], by decide, by decide, by decide⟩
      · exact ⟨.name s, [], by simp [Term.toks, nameToks, hs], rfl, by simp, by simp⟩
    | fn _ _ => simp [wellFormed] at h
    | _ => simp only [Term.toks]; exact ⟨_, _, rfl, rfl, by simp, by simp⟩
  | var x => simp only [Term.toks]; exact ⟨_, _, rfl, rfl, by simp, by simp⟩
  | fn f ts =>
    by_cases hf : f = ""
    · simp only [Term.toks, hf, ite_true, List.nil_append]; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
    · simp only [Term.toks, hf, ite_false, List.cons_append, List.nil_append]; exact ⟨_, _, rfl, rfl, by simp, by simp⟩
  | abs a => simp only [Term.toks]; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | pool ts =>
    simp only [Term.toks]
    split
    · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
    · exact ⟨_, _, rfl, rfl, by simp, by simp⟩
  | _ => simp [Term.isCompound] at hc

theorem toks_starts {t : Term} (h : wellFormed t = true) : ∃ a as, t.toks = a :: as ∧ starts a = true := by
  by_cases hc : t.isCompound = true
  · have simple {t : Term} (h : wellFormed t = true) : ∃ a as, wrap t t.toks = a :: as ∧ starts a = true :=
      wrap_starts fun hc => by
        obtain ⟨a, as, h1, h2, _⟩ := simple_starts h hc
        exact ⟨a, as, h1, h2⟩
    cases t with
    | val v =>
      cases v with
      | num n =>
        simp only [Term.isCompound, decide_eq_true_eq] at hc
        exact ⟨.mark .minus, [.num n.natAbs], by simp [Term.toks, hc], by decide⟩
      | _ => simp [Term.isCompound] at hc
    | bin op a b =>
      simp only [wellFormed, Bool.and_eq_true] at h
      obtain ⟨x, xs, h1, h2⟩ := simple h.1
      exact ⟨x, _, by rw [Term.toks, h1, List.cons_append], h2⟩
    | range a b =>
      simp only [wellFormed, Bool.and_eq_true] at h
      obtain ⟨x, xs, h1, h2⟩ := simple h.1
      exact ⟨x, _, by rw [Term.toks, h1, List.cons_append], h2⟩
    | neg a => simp only [Term.toks]; exact ⟨_, _, rfl, by decide⟩
    | compl a => simp only [Term.toks]; exact ⟨_, _, rfl, by decide⟩
    | _ => simp [Term.isCompound] at hc
  · obtain ⟨a, as, h1, h2, _⟩ := simple_starts h hc
    exact ⟨a, as, h1, h2⟩

theorem binary_op (op : Op) : ∃ l, binary op.mark = some (op, l) ∧ 1 ≤ l := by
  cases op <;> exact ⟨_, rfl, by decide⟩

theorem more_stops {n least : Nat} {t : Term} {rest : List Token} (hn : 1 ≤ n)
    (h : ∀ m tl, rest = .mark m :: tl → binary m = none) : more n least t rest = .ok (t, rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold more
  split
  · omega
  · rename_i m toks e
    rw [h m toks rfl]
  · rfl

theorem Stops.binary {rest : List Token} (h : Stops rest) : ∀ m tl, rest = .mark m :: tl → Parse.binary m = none := by
  rintro m tl rfl
  exact h.1

theorem primary_name {n : Nat} {f : String} {rest : List Token} (hn : 1 ≤ n) (h : NoParen rest) :
    primary n (.name f :: rest) = .ok (.val (.sym f), rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [primary]
  rintro toks rfl
  exact h rfl

/-- From how a simple term is read, and a compound one in parentheses, to how an operand is read. -/
theorem unary_wrap {t : Term} (h : wellFormed t = true)
    (simple : ¬ t.isCompound = true → ∀ n rest, 12 * t.toks.length ≤ n + 6 → NoParen rest →
      primary n (t.toks ++ rest) = .ok (t, rest))
    (whole : t.isCompound = true → ∀ n rest, 12 * t.toks.length ≤ n → Stops rest → term n (t.toks ++ rest) = .ok (t, rest))
    (n : Nat) (rest : List Token) (hn : 12 * (wrap t t.toks).length ≤ n + 4) (hr : NoParen rest) :
    unary n (wrap t t.toks ++ rest) = .ok (t, rest) := by
  by_cases hc : t.isCompound = true
  · simp only [wrap, hc, ite_true, List.length_cons, List.length_append, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    obtain ⟨a, as, h1, h2⟩ := toks_starts h
    have hw := whole hc n (.mark .rpar :: rest) (by omega) ⟨rfl, by decide, by decide⟩
    rw [h1] at hw ⊢
    have hl : list (n + 1) [] (a :: as ++ .mark .rpar :: rest) = .ok (([t], false), .mark .rpar :: rest) := by
      rw [List.cons_append] at hw ⊢
      rw [list]
      · simp [hw, Bind.bind, Except.bind, pure, Except.pure]
      · rintro toks e; injection e with e _; subst e; simp [starts] at h2
      · rintro toks e; injection e with e _; subst e; simp [starts] at h2
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hl ⊢
    simp [unary, primary, arguments, hl, expect, oneOrPool, tuple, Bind.bind, Except.bind, pure, Except.pure]
  · have hw : wrap t t.toks = t.toks := by simp [wrap, hc]
    rw [hw] at hn ⊢
    obtain ⟨a, as, h1, _, h3, h4⟩ := simple_starts h hc
    have hl : 1 ≤ t.toks.length := by simp [h1]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← simple hc n rest (by omega) hr, h1, List.cons_append, unary]
    · rintro toks e; injection e with e _; exact h3 e
    · rintro toks e; injection e with e _; exact h4 e

theorem negate_eq {a : Term} (h : (match a with | .val (.num _) => false | _ => true) = true) : negate a = .neg a := by
  unfold negate
  split
  · simp at h
  · rfl

theorem sharedName_eq {ts : List Term} (h : sharedName ts ≠ "") : ∀ t ∈ ts, t.name = sharedName ts := by
  cases ts with
  | nil => simp
  | cons t ts =>
    simp only [sharedName] at h ⊢
    split
    · rename_i ha
      intro t' ht
      rcases List.mem_cons.1 ht with rfl | ht
      · rfl
      · simpa using List.all_eq_true.1 ha t' ht
    · rename_i ha; simp [ha] at h

mutual
/-- How a term is read that needs no parentheses. -/
theorem primary_toks (t : Term) (h : wellFormed t = true) (hc : ¬ t.isCompound = true) (n : Nat) (rest : List Token)
    (hn : 12 * t.toks.length ≤ n + 6) (hr : NoParen rest) : primary n (t.toks ++ rest) = .ok (t, rest) := by
  match t with
  | .val .inf => 
    simp only [Term.toks, List.length_cons, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [primary]
  | .val .sup =>
    simp only [Term.toks, List.length_cons, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [primary]
  | .val (.str s) =>
    simp only [Term.toks, List.length_cons, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [primary]
  | .val (.num k) =>
    simp only [Term.isCompound, decide_eq_true_eq] at hc
    simp only [Term.toks, hc, ite_false, List.length_cons, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.cons_append, List.nil_append, primary]
    rw [show ((k.natAbs : Nat) : Int) = k by omega]
  | .val (.sym s) =>
    by_cases hs : s = ""
    · simp only [Term.toks, nameToks, hs, ite_true, List.length_cons, List.length_nil] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp [primary, arguments, list, expect, oneOrPool, tuple, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [Term.toks, nameToks, hs, ite_false, List.length_cons, List.length_nil] at hn ⊢
      exact primary_name (by omega) hr
  | .val (.fn _ _) => simp [wellFormed] at h
  | .var x =>
    simp only [Term.toks, List.length_cons, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [primary]
  | .abs a =>
    simp only [wellFormed] at h
    simp only [Term.toks, List.length_cons, List.length_append, List.length_nil] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := term_toks a h n (.mark .bar :: rest) (by omega) ⟨rfl, by decide, by decide⟩
    simp only [Term.toks, List.cons_append, List.append_assoc, List.nil_append]
    simp [primary, this, expect, Bind.bind, Except.bind, pure, Except.pure]
  | .fn f ts =>
    simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨_, h2⟩, h3⟩ := h
    by_cases hf : f = ""
    · subst hf
      by_cases h1 : ts.length = 1
      · obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := List.length_eq_one_iff.1 h1
        simp only [allWellFormed, Bool.and_true] at h3
        simp only [Term.toks, Term.allToks, h1, ite_true, decide_true, Bool.and_self, List.nil_append, List.length_cons,
          List.length_append, List.length_nil] at hn ⊢
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have := term_toks t h3 (n + 2) (.mark .comma :: .mark .rpar :: rest) (by omega) ⟨rfl, by decide, by decide⟩
        obtain ⟨a, as, e1, e2⟩ := toks_starts h3
        have hl : list (n + 3) [] (t.toks ++ .mark .comma :: .mark .rpar :: rest) = .ok (([t], true), .mark .rpar :: rest) := by
          rw [e1, List.cons_append] at this ⊢
          rw [list]
          · simp [this, list, Bind.bind, Except.bind]
          · rintro toks e; injection e with e _; subst e; simp [starts] at e2
          · rintro toks e; injection e with e _; subst e; simp [starts] at e2
        simp only [List.cons_append, List.append_assoc, List.nil_append]
        simp [primary, arguments, hl, expect, oneOrPool, tuple, Bind.bind, Except.bind, pure, Except.pure]
      · simp only [Term.toks, h1, ite_true, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false,
          List.nil_append, List.append_nil, List.length_cons, List.length_append, List.length_nil] at hn ⊢
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hl := list_toks ts h3 (by simpa using h2) n [] .rpar rest (.inl rfl) (by omega)
        simp only [List.cons_append, List.append_assoc, List.nil_append]
        have ht : tuple (ts, false) = .fn "" ts := by
          unfold tuple
          split
          · rename_i e; simp only [Prod.mk.injEq] at e; rw [e.1] at h1; simp at h1
          · rename_i e; simp only [Prod.mk.injEq] at e; rw [e.1] at h2; simp at h2
          · rename_i e; simp only [Prod.mk.injEq] at e; rw [e.1]
        simp [primary, arguments, hl, expect, oneOrPool, ht, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [Term.toks, hf, ite_false, decide_false, Bool.false_and, Bool.false_eq_true, List.cons_append,
        List.nil_append, List.append_nil, List.length_cons, List.length_append, List.length_nil] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hl := list_toks ts h3 (by simpa using h2) n [] .rpar rest (.inl rfl) (by omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      simp [primary, arguments, hl, expect, oneOrPool, call, h2, Bind.bind, Except.bind, pure, Except.pure]
  | .pool ts =>
    simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    have ho : oneOrPool ts = .pool ts := by
      unfold oneOrPool
      split
      · simp at h
      · rfl
    by_cases hf : sharedName ts = ""
    case neg =>
      simp only [Term.toks, hf, ite_false, List.length_cons, List.length_append, List.length_nil] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨parts, h1, h2, h3⟩ := parts_toks ts h.2 (by intro e; rw [e] at h; simp at h) _ hf (sharedName_eq hf) n [] rest
        (by omega)
      simp only [List.cons_append, List.append_assoc, List.nil_append, List.reverse_nil] at h1 ⊢
      simp [primary, h1, h2, h3, ho, Bind.bind, Except.bind, pure, Except.pure]
    simp only [Term.toks, hf, ite_true, List.length_cons, List.length_append, List.length_nil] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ha := arguments_toks ts h.2 (by intro e; rw [e] at h; simp at h) n [] rest (by omega)
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    have hm : ts.map (tuple ∘ fun t => ([t], false)) = ts := by
      have : (tuple ∘ fun t => ([t], false)) = id := by funext t; rfl
      rw [this, List.map_id]
    simp [primary, ha, hm, ho, Bind.bind, Except.bind, pure, Except.pure]
  | .bin .. | .neg _ | .compl _ | .range .. => simp [Term.isCompound] at hc
termination_by (sizeOf t, 0)

theorem operand_toks (t : Term) (h : wellFormed t = true) (n : Nat) (rest : List Token)
    (hn : 12 * (wrap t t.toks).length ≤ n + 4) (hr : NoParen rest) : unary n (wrap t t.toks ++ rest) = .ok (t, rest) :=
  unary_wrap h (fun hc n rest hn hr => primary_toks t h hc n rest hn hr) (fun _ n rest hn hr => term_toks t h n rest hn hr)
    n rest hn hr
termination_by (sizeOf t, 2)

theorem term_toks (t : Term) (h : wellFormed t = true) (n : Nat) (rest : List Token)
    (hn : 12 * t.toks.length ≤ n) (hr : Stops rest) : term n (t.toks ++ rest) = .ok (t, rest) := by
  -- It is enough to read it as one operand, perhaps with a sign.
  have one (n : Nat) (hn : 1 ≤ n) (hu : unary (n + 1) (t.toks ++ rest) = .ok (t, rest)) :
      term (n + 3) (t.toks ++ rest) = .ok (t, rest) := by
    have hl : level (n + 2) 1 (t.toks ++ rest) = .ok (t, rest) := by
      simp [level, hu, more_stops (Nat.le_add_left 1 n) hr.binary, Bind.bind, Except.bind]
    rw [term, hl]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    split
    · exact absurd rfl hr.2.1
    · rfl
  by_cases hc : t.isCompound = true
  · match t with
    | .val (.num k) =>
      simp only [Term.isCompound, decide_eq_true_eq] at hc
      simp only [Term.toks, hc, ite_true, List.length_cons, List.length_nil] at hn one ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      refine one (n + 2) (by omega) ?_
      simp only [List.cons_append, List.nil_append, unary, primary, Bind.bind, Except.bind, pure, Except.pure, negate]
      rw [show -((k.natAbs : Nat) : Int) = k by omega]
    | .neg a =>
      simp only [wellFormed, Bool.and_eq_true] at h
      simp only [Term.toks, List.length_cons] at hn one ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      refine one (n + 1) (by omega) ?_
      have := operand_toks a h.1 (n + 1) rest (by omega) hr.noParen
      simp [unary, this, negate_eq h.2, Bind.bind, Except.bind, pure, Except.pure]
    | .compl a =>
      simp only [wellFormed] at h
      simp only [Term.toks, List.length_cons] at hn one ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      refine one (n + 1) (by omega) ?_
      have := operand_toks a h (n + 1) rest (by omega) hr.noParen
      simp [unary, this, Bind.bind, Except.bind, pure, Except.pure]
    | .bin op a b =>
      simp only [wellFormed, Bool.and_eq_true] at h
      simp only [Term.toks, List.length_cons, List.length_append] at hn ⊢
      obtain ⟨l, hl, hl1⟩ := binary_op op
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h1 := operand_toks a h.1 (n + 3) (.mark op.mark :: (wrap b b.toks ++ rest)) (by omega)
        (by cases op <;> simp [NoParen, Op.mark])
      have h2 := operand_toks b h.2 (n + 1) rest (by omega) hr.noParen
      have h3 : ∀ least, level (n + 2) least (wrap b b.toks ++ rest) = .ok (b, rest) := by
        intro least
        simp [level, h2, more_stops (Nat.le_add_left 1 n) hr.binary, Bind.bind, Except.bind]
      have h4 : level (n + 4) 1 (wrap a a.toks ++ .mark op.mark :: (wrap b b.toks ++ rest)) = .ok (.bin op a b, rest) := by
        have : ¬ l < 1 := by omega
        simp only [level, h1, Bind.bind, Except.bind]
        rw [more]
        simp only [hl, this, ite_false, h3, Bind.bind, Except.bind]
        exact more_stops (by omega) hr.binary
      rw [List.append_assoc, List.cons_append, term, h4]
      simp only [Bind.bind, Except.bind, pure, Except.pure]
      split
      · exact absurd rfl hr.2.1
      · rfl
    | .range a b =>
      simp only [wellFormed, Bool.and_eq_true] at h
      simp only [Term.toks, List.length_cons, List.length_append] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h1 := operand_toks a h.1 (n + 2) (.mark .dots :: (wrap b b.toks ++ rest)) (by omega) (by simp [NoParen])
      have h2 := operand_toks b h.2 (n + 2) rest (by omega) hr.noParen
      have h3 : level (n + 3) 1 (wrap a a.toks ++ .mark .dots :: (wrap b b.toks ++ rest)) =
          .ok (a, .mark .dots :: (wrap b b.toks ++ rest)) := by
        simp only [level, h1, Bind.bind, Except.bind]
        exact more_stops (by omega) (by rintro m tl e; injection e with e _; injection e with e; subst e; rfl)
      have h4 : level (n + 3) 1 (wrap b b.toks ++ rest) = .ok (b, rest) := by
        simp only [level, h2, Bind.bind, Except.bind]
        exact more_stops (by omega) hr.binary
      rw [List.append_assoc, List.cons_append, term, h3]
      simp [h4, Bind.bind, Except.bind, pure, Except.pure]
    | .val .inf | .val .sup | .val (.sym _) | .val (.str _) | .val (.fn _ _) | .var _ | .fn .. | .abs _ | .pool _ =>
      simp [Term.isCompound] at hc
  · obtain ⟨a, as, h1, _, h3, h4⟩ := simple_starts h hc
    have hl : 1 ≤ t.toks.length := by simp [h1]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    refine one (n + 1) (by omega) ?_
    have := primary_toks t h hc (n + 1) rest (by omega) hr.noParen
    rw [← this, h1, List.cons_append, unary]
    · rintro toks e; injection e with e _; exact h3 e
    · rintro toks e; injection e with e _; exact h4 e
termination_by (sizeOf t, 1)

theorem list_toks (ts : List Term) (h : allWellFormed ts = true) (hne : ts ≠ []) (n : Nat) (done : List Term)
    (m : Mark) (rest : List Token) (hm : m = .rpar ∨ m = .semicolon) (hn : 12 * (Term.allToks .comma ts).length + 1 ≤ n) :
    list n done (Term.allToks .comma ts ++ .mark m :: rest) = .ok ((done.reverse ++ ts, false), .mark m :: rest) := by
  match ts with
  | [] => exact absurd rfl hne
  | t :: ts =>
    simp only [allWellFormed, Bool.and_eq_true] at h
    obtain ⟨a, as, e1, e2⟩ := toks_starts h.1
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have open_ : ∀ toks, list (n + 1) done (t.toks ++ toks) = (do
        let (t, toks) ← term n (t.toks ++ toks)
        match toks with
        | .mark .comma :: toks => list n (t :: done) toks
        | toks => return (((t :: done).reverse, false), toks)) := by
      intro toks
      rw [e1, List.cons_append, list]
      · rfl
      · rintro toks e; injection e with e _; subst e; simp [starts] at e2
      · rintro toks e; injection e with e _; subst e; simp [starts] at e2
    match hts : ts with
    | [] =>
      simp only [Term.allToks] at hn ⊢
      have := term_toks t h.1 n (.mark m :: rest) (by omega)
        (by rcases hm with rfl | rfl <;> exact ⟨rfl, by decide, by decide⟩)
      rw [open_, this]
      rcases hm with rfl | rfl <;> simp [Bind.bind, Except.bind, pure, Except.pure]
    | t' :: ts =>
      simp only [Term.allToks, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hn ⊢
      have h1 := term_toks t h.1 n (.mark .comma :: (Term.allToks .comma (t' :: ts) ++ .mark m :: rest)) (by omega)
        ⟨rfl, by decide, by decide⟩
      have h2 := list_toks (t' :: ts) h.2 (by simp) n (t :: done) m rest hm (by omega)
      rw [open_, h1]
      simp [h2, Bind.bind, Except.bind]
termination_by (sizeOf ts, 0)

theorem arguments_toks (ts : List Term) (h : allWellFormed ts = true) (hne : ts ≠ []) (n : Nat)
    (done : List (List Term × Bool)) (rest : List Token) (hn : 12 * (Term.allToks .semicolon ts).length + 2 ≤ n) :
    arguments n done (Term.allToks .semicolon ts ++ .mark .rpar :: rest) =
      .ok (done.reverse ++ ts.map fun t => ([t], false), rest) := by
  match ts with
  | [] => exact absurd rfl hne
  | t :: ts =>
    simp only [allWellFormed, Bool.and_eq_true] at h
    obtain ⟨a, as, e1, e2⟩ := toks_starts h.1
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have one : ∀ m tl, (m = .rpar ∨ m = .semicolon) → term n (t.toks ++ .mark m :: tl) = .ok (t, .mark m :: tl) →
        list (n + 1) [] (t.toks ++ .mark m :: tl) = .ok (([t], false), .mark m :: tl) := by
      intro m tl hm ht
      rw [e1, List.cons_append] at ht ⊢
      rw [list]
      · rcases hm with rfl | rfl <;> simp [ht, Bind.bind, Except.bind, pure, Except.pure]
      · rintro toks e; injection e with e _; subst e; simp [starts] at e2
      · rintro toks e; injection e with e _; subst e; simp [starts] at e2
    match hts : ts with
    | [] =>
      simp only [Term.allToks] at hn ⊢
      have := one .rpar rest (.inl rfl) (term_toks t h.1 n _ (by omega) ⟨rfl, by decide, by decide⟩)
      simp [arguments, this, expect, Bind.bind, Except.bind, pure, Except.pure]
    | t' :: ts =>
      simp only [Term.allToks, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hn ⊢
      have h1 := one .semicolon (Term.allToks .semicolon (t' :: ts) ++ .mark .rpar :: rest) (.inr rfl)
        (term_toks t h.1 n _ (by omega) ⟨rfl, by decide, by decide⟩)
      have h2 := arguments_toks (t' :: ts) h.2 (by simp) (n + 1) (([t], false) :: done) rest (by omega)
      rw [arguments, h1]
      simp only [Bind.bind, Except.bind]
      rw [h2]
      simp
termination_by (sizeOf ts, 0)

/-- One part of a pool of terms with the same name. -/
theorem part_toks (t : Term) (h : wellFormed t = true) (f : String) (hf : f ≠ "") (hs : t.name = f) (n : Nat) (m : Mark)
    (rest : List Token) (hm : m = .rpar ∨ m = .semicolon) (hn : 12 * t.partToks.length + 1 ≤ n) :
    ∃ p, list n [] (t.partToks ++ .mark m :: rest) = .ok (p, .mark m :: rest) ∧ call f p = t ∧ p.2 = false := by
  match t with
  | .fn g ts =>
    simp only [Term.name] at hs
    subst hs
    simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Term.partToks] at hn ⊢
    have := list_toks ts h.2 (by simpa using h.1.2) n [] m rest hm hn
    exact ⟨_, this, by simp [call, h.1.2], rfl⟩
  | .val (.sym s) =>
    simp only [Term.name] at hs
    subst hs
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨([], false), by rcases hm with rfl | rfl <;> simp [Term.partToks, list], rfl, rfl⟩
  | .val .inf | .val .sup | .val (.num _) | .val (.str _) | .val (.fn _ _) | .var _ | .abs _ | .pool _ | .bin .. | .neg _
  | .compl _ | .range .. => exact absurd hs.symm hf
termination_by (sizeOf t, 0)

theorem parts_toks (ts : List Term) (h : allWellFormed ts = true) (hne : ts ≠ []) (f : String) (hf : f ≠ "")
    (hs : ∀ t ∈ ts, t.name = f) (n : Nat) (done : List (List Term × Bool)) (rest : List Token)
    (hn : 12 * (Term.partsToks ts).length + 2 ≤ n) :
    ∃ parts, arguments n done (Term.partsToks ts ++ .mark .rpar :: rest) = .ok (done.reverse ++ parts, rest) ∧
      parts.map (call f) = ts ∧ parts.any (·.2) = false := by
  match ts with
  | [] => exact absurd rfl hne
  | t :: ts =>
    simp only [allWellFormed, Bool.and_eq_true] at h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    match hts : ts with
    | [] =>
      simp only [Term.partsToks] at hn ⊢
      obtain ⟨p, h1, h2, h3⟩ := part_toks t h.1 f hf (hs t (by simp)) n .rpar rest (.inl rfl) (by omega)
      exact ⟨[p], by simp [arguments, h1, expect, Bind.bind, Except.bind, pure, Except.pure], by simp [h2], by simp [h3]⟩
    | t' :: ts =>
      simp only [Term.partsToks, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hn ⊢
      obtain ⟨p, h1, h2, h3⟩ := part_toks t h.1 f hf (hs t (by simp)) n .semicolon
        (Term.partsToks (t' :: ts) ++ .mark .rpar :: rest) (.inr rfl) (by omega)
      obtain ⟨ps, h4, h5, h6⟩ := parts_toks (t' :: ts) h.2 (by simp) f hf (fun t ht => hs t (by simp [ht])) n (p :: done) rest
        (by omega)
      refine ⟨p :: ps, ?_, by simp [h2, h5], by rw [List.any_cons, h3, h6]; rfl⟩
      rw [arguments, h1]
      simp only [Bind.bind, Except.bind]
      rw [h4]
      simp
termination_by (sizeOf ts, 0)
end

theorem terms_toks (ts : List Term) (h : allWellFormed ts = true) (hne : ts ≠ []) (n : Nat) (done : List Term)
    (rest : List Token) (hn : 12 * (Term.allToks .comma ts).length + 1 ≤ n) (hr : Stops rest)
    (hc : ∀ tl, rest ≠ .mark .comma :: tl) :
    terms n done (Term.allToks .comma ts ++ rest) = .ok (done.reverse ++ ts, rest) := by
  induction ts generalizing n done with
  | nil => exact absurd rfl hne
  | cons t ts ih =>
    simp only [allWellFormed, Bool.and_eq_true] at h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    match hts : ts with
    | [] =>
      simp only [Term.allToks] at hn ⊢
      rw [terms, term_toks t h.1 n rest (by omega) hr]
      simp [Bind.bind, Except.bind, pure, Except.pure]
    | t' :: ts =>
      simp only [Term.allToks, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hn ⊢
      have h1 := term_toks t h.1 n (.mark .comma :: (Term.allToks .comma (t' :: ts) ++ rest)) (by omega)
        ⟨rfl, by decide, by decide⟩
      have h2 := ih h.2 (by simp) n (t :: done) (by omega)
      simp [terms, h1, h2, Bind.bind, Except.bind]

end Grounding.Parse
