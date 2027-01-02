import Grounding.LexShown
import Grounding.TermShown

/-!
# Shown programs are read as they were

`task_shown` proves that the checker reads the text that `Task.shown` gives as the very same program. So this text says all
about what the checker has read, whatever the source looked like. That takes no trust in the parser: only in `Show.lean`.
-/

namespace Grounding.Parse

/-! ## What follows, and what comes first -/

/-- What comes after a literal. -/
def Ends : List Token → Prop
  | .mark m :: _ => m = .comma ∨ m = .semicolon ∨ m = .colon ∨ m = .dot ∨ m = .rbrace ∨ m = .implied
  | _ => False

theorem Ends.eq {rest : List Token} (h : Ends rest) : ∃ m tl, rest = .mark m :: tl ∧
    (m = .comma ∨ m = .semicolon ∨ m = .colon ∨ m = .dot ∨ m = .rbrace ∨ m = .implied) := by
  unfold Ends at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · exact h.elim

theorem Ends.stops {rest : List Token} (h : Ends rest) : Stops rest := by
  obtain ⟨m, tl, rfl, h⟩ := h.eq
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide, by decide⟩

theorem Ends.sees {rest : List Token} (h : Ends rest) : seesAggregate rest = false := by
  obtain ⟨m, tl, rfl, h⟩ := h.eq
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem stops_rel (rel : Rel) (tl : List Token) : Stops (.mark rel.mark :: tl) := by
  cases rel <;> exact ⟨rfl, by decide, by decide⟩

theorem sees_rel (rel : Rel) (tl : List Token) : seesAggregate (.mark rel.mark :: tl) = false := by cases rel <;> rfl

theorem relation_mark (rel : Rel) : relation rel.mark = some rel := by cases rel <;> rfl

theorem flip_flip (rel : Rel) : rel.flip.flip = rel := by cases rel <;> rfl

theorem starts_sees {a : Token} {as : List Token} (h : starts a = true) : seesAggregate (a :: as) = false := by
  unfold seesAggregate
  split <;> first | rfl | (rename_i e; injection e with e _; subst e; simp [starts] at h)

theorem signs_toks (s : Sign) {a : Token} (h : a ≠ .not) (as : List Token) : signs (s.toks ++ a :: as) = (s, a :: as) := by
  cases s
  · show signs (a :: as) = _
    unfold signs; split <;> simp_all
  · show signs (.not :: a :: as) = _
    unfold signs; split <;> simp_all
  · rfl

theorem starts_not {a : Token} (h : starts a = true) : a ≠ .not := by rintro rfl; simp [starts] at h

/-- What a literal or an aggregate starts with. -/
def begins : Token → Bool
  | .not | .directive .count | .directive .sum | .directive .sumPlus | .directive .min | .directive .max => true
  | a => starts a

theorem begins_of_starts {a : Token} (h : starts a = true) : begins a = true := by
  unfold begins; split <;> first | rfl | exact h

theorem begins_mark {m : Mark} (h : begins (.mark m) = true) :
    m ≠ .comma ∧ m ≠ .semicolon ∧ m ≠ .colon ∧ m ≠ .dot ∧ m ≠ .rbrace := by
  cases m <;> simp_all [begins, starts]

theorem sign_begins (s : Sign) {a : Token} {as : List Token} (h : begins a = true) :
    ∃ b bs, s.toks ++ a :: as = b :: bs ∧ begins b = true := by
  cases s
  · exact ⟨a, as, rfl, h⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

/-! ## Lists with marks between -/

theorem joined_head {m : Mark} {l : List Token} {ls : List (List Token)} {a : Token} {as : List Token} (h : l = a :: as) :
    ∃ as', joined m (l :: ls) = a :: as' := by
  subst h
  cases ls with
  | nil => exact ⟨as, rfl⟩
  | cons b ls => exact ⟨_, rfl⟩

theorem length_le_joined {m : Mark} {l : List Token} {ls : List (List Token)} (h : l ∈ ls) :
    l.length ≤ (joined m ls).length := by
  induction ls with
  | nil => simp at h
  | cons b ls ih =>
    cases ls with
    | nil =>
      simp only [List.mem_singleton] at h
      simp [joined, h]
    | cons c ls =>
      simp only [joined, List.length_append, List.length_cons]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ih h; omega

/-- This is for any list in braces. -/
theorem upToBrace_joined {α} (read : List Token → Except (String × Nat) (α × List Token)) (toks : α → List Token) (es : List α)
    (h : ∀ e ∈ es, (∃ a as, toks e = a :: as ∧ a ≠ .mark .rbrace) ∧
      ∀ m tl, m = .semicolon ∨ m = .rbrace → read (toks e ++ .mark m :: tl) = .ok (e, .mark m :: tl))
    (n : Nat) (out : List α) (rest : List Token) (hn : (joined .semicolon (es.map toks)).length + 1 ≤ n) :
    upToBrace read n out (joined .semicolon (es.map toks) ++ .mark .rbrace :: rest) = .ok (out.reverse ++ es, rest) := by
  induction es generalizing n out with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [joined, upToBrace]
  | cons e es ih =>
    obtain ⟨⟨a, as, h1, h2⟩, h3⟩ := h e (by simp)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have open_ : ∀ tl, upToBrace read (n + 1) out (toks e ++ tl) = (do
        let (a, toks) ← read (toks e ++ tl)
        match toks with
        | .mark .semicolon :: toks => upToBrace read n (a :: out) toks
        | toks => return ((a :: out).reverse, ← expect .rbrace toks)) := by
      intro tl
      rw [h1, List.cons_append, upToBrace]
      · rfl
      · rintro toks e; injection e with e _; exact h2 e
    match es with
    | [] =>
      simp only [List.map_cons, List.map_nil, joined]
      rw [open_, h3 _ _ (.inr rfl)]
      simp [expect, Bind.bind, Except.bind, pure, Except.pure]
    | e' :: es =>
      simp only [List.map_cons, joined, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hn ⊢
      rw [open_, h3 _ _ (.inl rfl)]
      have := ih (fun e he => h e (by simp [he])) n (e :: out) (by simp only [List.map_cons]; omega)
      simp only [List.map_cons] at this
      simp [this, Bind.bind, Except.bind]

/-! ## Literals -/

theorem env_term {env : Env} (h : env.constants = none) (t : Term) : env.term t = t := by simp [Env.term, h]

theorem env_atom {env : Env} (h : env.constants = none) (t : Term) : env.atom t = t := by simp [Env.atom, h]

theorem chain_ends (env : Env) (sign : Sign) {n : Nat} (hn : 1 ≤ n) (left : Term) (out : List Lit) {rest : List Token}
    (hr : Ends rest) : chain env sign n left out rest = .ok (out, rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, tl, rfl, h⟩ := hr.eq
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [chain, relation]

theorem comparison_atom (env : Env) (he : env.constants = none) (sign : Sign) {n : Nat} (hn : 1 ≤ n) {t : Term}
    (h : isAtom t = true) {rest : List Token} (hr : Ends rest) :
    comparison env n sign t rest = .ok ([.atom sign t], rest) := by
  simp [comparison, chain_ends env sign hn _ _ hr, h, env_atom he, Bind.bind, Except.bind, pure, Except.pure]

theorem comparison_cmp (env : Env) (he : env.constants = none) {n : Nat} (a : Term) (rel : Rel) {b : Term}
    (h : wellFormed b = true) (hn : 12 * b.toks.length + 1 ≤ n) {rest : List Token} (hr : Ends rest) :
    comparison env n .pos a (.mark rel.mark :: (b.toks ++ rest)) = .ok ([.cmp a rel b], rest) := by
  obtain ⟨x, xs, h1, h2⟩ := toks_starts h
  have hl : 1 ≤ b.toks.length := by simp [h1]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : seesAggregate (b.toks ++ rest) = false := by rw [h1]; exact starts_sees h2
  have ht := term_toks b h n rest (by omega) hr.stops
  simp [comparison, chain, relation_mark, hs, ht, env_term he, chain_ends env .pos (show 1 ≤ n by omega) _ _ hr,
    Bind.bind, Except.bind, pure, Except.pure]

theorem lit_begins {l : Lit} (h : litOk l = true) : ∃ a as, l.toks = a :: as ∧ begins a = true := by
  cases l with
  | atom s t =>
    simp only [litOk, Bool.and_eq_true] at h
    obtain ⟨x, xs, h1, h2⟩ := toks_starts h.2
    simp only [Lit.toks, h1]
    exact sign_begins s (begins_of_starts h2)
  | cmp a rel b =>
    simp only [litOk, Bool.and_eq_true] at h
    obtain ⟨x, xs, h1, h2⟩ := toks_starts h.1
    simp only [Lit.toks, h1]
    exact ⟨x, _, rfl, begins_of_starts h2⟩

/-- How a literal is read that starts with a term. -/
theorem literal_term (env : Env) (n : Nat) (s : Sign) {a : Token} (as : List Token) (h : starts a = true) :
    literal env n (s.toks ++ a :: as) = (do
      let (left, toks) ← term n (a :: as)
      if seesAggregate toks then fail "an aggregate in a condition isn't supported" toks
      comparison env n s left toks) := by
  simp only [literal, signs_toks s (starts_not h)]
  split
  · rename_i e; injection e with e _; subst e; simp [starts] at h
  · rename_i e; injection e with e _; subst e; simp [starts] at h
  · simp [starts_sees h, Bind.bind, Except.bind, pure, Except.pure]

theorem literal_toks (env : Env) (he : env.constants = none) {l : Lit} (h : litOk l = true) {n : Nat}
    (hn : 12 * l.toks.length + 1 ≤ n) {rest : List Token} (hr : Ends rest) :
    literal env n (l.toks ++ rest) = .ok ([l], rest) := by
  cases l with
  | atom s t =>
    simp only [litOk, Bool.and_eq_true] at h
    simp only [Lit.toks, List.length_append] at hn
    obtain ⟨x, xs, h1, h2⟩ := toks_starts h.2
    have ht := term_toks t h.2 n rest (by omega) hr.stops
    rw [h1, List.cons_append] at ht
    simp only [Lit.toks, List.append_assoc, h1, List.cons_append]
    rw [literal_term env n s _ h2, ht]
    simp [hr.sees, comparison_atom env he s (show 1 ≤ n by omega) h.1 hr, Bind.bind, Except.bind, pure, Except.pure]
  | cmp a rel b =>
    simp only [litOk, Bool.and_eq_true] at h
    simp only [Lit.toks, List.length_append, List.length_cons] at hn
    obtain ⟨x, xs, h1, h2⟩ := toks_starts h.1
    have ht := term_toks a h.1 n (.mark rel.mark :: (b.toks ++ rest)) (by omega) (stops_rel rel _)
    rw [h1, List.cons_append] at ht
    simp only [Lit.toks, List.append_assoc, h1, List.cons_append]
    have := literal_term env n .pos (xs ++ .mark rel.mark :: (b.toks ++ rest)) h2
    simp only [Sign.toks, List.nil_append] at this
    rw [this, ht]
    simp [sees_rel, comparison_cmp env he a rel h.2 (show 12 * b.toks.length + 1 ≤ n by omega) hr,
      Bind.bind, Except.bind, pure, Except.pure]

/-! ## Conditions -/

/-- What comes after an element, of a list in braces or of a disjunction. -/
def ListEnds (m : Mark) : Prop := m = .semicolon ∨ m = .rbrace ∨ m = .implied ∨ m = .dot

theorem ListEnds.of {m : Mark} (h : m = .semicolon ∨ m = .rbrace) : ListEnds m := h.elim .inl fun h => .inr (.inl h)

theorem literals_joined (env : Env) (he : env.constants = none) (cond : List Lit) (h : ∀ l ∈ cond, litOk l = true)
    (hne : cond ≠ []) (d n : Nat) (out : List Lit) (m : Mark) (tl : List Token)
    (hd : 12 * (joined .comma (cond.map Lit.toks)).length + 1 ≤ d) (hn : (joined .comma (cond.map Lit.toks)).length ≤ n)
    (hm : ListEnds m) :
    literals env d n out (joined .comma (cond.map Lit.toks) ++ .mark m :: tl) = .ok (out.reverse ++ cond, .mark m :: tl) := by
  induction cond generalizing n out with
  | nil => exact absurd rfl hne
  | cons l cond ih =>
    have hl := h l (by simp)
    obtain ⟨a, as, h1, _⟩ := lit_begins hl
    have h1' : 1 ≤ l.toks.length := by simp [h1]
    match cond with
    | [] =>
      simp only [List.map_cons, List.map_nil, joined] at hd hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [literals, literal_toks env he hl hd (by rcases hm with rfl | rfl | rfl | rfl <;> simp [Ends])]
      rcases hm with rfl | rfl | rfl | rfl <;> simp [Bind.bind, Except.bind, pure, Except.pure]
    | l' :: cond =>
      simp only [List.map_cons, joined, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hd hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [literals, literal_toks env he hl (by omega) (by simp [Ends])]
      have := ih (fun l hl => h l (by simp [hl])) (by simp) n (l :: out) (by simp only [List.map_cons]; omega)
        (by simp only [List.map_cons]; omega)
      simp only [List.map_cons] at this
      simp [this, Bind.bind, Except.bind]

theorem condition_toks (env : Env) (he : env.constants = none) {cond : List Lit} (h : ∀ l ∈ cond, litOk l = true) {n : Nat}
    (hn : 12 * (condToks cond).length + 1 ≤ n) {m : Mark} (tl : List Token) (hm : ListEnds m) :
    condition env n (condToks cond ++ .mark m :: tl) = .ok (cond, .mark m :: tl) := by
  cases cond with
  | nil => rcases hm with rfl | rfl | rfl | rfl <;> simp [condToks, condition]
  | cons l cond =>
    obtain ⟨a, as, h1, h2⟩ := lit_begins (h l (by simp))
    simp only [condToks, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons, List.cons_append] at hn ⊢
    have hl := literals_joined env he (l :: cond) h (by simp) n n [] m tl (by omega) (by omega) hm
    simp only [List.map_cons] at hl ⊢
    obtain ⟨as', h3⟩ := joined_head (m := .comma) (ls := cond.map Lit.toks) h1
    rw [h3, List.cons_append] at hl ⊢
    rw [condition]
    · simpa using hl
    · rintro toks e; injection e with e _; subst e; exact absurd rfl (begins_mark h2).2.1
    · rintro toks e; injection e with e _; subst e; exact absurd rfl (begins_mark h2).2.2.2.2

theorem condToks_stops (cond : List Lit) {m : Mark} (tl : List Token) (hm : ListEnds m) :
    Stops (condToks cond ++ .mark m :: tl) ∧ ∀ tl', condToks cond ++ .mark m :: tl ≠ .mark .comma :: tl' := by
  cases cond with
  | nil => rcases hm with rfl | rfl | rfl | rfl <;> simp [condToks, Stops, binary]
  | cons l cond => simp [condToks, Stops, binary]

/-! ## Elements -/

theorem allOk {α} {p : α → Bool} {l : List α} (h : l.all p = true) : ∀ a ∈ l, p a = true := List.all_eq_true.1 h

theorem choiceElement_toks (env : Env) (he : env.constants = none) {e : Element} (h : elementOk e = true) {n : Nat}
    (hn : 12 * e.toks.length + 1 ≤ n) :
    (∃ a as, e.toks = a :: as ∧ a ≠ .mark .rbrace) ∧
      ∀ m tl, ListEnds m → choiceElement env n (e.toks ++ .mark m :: tl) = .ok (e, .mark m :: tl) := by
  obtain ⟨t, cond⟩ := e
  simp only [elementOk, Bool.and_eq_true] at h
  simp only [Element.toks, List.length_append] at hn ⊢
  obtain ⟨x, xs, h1, h2⟩ := toks_starts h.1.2
  refine ⟨⟨x, xs ++ condToks cond, by rw [h1]; rfl, by rintro rfl; simp [starts] at h2⟩, ?_⟩
  intro m tl hm
  have ht := term_toks t h.1.2 n (condToks cond ++ .mark m :: tl) (by omega) (condToks_stops cond tl hm).1
  have hc := condition_toks env he (allOk h.2) (n := n) (by omega) tl hm
  simp [choiceElement, ht, hc, h.1.1, env_atom he, Bind.bind, Except.bind, pure, Except.pure]

theorem allToks_starts {m : Mark} {t : Term} {ts : List Term} (h : wellFormed t = true) :
    ∃ a as, Term.allToks m (t :: ts) = a :: as ∧ starts a = true := by
  obtain ⟨x, xs, h1, h2⟩ := toks_starts h
  cases ts with
  | nil => exact ⟨x, xs, by simp [Term.allToks, h1], h2⟩
  | cons t' ts => exact ⟨x, _, by rw [Term.allToks, h1, List.cons_append], h2⟩

theorem tupleMember_toks (env : Env) (he : env.constants = none) {e : Element} (h : memberOk e = true) {n : Nat}
    (hn : 12 * e.tupleToks.length + 1 ≤ n) :
    (∃ a as, e.tupleToks = a :: as ∧ a ≠ .mark .rbrace) ∧
      ∀ m tl, m = .semicolon ∨ m = .rbrace → tupleMember env n (e.tupleToks ++ .mark m :: tl) = .ok (e, .mark m :: tl) := by
  obtain ⟨t, cond⟩ := e
  have hid : (fun t => env.term t) = id := by funext t; exact env_term he t
  simp only [memberOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i f ts
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨rfl, h2⟩ := h2
    cases ts with
    | nil =>
      cases cond with
      | nil =>
        refine ⟨⟨_, _, rfl, by decide⟩, ?_⟩
        intro m tl hm
        rcases hm with rfl | rfl <;>
          simp [Element.tupleToks, tupleMember, condition, Bind.bind, Except.bind, pure, Except.pure]
      | cons l cond =>
        have e1 : Element.tupleToks ⟨.fn "" [], l :: cond⟩ = condToks (l :: cond) := by simp [Element.tupleToks, Term.allToks]
        rw [e1] at hn ⊢
        refine ⟨⟨_, _, by simp only [condToks, List.isEmpty_cons, Bool.false_eq_true, ite_false]; rfl, by decide⟩, ?_⟩
        intro m tl hm
        have hc := condition_toks env he (allOk h1) hn tl (.of hm)
        have e2 : ∃ tl', condToks (l :: cond) = .mark .colon :: tl' := ⟨_, by simp [condToks]; rfl⟩
        obtain ⟨tl', e2⟩ := e2
        rw [e2, List.cons_append] at hc ⊢
        simp [tupleMember, hc, Bind.bind, Except.bind, pure, Except.pure]
    | cons t ts =>
      have e1 : Element.tupleToks ⟨.fn "" (t :: ts), cond⟩ = Term.allToks .comma (t :: ts) ++ condToks cond := by
        simp [Element.tupleToks]
      rw [e1] at hn ⊢
      simp only [List.length_append] at hn
      have hw : wellFormed t = true := by simp only [allWellFormed, Bool.and_eq_true] at h2; exact h2.1
      obtain ⟨x, xs, h3, h4⟩ := allToks_starts (m := .comma) (ts := ts) hw
      refine ⟨⟨x, xs ++ condToks cond, by rw [h3]; rfl, by rintro rfl; simp [starts] at h4⟩, ?_⟩
      intro m tl hm
      have hs := condToks_stops cond tl (.of hm)
      have ht := terms_toks (t :: ts) h2 (by simp) n [] (condToks cond ++ .mark m :: tl) (by omega) hs.1 hs.2
      have hc := condition_toks env he (allOk h1) (n := n) (by omega) tl (.of hm)
      rw [List.append_assoc]
      rw [h3, List.cons_append] at ht ⊢
      unfold tupleMember
      split
      · rename_i e; injection e with e _; subst e; simp [starts] at h4
      · simp [ht, hc, hid, Bind.bind, Except.bind, pure, Except.pure]
  · simp at h2

/-! ## Aggregates -/

/-- What comes after a part of a body. -/
def BodyEnds : List Token → Prop
  | .mark m :: _ => m = .comma ∨ m = .dot ∨ m = .semicolon ∨ m = .colon
  | _ => False

theorem BodyEnds.eq {rest : List Token} (h : BodyEnds rest) : ∃ m tl, rest = .mark m :: tl ∧
    (m = .comma ∨ m = .dot ∨ m = .semicolon ∨ m = .colon) := by
  unfold BodyEnds at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · exact h.elim

theorem BodyEnds.ends {rest : List Token} (h : BodyEnds rest) : Ends rest := by
  obtain ⟨m, tl, rfl, h⟩ := h.eq
  rcases h with rfl | rfl | rfl | rfl <;> simp [Ends]

theorem guard_none (env : Env) (n : Nat) {rest : List Token} (h : BodyEnds rest) : guard env n rest = .ok ([], rest) := by
  obtain ⟨m, tl, rfl, h⟩ := h.eq
  rcases h with rfl | rfl | rfl | rfl <;> simp [guard, relation, endsBody]

theorem guard_some (env : Env) (he : env.constants = none) {n : Nat} (rel : Rel) {t : Term} (h : wellFormed t = true)
    (hn : 12 * t.toks.length ≤ n) {rest : List Token} (hr : BodyEnds rest) :
    guard env n (.mark rel.mark :: (t.toks ++ rest)) = .ok ([(rel, t)], rest) := by
  simp [guard, relation_mark, term_toks t h n rest hn hr.ends.stops, env_term he, Bind.bind, Except.bind, pure, Except.pure]

theorem aggregate_toks (env : Env) (he : env.constants = none) (n : Nat) (sign : Sign) (left right : List (Rel × Term))
    (fold : Fold) (hf : fold ≠ .all) {es : List Element} (h : ∀ e ∈ es, memberOk e = true) (after rest : List Token)
    (hn : 12 * (joined .semicolon (es.map Element.tupleToks)).length + 1 ≤ n) (hg : guard env n after = .ok (right, rest)) :
    aggregate env n sign left (.directive fold.directive :: (braces (es.map Element.tupleToks) ++ after)) =
      .ok (⟨sign, fold, es, left ++ right⟩, rest) := by
  have hb := upToBrace_joined (tupleMember env n) Element.tupleToks es (fun e he' =>
    tupleMember_toks env he (h e he') (by
      have := length_le_joined (m := .semicolon) (List.mem_map_of_mem (f := Element.tupleToks) he')
      omega)) n [] after (by omega)
  cases fold <;> first | exact absurd rfl hf | skip
  all_goals
    simp [aggregate, Fold.directive, braces, expect, hb, hg, Bind.bind, Except.bind, pure, Except.pure]

/-! ## Bodies -/

abbrev Part := Lit ⊕ Agg

def Part.toks : Part → List Token
  | .inl l => l.toks
  | .inr a => a.toks

def Part.ok : Part → Bool
  | .inl l => litOk l
  | .inr a => aggOk a

def Part.lits : Part → List Lit
  | .inl l => [l]
  | .inr _ => []

def Part.aggs : Part → List Agg
  | .inl _ => []
  | .inr a => [a]

theorem sees_directive (fold : Fold) (tl : List Token) : seesAggregate (.directive fold.directive :: tl) = true := by
  cases fold <;> rfl

theorem begins_directive (fold : Fold) : begins (.directive fold.directive) = true := by cases fold <;> rfl

theorem agg_begins {a : Agg} (h : aggOk a = true) : ∃ x xs, a.toks = x :: xs ∧ begins x = true := by
  obtain ⟨sign, fold, es, guards⟩ := a
  simp only [aggOk, Bool.and_eq_true] at h
  match guards with
  | [] =>
    simp only [Agg.toks]
    exact sign_begins sign (begins_directive fold)
  | [(rel, t)] =>
    simp only [Agg.toks, List.cons_append]
    exact sign_begins sign (begins_directive fold)
  | (rel, t) :: (rel', t') :: _ =>
    have ht : wellFormed t = true := by have := h.1.2; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.1
    obtain ⟨x, xs, h1, h2⟩ := toks_starts ht
    simp only [Agg.toks, h1, List.cons_append]
    exact sign_begins sign (begins_of_starts h2)

theorem part_begins {p : Part} (h : p.ok = true) : ∃ x xs, p.toks = x :: xs ∧ begins x = true := by
  cases p with
  | inl l => exact lit_begins h
  | inr a => exact agg_begins h

/-- How a part of a body is read that starts with a term. -/
theorem bodyPart_term (env : Env) (n : Nat) (s : Sign) {a : Token} {as rest : List Token} {left : Term} (h : starts a = true)
    (ht : term n (a :: as) = .ok (left, rest)) (hs : seesAggregate rest = false) :
    bodyPart env n (s.toks ++ a :: as) =
      match (generalizing := false) rest with
      | .mark m :: rest' => match relation m with
        | some rel =>
          if seesAggregate rest' then (do
            let (a, toks) ← aggregate env n s [(rel.flip, env.term left)] rest'
            return (([], [a]), toks))
          else (do
            let (ls, toks) ← comparison env n s left rest
            return ((ls, []), toks))
        | none => (do
            let (ls, toks) ← comparison env n s left rest
            return ((ls, []), toks))
      | rest => (do
            let (ls, toks) ← comparison env n s left rest
            return ((ls, []), toks)) := by
  simp only [bodyPart, signs_toks s (starts_not h), starts_sees h, Bool.false_eq_true, ite_false]
  split
  · rename_i e; injection e with e _; subst e; simp [starts] at h
  · rename_i e; injection e with e _; subst e; simp [starts] at h
  · simp only [ht, hs, Bind.bind, Except.bind, Bool.false_eq_true, ite_false]
    rfl

theorem bodyPart_toks (env : Env) (he : env.constants = none) {p : Part} (h : p.ok = true) {n : Nat}
    (hn : 12 * p.toks.length + 1 ≤ n) {rest : List Token} (hr : BodyEnds rest) :
    bodyPart env n (p.toks ++ rest) = .ok ((p.lits, p.aggs), rest) := by
  cases p with
  | inl l =>
    cases l with
    | atom s t =>
      simp only [Part.ok, litOk, Bool.and_eq_true] at h
      simp only [Part.toks, Lit.toks, List.length_append] at hn
      obtain ⟨x, xs, h1, h2⟩ := toks_starts h.2
      have ht := term_toks t h.2 n rest (by omega) hr.ends.stops
      rw [h1, List.cons_append] at ht
      simp only [Part.toks, Lit.toks, List.append_assoc, h1, List.cons_append]
      rw [bodyPart_term env n s h2 ht hr.ends.sees]
      have hc := comparison_atom env he s (show 1 ≤ n by omega) h.1 hr.ends
      obtain ⟨m, tl, rfl, hm⟩ := hr.eq
      rcases hm with rfl | rfl | rfl | rfl <;>
        simp [relation, hc, Part.lits, Part.aggs, Bind.bind, Except.bind, pure, Except.pure]
    | cmp a rel b =>
      simp only [Part.ok, litOk, Bool.and_eq_true] at h
      simp only [Part.toks, Lit.toks, List.length_append, List.length_cons] at hn
      obtain ⟨x, xs, h1, h2⟩ := toks_starts h.1
      obtain ⟨y, ys, h3, h4⟩ := toks_starts h.2
      have ht := term_toks a h.1 n (.mark rel.mark :: (b.toks ++ rest)) (by omega) (stops_rel rel _)
      rw [h1, List.cons_append] at ht
      simp only [Part.toks, Lit.toks, List.append_assoc, h1, List.cons_append]
      have := bodyPart_term env n .pos h2 ht (sees_rel rel _)
      simp only [Sign.toks, List.nil_append] at this
      rw [this]
      have hs : seesAggregate (b.toks ++ rest) = false := by rw [h3]; exact starts_sees h4
      simp [relation_mark, hs, comparison_cmp env he a rel h.2 (show 12 * b.toks.length + 1 ≤ n by omega) hr.ends,
        Part.lits, Part.aggs, Bind.bind, Except.bind, pure, Except.pure]
  | inr a =>
    obtain ⟨sign, fold, es, guards⟩ := a
    simp only [Part.ok, aggOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hf, h1⟩, h2⟩, h3⟩ := h
    have hes := allOk h3
    have first : ∀ tl, bodyPart env n (sign.toks ++ .directive fold.directive :: tl) = (do
        let (a, toks) ← aggregate env n sign [] (.directive fold.directive :: tl)
        return (([], [a]), toks)) := by
      intro tl
      have : (Token.directive fold.directive) ≠ .not := by simp
      simp only [bodyPart, signs_toks sign this, sees_directive, ite_true]
    match guards with
    | [] =>
      simp only [Part.toks, Agg.toks, List.length_append, List.length_cons, braces, List.length_nil] at hn
      simp only [Part.toks, Agg.toks, List.append_assoc, List.cons_append]
      rw [first, aggregate_toks env he n sign [] [] fold hf hes rest rest (by omega) (guard_none env n hr)]
      rfl
    | [(rel, t)] =>
      simp only [List.all_cons, List.all_nil, Bool.and_true] at h2
      simp only [Part.toks, Agg.toks, List.length_append, List.length_cons, braces, List.length_nil] at hn
      simp only [Part.toks, Agg.toks, List.append_assoc, List.cons_append]
      rw [first, aggregate_toks env he n sign [] [(rel, t)] fold hf hes _ rest (by omega)
        (guard_some env he rel h2 (by omega) hr)]
      rfl
    | [(rel, t), (rel', t')] =>
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
      simp only [Part.toks, Agg.toks, List.length_append, List.length_cons, braces, List.length_nil] at hn
      obtain ⟨x, xs, e1, e2⟩ := toks_starts h2.1
      have ht := term_toks t h2.1 n (.mark rel.flip.mark :: (.directive fold.directive ::
        (braces (es.map Element.tupleToks) ++ .mark rel'.mark :: (t'.toks ++ rest)))) (by omega) (stops_rel _ _)
      rw [e1, List.cons_append] at ht
      simp only [Part.toks, Agg.toks, List.append_assoc, List.cons_append, e1]
      rw [bodyPart_term env n sign e2 ht (sees_rel _ _)]
      have ha := aggregate_toks env he n sign [(rel, t)] [(rel', t')] fold hf hes _ rest (by omega)
        (guard_some env he rel' h2.2 (by omega) hr)
      simp [relation_mark, sees_directive, flip_flip, env_term he, ha, Part.lits, Part.aggs, Bind.bind, Except.bind, pure,
        Except.pure]
    | _ :: _ :: _ :: _ => simp at h1

theorem widePart_of {env : Env} {n : Nat} {toks : List Token} {r} (h : bodyPart env n toks = .ok r) : widePart env n toks = .ok r := by
  simp only [widePart, h]

theorem length_le_parts : ∀ (ps : List Part), (∀ p ∈ ps, p.ok = true) → ps.length ≤ (joined .comma (ps.map Part.toks)).length
  | [], _ => Nat.zero_le _
  | [p], h => by
    obtain ⟨a, as, h1, _⟩ := part_begins (h p (by simp))
    simp [joined, h1]
  | p :: p' :: ps, h => by
    obtain ⟨a, as, h1, _⟩ := part_begins (h p (by simp))
    have := length_le_parts (p' :: ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, joined, List.length_append, List.length_cons, h1] at this ⊢
    omega

theorem bodyParts_joined (env : Env) (he : env.constants = none) (ps : List Part) (h : ∀ p ∈ ps, p.ok = true) (hne : ps ≠ [])
    (d n : Nat) (b : Body) (tl : List Token)
    (hd : 12 * (joined .comma (ps.map Part.toks)).length + 1 ≤ d) (hn : ps.length ≤ n) :
    bodyParts env d n b (joined .comma (ps.map Part.toks) ++ .mark .dot :: tl) =
      .ok (⟨b.lits.reverse ++ ps.flatMap Part.lits, b.aggs.reverse ++ ps.flatMap Part.aggs, b.conds.reverse⟩, .mark .dot :: tl) := by
  induction ps generalizing n b with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    have hp := h p (by simp)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    match ps with
    | [] =>
      simp only [List.map_cons, List.map_nil, joined] at hd ⊢
      rw [bodyParts, widePart_of (bodyPart_toks env he hp hd (by simp [BodyEnds]))]
      simp [Bind.bind, Except.bind, pure, Except.pure]
    | p' :: ps =>
      simp only [List.map_cons, joined, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hd hn ⊢
      rw [bodyParts, widePart_of (bodyPart_toks env he hp (by omega) (by simp [BodyEnds]))]
      have := ih (fun p hp => h p (by simp [hp])) (by simp) n
        { b with lits := p.lits.reverse ++ b.lits, aggs := p.aggs.reverse ++ b.aggs }
        (by simp only [List.map_cons]; omega) (by simp only [List.length_cons]; omega)
      simp only [List.map_cons] at this
      simp [this, Bind.bind, Except.bind]

/-- The same if conditional literals follow. -/
theorem bodyParts_before (env : Env) (he : env.constants = none) (ps : List Part) (h : ∀ p ∈ ps, p.ok = true) (hne : ps ≠ [])
    (d n : Nat) (b : Body) (rest : List Token) (hd : 12 * (joined .comma (ps.map Part.toks)).length + 1 ≤ d) :
    bodyParts env d (n + ps.length) b (joined .comma (ps.map Part.toks) ++ .mark .semicolon :: rest) =
      bodyParts env d n { b with lits := (ps.flatMap Part.lits).reverse ++ b.lits, aggs := (ps.flatMap Part.aggs).reverse ++ b.aggs } rest := by
  induction ps generalizing b with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    have hp := h p (by simp)
    match ps with
    | [] =>
      simp only [List.map_cons, List.map_nil, joined] at hd ⊢
      simp only [List.length_cons, List.length_nil, Nat.zero_add]
      rw [bodyParts, widePart_of (bodyPart_toks env he hp hd (by simp [BodyEnds]))]
      simp [Bind.bind, Except.bind]
    | p' :: ps =>
      simp only [List.map_cons, joined, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hd ⊢
      rw [← Nat.add_assoc, bodyParts, widePart_of (bodyPart_toks env he hp (by omega) (by simp [BodyEnds]))]
      have := ih (fun p hp => h p (by simp [hp])) (by simp)
        { b with lits := p.lits.reverse ++ b.lits, aggs := p.aggs.reverse ++ b.aggs } (by simp only [List.map_cons]; omega)
      simp only [List.map_cons, List.length_cons] at this
      simp [this, Bind.bind, Except.bind]

theorem bodyCondition_toks (env : Env) (he : env.constants = none) {cond : List Lit} (h : ∀ l ∈ cond, litOk l = true) {n : Nat}
    (hn : 12 * (joined .comma (cond.map Lit.toks)).length + 1 ≤ n) {m : Mark} (tl : List Token) (hm : m = .semicolon ∨ m = .dot) :
    bodyCondition env n (joined .comma (cond.map Lit.toks) ++ .mark m :: tl) = .ok (cond, .mark m :: tl) := by
  cases cond with
  | nil => rcases hm with rfl | rfl <;> simp [joined, bodyCondition]
  | cons l cond =>
    obtain ⟨a, as, h1, h2⟩ := lit_begins (h l (by simp))
    have hl := literals_joined env he (l :: cond) h (by simp) n n [] m tl hn (by omega)
      (hm.elim .inl fun h => .inr (.inr (.inr h)))
    simp only [List.map_cons] at hl ⊢
    obtain ⟨as', h3⟩ := joined_head (m := .comma) (ls := cond.map Lit.toks) h1
    rw [h3, List.cons_append] at hl ⊢
    rw [bodyCondition]
    · simpa using hl
    · rintro toks e; injection e with e _; subst e; exact absurd rfl (begins_mark h2).2.1
    · rintro toks e; injection e with e _; subst e; exact absurd rfl (begins_mark h2).2.2.2.1

theorem conds_joined (env : Env) (he : env.constants = none) (cs : List Conditional) (h : ∀ c ∈ cs, conditionalOk c = true)
    (hne : cs ≠ []) (d n : Nat) (b : Body) (tl : List Token)
    (hd : 12 * (joined .semicolon (cs.map Conditional.toks)).length + 1 ≤ d)
    (hn : (joined .semicolon (cs.map Conditional.toks)).length ≤ n) :
    bodyParts env d n b (joined .semicolon (cs.map Conditional.toks) ++ .mark .dot :: tl) =
      .ok (⟨b.lits.reverse, b.aggs.reverse, b.conds.reverse ++ cs⟩, .mark .dot :: tl) := by
  induction cs generalizing n b with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    have hc := h c (by simp)
    obtain ⟨l, cond⟩ := c
    simp only [conditionalOk, Bool.and_eq_true] at hc
    have hp : Part.ok (.inl l) = true := hc.1
    match cs with
    | [] =>
      simp only [List.map_cons, List.map_nil, joined, Conditional.toks, List.length_append, List.length_cons, List.append_assoc,
        List.cons_append] at hd hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 := widePart_of <| bodyPart_toks env he hp (n := d) (by simp only [Part.toks]; omega)
        (rest := .mark .colon :: (joined .comma (cond.map Lit.toks) ++ .mark .dot :: tl)) (by simp [BodyEnds])
      have h2 := bodyCondition_toks env he (allOk hc.2) (n := d) (by omega) tl (.inr rfl)
      simp only [Part.toks, Part.lits, Part.aggs] at h1
      rw [bodyParts, h1]
      simp [h2, Bind.bind, Except.bind, pure, Except.pure]
    | c' :: cs =>
      simp only [List.map_cons, joined, Conditional.toks, List.length_append, List.length_cons, List.append_assoc,
        List.cons_append] at hd hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 := widePart_of <| bodyPart_toks env he hp (n := d) (by simp only [Part.toks]; omega)
        (rest := .mark .colon :: (joined .comma (cond.map Lit.toks) ++ .mark .semicolon ::
          (joined .semicolon (Conditional.toks c' :: cs.map Conditional.toks) ++ .mark .dot :: tl))) (by simp [BodyEnds])
      have h2 := bodyCondition_toks env he (allOk hc.2) (n := d) (by omega)
        (joined .semicolon (Conditional.toks c' :: cs.map Conditional.toks) ++ .mark .dot :: tl) (.inl rfl)
      have h3 := ih (fun c hc => h c (by simp [hc])) (by simp) n { b with conds := ⟨l, cond⟩ :: b.conds }
        (by simp only [List.map_cons, Conditional.toks]; omega) (by simp only [List.map_cons, Conditional.toks]; omega)
      simp only [Part.toks, Part.lits, Part.aggs] at h1
      simp only [List.map_cons] at h3
      simp only [Conditional.toks] at h1 h2 h3
      rw [bodyParts, h1]
      simp [h2, h3, Bind.bind, Except.bind]

theorem conditional_begins {c : Conditional} (h : conditionalOk c = true) : ∃ x xs, c.toks = x :: xs ∧ begins x = true := by
  simp only [conditionalOk, Bool.and_eq_true] at h
  obtain ⟨x, xs, h1, h2⟩ := lit_begins h.1
  exact ⟨x, xs ++ .mark .colon :: joined .comma (c.cond.map Lit.toks), by simp only [Conditional.toks, h1, List.cons_append], h2⟩

theorem body_begins (env : Env) (n : Nat) {toks : List Token} {x : Token} {xs : List Token} (h : toks = x :: xs)
    (hx : begins x = true) {b : Body} {tl : List Token} (hb : bodyParts env n n {} toks = .ok (b, .mark .dot :: tl)) :
    body env n toks = .ok (b, tl) := by
  subst h
  rw [body]
  · simp [hb, expect, Bind.bind, Except.bind, pure, Except.pure]
  · rintro toks e; injection e with e _; subst e; exact absurd rfl (begins_mark hx).2.2.2.1

theorem body_toks (env : Env) (he : env.constants = none) {ls : List Lit} {as : List Agg} {cs : List Conditional}
    (h1 : ls.all litOk = true) (h2 : as.all aggOk = true) (h3 : cs.all conditionalOk = true) {n : Nat}
    (hn : 12 * (bodyToks ls as cs).length + 1 ≤ n) (tl : List Token) :
    body env n (bodyToks ls as cs ++ .mark .dot :: tl) = .ok (⟨ls, as, cs⟩, tl) := by
  let ps : List Part := ls.map .inl ++ as.map .inr
  have e1 : bodyToks ls as cs = joined .semicolon ((if ps.isEmpty then [] else [joined .comma (ps.map Part.toks)]) ++
      cs.map Conditional.toks) := by
    have : (ls.isEmpty && as.isEmpty) = ps.isEmpty := by cases ls <;> cases as <;> rfl
    simp only [bodyToks, this, ps, List.map_append, List.map_map]
    rfl
  have e2 : ps.flatMap Part.lits = ls := by
    simp only [ps, List.flatMap_append, List.flatMap_map, Part.lits]
    simp
  have e3 : ps.flatMap Part.aggs = as := by
    simp only [ps, List.flatMap_append, List.flatMap_map, Part.aggs]
    simp
  have hok : ∀ p ∈ ps, p.ok = true := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp; exact allOk h1 l hl
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp; exact allOk h2 a ha
  have hcs := allOk h3
  rw [e1] at hn ⊢
  clear e1
  generalize ps = qs at e2 e3 hok hn ⊢
  clear ps
  subst e2 e3
  cases qs with
  | nil =>
    cases cs with
    | nil => simp [joined, body]
    | cons c cs =>
      simp only [List.isEmpty_nil, ite_true, List.nil_append] at hn ⊢
      obtain ⟨x, xs, h4, h5⟩ := conditional_begins (hcs c (by simp))
      obtain ⟨xs', h6⟩ := joined_head (m := .semicolon) (ls := cs.map Conditional.toks) h4
      refine body_begins env n (x := x) (xs := xs' ++ .mark .dot :: tl) (by simp only [List.map_cons, h6, List.cons_append]) h5 ?_
      exact conds_joined env he (c :: cs) hcs (by simp) n n {} tl hn (by omega)
  | cons p ps =>
    obtain ⟨x, xs, h4, h5⟩ := part_begins (hok p (by simp))
    obtain ⟨xs', h6⟩ := joined_head (m := .comma) (ls := ps.map Part.toks) h4
    have hl := length_le_parts (p :: ps) hok
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append] at hn ⊢
    cases cs with
    | nil =>
      simp only [List.map_nil, joined] at hn ⊢
      refine body_begins env n (x := x) (xs := xs' ++ .mark .dot :: tl) (by simp only [List.map_cons, h6, List.cons_append]) h5 ?_
      exact bodyParts_joined env he (p :: ps) hok (by simp) n n {} tl hn (by omega)
    | cons c cs =>
      simp only [List.map_cons (f := Conditional.toks), joined, List.length_append, List.length_cons, List.append_assoc,
        List.cons_append] at hn ⊢
      refine body_begins env n (x := x) (xs := xs' ++ .mark .semicolon :: (joined .semicolon (c.toks :: cs.map Conditional.toks) ++
        .mark .dot :: tl)) (by simp only [List.map_cons, h6, List.cons_append]) h5 ?_
      obtain ⟨k, rfl⟩ : ∃ k, n = k + (p :: ps).length := ⟨n - (p :: ps).length, by omega⟩
      rw [bodyParts_before env he (p :: ps) hok (by simp) _ k {} _ (by omega)]
      have := conds_joined env he (c :: cs) hcs (by simp) (k + (p :: ps).length) k
        { lits := ((p :: ps).flatMap Part.lits).reverse ++ [], aggs := ((p :: ps).flatMap Part.aggs).reverse ++ [] } tl
        (by simp only [List.map_cons]; omega) (by simp only [List.map_cons]; omega)
      simp only [List.map_cons] at this
      simp only [this]
      simp

/-! ## Statements -/

theorem ruleBody_toks (env : Env) (he : env.constants = none) (h : Head) {ls : List Lit} {as : List Agg} {cs : List Conditional}
    (h1 : ls.all litOk = true) (h2 : as.all aggOk = true) (h3 : cs.all conditionalOk = true) {n : Nat}
    (hn : 12 * (bodyToks ls as cs).length + 1 ≤ n) (tl : List Token) :
    ruleBody env n h (.mark .implied :: (bodyToks ls as cs ++ .mark .dot :: tl)) = .ok ([.rule ⟨h, ls, as, cs⟩], tl) := by
  simp [ruleBody, body_toks env he h1 h2 h3 hn tl, Bind.bind, Except.bind, pure, Except.pure]

/-- What comes after a head. -/
def HeadEnds : List Token → Prop
  | .mark m :: _ => m = .implied ∨ m = .dot
  | _ => False

theorem HeadEnds.eq {rest : List Token} (h : HeadEnds rest) : ∃ m tl, rest = .mark m :: tl ∧ (m = .implied ∨ m = .dot) := by
  unfold HeadEnds at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · exact h.elim

theorem HeadEnds.stops {rest : List Token} (h : HeadEnds rest) : Stops rest := by
  obtain ⟨m, tl, rfl, h⟩ := h.eq
  rcases h with rfl | rfl <;> exact ⟨rfl, by decide, by decide⟩

theorem choice_toks (env : Env) (he : env.constants = none) (n : Nat) (lower : Option Term) {es : List Element}
    {upper : Option Term} (h1 : es.all elementOk = true) (h2 : boundOk upper = true) {rest : List Token} (hr : HeadEnds rest)
    (hn : 12 * (joined .semicolon (es.map Element.toks)).length + 1 ≤ n)
    (hu : ∀ t, upper = some t → 12 * t.toks.length ≤ n) :
    choice env n lower (braces (es.map Element.toks) ++
      (upperToks upper ++ rest)) = .ok (.choice lower es upper, rest) := by
  have hb := fun after => upToBrace_joined (choiceElement env n) Element.toks es (fun e he' =>
    (choiceElement_toks env he (allOk h1 e he') (by
      have := length_le_joined (m := .semicolon) (List.mem_map_of_mem (f := Element.toks) he')
      omega)).imp_right fun h m tl hm => h m tl (.of hm)) n [] after (by omega)
  cases upper with
  | none =>
    obtain ⟨m, tl, rfl, hm⟩ := hr.eq
    rcases hm with rfl | rfl <;>
      simp [choice, upperToks, braces, expect, hb, Bind.bind, Except.bind, pure, Except.pure]
  | some t =>
    have ht := term_toks t h2 n rest (hu t rfl) hr.stops
    simp [choice, upperToks, braces, expect, hb, ht, env_term he, Bind.bind, Except.bind, pure, Except.pure]

theorem headElements_joined (env : Env) (he : env.constants = none) (es : List Element) (h : ∀ e ∈ es, elementOk e = true)
    (hne : es ≠ []) (d n : Nat) (out : List Element) {rest : List Token} (hr : HeadEnds rest)
    (hd : 12 * (joined .semicolon (es.map Element.toks)).length + 1 ≤ d)
    (hn : (joined .semicolon (es.map Element.toks)).length ≤ n) :
    headElements env d n out (joined .semicolon (es.map Element.toks) ++ rest) = .ok (out.reverse ++ es, rest) := by
  induction es generalizing n out with
  | nil => exact absurd rfl hne
  | cons e es ih =>
    have he' := h e (by simp)
    match es with
    | [] =>
      simp only [List.map_cons, List.map_nil, joined] at hd hn ⊢
      obtain ⟨⟨a, as, h1, _⟩, h2⟩ := choiceElement_toks env he he' hd
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [h1, List.length_cons] at hn; omega⟩
      obtain ⟨m, tl, rfl, hm⟩ := hr.eq
      rw [headElements, h2 m tl (.inr (.inr hm))]
      rcases hm with rfl | rfl <;> simp [Bind.bind, Except.bind, pure, Except.pure]
    | e' :: es =>
      simp only [List.map_cons, joined, List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hd hn ⊢
      obtain ⟨_, h2⟩ := choiceElement_toks env he he' (n := d) (by omega)
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [headElements, h2 .semicolon _ (.inl rfl)]
      have := ih (fun l hl => h l (by simp [hl])) (by simp) n (e :: out) (by simp only [List.map_cons]; omega)
        (by simp only [List.map_cons]; omega)
      simp only [List.map_cons] at this
      simp [this, Bind.bind, Except.bind]

theorem head_toks (env : Env) (he : env.constants = none) (n : Nat) {h : Head} (hh : headOk h = true) {rest : List Token}
    (hr : HeadEnds rest) (hc : h = .constraint → ∃ tl, rest = .mark .implied :: tl) (hn : 12 * h.toks.length + 1 ≤ n) :
    head env n (h.toks ++ rest) = .ok (h, rest) := by
  cases h with
  | constraint =>
    obtain ⟨tl, rfl⟩ := hc rfl
    simp [Head.toks, head]
  | atom t =>
    simp only [headOk, Bool.and_eq_true] at hh
    simp only [Head.toks] at hn ⊢
    obtain ⟨x, xs, h1, h2⟩ := toks_starts hh.2
    have ht := term_toks t hh.2 n rest (by omega) hr.stops
    rw [h1, List.cons_append] at ht ⊢
    rw [head]
    · obtain ⟨m, tl, rfl, hm⟩ := hr.eq
      rcases hm with rfl | rfl <;> simp [ht, hh.1, env_atom he, Bind.bind, Except.bind, pure, Except.pure]
    · rintro toks e; injection e with e _; subst e; simp [starts] at h2
    · rintro toks e; injection e with e _; subst e; simp [starts] at h2
  | choice lower es upper =>
    simp only [headOk, Bool.and_eq_true] at hh
    simp only [Head.toks, List.length_append, braces, List.length_cons, List.length_nil] at hn
    have hu : ∀ t, upper = some t → 12 * t.toks.length ≤ n := by
      rintro t rfl
      simp only [upperToks, List.length_cons] at hn
      omega
    have hb := fun lower => choice_toks env he n lower hh.1.2 hh.2 hr (by omega) hu
    cases lower with
    | none =>
      have := hb none
      simp only [Head.toks, List.nil_append, List.append_assoc]
      simp only [braces, List.cons_append] at this ⊢
      rw [head, this]
    | some t =>
      have hw : wellFormed t = true := hh.1.1
      simp only [List.length_append, List.length_cons, List.length_nil] at hn
      obtain ⟨x, xs, h1, h2⟩ := toks_starts hw
      simp only [Head.toks, List.append_assoc, List.cons_append, List.nil_append]
      have ht := term_toks t hw n (.mark .le :: (braces (es.map Element.toks) ++
        (upperToks upper ++ rest))) (by omega) ⟨rfl, by decide, by decide⟩
      rw [h1, List.cons_append] at ht ⊢
      rw [head]
      · simp only [ht, Bind.bind, Except.bind, env_term he, hb]
      · rintro toks e; injection e with e _; subst e; simp [starts] at h2
      · rintro toks e; injection e with e _; subst e; simp [starts] at h2
  | either es =>
    simp only [headOk, Bool.and_eq_true] at hh
    obtain ⟨⟨hall, hone⟩, hsize⟩ := hh
    simp only [Head.toks] at hn ⊢
    cases es with
    | nil => cases hsize
    | cons e es =>
      have hd := headElements_joined env he (e :: es) (allOk hall) (by simp) n n [] hr hn (by omega)
      have he' := allOk hall e (by simp)
      simp only [elementOk, Bool.and_eq_true] at he'
      obtain ⟨x, xs, h1, h2⟩ := toks_starts he'.1.2
      -- What comes after the first atom shows that this is a disjunction.
      obtain ⟨m, tl, e1, hm, hlen⟩ : ∃ m tl, joined .semicolon ((e :: es).map Element.toks) ++ rest =
          e.atom.toks ++ .mark m :: tl ∧ (m = .colon ∨ m = .semicolon) ∧
          e.atom.toks.length ≤ (joined .semicolon ((e :: es).map Element.toks)).length := by
        obtain ⟨a, cond⟩ := e
        cases cond with
        | cons l cond =>
          cases es with
          | nil => exact ⟨.colon, _, by simp [joined, Element.toks, condToks]; rfl, .inl rfl, by simp [joined, Element.toks]⟩
          | cons e' es =>
            exact ⟨.colon, _, by simp [joined, Element.toks, condToks]; rfl, .inl rfl, by simp [joined, Element.toks]⟩
        | nil =>
          cases es with
          | nil => simp at hsize
          | cons e' es =>
            exact ⟨.semicolon, _, by simp [joined, Element.toks, condToks]; rfl, .inr rfl, by simp [joined, Element.toks]⟩
      have ht := term_toks e.atom he'.1.2 n (.mark m :: tl) (by omega)
        (by rcases hm with rfl | rfl <;> exact ⟨rfl, by decide, by decide⟩)
      rw [e1] at hd ⊢
      have hdis : disjunction env n (e.atom.toks ++ .mark m :: tl) = .ok (.either (e :: es), rest) := by
        simp only [disjunction, hd, Bind.bind, Except.bind, List.reverse_nil, List.nil_append]
        split
        · next h => cases h; simp at hsize
        · rw [if_pos hone]; rfl
      rw [h1, List.cons_append] at ht hdis ⊢
      rw [head]
      · rcases hm with rfl | rfl <;> simp only [ht, Bind.bind, Except.bind, hdis]
      · rintro toks e; injection e with e _; subst e; simp [starts] at h2
      · rintro toks e; injection e with e _; subst e; simp [starts] at h2

/-- What a rule starts with. -/
theorem head_first {h : Head} (hh : headOk h = true) (tl : List Token) (rest : List Token)
    (hc : h = .constraint → rest = .mark .implied :: tl) :
    ∃ a as, h.toks ++ rest = a :: as ∧ (starts a = true ∨ a = .mark .lbrace ∨ a = .mark .implied) := by
  cases h with
  | constraint => exact ⟨_, _, by rw [hc rfl]; rfl, .inr (.inr rfl)⟩
  | atom t =>
    simp only [headOk, Bool.and_eq_true] at hh
    obtain ⟨x, xs, h1, h2⟩ := toks_starts hh.2
    exact ⟨x, xs ++ rest, by simp [Head.toks, h1], .inl h2⟩
  | choice lower es upper =>
    cases lower with
    | none => exact ⟨_, _, by simp only [Head.toks, braces, List.nil_append, List.cons_append]; rfl, .inr (.inl rfl)⟩
    | some t =>
      simp only [headOk, Bool.and_eq_true] at hh
      obtain ⟨x, xs, h1, h2⟩ := toks_starts hh.1.1
      exact ⟨x, _, by simp only [Head.toks, h1, List.cons_append]; rfl, .inl h2⟩
  | either es =>
    simp only [headOk, Bool.and_eq_true] at hh
    cases es with
    | nil => cases hh.2
    | cons e es =>
      have he := allOk hh.1.1 e (by simp)
      simp only [elementOk, Bool.and_eq_true] at he
      obtain ⟨x, xs, h1, h2⟩ := toks_starts he.1.2
      have h3 : e.toks = x :: (xs ++ condToks e.cond) := by simp [Element.toks, h1]
      obtain ⟨as, h4⟩ := joined_head (m := .semicolon) (ls := es.map Element.toks) h3
      exact ⟨x, as ++ rest, by simp only [Head.toks, List.map_cons, h4, List.cons_append], .inl h2⟩

theorem statement_rule (env : Env) (n : Nat) {a : Token} (as : List Token)
    (h : starts a = true ∨ a = .mark .lbrace ∨ a = .mark .implied) :
    statement env n (a :: as) = (do
      let (h, toks) ← head env n (a :: as)
      ruleBody env n h toks) := by
  unfold statement
  split <;> first
    | rfl
    | (rename_i e
       injection e with e _
       subst e
       rcases h with h | h | h
       · simp [starts] at h
       · simp at h
       · simp at h)

theorem rule_toks (env : Env) (he : env.constants = none) {r : Rule} (h : ruleOk r = true) {n : Nat}
    (hn : 12 * r.toks.length + 1 ≤ n) (rest : List Token) :
    statement env n (r.toks ++ rest) = .ok ([.rule r], rest) := by
  obtain ⟨hd, ls, as, cs⟩ := r
  simp only [ruleOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  by_cases hb : hd ≠ .constraint ∧ ls = [] ∧ as = [] ∧ cs = []
  · obtain ⟨hne, rfl, rfl, rfl⟩ := hb
    have e : Rule.toks ⟨hd, [], [], []⟩ = hd.toks ++ [.mark .dot] := by
      cases hd <;> first | exact absurd rfl hne | simp [Rule.toks, bodyToks, joined]
    rw [e] at hn ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    rw [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨a, as, e1, e2⟩ := head_first h1 [] (.mark .dot :: rest) (fun e => absurd e hne)
    have hh := head_toks env he n h1 (rest := .mark .dot :: rest) (.inr rfl) (fun e => absurd e hne) (by omega)
    rw [e1] at hh ⊢
    rw [statement_rule env n as e2, hh]
    simp [ruleBody, expect, Bind.bind, Except.bind, pure, Except.pure]
  · have e : Rule.toks ⟨hd, ls, as, cs⟩ = hd.toks ++ .mark .implied :: (bodyToks ls as cs ++ [.mark .dot]) := by
      cases hd with
      | constraint => simp [Rule.toks]
      | _ =>
        have : (ls.isEmpty && as.isEmpty && cs.isEmpty) = false := by
          cases ls <;> cases as <;> cases cs <;> simp at hb ⊢
        simp [Rule.toks, this]
    rw [e] at hn ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨a, as', e1, e2⟩ := head_first h1 _ (.mark .implied :: (bodyToks ls as cs ++ .mark .dot :: rest)) (fun _ => rfl)
    have hh := head_toks env he n h1 (rest := .mark .implied :: (bodyToks ls as cs ++ .mark .dot :: rest)) (.inl rfl)
      (fun _ => ⟨_, rfl⟩) (by omega)
    rw [e1] at hh ⊢
    rw [statement_rule env n as' e2, hh]
    exact ruleBody_toks env he hd h2 h3 h4 (by omega) rest

theorem weak_toks (env : Env) (he : env.constants = none) {w : Weak} (h : weakOk w = true) {n : Nat}
    (hn : 12 * w.toks.length + 1 ≤ n) (rest : List Token) :
    statement env n (w.toks ++ rest) = .ok ([.weak w], rest) := by
  obtain ⟨wt, pr, ts, ls, as, cs⟩ := w
  simp only [weakOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hid : (fun t => env.term t) = id := by funext t; exact env_term he t
  simp only [Weak.toks, List.length_append, List.length_cons, List.length_nil] at hn
  simp only [Weak.toks, List.append_assoc, List.cons_append, List.nil_append]
  have hb := body_toks env he h4 h5 h6 (n := n) (by omega) (.mark .lbracket :: (wt.toks ++ .mark .at :: (pr.toks ++
    ((if ts.isEmpty then [] else .mark .comma :: Term.allToks .comma ts) ++ .mark .rbracket :: rest))))
  have hw := term_toks wt h1 n (.mark .at :: (pr.toks ++
    ((if ts.isEmpty then [] else .mark .comma :: Term.allToks .comma ts) ++ .mark .rbracket :: rest))) (by omega)
    ⟨rfl, by decide, by decide⟩
  have hp := term_toks pr h2 n ((if ts.isEmpty then [] else .mark .comma :: Term.allToks .comma ts) ++ .mark .rbracket :: rest)
    (by omega) (by cases ts <;> exact ⟨rfl, by decide, by decide⟩)
  have hc : cost env n false (wt.toks ++ .mark .at :: (pr.toks ++
      ((if ts.isEmpty then [] else .mark .comma :: Term.allToks .comma ts) ++ .mark .rbracket :: rest))) =
      .ok ((wt, pr, ts), .mark .rbracket :: rest) := by
    cases ts with
    | nil =>
      simp only [List.isEmpty_nil, ite_true, List.nil_append] at hw hp ⊢
      simp [cost, hw, hp, env_term he, Bind.bind, Except.bind, pure, Except.pure]
    | cons t ts =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons, List.cons_append] at hw hp hn ⊢
      have ht := terms_toks (t :: ts) h3 (by simp) n [] (.mark .rbracket :: rest) (by omega) ⟨rfl, by decide, by decide⟩ (by simp)
      simp [cost, hw, hp, ht, env_term he, hid, Bind.bind, Except.bind, pure, Except.pure]
  simp only [statement, hb, hc, expect, Bind.bind, Except.bind, pure, Except.pure, ite_true]

/-! ## Programs -/

def Item.toks : Item → List Token
  | .rule r => r.toks
  | .weak w => w.toks

def Item.ok : Item → Bool
  | .rule r => ruleOk r
  | .weak w => weakOk w

theorem Item.toks_ne (i : Item) : 1 ≤ i.toks.length := by
  cases i <;> simp only [Item.toks, Rule.toks, Weak.toks, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem statements_toks (env : Env) (he : env.constants = none) (its : List Item) (h : ∀ i ∈ its, i.ok = true) (d n : Nat)
    (out : List Item) (hd : 12 * (its.flatMap Item.toks).length + 1 ≤ d) (hn : (its.flatMap Item.toks).length ≤ n) :
    statements env d n true out (its.flatMap Item.toks) = .ok (out.reverse ++ its) := by
  induction its generalizing n out with
  | nil => simp [statements]
  | cons i its ih =>
    have hi := i.toks_ne
    simp only [List.flatMap_cons, List.length_append] at hd hn ⊢
    have hs : statement env d (i.toks ++ its.flatMap Item.toks) = .ok ([i], its.flatMap Item.toks) := by
      have := h i (by simp)
      cases i with
      | rule r => exact rule_toks env he this (by simp only [Item.toks] at hd; omega) _
      | weak w => exact weak_toks env he this (by simp only [Item.toks] at hd; omega) _
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := ih (fun i hi => h i (by simp [hi])) n (i :: out) (by omega) (by omega)
    cases ht : i.toks with
    | nil => rw [ht] at hi; simp at hi
    | cons a as =>
      rw [ht] at hs
      rw [List.cons_append] at hs ⊢
      rw [statements, show anyStatement env d _ = _ by rw [anyStatement, hs]]
      · simp [this, Bind.bind, Except.bind]
      · simp

/-! ## Tokens that aren't there -/

theorem good_joined {m : Mark} {ls : List (List Token)} (h : ∀ l ∈ ls, ∀ tok ∈ l, Good tok) : ∀ tok ∈ joined m ls, Good tok := by
  induction ls with
  | nil => simp [joined]
  | cons a ls ih =>
    cases ls with
    | nil => simpa [joined] using h
    | cons b ls =>
      intro tok ht
      simp only [joined, List.mem_append, List.mem_cons] at ht
      rcases ht with ht | rfl | ht
      · exact h a (by simp) tok ht
      · trivial
      · exact ih (fun l hl => h l (by simp only [List.mem_cons] at hl ⊢; exact .inr hl)) tok ht

theorem good_wrap {t : Term} (h : ∀ tok ∈ t.toks, Good tok) : ∀ tok ∈ wrap t t.toks, Good tok := by
  intro tok ht
  unfold wrap at ht
  split at ht
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ht | rfl
    · trivial
    · exact h tok ht
    · trivial
  · exact h tok ht

theorem good_name {t : Term} (h : wellFormed t = true) (hn : t.name ≠ "") : Good (.name t.name) := by
  match t with
  | .fn f ts =>
    simp only [wellFormed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.1.1.resolve_left hn
  | .val (.sym s) =>
    simp only [wellFormed, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.resolve_left hn
  | .val .inf | .val .sup | .val (.num _) | .val (.str _) | .val (.fn _ _) | .var _ | .abs _ | .pool _ | .bin .. | .neg _
  | .compl _ | .range .. => exact absurd rfl hn

mutual
theorem good_term (t : Term) (h : wellFormed t = true) : ∀ tok ∈ t.toks, Good tok := by
  intro tok ht
  match t with
  | .val .inf => simp only [Term.toks, List.mem_singleton] at ht; subst ht; simp [Good]
  | .val .sup => simp only [Term.toks, List.mem_singleton] at ht; subst ht; simp [Good]
  | .val (.num n) =>
    simp only [Term.toks] at ht
    split at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl | rfl <;> trivial
    · subst ht; trivial
  | .val (.sym s) =>
    simp only [wellFormed, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Term.toks, nameToks] at ht
    split at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl | rfl <;> trivial
    · rename_i hs; subst ht; exact h.resolve_left hs
  | .val (.str s) => simp only [Term.toks, List.mem_singleton] at ht; subst ht; trivial
  | .val (.fn _ _) => simp [wellFormed] at h
  | .var x => simp only [Term.toks, List.mem_singleton] at ht; subst ht; exact h
  | .fn f ts =>
    simp only [wellFormed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Term.toks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | rfl | (ht | ht) | rfl
    · split at ht
      · simp at ht
      · rename_i hf; simp only [List.mem_singleton] at ht; subst ht; exact h.1.1.resolve_left hf
    · trivial
    · exact good_terms .comma ts h.2 tok ht
    · split at ht
      · simp only [List.mem_singleton] at ht; subst ht; trivial
      · simp at ht
    · trivial
  | .bin op a b =>
    simp only [wellFormed, Bool.and_eq_true] at h
    simp only [Term.toks, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact good_wrap (good_term a h.1) tok ht
    · trivial
    · exact good_wrap (good_term b h.2) tok ht
  | .range a b =>
    simp only [wellFormed, Bool.and_eq_true] at h
    simp only [Term.toks, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact good_wrap (good_term a h.1) tok ht
    · trivial
    · exact good_wrap (good_term b h.2) tok ht
  | .neg a =>
    simp only [wellFormed, Bool.and_eq_true] at h
    simp only [Term.toks, List.mem_cons] at ht
    rcases ht with rfl | ht
    · trivial
    · exact good_wrap (good_term a h.1) tok ht
  | .compl a =>
    simp only [wellFormed] at h
    simp only [Term.toks, List.mem_cons] at ht
    rcases ht with rfl | ht
    · trivial
    · exact good_wrap (good_term a h) tok ht
  | .abs a =>
    simp only [wellFormed] at h
    simp only [Term.toks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ht | rfl
    · trivial
    · exact good_term a h tok ht
    · trivial
  | .pool ts =>
    simp only [wellFormed, Bool.and_eq_true] at h
    simp only [Term.toks] at ht
    split at ht <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl | ht | rfl
      · trivial
      · exact good_terms .semicolon ts h.2 tok ht
      · trivial
    · rename_i hf
      rcases ht with rfl | rfl | ht | rfl
      · cases ts with
        | nil => simp [sharedName] at hf
        | cons t ts =>
          have e := sharedName_eq hf t (by simp)
          rw [← e] at hf ⊢
          have hw := h.2
          simp only [allWellFormed, Bool.and_eq_true] at hw
          exact good_name hw.1 hf
      · trivial
      · exact good_parts ts h.2 tok ht
      · trivial
theorem good_terms (m : Mark) (ts : List Term) (h : allWellFormed ts = true) : ∀ tok ∈ Term.allToks m ts, Good tok := by
  intro tok ht
  match ts with
  | [] => simp [Term.allToks] at ht
  | [t] =>
    simp only [allWellFormed, Bool.and_true] at h
    exact good_term t h tok (by simpa [Term.allToks] using ht)
  | t :: t' :: ts =>
    simp only [allWellFormed, Bool.and_eq_true] at h
    simp only [Term.allToks, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact good_term t h.1 tok ht
    · trivial
    · exact good_terms m (t' :: ts) (by simp only [allWellFormed, Bool.and_eq_true]; exact h.2) tok ht
theorem good_part (t : Term) (h : wellFormed t = true) : ∀ tok ∈ t.partToks, Good tok := by
  match t with
  | .fn f ts =>
    simp only [wellFormed, Bool.and_eq_true] at h
    simpa only [Term.partToks] using good_terms .comma ts h.2
  | .val _ | .var _ | .abs _ | .pool _ | .bin .. | .neg _ | .compl _ | .range .. => simp [Term.partToks]
theorem good_parts (ts : List Term) (h : allWellFormed ts = true) : ∀ tok ∈ Term.partsToks ts, Good tok := by
  intro tok ht
  match ts with
  | [] => simp [Term.partsToks] at ht
  | [t] =>
    simp only [allWellFormed, Bool.and_true] at h
    exact good_part t h tok (by simpa [Term.partsToks] using ht)
  | t :: t' :: ts =>
    simp only [allWellFormed, Bool.and_eq_true] at h
    simp only [Term.partsToks, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact good_part t h.1 tok ht
    · trivial
    · exact good_parts (t' :: ts) (by simp only [allWellFormed, Bool.and_eq_true]; exact h.2) tok ht
end

theorem good_sign (s : Sign) : ∀ tok ∈ s.toks, Good tok := by
  cases s <;> simp [Sign.toks, Good]

theorem good_lit {l : Lit} (h : litOk l = true) : ∀ tok ∈ l.toks, Good tok := by
  intro tok ht
  cases l with
  | atom s t =>
    simp only [litOk, Bool.and_eq_true] at h
    simp only [Lit.toks, List.mem_append] at ht
    rcases ht with ht | ht
    · exact good_sign s tok ht
    · exact good_term t h.2 tok ht
  | cmp a rel b =>
    simp only [litOk, Bool.and_eq_true] at h
    simp only [Lit.toks, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact good_term a h.1 tok ht
    · trivial
    · exact good_term b h.2 tok ht

theorem good_cond {cond : List Lit} (h : cond.all litOk = true) : ∀ tok ∈ condToks cond, Good tok := by
  intro tok ht
  unfold condToks at ht
  split at ht
  · simp at ht
  · rcases List.mem_cons.1 ht with rfl | ht
    · trivial
    · refine good_joined ?_ tok ht
      intro l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact good_lit (allOk h l' hl')

theorem good_element {e : Element} (h : elementOk e = true) : ∀ tok ∈ e.toks, Good tok := by
  intro tok ht
  simp only [elementOk, Bool.and_eq_true] at h
  rcases List.mem_append.1 ht with ht | ht
  · exact good_term _ h.1.2 tok ht
  · exact good_cond h.2 tok ht

theorem good_member {e : Element} (h : memberOk e = true) : ∀ tok ∈ e.tupleToks, Good tok := by
  intro tok ht
  obtain ⟨t, cond⟩ := e
  simp only [memberOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  cases t with
  | fn f ts =>
    simp only [Bool.and_eq_true] at h2
    have hc := good_cond h1
    have hts := good_terms .comma ts h2.2
    cases ts with
    | nil =>
      cases cond with
      | nil => simp only [Element.tupleToks, List.mem_singleton] at ht; subst ht; trivial
      | cons l cond => exact hc tok (by simpa [Element.tupleToks, Term.allToks] using ht)
    | cons t ts =>
      simp only [Element.tupleToks, List.mem_append] at ht
      exact ht.elim (hts tok) (hc tok)
  | _ => simp at h2

theorem good_braces {ls : List (List Token)} (h : ∀ l ∈ ls, ∀ tok ∈ l, Good tok) : ∀ tok ∈ braces ls, Good tok := by
  intro tok ht
  simp only [braces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | ht | rfl
  · trivial
  · exact good_joined h tok ht
  · trivial

theorem good_agg {a : Agg} (h : aggOk a = true) : ∀ tok ∈ a.toks, Good tok := by
  obtain ⟨sign, fold, es, guards⟩ := a
  simp only [aggOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := h
  have hw : ∀ tok ∈ Token.directive fold.directive :: braces (es.map Element.tupleToks), Good tok := by
    intro tok ht
    rcases List.mem_cons.1 ht with rfl | ht
    · cases fold <;> simp [Good, Fold.directive]
    · refine good_braces ?_ tok ht
      intro l hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      exact good_member (allOk h3 e he)
  intro tok ht
  match guards with
  | [] =>
    simp only [Agg.toks] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact good_sign sign tok ht
    · exact hw tok ht
  | [(rel, t)] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h2
    simp only [Agg.toks] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact good_sign sign tok ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact hw tok ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · trivial
        · exact good_term t h2 tok ht
  | (rel, t) :: (rel', t') :: _ =>
    simp only [List.all_cons, Bool.and_eq_true] at h2
    simp only [Agg.toks] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact good_sign sign tok ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact good_term t h2.1 tok ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · trivial
        · rcases List.mem_append.1 ht with ht | ht
          · exact hw tok ht
          · rcases List.mem_cons.1 ht with rfl | ht
            · trivial
            · exact good_term t' h2.2.1 tok ht

theorem good_conditional {c : Conditional} (h : conditionalOk c = true) : ∀ tok ∈ c.toks, Good tok := by
  simp only [conditionalOk, Bool.and_eq_true] at h
  intro tok ht
  rcases List.mem_append.1 ht with ht | ht
  · exact good_lit h.1 tok ht
  rcases List.mem_cons.1 ht with rfl | ht
  · trivial
  · refine good_joined (fun l hl => ?_) tok ht
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact good_lit (allOk h.2 l' hl')

theorem good_body {ls : List Lit} {as : List Agg} {cs : List Conditional} (h1 : ls.all litOk = true) (h2 : as.all aggOk = true)
    (h3 : cs.all conditionalOk = true) : ∀ tok ∈ bodyToks ls as cs, Good tok := by
  refine good_joined ?_
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · split at hl
    · cases hl
    rw [List.mem_singleton.1 hl]
    refine good_joined ?_
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl; exact good_lit (allOk h1 l' hl')
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl; exact good_agg (allOk h2 a ha)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact good_conditional (allOk h3 c hc)

theorem good_head {h : Head} (hh : headOk h = true) : ∀ tok ∈ h.toks, Good tok := by
  intro tok ht
  cases h with
  | constraint => simp [Head.toks] at ht
  | atom t =>
    simp only [headOk, Bool.and_eq_true] at hh
    exact good_term t hh.2 tok ht
  | choice lower es upper =>
    simp only [headOk, Bool.and_eq_true] at hh
    simp only [Head.toks, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · cases lower with
      | none => simp at ht
      | some t =>
        rcases List.mem_append.1 ht with ht | ht
        · exact good_term t hh.1.1 tok ht
        · simp only [List.mem_singleton] at ht; subst ht; trivial
    · refine good_braces ?_ tok ht
      intro l hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      exact good_element (allOk hh.1.2 e he)
    · cases upper with
      | none => simp [upperToks] at ht
      | some t =>
        rcases List.mem_cons.1 ht with rfl | ht
        · trivial
        · exact good_term t hh.2 tok ht
  | either es =>
    simp only [headOk, Bool.and_eq_true] at hh
    simp only [Head.toks] at ht
    refine good_joined ?_ tok ht
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
    exact good_element (allOk hh.1.1 e he)

theorem good_item {i : Item} (h : i.ok = true) : ∀ tok ∈ i.toks, Good tok := by
  intro tok ht
  cases i with
  | rule r =>
    simp only [Item.ok, ruleOk, Bool.and_eq_true] at h
    simp only [Item.toks, Rule.toks, List.mem_append, List.mem_singleton] at ht
    rcases ht with ((ht | ht) | ht) | rfl
    · exact good_head h.1.1.1 tok ht
    · have : tok = .mark .implied := by
        split at ht
        · simpa using ht
        · simp at ht
          exact ht.2
      subst this
      trivial
    · exact good_body h.1.1.2 h.1.2 h.2 tok ht
    · trivial
  | weak w =>
    simp only [Item.ok, weakOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    simp only [Item.toks, Weak.toks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ht | rfl | rfl | ht | rfl | (ht | ht) | rfl
    · trivial
    · exact good_body h4 h5 h6 tok ht
    · trivial
    · trivial
    · exact good_term _ h1 tok ht
    · trivial
    · exact good_term _ h2 tok ht
    · split at ht
      · simp at ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · trivial
        · exact good_terms .comma _ h3 tok ht
    · trivial

theorem constants_good (n : Nat) (out : List (String × Term)) (toks : List Token) (h : ∀ tok ∈ toks, Good tok) :
    constants n out toks = .ok out := by
  induction toks with
  | nil => simp [constants]
  | cons a toks ih =>
    rw [constants]
    · exact ih fun tok ht => h tok (by simp [ht])
    · rintro rfl; have := h _ (List.mem_cons_self ..); simp [Good] at this

theorem definitions_good (n : Nat) (out : Std.HashMap Nat Head) (claimed : List Term) (toks : List Token)
    (h : ∀ tok ∈ toks, Good tok) : definitions n out claimed toks = .ok (out, claimed) := by
  induction toks with
  | nil => simp [definitions]
  | cons a toks ih =>
    rw [definitions]
    · exact ih fun tok ht => h tok (by simp [ht])
    · rintro rfl; have := h _ (List.mem_cons_self ..); simp [Good] at this

theorem no_blank (toks : List Token) (h : ∀ tok ∈ toks, Good tok) : toks.contains (.var "_") = false := by
  cases hc : toks.contains (.var "_") with
  | false => rfl
  | true =>
    have := h _ (List.contains_iff_mem.1 hc)
    simp [Good, isVar] at this

theorem nameBlanks_good (toks : List Token) (h : ∀ tok ∈ toks, Good tok) : nameBlanks toks = toks := by
  have := no_blank toks h
  simp only [nameBlanks, this, Bool.false_eq_true, ite_false]

/-! ## The theorem -/

/-- The items of a program, in the order in which it is shown. -/
def itemsOf (T : Task) : List Item := T.rules.map .rule ++ T.weak.map .weak

theorem taskOf_rule (r : Rule) (its : List Item) : taskOf (.rule r :: its) = ⟨r :: (taskOf its).rules, (taskOf its).weak⟩ := rfl

theorem taskOf_weak (w : Weak) (its : List Item) : taskOf (.weak w :: its) = ⟨(taskOf its).rules, w :: (taskOf its).weak⟩ := rfl

theorem taskOf_itemsOf (T : Task) : taskOf (itemsOf T) = T := by
  obtain ⟨rules, weak⟩ := T
  simp only [itemsOf]
  induction rules with
  | nil =>
    induction weak with
    | nil => rfl
    | cons w weak ih =>
      simp only [List.map_nil, List.nil_append, List.map_cons, taskOf_weak] at ih ⊢
      rw [ih]
  | cons r rules ih => rw [List.map_cons, List.cons_append, taskOf_rule, ih]

theorem toks_itemsOf (T : Task) : T.toks = (itemsOf T).flatMap Item.toks := by
  simp only [Task.toks, itemsOf, List.flatMap_append, List.flatMap_map]
  rfl

theorem items_shown {T : Task} (h : taskOk T = true) : items T.shown = .ok (itemsOf T) := by
  simp only [taskOk, Bool.and_eq_true] at h
  have hok : ∀ i ∈ itemsOf T, i.ok = true := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi; exact allOk h.1.1 r hr
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi; exact allOk h.1.2 w hw
  have hg : ∀ tok ∈ T.toks, Good tok := by
    intro tok ht
    rw [toks_itemsOf] at ht
    obtain ⟨i, hi, ht⟩ := List.mem_flatMap.1 ht
    exact good_item (hok i hi) tok ht
  obtain ⟨found, h1, h2⟩ := lex_render T.toks hg ((render T.toks).length + 1) 1 [] (by omega)
  have h3 : (found.map (·.1)).reverse = T.toks := by rw [h2]; simp
  have hs := statements_toks { fresh := freshName T.toks } rfl (itemsOf T) hok (12 * T.toks.length + 12) (12 * T.toks.length + 12) []
    (by rw [toks_itemsOf]; omega) (by rw [toks_itemsOf]; omega)
  rw [← toks_itemsOf] at hs
  have hb := no_blank _ hg
  simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hb
  simp [items, Task.shown, h1, h3, hb, nameBlanks_good _ hg, constants_good _ _ _ hg, definitions_good _ _ _ _ hg, located,
    resolved, checkClaimed, hs, Bind.bind, Except.bind, pure, Except.pure]

/-- The checker reads what it shows as the same program. -/
theorem task_shown {T : Task} (h : taskOk T = true) : task T.shown = .ok T := by
  have hs : separated T = T := by
    have h := h
    simp only [taskOk, separatesSigns, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [separated, h.2.2]
  simp [task, items_shown h, taskOf_itemsOf, hs, h, Bind.bind, Except.bind, pure, Except.pure]

theorem taskOk_of_read {source : String} {T : Task} (h : task source = .ok T) : taskOk T = true := by
  unfold task at h
  cases hi : items source with
  | error e => simp [hi, Bind.bind, Except.bind] at h
  | ok its =>
    simp only [hi, Bind.bind, Except.bind] at h
    split at h
    · rename_i hok; injection h with h; exact h ▸ hok
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Whatever text a program was read from, the text that the checker shows for it is read as the very same program. -/
theorem shown_of_read {source : String} {T : Task} (h : task source = .ok T) : task T.shown = .ok T :=
  task_shown (taskOk_of_read h)

/-- No answer of a program that was read has both `a` and `-a`. -/
theorem not_both_of_read {source : String} {T : Task} (h : task source = .ok T) {I : Model} (st : T.rules.Stable I)
    {a b : Value} (hab : a.negate = some b) (ha : I a) : ¬ I b := by
  have := taskOk_of_read h
  simp only [taskOk, Bool.and_eq_true] at this
  exact st.not_both this.2 hab ha

/-- Two programs with the same text are the same. -/
theorem shown_injective {T U : Task} (hT : taskOk T = true) (hU : taskOk U = true) (h : T.shown = U.shown) : T = U := by
  have h1 := task_shown hT
  rw [h, task_shown hU] at h1
  exact (Except.ok.inj h1).symm

end Grounding.Parse
