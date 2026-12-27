import Grounding.Parse

/-!
# Shown tokens are read as they were

`lex_render` proves that `lex` takes the text that `render` gives apart into the same tokens.
-/

namespace Grounding.Parse

/-- A token that `Show.lean` writes for a program from the parser. -/
def Good : Token → Prop
  | .name s => isName s = true
  | .var x => isVar x = true
  | .directive d => d = .inf ∨ d = .sup ∨ d = .count ∨ d = .min ∨ d = .max ∨ d = .sum ∨ d = .sumPlus
  | _ => True

/-! ## Numbers -/

theorem digitChar_facts : ∀ d < 10, digit (digitChar d) = d ∧ (digitChar d).isDigit = true ∧
    digitChar d ≠ '\n' ∧ (digitChar d).isWhitespace = false ∧ digitChar d ≠ '%' ∧ digitChar d ≠ '"' ∧ digitChar d ≠ '#' ∧
    digitChar d ≠ 'x' ∧ digitChar d ≠ 'o' ∧ digitChar d ≠ 'b' := by decide

theorem digits_spec (n : Nat) : digits n ≠ [] ∧ (∀ c ∈ digits n, ∃ d < 10, c = digitChar d) ∧
    (digits n).foldl (fun n c => n * 10 + digit c) 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digits]
    split
    · rename_i h
      refine ⟨by simp, ?_, ?_⟩
      · intro c hc
        exact ⟨n, h, by simpa using hc⟩
      · simp [(digitChar_facts n h).1]
    · rename_i h
      obtain ⟨_, h2, h3⟩ := ih (n / 10) (by omega)
      refine ⟨by simp, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h2 c hc
        · exact ⟨n % 10, by omega, by simpa using hc⟩
      · rw [List.foldl_append, h3]
        simp only [List.foldl_cons, List.foldl_nil, (digitChar_facts (n % 10) (by omega)).1]
        omega

theorem digit_of_not_word {c : Char} (h : isWord c = false) : ¬ digit c < 10 := by
  simp only [isWord, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_false_iff] at h
  unfold digit
  have hd : c.isDigit = false := h.1.1.2
  simp only [hd, Bool.false_eq_true, ite_false]
  split
  · omega
  · split
    · omega
    · omega

theorem span_append {p : Char → Bool} {w : List Char} {c : Char} {cs : List Char} (hw : ∀ a ∈ w, p a = true)
    (hc : p c = false) : (w ++ c :: cs).takeWhile p = w ∧ (w ++ c :: cs).dropWhile p = c :: cs := by
  rw [List.takeWhile_append_of_pos hw, List.dropWhile_append_of_pos hw]
  simp [hc]

theorem number_digits (n : Nat) {c : Char} (cs : List Char) (h : isWord c = false) :
    number 10 (digits n ++ c :: cs) = some (n, c :: cs) := by
  obtain ⟨h1, h2, h3⟩ := digits_spec n
  have hs := span_append (p := fun c => decide (digit c < 10)) (w := digits n) (c := c) (cs := cs)
    (by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := h2 a ha
      simp [(digitChar_facts d hd).1, hd])
    (by simpa using digit_of_not_word h)
  simp only [number, hs.1, hs.2, h3]
  simp [h1]

/-! ## Strings -/

theorem string_escape (text s cs : List Char) :
    string text (escape s ++ '"' :: cs) = .ok (text.reverse ++ s, cs) := by
  induction s generalizing text with
  | nil => simp [escape, string]
  | cons c s ih =>
    unfold escape
    split
    · simp at *
    · rename_i h
      injection h with h1 h2
      subst h1 h2
      simp [string, ih]
    · rename_i h
      injection h with h1 h2
      subst h1 h2
      simp [string, ih]
    · rename_i h
      injection h with h1 h2
      subst h1 h2
      simp [string, ih]
    · rename_i h1 h2 h3 h
      injection h with h4 h5
      subst h4 h5
      rw [List.cons_append, string]
      · simp [ih]
      all_goals simp_all

/-! ## Marks -/

theorem mark_text (m : Mark) (c : Char) (cs : List Char) (h : (Token.mark m).endsAt c = true) :
    mark (m.text ++ c :: cs) = some (m, c :: cs) := by
  cases m <;> simp only [Mark.text, List.cons_append, List.nil_append, Token.endsAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢ <;>
    simp_all [mark]

theorem mark_head (m : Mark) : ∃ c cs, m.text = c :: cs ∧ c ≠ '\n' ∧ c.isWhitespace = false ∧ c ≠ '%' ∧ c ≠ '"' ∧ c ≠ '#' ∧
    c.isDigit = false ∧ isWord c = false := by
  cases m <;> exact ⟨_, _, rfl, by decide⟩

/-! ## Words -/

theorem word_facts {c : Char} (h : isWord c = true) :
    c ≠ '\n' ∧ c.isWhitespace = false ∧ c ≠ '%' ∧ c ≠ '"' ∧ c ≠ '#' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; revert h; decide
  · cases hw : c.isWhitespace with
    | false => rfl
    | true =>
      simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide
  · rintro rfl; revert h; decide
  · rintro rfl; revert h; decide
  · rintro rfl; revert h; decide

theorem nameWord_head {c : Char} {cs : List Char} (h : isNameWord (c :: cs) = true) : c.isDigit = false := by
  by_cases hc : c = '_'
  · subst hc; decide
  · have : (c :: cs).dropWhile (· == '_') = c :: cs := by simp [hc]
    rw [isNameWord, this] at h
    simp only [List.head?_cons, Option.map_some, Option.getD_some, Char.isLower, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Char.isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    have := h.1
    simp only [UInt32.le_iff_toNat_le] at this ⊢
    have e1 : 'a'.val.toNat = 97 := by decide
    have e2 : '9'.val.toNat = 57 := by decide
    omega

theorem varWord_head {c : Char} {cs : List Char} (h : isVarWord (c :: cs) = true) : c.isDigit = false := by
  by_cases hc : c = '_'
  · subst hc; decide
  · have : (c :: cs).dropWhile (· == '_') = c :: cs := by simp [hc]
    simp only [isVarWord, this, List.cons.injEq, hc, false_and, decide_false, Bool.false_or, List.head?_cons, Option.map_some,
      Option.getD_some, Char.isUpper, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Char.isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    have := h.1
    simp only [UInt32.le_iff_toNat_le] at this ⊢
    have e1 : 'A'.val.toNat = 65 := by decide
    have e2 : '9'.val.toNat = 57 := by decide
    omega

/-- Only the number 0 starts with a zero. -/
theorem digits_zero {n : Nat} {as : List Char} (h : digits n = '0' :: as) : as = [] ∧ n = 0 := by
  induction n using Nat.strongRecOn generalizing as with
  | _ n ih =>
    rw [digits] at h
    split at h
    · rename_i hn
      injection h with h1 h2
      refine ⟨h2.symm, ?_⟩
      have : ∀ d < 10, digitChar d = '0' → d = 0 := by decide
      exact this n hn h1
    · obtain ⟨h1, _, _⟩ := digits_spec (n / 10)
      cases hd : digits (n / 10) with
      | nil => exact absurd hd h1
      | cons a l =>
        rw [hd, List.cons_append] at h
        injection h with h2 _
        subst h2
        have := (ih (n / 10) (by omega) hd).2
        omega

theorem lex_word (n line : Nat) (out : List (Token × Nat)) (w : List Char) (c : Char) (cs : List Char)
    (hw : ∀ a ∈ w, isWord a = true) (h0 : ∃ a as, w = a :: as ∧ a.isDigit = false) (hc : isWord c = false)
    (hv : (isNameWord w || isVarWord w) = true) :
    lex (n + 1) line out (w ++ c :: cs) = lex n line ((wordToken w, line) :: out) (c :: cs) := by
  obtain ⟨a, as, rfl, ha⟩ := h0
  have hs := span_append (cs := cs) hw hc
  have hwa := hw a (by simp)
  obtain ⟨h1, h2, h3, h4, h5⟩ := word_facts hwa
  rw [List.cons_append] at hs ⊢
  simp only [lex, h1, h2, h3, h4, h5, ha, hwa, ite_false, ite_true, Bool.false_eq_true, hs.1, hs.2, hv]

/-! ## Tokens -/

theorem notWord_of_endsAt {tok : Token} {c : Char} (h : tok.endsAt c = true)
    (ht : (∃ n, tok = .num n) ∨ (∃ s, tok = .name s) ∨ (∃ s, tok = .var s) ∨ tok = .not) : isWord c = false := by
  rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simpa [Token.endsAt] using h

theorem lex_token (n line : Nat) (out : List (Token × Nat)) (tok : Token) (c : Char) (cs : List Char) (hg : Good tok)
    (h : tok.endsAt c = true) :
    lex (n + 1) line out (tok.text ++ c :: cs) = lex n line ((tok, line) :: out) (c :: cs) := by
  cases tok with
  | num k =>
    have hc := notWord_of_endsAt h (.inl ⟨_, rfl⟩)
    have hn := number_digits k cs hc
    obtain ⟨h1, h2, _⟩ := digits_spec k
    simp only [Token.text]
    cases hd : digits k with
    | nil => exact absurd hd h1
    | cons a as =>
      rw [hd] at h2 hn
      obtain ⟨d, hd10, rfl⟩ := h2 a (by simp)
      obtain ⟨_, f1, f2, f3, f4, f5, f6, _⟩ := digitChar_facts d hd10
      -- No `x` comes second.
      have hx : ∀ y ys, as ++ c :: cs = y :: ys → y ≠ 'x' ∧ y ≠ 'o' ∧ y ≠ 'b' := by
        intro y ys hy
        cases as with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hy
          obtain ⟨rfl, _⟩ := hy
          refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert hc; decide)
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at hy
          obtain ⟨rfl, _⟩ := hy
          obtain ⟨e, he, rfl⟩ := h2 b (by simp)
          exact (digitChar_facts e he).2.2.2.2.2.2.2
      have hz : digitChar d = '0' → as = [] ∧ k = 0 := fun e => digits_zero (by rw [hd, e])
      rw [List.cons_append] at hn ⊢
      simp only [lex, f1, f2, f3, f4, f5, f6, ite_false, ite_true, Bool.false_eq_true]
      split
      · rename_i k' cs' hm
        split at hm
        · rename_i hh; exact absurd rfl (hx _ _ hh).1
        · rename_i hh; exact absurd rfl (hx _ _ hh).2.1
        · rename_i hh; exact absurd rfl (hx _ _ hh).2.2
        · rename_i e _ _ _
          obtain ⟨rfl, rfl⟩ := hz e
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.1, ← hm.2]
          rfl
        · rw [hn] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.1, ← hm.2]
      · rename_i hm
        split at hm
        · rename_i hh; exact absurd rfl (hx _ _ hh).1
        · rename_i hh; exact absurd rfl (hx _ _ hh).2.1
        · rename_i hh; exact absurd rfl (hx _ _ hh).2.2
        · simp at hm
        · rw [hn] at hm; simp at hm
  | name s =>
    have hc := notWord_of_endsAt h (.inr (.inl ⟨_, rfl⟩))
    simp only [Good, isName, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    have h0 : ∃ a as, s.toList = a :: as ∧ a.isDigit = false := by
      cases hs : s.toList with
      | nil => rw [hs] at h2; simp [isNameWord] at h2
      | cons a as => rw [hs] at h2; exact ⟨a, as, rfl, nameWord_head h2⟩
    simp only [Token.text]
    rw [lex_word n line out s.toList c cs h1 h0 hc (by simp [h2])]
    simp [wordToken, h2, h3]
  | var s =>
    have hc := notWord_of_endsAt h (.inr (.inr (.inl ⟨_, rfl⟩)))
    simp only [Good, isVar, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hg
    have h0 : ∃ a as, s.toList = a :: as ∧ a.isDigit = false := by
      cases hs : s.toList with
      | nil => rw [hs] at h3; simp [isVarWord] at h3
      | cons a as => rw [hs] at h3; exact ⟨a, as, rfl, varWord_head h3⟩
    have h4 : s.toList ≠ ['n', 'o', 't'] := by
      intro e; rw [e] at h2; revert h2; decide
    simp only [Token.text]
    rw [lex_word n line out s.toList c cs h1 h0 hc (by simp [h3])]
    simp [wordToken, h2, h4]
  | not =>
    have hc := notWord_of_endsAt h (.inr (.inr (.inr rfl)))
    have := lex_word n line out ['n', 'o', 't'] c cs (by decide) ⟨_, _, rfl, by decide⟩ hc (by decide)
    simpa [Token.text, wordToken] using this
  | str s =>
    have := string_escape [] s.toList (c :: cs)
    simp only [Token.text, List.cons_append, List.append_assoc, List.nil_append]
    have e : ('"' : Char).isWhitespace = false := by decide
    simp [lex, this, e]
  | directive d =>
    have hc : isWord c = false ∧ c ≠ '+' := by simpa [Token.endsAt] using h
    have e : ('#' : Char).isWhitespace = false := by decide
    have step : ∀ (w : List Char), (∀ a ∈ w, isWord a = true) → ∀ (x : Char) (xs : List Char), isWord x = false →
        lex (n + 1) line out ('#' :: (w ++ x :: xs)) =
          lex n line ((.directive (directive w (x :: xs)).1, line) :: out) (directive w (x :: xs)).2 := by
      intro w hw x xs hx
      have hs := span_append (cs := xs) hw hx
      simp [lex, e, hs.1, hs.2]
    simp only [Good] at hg
    simp only [Token.text, List.cons_append]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Directive.text, step _ (by decide) c cs hc.1]; rfl
    · rw [Directive.text, step _ (by decide) c cs hc.1]; rfl
    · rw [Directive.text, step _ (by decide) c cs hc.1]; rfl
    · rw [Directive.text, step _ (by decide) c cs hc.1]; rfl
    · rw [Directive.text, step _ (by decide) c cs hc.1]; rfl
    · rw [Directive.text, step _ (by decide) c cs hc.1]
      have : directive ['s', 'u', 'm'] (c :: cs) = (.sum, c :: cs) := by
        unfold directive; split <;> simp_all
      rw [this]
    · exact step ['s', 'u', 'm'] (by decide) '+' (c :: cs) (by decide)
  | mark m =>
    have hm := mark_text m c cs h
    obtain ⟨a, as, ht, f1, f2, f3, f4, f5, f6, f7⟩ := mark_head m
    simp only [Token.text]
    rw [ht, List.cons_append] at hm ⊢
    simp only [lex, f1, f2, f3, f4, f5, f6, f7, ite_false, Bool.false_eq_true, hm]

/-! ## Texts -/

theorem endsAt_blank (tok : Token) : tok.endsAt ' ' = true ∧ tok.endsAt '\n' = true := by
  cases tok with
  | mark m => cases m <;> decide
  | _ => exact ⟨rfl, rfl⟩

theorem text_head {tok : Token} (hg : Good tok) : ∃ c cs, tok.text = c :: cs := by
  cases h : tok.text with
  | cons c cs => exact ⟨c, cs, rfl⟩
  | nil =>
    exfalso
    cases tok with
    | num k => exact (digits_spec k).1 h
    | name s =>
      simp only [Token.text] at h
      simp [Good, isName, h, isNameWord] at hg
    | var s =>
      simp only [Token.text] at h
      simp [Good, isVar, isVarWord, h] at hg
    | mark m => cases m <;> simp [Token.text, Mark.text] at h
    | _ => simp [Token.text] at h

theorem lex_render (toks : List Token) (hg : ∀ tok ∈ toks, Good tok) (n line : Nat) (out : List (Token × Nat))
    (hn : (render toks).length < n) :
    ∃ found, lex n line out (render toks) = .ok found ∧ found.map (·.1) = toks.reverse ++ out.map (·.1) := by
  induction toks generalizing n line out with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [render] at hn; omega⟩
    exact ⟨out, by simp [render, lex], by simp⟩
  | cons a rest ih =>
    have ha := hg a (by simp)
    obtain ⟨c0, cs0, ht⟩ := text_head ha
    cases rest with
    | nil =>
      simp only [render, ht, List.length_append, List.length_cons, List.length_nil] at hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      refine ⟨(a, line) :: out, ?_, by simp⟩
      rw [render, lex_token _ line out a '\n' [] ha (endsAt_blank a).2]
      simp [lex]
    | cons b rest =>
      have hb := hg b (by simp)
      obtain ⟨c1, cs1, ht1⟩ := text_head hb
      have hr : ∃ cs, render (b :: rest) = c1 :: cs := by
        cases rest with
        | nil => exact ⟨cs1 ++ ['\n'], by simp [render, ht1]⟩
        | cons d rest => exact ⟨cs1 ++ (gap b d ++ render (d :: rest)), by simp [render, ht1]⟩
      obtain ⟨cs, hr⟩ := hr
      have ih := ih (fun t ht => hg t (by simp [ht]))
      simp only [render, List.length_append, ht, List.length_cons] at hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [render, List.append_assoc]
      -- What is between the tokens.
      have hgap : (gap a b = ['\n']) ∨ (gap a b = [] ∧ a.endsAt c1 = true) ∨ gap a b = [' '] := by
        unfold gap
        split
        · exact .inl rfl
        · split
          · rename_i h
            simp only [ht1, List.headD_cons, Bool.and_eq_true] at h
            exact .inr (.inl ⟨rfl, h.2⟩)
          · exact .inr (.inr rfl)
      rcases hgap with hgap | ⟨hgap, he⟩ | hgap
      · rw [hgap] at hn ⊢
        simp only [List.length_cons, List.length_nil] at hn
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [List.cons_append, List.nil_append, lex_token _ line out a '\n' _ ha (endsAt_blank a).2]
        obtain ⟨found, h1, h2⟩ := ih n (line + 1) ((a, line) :: out) (by omega)
        exact ⟨found, by simp [lex, h1], by simp [h2]⟩
      · rw [hgap] at hn ⊢
        rw [List.nil_append, hr, lex_token _ line out a c1 _ ha he, ← hr]
        obtain ⟨found, h1, h2⟩ := ih n line ((a, line) :: out) (by simp at hn; omega)
        exact ⟨found, h1, by simp [h2]⟩
      · rw [hgap] at hn ⊢
        simp only [List.length_cons, List.length_nil] at hn
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [List.cons_append, List.nil_append, lex_token _ line out a ' ' _ ha (endsAt_blank a).1]
        obtain ⟨found, h1, h2⟩ := ih n line ((a, line) :: out) (by omega)
        have e : (' ' : Char).isWhitespace = true := by decide
        exact ⟨found, by simp [lex, h1, e], by simp [h2]⟩

end Grounding.Parse
