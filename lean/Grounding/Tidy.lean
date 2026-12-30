import Grounding.Combine
import Grounding.Either

/-!
# The normal form

A conditional literal starts as an aggregate, and grounders often write what is left of it as plain literals. So this
makes literals of the aggregates that say no more than these.
-/

namespace Grounding

/-- The literals that an aggregate is as good as. -/
def ALit.lits? : ALit → Option (List GLit)
  | (.pos, ⟨fold, [(t, cond)], least⟩) => if 0 < least ∧ least ≤ fold.weight t then some cond else none
  | _ => none

theorem ALit.lits?_spec {x : ALit} {cond : List GLit} (h : x.lits? = some cond) {S I : Model} (hS : ∀ a, S a → I a) :
    x.holds S I ↔ HoldsAt S I cond := by
  unfold ALit.lits? at h
  split at h
  · next fold t c least =>
    split at h
    · next hl =>
      cases h
      have one : ∀ M : Model, (FAgg.mk fold [(t, cond)] least).holds M I ↔ HoldsAt M I cond := by
        intro M
        have counts : ∀ u, (FAgg.mk fold [(t, cond)] least).counts M I u ↔ u = t ∧ HoldsAt M I cond := by
          intro u
          simp only [FAgg.counts, List.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ => ⟨h1, h2 ▸ h3⟩, fun ⟨h1, h2⟩ => ⟨_, ⟨h1, rfl⟩, h2⟩⟩
        constructor
        · rintro ⟨n, ⟨all, _, hall, rfl⟩, hle⟩
          refine Classical.byContradiction fun hn => ?_
          have : all = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => hn ((counts u).1 ((hall u).1 hu)).2
          subst this
          simp only [List.map_nil, List.sum_nil] at hle
          omega
        · intro hc
          exact ⟨_, ⟨[t], by simp, fun u => by rw [counts]; simp [hc], rfl⟩, by simpa using hl.2⟩
      simp only [ALit.holds, one]
      exact ⟨fun h => h.1, fun h => ⟨h, h.mono hS⟩⟩
    · cases h
  · cases h

/-- The literals that some aggregates are as good as, and the aggregates that are left. -/
def tidyAggs (xs : List ALit) : List GLit × List ALit :=
  (xs.flatMap fun x => x.lits?.getD [], xs.filter fun x => x.lits?.isNone)

theorem tidyAggs_spec {xs : List ALit} {S I : Model} (hS : ∀ a, S a → I a) :
    AllMet S I xs ↔ HoldsAt S I (tidyAggs xs).1 ∧ AllMet S I (tidyAggs xs).2 := by
  simp only [tidyAggs, AllMet, HoldsAt, List.mem_flatMap, List.mem_filter]
  constructor
  · intro h
    refine ⟨?_, fun x hx => h x hx.1⟩
    rintro l ⟨x, hx, hl⟩
    cases e : x.lits? with
    | none => simp [e] at hl
    | some cond =>
      rw [e] at hl
      exact (ALit.lits?_spec e hS).1 (h x hx) l hl
  · rintro ⟨h1, h2⟩ x hx
    cases e : x.lits? with
    | some cond => exact (ALit.lits?_spec e hS).2 fun l hl => h1 l ⟨x, hx, by rw [e]; exact hl⟩
    | none => exact h2 x ⟨hx, by rw [e]; rfl⟩

theorem holdsAt_append {S I : Model} {xs ys : List GLit} : HoldsAt S I (xs ++ ys) ↔ HoldsAt S I xs ∧ HoldsAt S I ys := by
  simp only [HoldsAt, List.mem_append, or_imp, forall_and]

def tidyRule (x : GRule × List ALit) : GRule × List ALit := ({ x.1 with body := x.1.body ++ (tidyAggs x.2).1 }, (tidyAggs x.2).2)

def tidyForbidden (x : List GLit × List ALit) : List GLit × List ALit := (x.1 ++ (tidyAggs x.2).1, (tidyAggs x.2).2)

def tidyCount (x : FCount × List ALit) : FCount × List ALit := ({ x.1 with body := x.1.body ++ (tidyAggs x.2).1 }, (tidyAggs x.2).2)

def tidy (F : AFGround) : AFGround := ⟨F.rules.map tidyRule, F.forbidden.map tidyForbidden, F.counts.map tidyCount⟩

theorem tidy_closed {F : AFGround} {S I : Model} (hS : ∀ a, S a → I a) :
    Closed (F.read S I) I S ↔ Closed ((tidy F).read S I) I S := by
  rw [closed_iff, closed_iff]
  constructor
  · intro h r ys hr hx hb hf
    obtain ⟨⟨r, xs⟩, hm', e⟩ := List.mem_map.1 hr
    cases e
    have hb := holdsAt_append.1 hb
    exact h r xs hm' ((tidyAggs_spec hS).2 ⟨hb.2, hx⟩) hb.1 hf
  · intro h r xs hr hx hb hf
    have hx := (tidyAggs_spec hS).1 hx
    exact h (tidyRule (r, xs)).1 _ (List.mem_map_of_mem (f := tidyRule) hr) hx.2 (holdsAt_append.2 ⟨hb, hx.1⟩) hf

theorem tidy_stable (F : AFGround) (I : Model) : F.Stable I ↔ (tidy F).Stable I := by
  have hI : ∀ a, I a → I a := fun _ h => h
  constructor
  · intro st
    refine ⟨(tidy_closed hI).1 st.closed, fun S hS cl => st.least S hS ((tidy_closed hS).2 cl), ?_, ?_⟩
    · rintro body ⟨ys, hm, hx⟩ hb
      obtain ⟨⟨b, xs⟩, hm', e⟩ := List.mem_map.1 hm
      cases e
      have hb := holdsAt_append.1 (holdsAt_same.2 hb)
      exact st.allowed b ⟨xs, hm', (tidyAggs_spec hI).2 ⟨hb.2, hx⟩⟩ (holdsAt_same.1 hb.1)
    · rintro _ ⟨d, ys, hm, hx, rfl⟩ hb
      obtain ⟨⟨c, xs⟩, hm', e⟩ := List.mem_map.1 hm
      cases e
      have hb := holdsAt_append.1 (holdsAt_same.2 hb)
      exact st.counted c.toCount ⟨c, xs, hm', (tidyAggs_spec hI).2 ⟨hb.2, hx⟩, rfl⟩ (holdsAt_same.1 hb.1)
  · intro st
    refine ⟨(tidy_closed hI).2 st.closed, fun S hS cl => st.least S hS ((tidy_closed hS).1 cl), ?_, ?_⟩
    · rintro body ⟨xs, hm, hx⟩ hb
      have hx := (tidyAggs_spec hI).1 hx
      exact st.allowed _ ⟨_, List.mem_map_of_mem (f := tidyForbidden) hm, hx.2⟩ (holdsAt_same.1 (holdsAt_append.2 ⟨holdsAt_same.2 hb, hx.1⟩))
    · rintro _ ⟨c, xs, hm, hx, rfl⟩ hb
      have hx := (tidyAggs_spec hI).1 hx
      exact st.counted (tidyCount (c, xs)).1.toCount ⟨_, _, List.mem_map_of_mem (f := tidyCount) hm, hx.2, rfl⟩
        (holdsAt_same.1 (holdsAt_append.2 ⟨holdsAt_same.2 hb, hx.1⟩))

/-- The normal form. -/
def normalize : Nat → AFGround → AFGround
  | 0, F => F
  | n + 1, F =>
    let G := normalizeOnce F
    let H := tidy (dropIdle (dropForbidden (combine G)))
    -- A rule that is left out may have been the last one for its atom, which matters to other rules.
    let isSettled := F.aggCount = 0 && !F.rules.any fun r => clashes r.1.body
    if H.rules.length = G.rules.length && H.aggCount = G.aggCount && (isSettled || G.size = F.size) then H else normalize n H

theorem normalize_stable : ∀ (n : Nat) (F : AFGround) (I : Model),
    F.Stable I ↔ (normalize n F).Stable I
  | 0, _, _ => Iff.rfl
  | n + 1, F, I => by
    have once := ((((normalizeOnce_stable F I).trans (combine_stable (normalizeOnce F) I)).trans
      (dropForbidden_stable _ I)).trans (dropIdle_stable _ I)).trans (tidy_stable _ I)
    simp only [normalize]
    split
    · exact once
    · exact once.trans (normalize_stable n _ I)

end Grounding
