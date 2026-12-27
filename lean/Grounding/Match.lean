import Grounding.Finite

/-!
# Finding a rule's instances

There are infinitely many values to try for each variable, but only those matter that match the atoms of `J`. This
matches literals one by one, and the theorems say that it misses nothing: it only ever needs to narrow the values down,
so where it doesn't know how to use a term, it leaves the variables open.
-/

namespace Grounding

/-! ## Partial assignments -/

abbrev Subst := List (String × Value)

def Subst.fn (s : Subst) (x : String) : Value := (s.lookup x).getD .inf

/-- `σ` gives the variables in `s` the same values. -/
def Ext (s : Subst) (σ : String → Value) : Prop := ∀ x v, s.lookup x = some v → σ x = v

def Subst.binds (s : Subst) (xs : List String) : Bool := xs.all fun x => (s.lookup x).isSome

theorem Ext.agree {s : Subst} {σ : String → Value} (h : Ext s σ) {xs : List String} (hb : s.binds xs = true) :
    Agree xs σ s.fn := by
  intro x hx
  simp only [Subst.binds, List.all_eq_true] at hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hb x hx)
  simp [Subst.fn, hv, h x v hv]

theorem Ext.cons {s : Subst} {σ : String → Value} (h : Ext s σ) (x : String) : Ext ((x, σ x) :: s) σ := by
  intro y v hy
  simp only [List.lookup] at hy
  split at hy
  · next he => simp only [beq_iff_eq] at he; cases hy; rw [he]
  · exact h y v hy

theorem Agree.mono {xs ys : List String} {σ τ : String → Value} (h : Agree xs σ τ) (hs : ∀ x ∈ ys, x ∈ xs) :
    Agree ys σ τ := fun x hx => h x (hs x hx)

theorem Agree.symm {xs : List String} {σ τ : String → Value} (h : Agree xs σ τ) : Agree xs τ σ :=
  fun x hx => (h x hx).symm

mutual
theorem Term.vals_congr {σ τ : String → Value} : ∀ (t : Term), Agree t.vars σ τ → t.vals σ = t.vals τ
  | .val _, _ => rfl
  | .var x, h => by simp [Term.vals, h x (by simp [Term.vars])]
  | .fn _ ts, h => by simp only [Term.vals]; rw [Term.valsAll_congr ts h]
  | .bin _ a b, h => by
    simp only [Term.vals]
    rw [Term.vals_congr a (h.mono (by simp +contextual [Term.vars])),
      Term.vals_congr b (h.mono (by simp +contextual [Term.vars]))]
  | .neg a, h => by simp only [Term.vals]; rw [Term.vals_congr a h]
  | .compl a, h => by simp only [Term.vals]; rw [Term.vals_congr a h]
  | .abs a, h => by simp only [Term.vals]; rw [Term.vals_congr a h]
  | .range a b, h => by
    simp only [Term.vals]
    rw [Term.vals_congr a (h.mono (by simp +contextual [Term.vars])),
      Term.vals_congr b (h.mono (by simp +contextual [Term.vars]))]
  | .pool ts, h => by simp only [Term.vals]; rw [Term.valsAny_congr ts h]
theorem Term.valsAll_congr {σ τ : String → Value} :
    ∀ (ts : List Term), Agree (Term.varsAll ts) σ τ → Term.valsAll σ ts = Term.valsAll τ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.valsAll]
    rw [Term.vals_congr t (h.mono (by simp +contextual [Term.varsAll])),
      Term.valsAll_congr ts (h.mono (by simp +contextual [Term.varsAll]))]
theorem Term.valsAny_congr {σ τ : String → Value} :
    ∀ (ts : List Term), Agree (Term.varsAll ts) σ τ → Term.valsAny σ ts = Term.valsAny τ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.valsAny]
    rw [Term.vals_congr t (h.mono (by simp +contextual [Term.varsAll])),
      Term.valsAny_congr ts (h.mono (by simp +contextual [Term.varsAll]))]
end

theorem Lit.instances_congr {σ τ : String → Value} (l : Lit) (h : Agree l.vars σ τ) :
    l.instances σ = l.instances τ := by
  cases l with
  | atom s t => simp only [Lit.instances]; rw [Term.vals_congr t h]
  | cmp a r b =>
    simp only [Lit.instances]
    rw [Term.vals_congr a (h.mono (by simp +contextual [Lit.vars])),
      Term.vals_congr b (h.mono (by simp +contextual [Lit.vars]))]

theorem instances_congr {σ τ : String → Value} : ∀ (ls : List Lit), Agree (varsOf ls) σ τ →
    instances σ ls = instances τ ls
  | [], _ => rfl
  | l :: ls, h => by
    simp only [instances]
    rw [Lit.instances_congr l (h.mono (by simp +contextual [varsOf])),
      instances_congr ls (h.mono (by
        intro x hx
        simp only [varsOf, List.flatMap_cons, List.mem_append] at hx ⊢
        exact .inr hx))]

theorem boundVals_congr {σ τ : String → Value} (t : Option Term) (h : Agree (boundVars t) σ τ) :
    boundVals σ t = boundVals τ t := by
  cases t with
  | none => rfl
  | some t => simp only [boundVals]; rw [Term.vals_congr t h]

/-! ## Matching a term with a value -/

/-- The first operand, given the result and the second. `none` if this doesn't know, and `some []` if there is none. -/
def Op.solveLeft (op : Op) (result b : Int) : Option (List Int) :=
  match op with
  | .add => some [result - b]
  | .sub => some [result + b]
  | .mul => if b = 0 then none else if result % b = 0 then some [result / b] else some []
  | _ => none

def Op.solveRight (op : Op) (result a : Int) : Option (List Int) :=
  match op with
  | .add => some [result - a]
  | .sub => some [a - result]
  | .mul => if a = 0 then none else if result % a = 0 then some [result / a] else some []
  | _ => none

theorem Op.solveLeft_spec {op : Op} {a b c : Int} (h : op.int a b = some c) {all : List Int}
    (hs : op.solveLeft c b = some all) : a ∈ all := by
  cases op <;> simp only [Op.int, Option.some.injEq] at h <;> simp only [Op.solveLeft] at hs
  case add => cases hs; simp; omega
  case sub => cases hs; simp; omega
  case mul =>
    subst h
    split at hs
    · cases hs
    · next hb =>
      simp only [Int.mul_emod_left, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      simp [Int.mul_ediv_cancel _ hb]
  all_goals cases hs

theorem Op.solveRight_spec {op : Op} {a b c : Int} (h : op.int a b = some c) {all : List Int}
    (hs : op.solveRight c a = some all) : b ∈ all := by
  cases op <;> simp only [Op.int, Option.some.injEq] at h <;> simp only [Op.solveRight] at hs
  case add => cases hs; simp; omega
  case sub => cases hs; simp; omega
  case mul =>
    subst h
    split at hs
    · cases hs
    · next hb =>
      simp only [Int.mul_emod_right, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      simp [Int.mul_ediv_cancel_left _ hb]
  all_goals cases hs

theorem Op.apply_eq {op : Op} {x y v : Value} (h : op.apply x y = some v) :
    ∃ a b c, x = .num a ∧ y = .num b ∧ v = .num c ∧ op.int a b = some c := by
  cases x <;> cases y <;> simp only [Op.apply, Option.map_eq_some_iff] at h
  case num.num a b =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨a, b, c, rfl, rfl, rfl, hc⟩
  all_goals cases h

theorem Value.mapNum_eq {f : Int → Int} {x v : Value} (h : x.mapNum f = some v) : ∃ a, x = .num a ∧ v = .num (f a) := by
  cases x <;> simp only [Value.mapNum] at h
  case num a => cases h; exact ⟨a, rfl, rfl⟩
  all_goals cases h

theorem flipName_flipName (s : String) : flipName (flipName s) = s := by
  obtain ⟨cs, rfl⟩ : ∃ cs, s = String.ofList cs := ⟨s.toList, by simp⟩
  simp only [flipName, String.toList_ofList]
  split
  · next h =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      by_cases hc : c = '-'
      · subst hc
        simp only [List.takeWhile_cons, decide_true, ite_true, List.length_cons] at h
        have : ¬ (cs.takeWhile (· = '-')).length % 2 = 1 := by omega
        simp [this]
      · simp [hc] at h
  · next h =>
    have : ((cs.takeWhile (· = '-')).length + 1) % 2 = 1 := by omega
    simp [this]

theorem Value.negate_negate {x v : Value} (h : x.negate = some v) : v.negate = some x := by
  cases x <;> simp only [Value.negate, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Value.negate, flipName_flipName]

/-- The numbers among the values of a term whose variables are bound, or `none`. -/
def known (s : Subst) (t : Term) : Option (List Value) :=
  if s.binds t.vars then some (t.vals s.fn) else none

theorem known_spec {s : Subst} {σ : String → Value} (h : Ext s σ) {t : Term} {vs : List Value}
    (hk : known s t = some vs) : vs = t.vals σ := by
  simp only [known] at hk
  split at hk
  · next hb => cases hk; exact (Term.vals_congr t (h.agree hb)).symm
  · cases hk

mutual
/-- Ways to extend `s` that may give `t` the value `v`. -/
def matchTerm : Term → Value → Subst → List Subst
  | .val w, v, s => if w = v then [s] else []
  | .var x, v, s => match s.lookup x with
    | some w => if w = v then [s] else []
    | none => [(x, v) :: s]
  | .fn f ts, v, s => match v with
    | .fn g vs => if f = g then matchTerms ts vs s else []
    | _ => []
  | .pool ts, v, s => matchAny ts v s
  | .neg a, v, s => match v.negate with
    | some x => matchTerm a x s
    | none => []
  | .bin op a b, v, s => match v with
    | .num n =>
      match known s b with
      | some ys => ys.flatMap fun y => match y with
        | .num y => match op.solveLeft n y with
          | some xs => xs.flatMap fun x => matchTerm a (.num x) s
          | none => [s]
        | _ => []
      | none => match known s a with
        | some xs => xs.flatMap fun x => match x with
          | .num x => match op.solveRight n x with
            | some ys => ys.flatMap fun y => matchTerm b (.num y) s
            | none => [s]
          | _ => []
        | none => [s]
    | _ => []
  | .compl a, v, s => match v with
    | .num n => matchTerm a (.num (complInt n)) s
    | _ => []
  | .abs _, _, s => [s]
  | .range _ _, _, s => [s]
def matchTerms : List Term → List Value → Subst → List Subst
  | [], [], s => [s]
  | t :: ts, v :: vs, s => (matchTerm t v s).flatMap fun s' => matchTerms ts vs s'
  | _, _, _ => []
def matchAny : List Term → Value → Subst → List Subst
  | [], _, _ => []
  | t :: ts, v, s => matchTerm t v s ++ matchAny ts v s
end

mutual
theorem matchTerm_complete {σ : String → Value} : ∀ (t : Term) (v : Value) (s : Subst), v ∈ t.vals σ → Ext s σ →
    ∃ s' ∈ matchTerm t v s, Ext s' σ
  | .val w, v, s, hv, he => by
    simp only [Term.vals, List.mem_singleton] at hv
    exact ⟨s, by simp [matchTerm, hv], he⟩
  | .var x, v, s, hv, he => by
    simp only [Term.vals, List.mem_singleton] at hv
    subst hv
    cases hl : s.lookup x with
    | some w => exact ⟨s, by simp [matchTerm, hl, he x w hl], he⟩
    | none => exact ⟨(x, σ x) :: s, by simp [matchTerm, hl], he.cons x⟩
  | .fn f ts, v, s, hv, he => by
    simp only [Term.vals, List.mem_map] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    obtain ⟨s', hs', he'⟩ := matchTerms_complete ts vs s hvs he
    exact ⟨s', by simpa [matchTerm] using hs', he'⟩
  | .pool ts, v, s, hv, he => by
    simp only [Term.vals] at hv
    simpa only [matchTerm] using matchAny_complete ts v s hv he
  | .neg a, v, s, hv, he => by
    simp only [Term.vals, List.mem_filterMap] at hv
    obtain ⟨x, hx, hm⟩ := hv
    simpa only [matchTerm, Value.negate_negate hm] using matchTerm_complete a x s hx he
  | .compl a, v, s, hv, he => by
    simp only [Term.vals, List.mem_filterMap] at hv
    obtain ⟨x, hx, hm⟩ := hv
    obtain ⟨n, rfl, rfl⟩ := Value.mapNum_eq hm
    have : complInt (complInt n) = n := by simp only [complInt]; omega
    simpa only [matchTerm, this] using matchTerm_complete a (.num n) s hx he
  | .abs _, _, s, _, he => ⟨s, by simp [matchTerm], he⟩
  | .range _ _, _, s, _, he => ⟨s, by simp [matchTerm], he⟩
  | .bin op a b, v, s, hv, he => by
    simp only [Term.vals, List.mem_flatMap, List.mem_filterMap] at hv
    obtain ⟨x, hx, y, hy, hop⟩ := hv
    obtain ⟨m, n, c, rfl, rfl, rfl, hc⟩ := Op.apply_eq hop
    simp only [matchTerm]
    split
    · next ys hk =>
      rw [known_spec he hk]
      simp only [List.mem_flatMap]
      cases hl : op.solveLeft c n with
      | none => exact ⟨s, ⟨_, hy, by simp [hl]⟩, he⟩
      | some xs =>
        obtain ⟨s', hs', he'⟩ := matchTerm_complete a (.num m) s hx he
        exact ⟨s', ⟨_, hy, by simpa [hl] using ⟨m, Op.solveLeft_spec hc hl, hs'⟩⟩, he'⟩
    · split
      · next xs hk =>
        rw [known_spec he hk]
        simp only [List.mem_flatMap]
        cases hl : op.solveRight c m with
        | none => exact ⟨s, ⟨_, hx, by simp [hl]⟩, he⟩
        | some ys =>
          obtain ⟨s', hs', he'⟩ := matchTerm_complete b (.num n) s hy he
          exact ⟨s', ⟨_, hx, by simpa [hl] using ⟨n, Op.solveRight_spec hc hl, hs'⟩⟩, he'⟩
      · exact ⟨s, by simp, he⟩
theorem matchTerms_complete {σ : String → Value} : ∀ (ts : List Term) (vs : List Value) (s : Subst),
    vs ∈ Term.valsAll σ ts → Ext s σ → ∃ s' ∈ matchTerms ts vs s, Ext s' σ
  | [], vs, s, hv, he => by
    simp only [Term.valsAll, List.mem_singleton] at hv
    subst hv
    exact ⟨s, by simp [matchTerms], he⟩
  | t :: ts, vs, s, hv, he => by
    simp only [Term.valsAll, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨w, hw, ws, hws, rfl⟩ := hv
    obtain ⟨s1, h1, he1⟩ := matchTerm_complete t w s hw he
    obtain ⟨s2, h2, he2⟩ := matchTerms_complete ts ws s1 hws he1
    exact ⟨s2, by simp only [matchTerms, List.mem_flatMap]; exact ⟨s1, h1, h2⟩, he2⟩
theorem matchAny_complete {σ : String → Value} : ∀ (ts : List Term) (v : Value) (s : Subst),
    v ∈ Term.valsAny σ ts → Ext s σ → ∃ s' ∈ matchAny ts v s, Ext s' σ
  | [], _, _, hv, _ => by simp [Term.valsAny] at hv
  | t :: ts, v, s, hv, he => by
    simp only [Term.valsAny, List.mem_append] at hv
    simp only [matchAny, List.mem_append]
    rcases hv with hv | hv
    · obtain ⟨s', h, he'⟩ := matchTerm_complete t v s hv he
      exact ⟨s', .inl h, he'⟩
    · obtain ⟨s', h, he'⟩ := matchAny_complete ts v s hv he
      exact ⟨s', .inr h, he'⟩
end

/-! ## An index of the atoms in `J` -/

/-- An atom's predicate and number of arguments, and perhaps one argument with its place. -/
abbrev Key := String × Nat × Option (Nat × Value)

def argKeys (f : String) (n : Nat) : Nat → List Value → List Key
  | _, [] => []
  | i, v :: vs => (f, n, some (i, v)) :: argKeys f n (i + 1) vs

def keysOf : Value → List Key
  | .fn f vs => (f, vs.length, none) :: argKeys f vs.length 0 vs
  | _ => []

abbrev Index := Std.HashMap Key (List Value)

def Index.addKeys (ix : Index) (v : Value) : List Key → Index
  | [] => ix
  | k :: ks => Index.addKeys (ix.insert k (v :: ix.getD k [])) v ks

def Index.build : List Value → Index → Index
  | [], ix => ix
  | v :: vs, ix => Index.build vs (Index.addKeys ix v (keysOf v))

theorem Index.addKeys_mono {v w : Value} {k : Key} : ∀ (ks : List Key) (ix : Index), w ∈ ix.getD k [] →
    w ∈ (Index.addKeys ix v ks).getD k []
  | [], _, h => h
  | j :: ks, ix, h => by
    simp only [Index.addKeys]
    refine Index.addKeys_mono ks _ ?_
    rw [Std.HashMap.getD_insert]
    split
    · next he => rw [beq_iff_eq] at he; subst he; exact List.mem_cons_of_mem _ h
    · exact h

theorem Index.addKeys_mem {v : Value} {k : Key} : ∀ (ks : List Key) (ix : Index), k ∈ ks →
    v ∈ (Index.addKeys ix v ks).getD k []
  | j :: ks, ix, h => by
    simp only [Index.addKeys]
    rcases List.mem_cons.1 h with rfl | h
    · exact Index.addKeys_mono ks _ (by simp)
    · exact Index.addKeys_mem ks _ h

theorem Index.build_mono {w : Value} {k : Key} : ∀ (vs : List Value) (ix : Index), w ∈ ix.getD k [] →
    w ∈ (Index.build vs ix).getD k []
  | [], _, h => h
  | _ :: vs, _, h => Index.build_mono vs _ (Index.addKeys_mono _ _ h)

theorem Index.build_mem {v : Value} {k : Key} : ∀ (vs : List Value) (ix : Index), v ∈ vs → k ∈ keysOf v →
    v ∈ (Index.build vs ix).getD k []
  | w :: vs, ix, h, hk => by
    simp only [Index.build]
    rcases List.mem_cons.1 h with rfl | h
    · exact Index.build_mono vs _ (Index.addKeys_mem _ _ hk)
    · exact Index.build_mem vs _ h hk

/-- The atoms that may be true, ready for matching. -/
structure Table where
  J : Atoms
  index : Index
  complete : ∀ v ∈ J, ∀ k ∈ keysOf v, v ∈ index.getD k []

def Table.of (J : Atoms) : Table :=
  ⟨J, Index.build J.toList ∅, fun _ hv _ hk => Index.build_mem _ _ (Std.HashSet.mem_toList.2 hv) hk⟩

/-- The first argument that has just one value, with its place. -/
def firstKnown (s : Subst) : Nat → List Term → Option (Nat × Value)
  | _, [] => none
  | i, t :: ts => match known s t with
    | some [v] => some (i, v)
    | _ => firstKnown s (i + 1) ts

theorem Term.valsAll_length {σ : String → Value} : ∀ (ts : List Term) (vs : List Value), vs ∈ Term.valsAll σ ts →
    vs.length = ts.length
  | [], vs, h => by simp only [Term.valsAll, List.mem_singleton] at h; simp [h]
  | t :: ts, vs, h => by
    simp only [Term.valsAll, List.mem_flatMap, List.mem_map] at h
    obtain ⟨w, _, ws, hws, rfl⟩ := h
    simp [Term.valsAll_length ts ws hws]

theorem firstKnown_spec {s : Subst} {σ : String → Value} (he : Ext s σ) {f : String} {n : Nat} :
    ∀ (ts : List Term) (i : Nat) (p : Nat × Value) (vs : List Value), firstKnown s i ts = some p →
      vs ∈ Term.valsAll σ ts → (f, n, some p) ∈ argKeys f n i vs
  | [], _, _, _, h, _ => by simp [firstKnown] at h
  | t :: ts, i, p, vs, h, hv => by
    simp only [Term.valsAll, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨w, hw, ws, hws, rfl⟩ := hv
    simp only [firstKnown] at h
    split at h
    · next v hk =>
      cases h
      have := known_spec he hk
      rw [← this, List.mem_singleton] at hw
      simp [argKeys, hw]
    · exact List.mem_cons_of_mem _ (firstKnown_spec he ts (i + 1) p ws h hws)

/-- Atoms of `J` that may match this term. -/
def Table.candidates (T : Table) (s : Subst) : Term → List Value
  | .val v => if T.J.contains v then [v] else []
  | .fn f ts => T.index.getD (f, ts.length, firstKnown s 0 ts) []
  | _ => T.J.toList

theorem Table.candidates_complete (T : Table) {s : Subst} {σ : String → Value} (he : Ext s σ) (t : Term) (v : Value)
    (hv : v ∈ t.vals σ) (hJ : v ∈ T.J) : v ∈ T.candidates s t := by
  cases t with
  | val w =>
    simp only [Term.vals, List.mem_singleton] at hv
    subst hv
    simp [Table.candidates, hJ]
  | fn f ts =>
    simp only [Term.vals, List.mem_map] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    have hl := Term.valsAll_length ts vs hvs
    refine T.complete _ hJ _ ?_
    simp only [keysOf, hl]
    cases hf : firstKnown s 0 ts with
    | none => exact List.mem_cons_self
    | some p => exact List.mem_cons_of_mem _ (firstKnown_spec he ts 0 p vs hf hvs)
  | _ => exact Std.HashSet.mem_toList.2 hJ

/-! ## Matching literals -/

def matchLit (T : Table) (s : Subst) : Lit → List Subst
  | .atom .pos t => (T.candidates s t).flatMap fun v => matchTerm t v s
  | .atom _ _ => [s]
  | .cmp a rel b =>
    match known s a, known s b with
    | some xs, some ys => if xs.any fun x => ys.any fun y => rel.holds x y then [s] else []
    | some xs, none => if rel = .eq then xs.flatMap fun x => matchTerm b x s else [s]
    | none, some ys => if rel = .eq then ys.flatMap fun y => matchTerm a y s else [s]
    | none, none => [s]

def matchLits (T : Table) : List Lit → List Subst → List Subst
  | [], ss => ss
  | l :: ls, ss => matchLits T ls (ss.flatMap fun s => matchLit T s l)

/-- `σ` satisfies the literal, as far as `J` tells. -/
def Fits (J : Atoms) (σ : String → Value) : Lit → Prop
  | .atom .pos t => ∃ v ∈ t.vals σ, v ∈ J
  | .atom _ _ => True
  | .cmp a rel b => ∃ x ∈ a.vals σ, ∃ y ∈ b.vals σ, rel.holds x y = true

theorem matchLit_complete (T : Table) {s : Subst} {σ : String → Value} (he : Ext s σ) (l : Lit) (h : Fits T.J σ l) :
    ∃ s' ∈ matchLit T s l, Ext s' σ := by
  cases l with
  | atom sg t =>
    cases sg
    · obtain ⟨v, hv, hJ⟩ := h
      obtain ⟨s', hs', he'⟩ := matchTerm_complete t v s hv he
      exact ⟨s', by simp only [matchLit, List.mem_flatMap]; exact ⟨v, T.candidates_complete he t v hv hJ, hs'⟩, he'⟩
    · exact ⟨s, by simp [matchLit], he⟩
    · exact ⟨s, by simp [matchLit], he⟩
  | cmp a rel b =>
    obtain ⟨x, hx, y, hy, hr⟩ := h
    simp only [matchLit]
    split
    · next ha hb =>
      rw [known_spec he ha, known_spec he hb]
      refine ⟨s, ?_, he⟩
      have : ((a.vals σ).any fun x => (b.vals σ).any fun y => rel.holds x y) = true := by
        simp only [List.any_eq_true]; exact ⟨x, hx, y, hy, hr⟩
      simp [this]
    · next ha _ =>
      split
      · next hq =>
        subst hq
        simp only [Rel.holds, decide_eq_true_eq] at hr
        subst hr
        obtain ⟨s', hs', he'⟩ := matchTerm_complete b x s hy he
        exact ⟨s', by simp only [List.mem_flatMap]; exact ⟨x, by rw [known_spec he ha]; exact hx, hs'⟩, he'⟩
      · exact ⟨s, by simp, he⟩
    · next _ hb =>
      split
      · next hq =>
        subst hq
        simp only [Rel.holds, decide_eq_true_eq] at hr
        subst hr
        obtain ⟨s', hs', he'⟩ := matchTerm_complete a x s hx he
        exact ⟨s', by simp only [List.mem_flatMap]; exact ⟨x, by rw [known_spec he hb]; exact hy, hs'⟩, he'⟩
      · exact ⟨s, by simp, he⟩
    · exact ⟨s, by simp, he⟩

theorem matchLits_complete (T : Table) {σ : String → Value} : ∀ (ls : List Lit) (ss : List Subst),
    (∀ l ∈ ls, Fits T.J σ l) → (∃ s ∈ ss, Ext s σ) → ∃ s ∈ matchLits T ls ss, Ext s σ
  | [], _, _, h => h
  | l :: ls, ss, hf, ⟨s, hs, he⟩ => by
    obtain ⟨s', hs', he'⟩ := matchLit_complete T he l (hf l List.mem_cons_self)
    exact matchLits_complete T ls _ (fun l hl => hf l (List.mem_cons_of_mem _ hl))
      ⟨s', by simp only [List.mem_flatMap]; exact ⟨s, hs, hs'⟩, he'⟩

/-- An instance whose positive atoms are all in `J` fits each literal. -/
theorem fits_of_instance {J : Atoms} {σ : String → Value} : ∀ (ls : List Lit) (body : List GLit),
    body ∈ instances σ ls → (∀ a, ⟨.pos, a⟩ ∈ body → a ∈ J) → ∀ l ∈ ls, Fits J σ l
  | [], _, _, _, _, h => by simp at h
  | l :: ls, body, hb, hJ, m, hm => by
    simp only [instances, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨x, hx, y, hy, rfl⟩ := hb
    rcases List.mem_cons.1 hm with rfl | hm
    · cases m with
      | atom sg t =>
        simp only [Lit.instances, List.mem_map] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        cases sg
        · exact ⟨v, hv, hJ v (by simp)⟩
        · trivial
        · trivial
      | cmp a rel b =>
        simp only [Lit.instances] at hx
        split at hx
        · next h =>
          simp only [List.any_eq_true] at h
          obtain ⟨x, hx, y, hy, hr⟩ := h
          exact ⟨x, hx, y, hy, hr⟩
        · cases hx
    · exact fits_of_instance ls y hy (fun a ha => hJ a (List.mem_append_right _ ha)) m hm

/-- An order in which to match the literals of a body, by their places. It may name some twice, and leave some out. -/
def pick (body : List Lit) (order : List Nat) : List Lit := order.filterMap (body[·]?)

theorem pick_mem {body : List Lit} {order : List Nat} : ∀ l ∈ pick body order, l ∈ body := by
  intro l h
  simp only [pick, List.mem_filterMap] at h
  obtain ⟨i, _, h⟩ := h
  exact List.mem_of_getElem? h

/-- Whichever the order, some assignment that this finds is part of `σ`. -/
theorem find_complete (T : Table) {σ : String → Value} {s : Subst} (he : Ext s σ) {ls : List Lit} {body : List GLit}
    (hb : body ∈ instances σ ls) (hJ : ∀ a, ⟨.pos, a⟩ ∈ body → a ∈ T.J) (order : List Nat) :
    ∃ s' ∈ matchLits T (pick ls order) [s], Ext s' σ :=
  matchLits_complete T _ _ (fun l hl => fits_of_instance ls body hb hJ l (pick_mem l hl)) ⟨s, by simp, he⟩

end Grounding
