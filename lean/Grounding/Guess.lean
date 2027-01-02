import Grounding.Check

/-!
# Guesses

This finds the atoms and ranks that `groundWith` checks. If it is wrong, the checker refuses a pair that it could have
accepted, and nothing worse. The last definition is the checker that the command runs, with its theorem.
-/

namespace Grounding

def Term.predList (t : Term) : List Pred := t.preds.getD []

def Rule.headPreds (r : Rule) : List Pred :=
  match r.head with
  | .constraint => []
  | .atom h => h.predList
  | .choice _ es _ | .either es => es.flatMap (·.atom.predList)

def bodyPreds (ls : List Lit) : List Pred :=
  ls.flatMap fun | .atom _ t => t.predList | _ => []

def Rule.uses (r : Rule) : List Pred :=
  let body := bodyPreds r.body ++ r.parts.flatMap fun a => a.elements.flatMap fun e => bodyPreds e.cond
  match r.head with
  | .choice _ es _ | .either es => body ++ es.flatMap fun e => bodyPreds e.cond
  | _ => body

/-- Tarjan's algorithm, which finds what depends on each other. -/
structure Search (α : Type) [BEq α] [Hashable α] where
  next : Nat := 0
  index : Std.HashMap α Nat := {}
  low : Std.HashMap α Nat := {}
  stack : List α := []
  onStack : Std.HashSet α := {}
  rank : Std.HashMap α Nat := {}
  count : Nat := 0

partial def visit {α : Type} [BEq α] [Hashable α] (edges : Std.HashMap α (List α)) (p : α) : StateM (Search α) Unit := do
  let here := (← get).next
  modify fun s => { s with next := here + 1, index := s.index.insert p here, low := s.low.insert p here,
                           stack := p :: s.stack, onStack := s.onStack.insert p }
  for q in edges.getD p [] do
    let s ← get
    match s.index[q]? with
    | none =>
      visit edges q
      modify fun s => { s with low := s.low.insert p (min (s.low.getD p 0) (s.low.getD q 0)) }
    | some i =>
      if s.onStack.contains q then
        modify fun s => { s with low := s.low.insert p (min (s.low.getD p 0) i) }
  let s ← get
  if s.low.getD p 0 = here then
    let group := s.stack.takeWhile (· != p) ++ [p]
    let rank := group.foldl (fun m q => m.insert q s.count) s.rank
    let onStack := group.foldl (fun m q => m.erase q) s.onStack
    set { s with stack := s.stack.drop group.length, onStack, rank, count := s.count + 1 }

/-- Each node comes after those that it leads to, or beside them. -/
def ranksFrom {α : Type} [BEq α] [Hashable α] (edges : Std.HashMap α (List α)) : Std.HashMap α Nat := Id.run do
  let mut s : Search α := {}
  for (p, _) in edges.toList do
    if !s.index.contains p then
      s := ((visit edges p).run s).2
  return s.rank

/-- Each predicate comes after those that it depends on, or beside them. -/
def ranksOf (P : Program) : Std.HashMap Pred Nat := Id.run do
  let mut edges : Std.HashMap Pred (List Pred) := {}
  for r in P do
    let heads := r.headPreds.eraseDups
    let uses := r.uses.eraseDups
    for (h, i) in heads.zipIdx do
      let beside := heads[(i + 1) % heads.length]!
      edges := edges.insert h (beside :: uses ++ edges.getD h [])
  return ranksFrom edges

/-- The same for the atoms of a ground program. -/
def atomRanks (F : AFGround) : Std.HashMap Value Nat :=
  let pos (body : List GLit) := body.filterMap fun l => if isPos l then some l.atom else none
  let edges := F.rules.foldl (init := (∅ : Std.HashMap Value (List Value))) fun m (r, xs) =>
    let uses := pos r.body ++ xs.flatMap fun x => if x.1 = .pos then x.2.elements.flatMap fun e => pos e.2 else []
    m.insert r.head (uses ++ m.getD r.head [])
  ranksFrom edges

/-- The heads of a program without variables. -/
def groundHeads (P : Program) : List Value :=
  P.flatMap fun r => match r.head with
    | .constraint => []
    | .atom h => h.vals fun _ => .inf
    | .choice _ es _ | .either es => es.flatMap fun e => e.atom.vals fun _ => .inf

mutual
/-- No number in it is far beyond 32 bits. -/
def Value.isSmall : Value → Bool
  | .num n => n.natAbs < 2 ^ 64
  | .fn _ vs => Value.areSmall vs
  | _ => true
def Value.areSmall : List Value → Bool
  | [] => true
  | v :: vs => v.isSmall && Value.areSmall vs
end

/-- Raises `J` until the rules of one level give nothing new. -/
partial def settle (rules : List (Nat × Rule)) (g : Guess) (limit rounds : Nat) :
    Except String (Guess × List GRule) := do
  let mut found := []
  let mut new : Std.HashSet Value := {}
  for (n, r) in rules do
    match g.rule r with
    | none =>
      let deep := if !r.aggs.any (isSmaller (g.isRec r)) then "" else ". It has an aggregate that depends on the rule's own " ++
        "head, which can't have `!=`, negative numbers or several bounds to choose from"
      throw s!"rule {n}: can't find its instances{deep}"
    | some F =>
      for x in F.rules do
        if !g.table.J.contains x.1.head then new := new.insert x.1.head
      found := F.plain :: found
  if new.isEmpty then return (g, found.reverse.flatten)
  let J := new.fold (·.insert ·) g.table.J
  -- A wrong atom in the hint may lead to infinitely many more.
  if rounds = 0 || J.size > limit || !new.all Value.isSmall then
    throw s!"it needs atoms that the ground program doesn't have, such as {(repr new.toList.head?).pretty}"
  settle rules { g with table := Table.of J } limit (rounds - 1)

/-- `hint` has the atoms that matter, or some of them. Any others are found, up to the limits. -/
def guess (P : Program) (hint : List Value) (limit := 2 * hint.length + 10000) (rounds := 100) : Except String Guess := do
  let ranks := ranksOf P
  let levels := (P.zipIdx 1).foldl (init := (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (List (Nat × Rule))))
    fun m (r, n) => match r.headPreds with
      | [] => m
      | p :: _ => let l := ranks.getD p 0; m.insert l ((n, r) :: m.getD l [])
  let mut g : Guess := ⟨Table.of (Std.HashSet.ofList hint), ∅, fun p => ranks.getD p 0⟩
  for l in List.range (ranks.size + 1) do
    match levels[l]? with
    | none => pure ()
    | some rules =>
      let (g', found) ← settle rules.reverse g limit rounds
      let K := g.K
      -- What a lower level settled needs no second look.
      let sure := (found.filter (settles g'.table.J g'.rank)).map fun r =>
        { r with body := r.body.filter fun l => isPos l && !K.contains l.atom }
      g := { g' with K := (derive sure).fold (·.insert ·) K }
  return g

/-- What went wrong, for a person to read. -/
def explain (g h : Guess) (P Q : Program) : String := Id.run do
  let some F := groundWith g P | return "the first program's instances don't check"
  let some G := groundWith h Q | return "the second program's instances don't check"
  let F := final true atomRanks F
  let G := final true atomRanks G
  let only {α} [DecidableEq α] [Hashable α] [Repr α] (what : String) (xs ys : List α) : String :=
    let Y := Std.HashSet.ofList ys
    let extra := xs.filter fun x => !Y.contains x
    if extra.isEmpty then ""
    else s!"\nonly the {what}: {extra.length}, such as {(repr (extra.take 2)).pretty 160}"
  return "the programs may differ" ++
    only "first has these rules" F.rules G.rules ++ only "second has these rules" G.rules F.rules ++
    only "first has these constraints" F.forbidden G.forbidden ++
    only "second has these constraints" G.forbidden F.forbidden ++
    only "first has these choices" F.counts G.counts ++ only "second has these choices" G.counts F.counts

def check (P Q : Program) : Except String Unit :=
  let hint := groundHeads Q
  match guess P hint, guess Q hint with
  | .ok g, .ok h => if checkWith atomRanks g h P Q then .ok () else .error (explain g h P Q)
  | .error e, _ => .error s!"the first program: {e}"
  | _, .error e => .error s!"the second program: {e}"

/-- If the checker accepts two programs, then they have the same answers. -/
theorem check_sound {P Q : Program} (h : check P Q = .ok ()) (I : Model) : P.Stable I ↔ Q.Stable I := by
  simp only [check] at h
  split at h
  · split at h
    · next hc => exact checkWith_sound hc I
    · cases h
  · cases h
  · cases h

end Grounding
