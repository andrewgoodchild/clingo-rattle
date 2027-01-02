import Grounding.Conflict
import Grounding.Ground
import Grounding.Read

/-!
# Finds what clashes

This has the solver look for the parts of a program that leave no answer, for `Conflict.lean` to check. Nothing here is
trusted. If it is wrong, then the checker refuses what it found.

It starts without any part, and has the solver name the parts that its answer breaks. Some of these are added until there is
no answer, and then those that aren't needed are left out again. So the solver does all of the work, and only the parts that
matter are ever looked at.
-/

namespace Grounding.Conflict

/-! ## Which values tell parts apart -/

/-- The predicates that no choice can change. This may leave out some. -/
def given (P : Program) : Pred → Bool := Id.run do
  let ranks := ranksOf P
  -- Such as `a :- not b.` and `b :- not a.`, which choose too.
  let isLoop (r : Rule) : Bool :=
    let beside (p : Pred) : Bool := r.headPreds.any fun q => ranks.getD p 0 = ranks.getD q 0
    (r.body.any fun | .atom .pos _ => false | .atom _ t => t.predList.any beside | _ => false) ||
      r.parts.any fun a => a.elements.any fun e => (bodyPreds e.cond).any beside
  let starts (r : Rule) : Bool := match r.head with
    | .choice .. | .either _ => true
    | _ => isLoop r
  let mut changes : Std.HashSet Pred := Std.HashSet.ofList ((P.filter starts).flatMap Rule.headPreds)
  -- What a rule uses comes before its head, or beside it.
  for _ in List.range (ranks.size + 1) do
    let new := P.flatMap fun r => if r.uses.any changes.contains then r.headPreds.filter (!changes.contains ·) else []
    if new.isEmpty then break
    changes := changes.insertMany new
  let all := changes
  return fun p => !all.contains p

/-- The variables whose values name a part: those that the program's data gives, or all if there are none. In
`:- border(A,B), colour(A,X), colour(B,X).` these are `A` and `B`. -/
def naming (isGiven : Pred → Bool) (r : Rule) : List String :=
  let atoms := r.body.filterMap fun | .atom .pos t => some t | _ => none
  -- What is written as `_` tells a person nothing.
  let isNamed (x : String) : Bool := !x.startsWith "_X"
  let data := (atoms.filter fun t => t.predList.all isGiven).flatMap Term.vars
  ((if data.isEmpty then atoms.flatMap Term.vars else data).filter isNamed).eraseDups

/-! ## Rules that name what an answer breaks -/

def fresh (t : Term) : StateM (List Lit) Term := modifyGet fun all =>
  let x := Term.var s!"Item{all.length}"
  (x, .cmp x .eq t :: all)

mutual
/-- The term with a new variable for each interval and pool, and what these variables are. -/
def lifted : Term → StateM (List Lit) Term
  | .fn f ts => return .fn f (← liftedAll ts)
  | .neg t => return .neg (← lifted t)
  | .bin op a b => return .bin op (← lifted a) (← lifted b)
  | .range a b => fresh (.range a b)
  | .pool ts => fresh (.pool ts)
  | t => pure t
def liftedAll : List Term → StateM (List Lit) (List Term)
  | [] => pure []
  | t :: ts => return (← lifted t) :: (← liftedAll ts)
end

/-- An atom may be a pool itself, such as `(a;b)`. -/
def alternatives : Term → List Term
  | .pool ts => ts
  | t => [t]

/-- `name(PLACE,VALUES) :- body.`, where the body says that the rule is broken. -/
def marks (name : String) (place : Nat) (vars : List String) (r : Rule) : Rule :=
  let head := Head.atom (.fn name (.val (.num place) :: vars.map .var))
  match r.head with
  | .choice lower es upper =>
    let elements := es.flatMap fun e => (alternatives e.atom).map fun a =>
      let (a, more) := (lifted a).run []
      (⟨.fn "" [a], more.reverse ++ .atom .pos a :: e.cond⟩ : Element)
    let guards := (lower.toList.map fun t => (Rel.ge, t)) ++ upper.toList.map fun t => (Rel.le, t)
    { r with head, aggs := ⟨.neg, .count, elements, guards⟩ :: r.aggs }
  | _ => { r with head }

/-! ## The search -/

/-- A part, as the solver names it. -/
abbrev Suspect := Nat × List Value

inductive Outcome where
  | clash
  /-- There is an answer, which breaks these. -/
  | fits (broken : List Suspect)
  | unknown

structure Hunt where
  solver : String
  folder : System.FilePath
  task : Task
  /-- When to give up, in milliseconds. -/
  deadline : Nat
  /-- A name that the program doesn't have. -/
  name : String
  /-- The variables whose values name a part of each rule. -/
  vars : Std.HashMap Nat (List String)

def Hunt.part (h : Hunt) (s : Suspect) : Part :=
  -- Without values, this is the whole rule.
  ⟨s.1, if s.2.isEmpty then [] else (h.vars.getD s.1 []).zip (s.2.map Value.asTerm)⟩

/-- Runs the solver for a proof, and for the ground program too if it is asked for. -/
def Hunt.run (h : Hunt) (T : Task) (wantsGround : Bool) (limit : Option Nat) : IO (UInt32 × Option Cert.Certificate × String) := do
  let (file, proof) := (h.folder / "parts.lp", h.folder / "parts.proof")
  IO.FS.writeFile file T.shown
  if ← proof.pathExists then IO.FS.removeFile proof
  let limits := limit.toArray.map fun n => s!"--time-limit={n}"
  let search ← IO.Process.spawn { cmd := h.solver, args := #["--proof", proof.toString] ++ limits ++ #[file.toString], stdin := .null, stdout := .null, stderr := .null }
  let ground ← if wantsGround then (·.stdout) <$> IO.Process.output { cmd := h.solver, args := #["--text", file.toString] } else pure ""
  let code ← search.wait
  -- 20 says that there is no answer. To read why takes longer, and doesn't matter yet.
  if !(← proof.pathExists) || code = 20 && !wantsGround then return (code, none, ground)
  return (code, (Cert.certificate (← IO.FS.readFile proof)).toOption, ground)

def Hunt.secondsLeft (h : Hunt) : IO Nat := return (h.deadline - (← IO.monoMsNow) + 999) / 1000

/-- Whether these parts clash. If not, then the answer names what it breaks. -/
def Hunt.try (h : Hunt) (suspects : List Suspect) (places : List Nat) : IO Outcome := do
  let left ← h.secondsLeft
  if left = 0 then return .unknown
  let T := Conflict.task h.task (suspects.map h.part)
  let names := places.filterMap fun i => h.task.rules[i]?.map (marks h.name i (h.vars.getD i []))
  match ← h.run { T with rules := T.rules ++ names } false (some left) with
  | (20, _, _) => return .clash
  | (_, some c, _) => match c.answers with
    | [] => return .unknown
    | A :: _ => return .fits <| A.filterMap fun
      | .fn p (.num i :: vs) => if p = h.name then some (i.toNat, vs) else none
      | _ => none
  | _ => return .unknown

/-- The first of each rule, then the second of each, and so on. -/
def inTurn (all : List Suspect) : List Suspect :=
  let (_, ranked) := all.foldl (init := ((∅ : Std.HashMap Nat Nat), [])) fun (seen, out) s =>
    let n := seen.getD s.1 0
    (seen.insert s.1 (n + 1), (n, s) :: out)
  (ranked.reverse.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- Adds what the answers break until there is none. -/
partial def Hunt.grow (h : Hunt) (places : List Nat) (most : Nat) (suspects : List Suspect) : IO (Option (List Suspect)) := do
  if suspects.length > most then return none
  match ← h.try suspects places with
  | .clash => return some suspects
  | .unknown => return none
  | .fits broken =>
    let new := inTurn (broken.filter (!suspects.contains ·))
    if new.isEmpty then return none
    h.grow places most (suspects ++ new.take (1 + suspects.length / 3))

/-- Leaves out as many at once as it can, and then fewer, until each one that is left is needed. An answer that breaks only
one of them shows that this one is. -/
partial def Hunt.shrink (h : Hunt) (isWhole : Bool) (suspects : List Suspect) : IO (List Suspect) := do
  let mut kept := suspects
  let mut needed : Std.HashSet Suspect := ∅
  let mut size := max 1 (suspects.length / 2)
  repeat
    let mut before : List Suspect := []
    let mut after := kept
    while !after.isEmpty do
      let chunk := after.take size
      after := after.drop size
      if chunk.any needed.contains then
        if chunk.length = 1 then before := before ++ chunk; continue
        -- The others may still go.
      let out := chunk.filter (!needed.contains ·)
      let stay := chunk.filter needed.contains
      if out.isEmpty then before := before ++ chunk; continue
      let others := before ++ stay ++ after
      match ← h.try others (if isWhole then [] else (out.map (·.1)).eraseDups) with
      | .clash => before := before ++ stay
      | .fits broken =>
        before := before ++ chunk
        match out.filter broken.contains with
        | [one] => needed := needed.insert one
        | _ => if let [one] := out then needed := needed.insert one
      | .unknown => before := before ++ chunk
    kept := before
    if size = 1 then break
    size := size / 2
  return kept

/-- What the checker needs to see. -/
def Hunt.evidence (h : Hunt) (T : Task) (limit : Option Nat) : IO (Except String Evidence) := do
  match ← h.run T true limit with
  | (_, some c, text) => return (Parse.task text).map (⟨·, c⟩)
  | (code, none, _) => return .error s!"the solver gave no proof, and ended with status {code}"

/-- A name that no atom of the program has. -/
def unused (P : Program) : String := Id.run do
  let names := Std.HashSet.ofList (P.flatMap fun r => (r.headPreds ++ r.uses).map (·.1))
  let mut name := "broken"
  while names.contains name do name := name ++ "_"
  return name

/-- More parts than this tell a person less than the rules do. -/
def mostParts : Nat := 100

/-- The parts that clash, or `none` if the program has an answer, or a message. -/
def Hunt.find (h : Hunt) : IO (Except String (Option (List Part))) := do
  let all := (h.task.rules.zipIdx.filter fun (r, _) => isPart r).map (·.2)
  match ← h.try (all.map (·, [])) [] with
  | .fits _ => return .ok none
  | .unknown => return .error "the solver found neither an answer nor a proof that there is none"
  | .clash => pure ()
  -- Whole rules come first, and then only for some values of their variables.
  let rules ← h.shrink true (all.map (·, []))
  let places := rules.map (·.1)
  match ← h.grow places (3 * mostParts) [] with
  | some found =>
    let found ← h.shrink false found
    return .ok (some ((if found.length ≤ mostParts then found.mergeSort (·.1 ≤ ·.1) else rules).map h.part))
  | none => return .ok (some (rules.map h.part))

/-- Gives the search this many seconds. -/
def hunt (solver : String) (folder : System.FilePath) (T : Task) (seconds : Nat) : IO Hunt := do
  let isGiven := given T.rules
  let vars := T.rules.zipIdx.foldl (init := (∅ : Std.HashMap Nat (List String))) fun m (r, i) =>
    if isPart r then m.insert i ((naming isGiven r).filter r.globals.contains) else m
  return ⟨solver, folder, T, (← IO.monoMsNow) + 1000 * seconds, unused T.rules, vars⟩

end Grounding.Conflict
