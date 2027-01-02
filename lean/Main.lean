import Grounding.Guess
import Grounding.Parse
import Grounding.Certificate
import Grounding.Read
import Grounding.Select
import Grounding.Ground
import Grounding.Suspects

/-!
`groundcheck --solve SOLVER PROGRAM [OPTION ..]` has the solver look for answers, and prints only what it has checked itself.
`groundcheck PROGRAM GROUND` accepts only if both programs have the same answers, and each costs the same in both.
`groundcheck PROGRAM GROUND PROOF` accepts only if the first program has just the answers that the proof lists, or if
these are optimal, or all that are optimal, or at least answers, as the proof has it. With `--answers` first, it prints
them, with every atom.
`groundcheck --ground PROGRAM` prints a program without variables that has the same answers, at the same costs.
`groundcheck --why SOLVER PROGRAM [SECONDS]` says which constraints and bounds of a program without answers clash.
`groundcheck --show PROGRAM` prints the program as the checker has read it. That text always reads as the same program.
-/

open Grounding

def parsed {α} (read : String → Except String α) (file text : String) : IO α :=
  match read text with
  | .ok p => return p
  | .error e => throw (IO.userError s!"{file}: {e}")

def load {α} (read : String → Except String α) (file : String) : IO α := do
  parsed read file (← IO.FS.readFile file)

def report (result : Except String Unit) (accepted : String) : IO UInt32 := do
  match result with
  | .ok () => IO.println s!"ACCEPTED: {accepted}"; return 0
  | .error e => IO.println s!"REFUSED: {e}"; return 1

/-- Its cost at each priority at which it pays something, with the highest one first. -/
def costs (answer : List Value) : String :=
  match (Cert.prioritiesOf answer).map fun p => s!"{Cert.costAt answer p}@{p}" with
  | [] => "nothing"
  | all => " ".intercalate all

def claim (c : Cert.Certificate) (hasCosts : Bool) (one := "the proof's answer") : String :=
  let more := if hasCosts then ", and there may be others and better ones" else ", and there may be others"
  match c.goal, c.answers with
  | .all, [] => "the program has no answer"
  | .all, [_] => "the program has exactly 1 answer"
  | .all, all => s!"the program has exactly {all.length} answers"
  | .optimum, all => s!"{one} is optimal, and costs {costs (all.headD [])}"
  | .optima, [a] => s!"the program has exactly 1 optimal answer, which costs {costs a}"
  | .optima, all => s!"the program has exactly {all.length} optimal answers, which cost {costs (all.headD [])}"
  | .some, [_] => s!"this is an answer{more}"
  | .some, all => s!"the program has these {all.length} answers{more}"

/-- Whether it says `not p(X,_)`, which the checker reads as `0 != 0 : p(X,_X1)`. -/
def isUnnamed : Conditional → Bool
  | ⟨.cmp (.val (.num 0)) .ne (.val (.num 0)), [.atom .pos t]⟩ => t.vars.any (·.startsWith "_X")
  | _ => false

/-- Runs the solver twice, for a proof and for the ground program. What it prints is thrown away, except for messages on
stderr. So nothing that the solver does can make this print an answer that isn't one. -/
def solve (solver file : String) (options : List String) : IO UInt32 := do
  if let some it := options.find? fun it => it.startsWith "-c" || it.startsWith "--const" then
    throw (IO.userError s!"`{it}` would change the program, so change its `#const` instead")
  if file.startsWith "-" then throw (IO.userError s!"`{file}` isn't the name of a program; options come after it")
  let text ← IO.FS.readFile file
  let task ← parsed Parse.task file text
  let choice ← parsed Select.choice file text
  IO.FS.withTempDir fun folder => do
    let proof := folder / "proof"
    -- For `not p(_)` the solver has atoms of its own, which the checker can't read. So it gets what the checker has read.
    let given := folder / "program.lp"
    let isRewritten := task.rules.any (·.conds.any isUnnamed) || task.weak.any (·.conds.any isUnnamed)
    if isRewritten then IO.FS.writeFile given task.shown
    let file := if isRewritten then given.toString else file
    let search ← IO.Process.spawn { cmd := solver, args := #["--proof", proof.toString, file] ++ options.toArray, stdin := .null, stdout := .null }
    let ground ← IO.Process.output { cmd := solver, args := #["--text", file] }
    let code ← search.wait
    if ground.exitCode ≠ 0 then
      IO.println s!"UNDECIDED: the solver gave no ground program, and ended with status {ground.exitCode}"; return 2
    if !(← proof.pathExists) then
      IO.println s!"UNDECIDED: the solver gave no proof, and ended with status {code}"; return 2
    if (ground.stdout.splitOn "#p_").length > 1 then
      IO.println "UNDECIDED: the checker can't read `not p(_)` in a condition or with an interval, nor `not not p(_)`. Add a rule such as `some :- p(_).` and use `some` instead"
      return 2
    let certificate ← load Cert.certificate proof.toString
    match Cert.checkAnswers task (← parsed Parse.task "the ground program" ground.stdout) certificate with
    | .error e => IO.println s!"REFUSED, so no answer is shown: {e}"; return 1
    | .ok () =>
      for (answer, i) in certificate.answers.zipIdx 1 do
        IO.println s!"Answer: {i}\n{" ".intercalate ((choice.selected (Cert.plainAtoms answer)).map Cert.text)}"
        if !task.weak.isEmpty then IO.println s!"Costs: {costs answer}"
      if choice.hasTerms && !certificate.answers.isEmpty then
        IO.println "(Terms that `#show` adds aren't checked, and left out.)"
      IO.println s!"CHECKED: {claim certificate (!task.weak.isEmpty) "this answer"}"
      return 0

/-- `not p(X,_)` in place of `0 != 0 : p(X,_X1)`, which is how the checker reads it. -/
def asWritten (r : Rule) : Rule :=
  let blank : Term → Term
    | .fn p ts => .fn p (ts.map fun | .var x => .var (if x.startsWith "_X" then "_" else x) | t => t)
    | t => t
  let literal : Conditional → Option Lit
    | c@⟨_, [.atom _ t]⟩ => if isUnnamed c then some (.atom .neg (blank t)) else none
    | _ => none
  { r with body := r.body ++ r.conds.filterMap literal, conds := r.conds.filter fun c => (literal c).isNone }

/-- Prints the parts of a conflict, each rule once, with the values that matter. -/
def printParts (P : Program) (parts : List Conflict.Part) : IO Unit := do
  let mut last := none
  for (part, i) in parts.zipIdx 1 do
    if last != some part.place then
      IO.print (Task.shown ⟨(P[part.place]?).toList.map asWritten, []⟩)
      last := some part.place
    let values := part.values.map fun (x, v) => s!"{x} = {", ".intercalate ((v.vals fun _ => .inf).map Cert.text)}"
    IO.println s!"  {i}. {if values.isEmpty then "the whole rule" else ", ".intercalate values}"

/-- Has the solver find out why there is no answer, and prints only what was checked. -/
def why (solver file : String) (seconds : Nat) : IO UInt32 := do
  let text ← IO.FS.readFile file
  let task := { ← parsed Parse.task file text with weak := [] }
  let choice ← parsed Select.choice file text
  let shown (A : List Value) : String := " ".intercalate ((choice.selected A).map Cert.text)
  IO.FS.withTempDir fun folder => do
    let hunt ← Conflict.hunt solver folder task seconds
    match ← hunt.find with
    | .error e => IO.println s!"UNDECIDED: {e}"; return 2
    | .ok none =>
      match (← hunt.evidence task none).bind fun e => return (e, ← Cert.checkAnswers task e.ground e.certificate) with
      | .ok (⟨_, c⟩, ()) =>
        let some A := c.answers.head? | IO.println "UNDECIDED: the solver contradicts itself"; return 2
        IO.println s!"Answer: 1\n{shown (Cert.plainAtoms A)}\nCHECKED: this is an answer, so nothing clashes"
        return 0
      | .error e => IO.println s!"REFUSED: {e}"; return 1
    | .ok (some parts) =>
      let whole ← hunt.evidence (Conflict.task task parts) none
      if let .error e := whole.bind (Conflict.checkClash task parts) then IO.println s!"REFUSED: {e}"; return 1
      if parts.isEmpty then
        IO.println "CHECKED: the program has no answer, even without its constraints and the bounds of its choices"
        return 0
      let each ← (List.range parts.length).mapM fun i => hunt.evidence (Conflict.task task (parts.eraseIdx i)) (some seconds)
      let result := do Conflict.checkConflict task parts (← whole) (← each.mapM id)
      printParts task.rules parts
      match result with
      | .ok answers =>
        IO.println "Without one of these, the others allow an answer, with all other constraints and bounds left out:"
        for (A, i) in answers.zipIdx 1 do IO.println s!"  {i}. {if (choice.selected A).isEmpty then "(nothing to show)" else shown A}"
        IO.println s!"CHECKED: the program has no answer, since {if parts.length = 1 then "this can't hold" else s!"these {parts.length} clash"}, and none can be left out"
      | .error _ => IO.println s!"CHECKED: the program has no answer, since these {parts.length} clash, and perhaps fewer do"
      return 0

def main (args : List String) : IO UInt32 := do
  let shows := args.head? == some "--answers"
  try
    match if shows then args.drop 1 else args with
    | "--solve" :: solver :: file :: options => solve solver file options
    | ["--why", solver, file] => why solver file 60
    | ["--why", solver, file, seconds] =>
      let some n := seconds.toNat? | throw (IO.userError s!"`{seconds}` isn't a number of seconds")
      why solver file n
    | ["--ground", file] =>
      match ground (← load Parse.task file) with
      | .ok Q => IO.print Q.shown; return 0
      | .error e => IO.eprintln s!"UNDECIDED: {e}"; return 1
    | ["--show", file] => IO.print (← load Parse.task file).shown; return 0
    | [first, second] =>
      let first ← load Parse.task first
      let second ← load Parse.task second
      report (checkTask first second)
        s!"both programs have the same answers{if first.weak.isEmpty then "" else ", at the same costs"}"
    | [first, second, proof] =>
      let certificate ← load Cert.certificate proof
      let first ← load Parse.task first
      let result := Cert.checkAnswers first (← load Parse.task second) certificate
      let code ← report result (claim certificate (!first.weak.isEmpty))
      if shows && code == 0 then
        for (answer, i) in certificate.answers.zipIdx 1 do
          IO.println s!"Answer: {i}\n{" ".intercalate ((Cert.plainAtoms answer).map Cert.text)}"
      return code
    | _ =>
      IO.eprintln "usage: groundcheck --solve SOLVER PROGRAM [OPTION ..], or groundcheck [--answers] PROGRAM GROUND [PROOF],\nor groundcheck --why SOLVER PROGRAM [SECONDS], or groundcheck --ground PROGRAM, or groundcheck --show PROGRAM"
      return 2
  catch e => IO.eprintln s!"error: {e}"; return 2
