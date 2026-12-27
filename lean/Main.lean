import Grounding.Guess
import Grounding.Parse
import Grounding.Certificate
import Grounding.Read

/-!
`groundcheck PROGRAM GROUND` accepts only if both programs have the same answers, and each costs the same in both.
`groundcheck PROGRAM GROUND PROOF` accepts only if the first program has just the answers that the proof lists, or if
these are optimal, or all that are optimal, as the proof has it. With `--answers` first, it prints them, with every atom.
`groundcheck --show PROGRAM` prints the program as the checker has read it. That text always reads as the same program.
-/

open Grounding

def load {α} (read : String → Except String α) (file : String) : IO α := do
  match read (← IO.FS.readFile file) with
  | .ok p => return p
  | .error e => throw (IO.userError s!"{file}: {e}")

def report (result : Except String Unit) (accepted : String) : IO UInt32 := do
  match result with
  | .ok () => IO.println s!"ACCEPTED: {accepted}"; return 0
  | .error e => IO.println s!"REFUSED: {e}"; return 1

/-- Its cost at each priority at which it pays something, with the highest one first. -/
def costs (answer : List Value) : String :=
  match (Cert.prioritiesOf answer).map fun p => s!"{Cert.costAt answer p}@{p}" with
  | [] => "nothing"
  | all => " ".intercalate all

def claim (c : Cert.Certificate) : String :=
  match c.goal, c.answers with
  | .all, [] => "the program has no answer"
  | .all, [_] => "the program has exactly 1 answer"
  | .all, all => s!"the program has exactly {all.length} answers"
  | .optimum, all => s!"the proof's answer is optimal, and costs {costs (all.headD [])}"
  | .optima, [a] => s!"the program has exactly 1 optimal answer, which costs {costs a}"
  | .optima, all => s!"the program has exactly {all.length} optimal answers, which cost {costs (all.headD [])}"

def main (args : List String) : IO UInt32 := do
  let shows := args.head? == some "--answers"
  try
    match if shows then args.drop 1 else args with
    | ["--show", file] => IO.print (← load Parse.task file).shown; return 0
    | [first, second] =>
      let first ← load Parse.task first
      let second ← load Parse.task second
      report (checkTask first second)
        s!"both programs have the same answers{if first.weak.isEmpty then "" else ", at the same costs"}"
    | [first, second, proof] =>
      let certificate ← load Cert.certificate proof
      let result := Cert.checkAnswers (← load Parse.task first) (← load Parse.task second) certificate
      let code ← report result (claim certificate)
      if shows && code == 0 then
        for (answer, i) in certificate.answers.zipIdx 1 do
          IO.println s!"Answer: {i}\n{" ".intercalate ((Cert.plainAtoms answer).map Cert.text)}"
      return code
    | _ =>
      IO.eprintln "usage: groundcheck [--answers] PROGRAM GROUND [PROOF], or groundcheck --show PROGRAM"
      return 2
  catch e => IO.eprintln s!"error: {e}"; return 2
