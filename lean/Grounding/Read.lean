import Grounding.Certificate
import Grounding.Parse

/-!
# Reads certificates

`clingo --proof` writes them. Nothing here is trusted: a certificate that is read wrongly is refused, or proves the same.
-/

namespace Grounding.Cert

abbrev Reader := StateT (List String) (Except String)

def line : Reader String := do
  match ← get with
  | [] => throw "the proof ends too early"
  | l :: ls => set ls; return l

/-- As many lines as the title says. -/
def part (title : String) : Reader (List String) := do
  let l ← line
  match (l.splitOn " ") with
  | [t, n] => match n.toNat?, t == title with
    | some n, true => (List.range n).mapM fun _ => line
    | _, _ => throw s!"expected `{title}`, and not `{l}`"
  | _ => throw s!"expected `{title}`, and not `{l}`"

def number (s : String) : Except String Int :=
  match s.toInt? with
  | some n => .ok n
  | none => .error s!"expected a number, and not `{s}`"

/-- A line such as `:- 0<=#sum{1:p;2:q,not r}.` -/
def sum : Rule → Except String Sum
  | ⟨.constraint, [], [a], []⟩ => do
    let elements ← a.elements.mapM fun e => match e.atom.vals (fun _ => .inf), instances (fun _ => .inf) e.cond with
      | [t], [cond] => .ok (t, cond)
      | _, _ => .error "a sum of the proof isn't one"
    let (_, items) := elements.foldl (init := ((∅ : Std.HashSet Value), #[])) fun (seen, items) (t, _) =>
      if seen.contains t then (seen, items) else (seen.insert t, items.push t)
    return ⟨a.fold, elements, items⟩
  | _ => .error "a sum of the proof isn't one"

def natural (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"expected a number, and not `{s}`"

/-- An atom, or `#item SUM I`, or `#sum SUM COUNT LEAST`. -/
def thing (l : String) (atom : Option Rule) : Except String Thing :=
  match atom, l.splitOn " " with
  | some ⟨.atom t, [], [], []⟩, _ => match t.vals fun _ => .inf with
    | [v] => .ok (.atom v)
    | _ => .error "an atom of the proof isn't one"
  | none, ["#item", t, i] => return .item ((← natural t) - 1) (← natural i)
  | none, ["#sum", t, n, least] => return .total ((← natural t) - 1) (← natural n) (← number least)
  | _, _ => .error "an atom of the proof isn't one"

def certificate (source : String) : Except String Certificate := do
  let ((goalLine, sumLines, clauses), rest) ← (do
    let goal ← line
    let sums ← part "sums"
    let atomLines ← part "atoms"
    let answers ← part "answers"
    let lists ← part "lists"
    let groups ← part "groups"
    let variables ← part "variables"
    let costs ← part "costs"
    let clauses ← part "clauses"
    let title ← line
    if title != "proof" then throw s!"expected `proof`, and not `{title}`"
    return (goal, sums, atomLines, answers, lists, groups, variables, costs, clauses) : Reader _).run (source.splitOn "\n")
  let (atomLines, answers, lists, groups, variables, costs, clauses) := clauses
  let goal ← match goalLine with
    | "goal all" => pure Goal.all
    | "goal optimum" => pure .optimum
    | "goal optima" => pure .optima
    | "goal some" => pure .some
    | l => throw s!"expected the proof's goal, and not `{l}`"
  let sums ← (Parse.taskOf (← Parse.items ("\n".intercalate sumLines))).rules.mapM sum
  let isHidden (l : String) : Bool := l.startsWith "#item " || l.startsWith "#sum "
  -- An atom that stands for a cost is written as a weak constraint.
  let mut named := (← Parse.items ("\n".intercalate (atomLines.filter fun l => !isHidden l))).map fun
    | .rule r => r
    | .weak w => w.rule
  let mut things := #[]
  for l in atomLines do
    if isHidden l then things := things.push (← thing l none)
    else
      things := things.push (← thing l named.head?)
      named := named.tail
  let one (n : Int) : Except String Thing :=
    match things[n.natAbs - 1]? with
    | some a => .ok a
    | none => .error s!"the proof has no atom {n}"
  let atom (n : Int) : Except String Value := do
    match ← one n with
    | .atom a => return a
    | _ => throw s!"{n} isn't an atom"
  let numbers (l : String) : Except String (List Int) := ((l.splitOn " ").drop 1).mapM number
  let answers ← answers.mapM fun l => do (← numbers l).mapM atom
  let lists ← lists.mapM fun l => do return (← (← numbers l).mapM atom).toArray
  let lit (n : Int) : CLit := (n.natAbs - 1, decide (0 < n))
  let groups ← groups.mapM fun l => do return (← numbers l).map lit
  let own := variables.takeWhile (·.front ≠ 'u')
  let outputs ← (variables.drop own.length).mapM fun l => do
    match l.front, ← numbers l with
    | 'u', [g, least] => return (g.toNat - 1, least.toNat)
    | _, _ => throw s!"the variable `{l}` comes too late"
  let meanings ← own.mapM fun l => do
    let ns ← numbers l
    match l.front, ns with
    | 'a', [n] => return Meaning.one (← one n)
    | 'b', ns => return .all (← ns.mapM fun n => do return (← one n, decide (0 < n)))
    | 'n', [] => return .never
    | 'c', [l, i, j] => return .count (l.toNat - 1) i.toNat j.toNat
    | _, _ => throw s!"what does the variable `{l}` mean?"
  let splits ← costs.mapM fun l => do
    -- Each part is a priority's place, a group, a weight and variables, and ends with 0.
    let (parts, rest) := (← numbers l).foldl (init := (([] : List (List Int)), ([] : List Int))) fun (parts, part) n =>
      if n = 0 then (part.reverse :: parts, []) else (parts, n :: part)
    if !rest.isEmpty then throw s!"`{l}` isn't about costs"
    parts.reverse.mapM fun
      | level :: group :: weight :: outputs =>
        return (⟨level.toNat - 1, group.toNat - 1, weight, outputs.map (·.toNat - 1)⟩ : Split)
      | _ => throw s!"`{l}` isn't about costs"
  let clauses ← clauses.mapM fun l => do
    let ns ← numbers l
    match l.front with
    | 'm' => return (Reason.meaning, ns.map lit)
    | 'r' => return (.rule, ns.map lit)
    | 'f' => return (.constraint, ns.map lit)
    | 'b' => return (.bounds, ns.map lit)
    | 'c' => return (.count, ns.map lit)
    | 'i' | 'd' =>
      match (ns.dropWhile (· ≠ 0)).drop 1 with
      | [t, i] =>
        let why := if l.front = 'i' then Reason.item else .next
        return (why (t.toNat - 1) i.toNat, (ns.takeWhile (· ≠ 0)).map lit)
      | _ => throw s!"`{l}` names no item"
    | 'w' => return (.total, ns.map lit)
    | 'u' => return (.tally, ns.map lit)
    | 'o' => return (.cost (((ns.dropWhile (· ≠ 0)).drop 1).headD 0).toNat.pred, (ns.takeWhile (· ≠ 0)).map lit)
    | 'x' => return (.answer (((ns.dropWhile (· ≠ 0)).drop 1).headD 0).toNat.pred, (ns.takeWhile (· ≠ 0)).map lit)
    | 'l' => return (.loop (← ((ns.dropWhile (· ≠ 0)).drop 1).mapM one), (ns.takeWhile (· ≠ 0)).map lit)
    | _ => throw s!"unknown reason in `{l}`"
  -- If others aren't ruled out, then there is nothing to derive.
  let proof ← if goal = .some then pure #[] else Std.Tactic.BVDecide.LRAT.parseLRATProof ("\n".intercalate rest).toUTF8
  return ⟨goal, answers, ⟨sums.toArray, lists.toArray, meanings.toArray⟩, ⟨groups.toArray, outputs.toArray⟩, splits.toArray,
    clauses, proof⟩

/-! ## Writes answers -/

mutual
/-- As clingo prints it. -/
def text : Value → String
  | .inf => "#inf"
  | .sup => "#sup"
  | .num n => toString n
  | .sym s => if s = "" || s = "-" then s ++ "()" else s
  | .str s => "\"" ++ ((s.replace "\\" "\\\\").replace "\n" "\\n").replace "\"" "\\\"" ++ "\""
  | .fn "" [v] => s!"({text v},)"
  | .fn "-" [v] => s!"-({text v},)"
  | .fn f vs => s!"{f}({textAll vs})"
def textAll : List Value → String
  | [] => ""
  | [v] => text v
  | v :: vs => text v ++ "," ++ textAll vs
end

end Grounding.Cert
