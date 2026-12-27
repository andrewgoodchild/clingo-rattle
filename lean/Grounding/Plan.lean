import Grounding.Match

/-!
# Orders in which to match literals

Nothing here needs a proof, since the matching misses nothing in any order. A bad order is slow, or leaves a variable
open, and then the checker gives up.
-/

namespace Grounding

def within (bound : List String) (xs : List String) : Bool := xs.all (bound.contains ·)

mutual
/-- The variables that are bound after a match with this term, given those bound before. -/
def Term.binds (bound : List String) : Term → List String
  | .val _ => bound
  | .var x => if bound.contains x then bound else x :: bound
  | .fn _ ts => Term.bindsAll bound ts
  | .neg a => a.binds bound
  | .compl a => a.binds bound
  | .bin op a b => match op with
    | .add | .sub | .mul =>
      if within bound b.vars then a.binds bound else if within bound a.vars then b.binds bound else bound
    | _ => bound
  | _ => bound
def Term.bindsAll (bound : List String) : List Term → List String
  | [] => bound
  | t :: ts => Term.bindsAll (t.binds bound) ts
end

def Lit.binds (bound : List String) : Lit → List String
  | .atom .pos t => t.binds bound
  | .cmp a .eq b =>
    if within bound a.vars then b.binds bound else if within bound b.vars then a.binds bound else bound
  | _ => bound

/-- How soon to match this literal; the least comes first. -/
def Lit.cost (bound : List String) (l : Lit) : Nat :=
  match l with
  | .atom .pos t =>
    let (known, all) := match t with
      | .fn _ ts => ((ts.filter fun t => within bound t.vars).length, ts.length)
      | _ => (0, 0)
    if known = all then 1 else if 0 < known then 100 + (all - known) else 1000 + all
  | .cmp a .eq b =>
    if within bound l.vars then 0
    else if within bound a.vars || within bound b.vars then 10 else 100000
  | .cmp .. => if within bound l.vars then 0 else 100000
  | _ => 100000

partial def orderFrom (lits : Array Lit) (bound : List String) (left : List Nat) (out : Array Nat) :
    List String × Array Nat :=
  match left with
  | [] => (bound, out)
  | first :: _ =>
    let cost i := (lits[i]!).cost bound
    let best := left.foldl (fun b i => if cost i < cost b then i else b) first
    if cost best ≥ 100000 then (bound, out)
    else orderFrom lits ((lits[best]!).binds bound) (left.filter (· ≠ best)) (out.push best)

/-- Places of the literals, in the order to match them. A second round uses arithmetic that the first couldn't. -/
def orderOf (lits : List Lit) (bound : List String) : List Nat :=
  let all := lits.toArray
  let places := List.range lits.length
  let (bound, out) := orderFrom all bound places #[]
  if within bound (varsOf lits) then out.toList
  else
    let again := places.filter fun i => !within bound (all[i]!).vars
    let (_, more) := orderFrom all bound again #[]
    out.toList ++ more.toList ++ places

end Grounding
