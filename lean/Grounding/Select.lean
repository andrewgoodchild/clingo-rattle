import Grounding.Read

/-!
# Which atoms of an answer are printed

`#show p/n.` changes nothing about a program's answers, so `Semantics.lean` doesn't have it, and no theorem says that this
reads it as clingo does. It can only leave out atoms of an answer that was checked, as `mem_of_selected` says.
-/

namespace Grounding.Select

/-- What the `#show` statements of a program ask for. -/
structure Choice where
  /-- Whether only some predicates are printed. -/
  isLimited : Bool := false
  /-- Their names, with a `-` if they have one, and their arities. -/
  signatures : List (String × Nat) := []
  /-- Whether some statement shows a term, which isn't an atom of the answer. -/
  hasTerms : Bool := false

def Choice.add (c : Choice) (name : String) (arity : Nat) : Choice :=
  { c with isLimited := true, signatures := c.signatures ++ [(name, arity)] }

def find (c : Choice) : List Token → Choice
  | .directive .show :: .mark .dot :: toks => find { c with isLimited := true } toks
  | .directive .show :: .name p :: .mark .slash :: .num n :: .mark .dot :: toks => find (c.add p n) toks
  | .directive .show :: .mark .minus :: .name p :: .mark .slash :: .num n :: .mark .dot :: toks =>
    find (c.add ("-" ++ p) n) toks
  | .directive .show :: toks => find { c with hasTerms := true } toks
  | _ :: toks => find c toks
  | [] => c

/-- What this program's text asks for. -/
def choice (source : String) : Except String Choice := do
  let chars := source.toList
  return find {} ((← Parse.lex (chars.length + 1) 1 [] chars).map (·.1)).reverse

def signature : Value → Option (String × Nat)
  | .sym p => some (p, 0)
  | .fn p vs => some (p, vs.length)
  | _ => none

def Choice.selects (c : Choice) (a : Value) : Bool :=
  !c.isLimited || match signature a with
    | some s => c.signatures.contains s
    | none => false

def Choice.selected (c : Choice) (A : List Value) : List Value := A.filter c.selects

/-- Nothing else is printed than atoms of the answer. -/
theorem mem_of_selected {c : Choice} {A : List Value} {a : Value} (h : a ∈ c.selected A) : a ∈ A :=
  (List.mem_filter.1 h).1

end Grounding.Select
