import Lean

/-!
Prints what theorems say, and each definition that this rests on, for `kernel.py` to compare with `statements.txt`.

    lean --run statements.lean MODULE [-OPAQUE ..] THEOREM ..

An OPAQUE is a program that a theorem is about. Only its type is printed, since the theorem is what says that it is right.
The number after each one changes with anything in it, also with what Lean doesn't print.
-/

open Lean Meta

/-- Whether it is ours, and not from Lean's library. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !(`Init).isPrefixOf env.header.moduleNames[i]! && !(`Std).isPrefixOf env.header.moduleNames[i]! &&
      !(`Lean).isPrefixOf env.header.moduleNames[i]!
  | none => true

/-- The constants that it is made of. A proof isn't part of what something says. -/
def partsOf (opaques : List Name) (c : ConstantInfo) : Array Name :=
  let own := c.type.getUsedConstants
  if opaques.contains c.name then own else match c with
  | .defnInfo d => own ++ d.value.getUsedConstants
  | .opaqueInfo d => own ++ d.value.getUsedConstants
  | .inductInfo i => own ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo i => own.push i.induct
  | .recInfo i => own ++ i.all.toArray
  | _ => own

partial def reach (env : Environment) (opaques : List Name) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n || !isOurs env n then return
  modify fun (seen, out) => (seen.insert n, out)
  let some c := env.find? n | return
  for m in partsOf opaques c do reach env opaques m
  modify fun (seen, out) => (seen, out.push n)

/-- A number that changes with anything in it, also what isn't printed, such as implicit arguments. -/
def mark (opaques : List Name) (c : ConstantInfo) : UInt64 :=
  let value := if opaques.contains c.name then 0 else match c with
    | .defnInfo d => hash d.value
    | .opaqueInfo d => hash d.value
    | _ => 0
  mixHash (hash c.type) value

def line (f : Format) : String := f.pretty 120

def show' (opaques : List Name) (c : ConstantInfo) : MetaM String := do
  let head := s!"{c.name} : {line (← ppExpr c.type)}"
  if opaques.contains c.name then return s!"program {head}"
  match c with
  | .thmInfo _ => return s!"theorem {head}"
  | .defnInfo d =>
    -- What is recursive is easier to read as equations.
    let isPlain := (d.value.find? fun e => e.isConst && (e.constName!.isInternal || (`brecOn).isSuffixOf e.constName! || e.constName! == ``WellFounded.fix)).isNone
    if !isPlain then
      if let some eqs ← getEqnsFor? c.name then
        let all ← eqs.mapM fun e => return s!"\n  | {line (← ppExpr (← getConstInfo e).type)}"
        return s!"def {head}{"".intercalate all.toList}"
    return s!"def {head} :=\n  {line (← ppExpr d.value)}"
  | .inductInfo i =>
    let all ← i.ctors.mapM fun n => return s!"\n  | {n} : {line (← ppExpr (← getConstInfo n).type)}"
    return s!"inductive {head}{"".intercalate all}"
  | _ => return head

unsafe def main (args : List String) : IO Unit := do
  let module :: names := args | throw (IO.userError "no module")
  let opaques := (names.filter (·.startsWith "-")).map fun s => (s.drop 1).toString.toName
  let theorems := (names.filter (!·.startsWith "-")).map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := module.toName }] {} (loadExts := true)
  for n in theorems ++ opaques do
    if !env.contains n then throw (IO.userError s!"there is no {n}")
  let (_, _, found) := (theorems.forM (reach env opaques)).run (∅, #[])
  let options : Options := KVMap.mk [(`pp.proofs, .ofBool false), (`pp.fieldNotation, .ofBool false), (`pp.maxSteps, .ofNat 1000000),
    (`maxRecDepth, .ofNat 100000), (`pp.deepTerms, .ofBool true)] |> fun m => m.entries.foldl (fun o (k, v) => o.insert k v) {}
  let printed : MetaM Unit := do
    -- What Lean has made itself, such as how to take a structure apart, says nothing that a person would read.
    let mut (count, rest) := (0, (7 : UInt64))
    for n in theorems ++ found.toList.filter (!theorems.contains ·) do
      let c ← getConstInfo n
      let isMinor := n.isInternal || c matches .ctorInfo _ | .recInfo _ || (← isMatcher n) || isAuxRecursor env n ||
        isNoConfusion env n || env.isProjectionFn n || !theorems.contains n && c matches .thmInfo _ ||
        n matches .str _ "ctorIdx" | .str _ "go"
      if isMinor then (count, rest) := (count + 1, mixHash rest (mixHash (hash n) (mark opaques c)))
      else IO.println s!"{← show' opaques c}\n  -- {mark opaques c}\n"
    IO.println s!"{count} parts that Lean has made\n  -- {rest}"
  let _ ← (printed.run' {}).toIO { fileName := "", fileMap := default, options, maxHeartbeats := 0, openDecls := [.simple `Grounding []] } { env }
