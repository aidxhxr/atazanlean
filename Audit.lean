import AtaZan
open Lean Elab Command

/-- Every theorem in the AtaZan modules, and any axiom beyond Lean's three standard ones. -/
elab "#audit" : command => do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`AtaZan).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let .thmInfo _ := info | continue
    n := n + 1
    for a in ← collectAxioms name do
      unless ok.contains a do bad := bad.push (name, a)
  if bad.isEmpty then logInfo m!"{n} theorems, all using only Lean's standard axioms"
  else logError m!"{n} theorems; these use other axioms: {bad.toList}"

#audit
