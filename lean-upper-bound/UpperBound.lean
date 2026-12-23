/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.TriangleRamseyFour62
import Lean.Util.CollectAxioms

/-!
# Statements and axiom check for `S(6) ≤ 1836`

The `example`s fix the statements of the main theorems. The command at the end checks that no
module `ClassicalSchur.*` declares an axiom, and that each theorem in them depends only on
`propext`, `Classical.choice` and `Quot.sound`. The build of this file fails otherwise.
-/

open ClassicalSchur ClassicalSchur.TriangleRamseyFour62

example : TriangleRamsey 4 62 := triangleRamsey_four_62
example : TriangleRamsey 5 307 := triangleRamsey_five_307
example : TriangleRamsey 6 1838 := triangleRamsey_six_1838
example : schurNumber 5 ≤ 301 := schurNumber_five_le_301
example : schurNumber 6 ≤ 1836 := schurNumber_six_le_1836
example : ∀ k : ℕ, schurPalNumber k ≤ schurModNumber k := schurPalNumber_le_schurModNumber

#print axioms schurNumber_six_le_1836
#print axioms schurPalNumber_le_schurModNumber

open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Array Name := #[]
  for (name, info) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? name then
      if (`ClassicalSchur).isPrefixOf moduleNames[idx]! then
        match info with
        | .axiomInfo _ => throwError "axiom {name} in {moduleNames[idx]!}"
        | .thmInfo _ => theorems := theorems.push name
        | _ => pure ()
  for name in theorems do
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "{name} depends on the axiom {ax}"
  let modules := (moduleNames.filter (`ClassicalSchur).isPrefixOf).size
  unless modules == 98 && theorems.size > 1000 do
    throwError "expected 98 modules, found {modules} with {theorems.size} theorems"
  logInfo m!"AXIOM CHECK PASS: {theorems.size} theorems in {modules} modules"
