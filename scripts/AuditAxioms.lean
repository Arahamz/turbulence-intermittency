/-
scripts/AuditAxioms.lean

Collects, for every declaration of the namespace Intermittency, the axioms on which it
depends, and reports any axiom other than propext, Classical.choice and Quot.sound.

Run from the repository root after `lake build`:
  lake env lean scripts/AuditAxioms.lean

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
import Intermittency

open Lean Elab Command

/-- Collect the axioms used by every declaration of the `Intermittency` namespace. -/
elab "#audit_intermittency" : command => do
  let env ← getEnv
  let names : Array Name := env.constants.fold (init := #[]) fun acc c _ =>
    if (`Intermittency).isPrefixOf c then acc.push c else acc
  let mut bad : Array (Name × Array Name) := #[]
  let mut all : Array Name := #[]
  for c in names do
    let axs ← liftCoreM (Lean.collectAxioms c)
    for a in axs do
      if !all.contains a then all := all.push a
    let extra := axs.filter fun a =>
      !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !extra.isEmpty then bad := bad.push (c, extra)
  logInfo m!"declarations checked: {names.size}; axioms used: {all}; \
    declarations using any other axiom: {bad.size} {bad}"

#audit_intermittency
