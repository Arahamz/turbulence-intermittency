/-
scripts/ListDeclarations.lean

Prints the named declarations of the library, each with the module that defines it,
separated by a tab. The list is the input of scripts/check_kernel.sh, which passes the
names to the external type checker, and of analysis/verification/check_formal_names.py,
which compares them with the appendix of the paper.

Run from the repository root after `lake build`:
  lake env lean scripts/ListDeclarations.lean > declarations.tsv

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
import Intermittency

open Lean Elab Command

/-- Print every declaration of a module of the library whose name is not internal and
survives a round trip through its string form. -/
elab "#list_intermittency" : command => do
  let env ← getEnv
  let entries : Array (Name × Name) := env.constants.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if (`Intermittency).isPrefixOf m && !c.isInternal && c.toString.toName == c then
        acc.push (c, m)
      else acc
    | none => acc
  let sorted := entries.qsort fun a b => a.1.toString < b.1.toString
  for (c, m) in sorted do
    IO.println s!"{c}\t{m}"

#list_intermittency
