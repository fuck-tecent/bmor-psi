import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/PrimeBins18Data.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PrimeBins18Internal

inductive Bin18Tab : Type where
  | empty
  | node (val : PrimeBin18) (evenSub oddSub : Bin18Tab)
  deriving Repr, Inhabited

def Bin18Tab.get : Bin18Tab → Nat → PrimeBin18
  | .empty, _ => ⟨[], SciHi18.zero, 0, S28⟩
  | .node v _ _, 0 => v
  | .node _ ev od, k + 1 =>
    if k % 2 == 0 then ev.get (k / 2) else od.get (k / 2)

abbrev tE := Bin18Tab.empty
abbrev tN := Bin18Tab.node
abbrev mkB0 (ps : List Nat) (sl : Int) : PrimeBin18 := ⟨ps, SciHi18.zero, 0, sl⟩
abbrev mkBR (rcm rce rm sl : Int) : PrimeBin18 := ⟨[], ⟨rcm, rce⟩, rm, sl⟩
abbrev mkBM (ps : List Nat) (rcm rce rm sl : Int) : PrimeBin18 := ⟨ps, ⟨rcm, rce⟩, rm, sl⟩

end PrimeBins18Internal
end BuchstabSwitchingK2.FiniteSlabs
