import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Width16
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Width8
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Width4
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Width2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Width1
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18HeadProfiles

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/PrimeBins18Data.lean
-/

namespace BuchstabSwitchingK2.FiniteSlabs
def bins18For (stepInv : Nat) (j : Nat) : PrimeBin18 :=
  if stepInv == 16 then PrimeBins18Internal.bins18_16.get j
  else if stepInv == 8 then PrimeBins18Internal.bins18_8.get j
  else if stepInv == 4 then PrimeBins18Internal.bins18_4.get j
  else if stepInv == 2 then PrimeBins18Internal.bins18_2.get j
  else if stepInv == 1 then PrimeBins18Internal.bins18_1.get j
  else ⟨[], SciHi18.zero, 0, S28⟩

def headProf18 (stepInv foldPrime : Nat) (prim : Bool) : Nat × List (Int × Int) × List (Int × Int) :=
  if stepInv == 16 && foldPrime == 47 then
    if prim then (62, PrimeBins18Internal.hp18_16_47_p_0, PrimeBins18Internal.hp18_16_47_p_1)
    else (62, PrimeBins18Internal.hp18_16_47_0_0, PrimeBins18Internal.hp18_16_47_0_1)
  else if stepInv == 8 && foldPrime == 47 then
    if prim then (31, PrimeBins18Internal.hp18_8_47_p_0, PrimeBins18Internal.hp18_8_47_p_1)
    else (31, PrimeBins18Internal.hp18_8_47_0_0, PrimeBins18Internal.hp18_8_47_0_1)
  else if stepInv == 8 && foldPrime == 19 then
    if prim then (24, PrimeBins18Internal.hp18_8_19_p_0, PrimeBins18Internal.hp18_8_19_p_1)
    else (24, PrimeBins18Internal.hp18_8_19_0_0, PrimeBins18Internal.hp18_8_19_0_1)
  else (0, [], [])

end BuchstabSwitchingK2.FiniteSlabs
