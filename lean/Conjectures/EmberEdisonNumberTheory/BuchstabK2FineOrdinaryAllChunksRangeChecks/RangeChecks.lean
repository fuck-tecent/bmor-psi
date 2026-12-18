import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAudit.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck


/-!
# Range checks for the K2 ordinary-sieve assembly (`OrdinaryAllChunks` section 1)

Lines 58-89 of `BuchstabSwitchingK2/FiniteSlabs/OrdAuditChunks/OrdinaryAllChunks.lean`
(upstream commit `9cd39507d69a9b9029674950f834f6fdfc7be926`), copied verbatim except that
`private` is removed so that the assembly module can use the declarations. No upstream
declaration is renamed, weakened, or given different data or end points.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def maxZFor (stepInv : Nat) : Nat :=
  if stepInv == 16 then 76
  else if stepInv == 8 then 174
  else if stepInv == 4 then 132
  else if stepInv == 2 then 170
  else if stepInv == 1 then 348
  else 0

def checkCellOrdRange (c : FiniteCellCert) : Bool :=
  Nat.ble c.zBin (maxZFor c.stepInv) &&
  (!(c.ordFoldPrime != 0) ||
    ((c.stepInv == 16 && c.ordFoldPrime == 47) ||
     (c.stepInv == 8 && (c.ordFoldPrime == 47 || c.ordFoldPrime == 19))))

theorem ordRange_all18 :
    allChunksTo3685.all (fun ch => ch.certs.all checkCellOrdRange) = true := by
  decide +kernel

def bins18ZeroRest (si zMax : Nat) : Bool :=
  (List.range zMax).all (fun i => (bins18For si (i + 1)).restCountHi == SciHi18.zero)

theorem bins18_16_zeroRest : bins18ZeroRest 16 76 = true := by decide +kernel
theorem bins18_8_zeroRest : bins18ZeroRest 8 44 = true := by decide +kernel

theorem ch01_pruned_z_bound :
    chunk01.certs.all (fun c =>
      (c.stepInv == 16 && Nat.ble c.zBin 76) || (c.stepInv == 8 && Nat.ble c.zBin 44)) = true := by
  decide +kernel

theorem ch02_pruned_z_bound :
    chunk02.certs.all (fun c => c.stepInv == 8 && Nat.ble c.zBin 44) = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
