import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.BuchstabGridData
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.LogExpGamma

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA.Numerics

theorem gridM_pos : 0 < gridM := by decide

noncomputable def gridS (i : Nat) : ℝ := (i : ℝ) / (gridM : ℝ)

def FCellLoNat (i : Nat) : Nat := (PhiLoTab.getD (i + 1) 0 * gridM) / (i + 1)
def FCellHiNat (i : Nat) : Nat := ceilDiv (PhiHiTab.getD i 0 * gridM) i
def fCellLoNat (i : Nat) : Nat := (phiLoTab.getD i 0 * gridM) / i
def fCellHiNat (i : Nat) : Nat := ceilDiv (phiHiTab.getD (i + 1) 0 * gridM) (i + 1)
def wCellLoNat (i : Nat) : Nat := (WLoTab.getD i 0 * gridM) / (i + 1)
def wCellHiNat (i : Nat) : Nat := ceilDiv (WHiTab.getD (i + 1) 0 * gridM) i

end OnePlusA.Numerics
