import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate
import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.PrimesAndDiff

/-!
# Bridge from `Conjectures.Erdos.Beal55SplitPrimeEstimate` to `PyjamaUpper`

Discharges `Beal55SplitHyp`, `PrimeMod4Hyp`, and `PrimesMod12Hyp` directly from the
already-proven `Conjectures.Erdos.Beal55SplitPrimeEstimate`.
-/

noncomputable section

namespace PyjamaUpper

theorem beal55SplitHyp_true : Beal55SplitHyp := by
  obtain ⟨C, hC, hmain⟩ := Conjectures.Erdos.Beal55SplitPrimeEstimate
  refine ⟨C, hC, fun K _ _ _ X hX => ?_⟩
  convert hmain K X hX <;> exact Finset.filter_congr_decidable _ _ _

theorem primeMod4Hyp_true : PrimeMod4Hyp :=
  primeMod4_of_beal55 beal55SplitHyp_true

theorem primesMod12Hyp_true : PrimesMod12Hyp :=
  primesMod12_of_beal55 beal55SplitHyp_true

end PyjamaUpper
