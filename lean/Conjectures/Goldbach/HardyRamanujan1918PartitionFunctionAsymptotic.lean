import Mathlib
import Conjectures.Goldbach.HardyRamanujan1918PartitionFunctionAsymptotic.PartitionAsymptotic

theorem Conjectures.Goldbach.HardyRamanujan1918PartitionFunctionAsymptotic : (letI := Classical.propDecidable;
Filter.Tendsto
  (fun n : ℕ =>
    ((Fintype.card (Nat.Partition n) : ℝ) /
      ((1 / (4 * (n : ℝ) * Real.sqrt 3)) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)))))
  Filter.atTop (nhds 1)) := by
  classical
  have hmain : ∀ᶠ n : ℕ in Filter.atTop, GoldbachPartition.hardyRamanujanMainTerm n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold GoldbachPartition.hardyRamanujanMainTerm
    positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one hmain).mp
    GoldbachPartition.hardyRamanujanAsymptotic
