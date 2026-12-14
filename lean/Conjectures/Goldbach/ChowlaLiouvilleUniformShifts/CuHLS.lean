import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHLSCore

open Finset ChowlaMajor
open scoped Classical

namespace CU.MA

/-- The positive indices in the product pool keep every complex power continuous. -/
theorem hls_A_continuous {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (j : ℤ) (q : ℕ) (a : ℤ) (ω : ℝ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun t : ℝ => ‖Anorm P (∏ i : Fin k, P.V i) j q a ω Q χ t‖ ^ 2) := by
  apply Continuous.pow
  apply Continuous.norm
  unfold Anorm
  refine continuous_const.mul (continuous_finsetSum _ fun b hb => continuous_const.mul ?_)
  have hb0 : 0 < b := (prodSet_mem_props P (M := 1) (fun _ _ _ => Nat.coprime_one_right _) hb).1
  exact Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hb0.ne'))

end CU.MA
