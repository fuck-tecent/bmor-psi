import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigDefs

namespace TFI.Rig
open Finset
variable {q : ℕ} [Fact q.Prime]

theorem nrm_sq (g : ZMod q → ℝ) : nrm g ^ 2 = ∑ z, g z ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem nrm_nonneg (g : ZMod q → ℝ) : 0 ≤ nrm g := Real.sqrt_nonneg _

theorem dot_le (g f : ZMod q → ℝ) :
    |∑ z, g z * f z| ≤ nrm g * nrm f := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, sq_abs, nrm] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun z => |g z|) (fun z => |f z|)

theorem nrm_add_le (g f : ZMod q → ℝ) :
    nrm (fun z => g z + f z) ≤ nrm g + nrm f := by
  apply le_of_sq_le_sq _ (add_nonneg (nrm_nonneg _) (nrm_nonneg _))
  simp only [nrm_sq, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith only [(le_abs_self _).trans (dot_le g f)]

end TFI.Rig
