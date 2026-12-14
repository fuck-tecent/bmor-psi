import Conjectures.Tfc.Tf026.N07NewtonShellInterior
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual exterior Newton shell value

F027 / G1.1. Symmetry of the squared displacement for two unit directions
interchanges the shell and observation radii in the literal Gamma angular
integral. The proved actual interior law then determines the exterior value.
This equivalent algebraic argument does not assume a decay or shell oracle.
The singular equal-radius sphere is still a separate obligation.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonShellExterior

open TfcTf000.NewtonRepresentation TfcTf000.NewtonRadialHarmonic TfcTf000.NewtonShellInterior

private theorem displacement_norm_swap {N : ℕ} (r s : ℝ) (θ η : UnitSphere N) :
    ‖r • θ.1 - s • η.1‖ = ‖s • θ.1 - r • η.1‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have hη : ‖η.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using η.2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hθ, hη, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Exact radius interchange for the genuine angular integral, including its
original zero-at-the-pole choice. No integrability conclusion is inferred here. -/
theorem shellProfile_swap {N : ℕ} (hN : 3 ≤ N) (s r : ℝ) (θ : UnitSphere N) :
    shellProfile s θ r = shellProfile r θ s := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  unfold shellProfile kernelShell
  apply integral_congr_ae
  exact Eventually.of_forall (fun η => by
    change rieszKernel N 2 (r • θ.1 - s • η.1) = rieszKernel N 2 (s • θ.1 - r • η.1)
    simp only [rieszKernel_eq_norm_rpow hNr, displacement_norm_swap r s θ η])

/-- Full original exterior scalar shell value for every N >= 3. -/
theorem shellProfile_eq_origin_of_gt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hsr : s < r) (θ : UnitSphere N) :
    shellProfile s θ r = r ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rw [shellProfile_swap hN]
  exact shellProfile_eq_origin_of_lt hN (lt_trans hs hsr) hs hsr θ

/-- The actual exterior law in spatial variables, with no supplied unit direction. -/
theorem kernelShell_eq_origin_of_norm_gt {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hsx : s < ‖x‖) :
    kernelShell N x s = ‖x‖ ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_trans hs hsx)
  let θ : UnitSphere N := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  rw [kernelShell_eq_shellProfile hN s θ x]
  exact shellProfile_eq_origin_of_gt hN hs hsx θ

/-- The actual Newton maximum-radius formula away from the singular shell.
The equality case has deliberately not been hidden in the target. -/
theorem kernelShell_eq_max_of_norm_ne {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 0 < s) {x : Space N} (hxs : ‖x‖ ≠ s) :
    kernelShell N x s = (max ‖x‖ s) ^ (2 - (N : ℝ)) / ((N : ℝ) - 2) := by
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact kernelShell_eq_origin_of_norm_lt hN hs hlt
  · rw [max_eq_left hgt.le]
    exact kernelShell_eq_origin_of_norm_gt hN hs hgt

end TfcTf000.NewtonShellExterior
