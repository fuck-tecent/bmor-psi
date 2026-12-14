import Conjectures.Tfc.Tf006.P2FractionalDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The original bounded nonlinear trace equation preserves a Holder modulus

F044 / TF006. The original potential bound and kappa>1 are proved inputs.
The literal positive-part source is Lipschitz on the actual attained range.
No potential Holder condition or stronger boundary smoothness is assumed.
-/

noncomputable section
open Set

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem nonnegative_rpow_modulus {B p a b : ℝ} (hp : 1 ≤ p)
    (ha : a ∈ Icc 0 B) (hb : b ∈ Icc 0 B) :
    ‖b ^ p - a ^ p‖ ≤ (p * B ^ (p - 1)) * ‖b - a‖ := by
  have hd : ∀ t ∈ Icc 0 B, HasDerivWithinAt (fun r : ℝ => r ^ p)
      (p * t ^ (p - 1)) (Icc 0 B) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc 0 B, ‖p * t ^ (p - 1)‖ ≤ p * B ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ p),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith))
      (by linarith)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Icc 0 B) ha hb

/-- Every original strict q<4 ground pays the actual nonlinear modulus transfer. -/
theorem ground_plasmaDensity_modulus_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Space params.N,
      ‖plasmaDensity (params := params) w x - plasmaDensity (params := params) w y‖ ≤
        L * ‖potential params u x - potential params u y‖ := by
  let p : ℝ := plasmaExponent params.q
  let B : ℝ := potential params u 0 + 1
  have hp1 : 1 < p := hp.exponent_gt_one
  have hV0 : 0 < potential params u 0 := hu.isSolution.potential_pos hp.isAdmissible 0
  have hB : 0 < B := by dsimp [B]; linarith
  let L : ℝ := p * B ^ (p - 1)
  have hL : 0 < L := mul_pos (by linarith) (Real.rpow_pos_of_pos hB _)
  refine ⟨L, hL, fun x y => ?_⟩
  have hVx : potential params u x ≤ potential params u 0 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ground_potential_bound_by_center w hu x)
  have hVy : potential params u y ≤ potential params u 0 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ground_potential_bound_by_center w hu y)
  have hx : max (potential params u x - 1) 0 ∈ Icc (0 : ℝ) B :=
    ⟨le_max_right _ _, max_le (by dsimp [B]; linarith) hB.le⟩
  have hy : max (potential params u y - 1) 0 ∈ Icc (0 : ℝ) B :=
    ⟨le_max_right _ _, max_le (by dsimp [B]; linarith) hB.le⟩
  have hmax : ‖max (potential params u x - 1) 0 - max (potential params u y - 1) 0‖ ≤
      ‖potential params u x - potential params u y‖ := by
    have h := abs_max_sub_max_le_abs (potential params u x - 1) (potential params u y - 1) 0
    rw [show (potential params u x - 1) - (potential params u y - 1) =
      potential params u x - potential params u y by ring] at h
    simpa only [Real.norm_eq_abs] using h
  rw [plasmaDensity_eq_positivePart w hu hp.p_eq_two x,
    plasmaDensity_eq_positivePart w hu hp.p_eq_two y]
  exact (nonnegative_rpow_modulus hp1.le hy hx).trans
    (mul_le_mul_of_nonneg_left hmax hL.le)

end TfcTf000.P2Fractional
