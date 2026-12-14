import Conjectures.Tfc.Tf010.NewtonRepresentation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Exact radial variation spaces for TF007

Only regularity, the regular-origin slope and the three original finite
weighted suprema enter the differential input. A finite common nonnegative
bound is equivalent to the finite sum of these nonnegative suprema. The raw
profile on negative radii has no meaning; evenProfile gives its actual radial
extension and the right profile derivatives at nonnegative radii.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonKernelSpaces

open TfcTf000.NewtonRepresentation

def evenProfile (Z : ℝ → ℝ) (r : ℝ) : ℝ := Z |r|

/-- The literal regular radial C2 differential input on R^N. -/
structure OriginalRadialVariation (N : ℕ) (m : ℝ) (Z : ℝ → ℝ) : Prop where
  radial_regular : ContDiff ℝ 2 (fun x : Space N => Z ‖x‖)
  origin_slope : deriv (evenProfile Z) 0 = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0,
    (1 + r) ^ m * |Z r| ≤ C ∧
    (1 + r) ^ (m + 1) * |deriv (evenProfile Z) r| ≤ C ∧
    (1 + r) ^ (m + 2) * |deriv (deriv (evenProfile Z)) r| ≤ C

/-- A physical working profile. Its regularity is derived from the original
radial C2 input, rather than being added to that input. -/
structure WeightedC2Variation (m : ℝ) (z : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ 2 z
  origin_slope : deriv z 0 = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0,
    (1 + r) ^ m * |z r| ≤ C ∧
    (1 + r) ^ (m + 1) * |deriv z r| ≤ C ∧
    (1 + r) ^ (m + 2) * |deriv (deriv z) r| ≤ C

/-- The weaker source corollary has no derivative input. -/
structure WeightedContinuousVariation (sigma : ℝ) (Z : ℝ → ℝ) : Prop where
  continuous : ContinuousOn Z (Ici (0 : ℝ))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (1 + r) ^ sigma * |Z r| ≤ C

/-- The physical Jacobi equation, for an explicitly supplied coefficient.
No endpoint limit or sign is included in this definition. -/
def JacobiEquation (n : ℝ) (a z : ℝ → ℝ) : Prop :=
  ∀ r > 0, deriv (deriv z) r + (n - 1) * deriv z r / r + a r * z r = 0

theorem evenProfile_of_nonneg (Z : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    evenProfile Z r = Z r := by simp only [evenProfile, abs_of_nonneg hr]

theorem evenProfile_zero (Z : ℝ → ℝ) : evenProfile Z 0 = Z 0 := by
  simp only [evenProfile, abs_zero]

/-- Actual ambient radial regularity pays C2 of the even physical profile. -/
theorem evenProfile_contDiff {N : ℕ} {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 (fun x : Space N => Z ‖x‖)) (theta : UnitSphere N) :
    ContDiff ℝ 2 (evenProfile Z) := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hray : ContDiff ℝ 2 (fun r : ℝ => r • theta.1) := by fun_prop
  convert hZ.comp hray using 1
  funext r
  simp only [Function.comp_def, evenProfile, norm_smul, Real.norm_eq_abs, htheta, mul_one]

/-- Exact original-to-working-space consumer; nothing about the Jacobi
solution or its tail is presumed. -/
theorem OriginalRadialVariation.toWeighted {N : ℕ} {m : ℝ} {Z : ℝ → ℝ}
    (hZ : OriginalRadialVariation N m Z) (theta : UnitSphere N) :
    WeightedC2Variation m (evenProfile Z) := by
  refine ⟨evenProfile_contDiff hZ.radial_regular theta, hZ.origin_slope, ?_⟩
  obtain ⟨C, hC, hb⟩ := hZ.bounded
  refine ⟨C, hC, ?_⟩
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using hb r hr

/-- The finite weighted supremum gives the actual physical power bound. -/
theorem weighted_bound_norm_le_rpow {m : ℝ} {f : ℝ → ℝ} {C r : ℝ}
    (hm : 0 ≤ m) (hb : (1 + r) ^ m * |f r| ≤ C) (hr : 0 < r) :
    ‖f r‖ ≤ C * r ^ (-m) := by
  have hpw : r ^ m ≤ (1 + r) ^ m :=
    Real.rpow_le_rpow hr.le (by linarith) hm
  have h : r ^ m * |f r| ≤ C :=
    (mul_le_mul_of_nonneg_right hpw (abs_nonneg _)).trans hb
  rw [Real.norm_eq_abs, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr
  simpa only [mul_comm] using h

/-- The zero limit is a consequence of the weight, not a target premise. -/
theorem weighted_bound_tendsto_zero {m : ℝ} {f : ℝ → ℝ} (hm : 0 < m)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 0, (1 + r) ^ m * |f r| ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hb
  have hpow : Tendsto (fun r : ℝ => C * r ^ (-m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hm).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg (f r))) _ hpow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact weighted_bound_norm_le_rpow hm.le (hbound r hr.le) hr

/-- All three source limits are derived from the actual three finite weights. -/
theorem WeightedC2Variation.tendsto_zero {m : ℝ} {z : ℝ → ℝ}
    (hz : WeightedC2Variation m z) (hm : 0 < m) :
    Tendsto z atTop (𝓝 0) ∧ Tendsto (deriv z) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv z)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := hz.bounded
  exact ⟨weighted_bound_tendsto_zero hm ⟨C, hC, fun r hr => (hb r hr).1⟩,
    weighted_bound_tendsto_zero (by linarith : 0 < m + 1)
      ⟨C, hC, fun r hr => (hb r hr).2.1⟩,
    weighted_bound_tendsto_zero (by linarith : 0 < m + 2)
      ⟨C, hC, fun r hr => (hb r hr).2.2⟩⟩

/-- The exact variation class is closed under the center normalization scalar. -/
theorem WeightedC2Variation.const_mul {m : ℝ} {z : ℝ → ℝ}
    (hz : WeightedC2Variation m z) (c : ℝ) :
    WeightedC2Variation m (fun r => c * z r) := by
  refine ⟨contDiff_const.mul hz.regular, ?_, ?_⟩
  · simp only [deriv_const_mul_field, hz.origin_slope, mul_zero]
  · obtain ⟨C, hC, hb⟩ := hz.bounded
    refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
    intro r hr
    have h := hb r hr
    simp only [deriv_const_mul_field', deriv_const_mul_field, abs_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc
        (1 + r) ^ m * (|c| * |z r|) = |c| * ((1 + r) ^ m * |z r|) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
    · calc
        (1 + r) ^ (m + 1) * (|c| * |deriv z r|) =
            |c| * ((1 + r) ^ (m + 1) * |deriv z r|) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left h.2.1 (abs_nonneg _)
    · calc
        (1 + r) ^ (m + 2) * (|c| * |deriv (deriv z) r|) =
            |c| * ((1 + r) ^ (m + 2) * |deriv (deriv z) r|) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)

/-- Scaling an actual solution of the physical Jacobi equation preserves it. -/
theorem JacobiEquation.const_mul {n : ℝ} {a z : ℝ → ℝ}
    (hz : JacobiEquation n a z) (c : ℝ) : JacobiEquation n a (fun r => c * z r) := by
  intro r hr
  simp only [deriv_const_mul_field', deriv_const_mul_field]
  calc
    c * deriv (deriv z) r + (n - 1) * (c * deriv z r) / r + a r * (c * z r) =
        c * (deriv (deriv z) r + (n - 1) * deriv z r / r + a r * z r) := by ring
    _ = 0 := by rw [hz r hr, mul_zero]

end TfcTf000.NewtonKernelSpaces
