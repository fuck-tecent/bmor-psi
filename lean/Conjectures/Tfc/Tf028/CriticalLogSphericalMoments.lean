import Conjectures.Tfc.Tf000.ReflectionCenter
import Conjectures.Tfc.Tf028.AlphaZeroBallFinitePart
import Conjectures.Tfc.Tf028.NewtonAngular
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The genuine probability-normalized angular logarithmic cost

F045 / TF028, original Section 5. The actual unchanged Haar-to-sphere
measure, proved all-N mass and isometry invariance pay the true logarithmic
average. This module proves off-diagonal integrability and exact geometric
calibration only. It does not assume or prove the later angular convexity,
diagonal continuity, boundary transport or centered uniqueness conclusions.
No Newton alpha=2 shell value or N>=3 restriction is used.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog
open NewtonRepresentation NewtonAngular

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def angularLogShell (N : ℕ) (e : Space N) (r s : ℝ) : ℝ :=
  (AlphaZero.sphereCoefficient N)⁻¹ *
    ∫ theta : UnitSphere N, Real.log ‖r • e - s • theta.1‖ ∂angularMeasure N

def angularLogCost (N : ℕ) (e : Space N) (x y : ℝ) : ℝ :=
  angularLogShell N e (Real.exp x) (Real.exp y)

private theorem angularLogShell_distance_ne_zero {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (theta : UnitSphere N) :
    r • e - s • theta.1 ≠ 0 := by
  intro hz
  have hn := congrArg norm (sub_eq_zero.mp hz)
  have hrnorm : ‖r • e‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hsnorm : ‖s • theta.1‖ = s := norm_positive_smul_sphere theta hs
  rw [hrnorm, hsnorm] at hn
  exact hrs hn

/-- Actual angular logarithmic continuity off the singular radial shell. -/
theorem angularLogShell_row_continuous {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    Continuous (fun theta : UnitSphere N => Real.log ‖r • e - s • theta.1‖) := by
  have hz : Continuous (fun theta : UnitSphere N => r • e - s • theta.1) :=
    continuous_const.sub (continuous_subtype_val.const_smul s)
  exact hz.norm.log fun theta =>
    norm_ne_zero_iff.mpr (angularLogShell_distance_ne_zero he hr hs hrs theta)

/-- Every actual off-diagonal angular row is integrable against the
genuine finite surface measure. No diagonal finiteness is claimed. -/
theorem angularLogShell_row_integrable {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    Integrable (fun theta : UnitSphere N => Real.log ‖r • e - s • theta.1‖)
      (angularMeasure N) :=
  (angularLogShell_row_continuous he hr hs hrs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Actual angular Haar invariance applies to the logarithmic kernel,
without using the restricted Newton kernel-shell theorem. -/
theorem angularLogShell_isometry {N : ℕ} (E : Space N ≃ₗᵢ[ℝ] Space N)
    (e : Space N) (r s : ℝ) :
    angularLogShell N (E e) r s = angularLogShell N e r s := by
  unfold angularLogShell
  rw [← angular_integral_comp E (fun theta : UnitSphere N =>
    Real.log ‖r • E e - s • theta.1‖)]
  apply congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
  apply integral_congr_ae
  exact Eventually.of_forall fun theta => by
    change Real.log ‖r • E e - s • (sphereMap E theta).1‖ =
      Real.log ‖r • e - s • theta.1‖
    rw [sphereMap_apply_coe, ← E.map_smul, ← E.map_smul, ← E.map_sub, E.norm_map]

/-- The actual mean depends on the norm of its selected direction. -/
theorem angularLogShell_eq_of_norm_eq {N : ℕ} {e f : Space N}
    (hef : ‖e‖ = ‖f‖) (r s : ℝ) :
    angularLogShell N e r s = angularLogShell N f r s := by
  let E : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (e - f))ᗮ
  have hmap : E e = f := Submodule.reflection_sub hef
  calc
    angularLogShell N e r s = angularLogShell N (E e) r s :=
      (angularLogShell_isometry E e r s).symm
    _ = angularLogShell N f r s := by rw [hmap]

/-- The literal angular distance is symmetric in the two real radii
for unit directions. This totalized identity grants no singular-shell
integrability credit by itself. -/
theorem angularLogShell_symm {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    (r s : ℝ) : angularLogShell N e r s = angularLogShell N e s r := by
  unfold angularLogShell
  apply congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
  apply integral_congr_ae
  exact Eventually.of_forall fun theta => by
    have htheta : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    have hsquare : ‖r • e - s • theta.1‖ ^ 2 = ‖s • e - r • theta.1‖ ^ 2 := by
      simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, htheta, mul_one,
        sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    have hnorm : ‖r • e - s • theta.1‖ = ‖s • e - r • theta.1‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
    exact congrArg Real.log hnorm

/-- The genuine probability surface normalization pays the exact
logarithmic scale increment, including all N>=1. -/
theorem angularLogShell_scale {N : ℕ} (hN : 1 ≤ N) {e : Space N} (he : ‖e‖ = 1)
    {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (hc : 0 < c) :
    angularLogShell N e (c * r) (c * s) = Real.log c + angularLogShell N e r s := by
  have hI := angularLogShell_row_integrable he hr hs hrs
  have hpoint (theta : UnitSphere N) :
      Real.log ‖(c * r) • e - (c * s) • theta.1‖ =
        Real.log c + Real.log ‖r • e - s • theta.1‖ := by
    have hv : (c * r) • e - (c * s) • theta.1 = c • (r • e - s • theta.1) := by
      rw [smul_sub, smul_smul, smul_smul]
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      Real.log_mul hc.ne' (norm_ne_zero_iff.mpr (angularLogShell_distance_ne_zero he hr hs hrs theta))]
  unfold angularLogShell
  calc
    (AlphaZero.sphereCoefficient N)⁻¹ *
        (∫ theta : UnitSphere N, Real.log ‖(c * r) • e - (c * s) • theta.1‖
          ∂angularMeasure N) =
        (AlphaZero.sphereCoefficient N)⁻¹ *
          (∫ theta : UnitSphere N, Real.log c + Real.log ‖r • e - s • theta.1‖
            ∂angularMeasure N) :=
      congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
        (integral_congr_ae (Eventually.of_forall hpoint))
    _ = Real.log c + (AlphaZero.sphereCoefficient N)⁻¹ *
        (∫ theta : UnitSphere N, Real.log ‖r • e - s • theta.1‖ ∂angularMeasure N) := by
      rw [integral_add (integrable_const _) hI, integral_const, smul_eq_mul,
        AlphaZero.angularMeasure_mass_allN hN]
      field_simp [(AlphaZero.sphereCoefficient_pos hN).ne'] <;> ring

theorem angularLogCost_symm {N : ℕ} {e : Space N} (he : ‖e‖ = 1) (x y : ℝ) :
    angularLogCost N e x y = angularLogCost N e y x :=
  angularLogShell_symm he (Real.exp x) (Real.exp y)

/-- Source logarithmic coordinates retain the exact common translation
law off the singular diagonal; no curvature premise has been introduced. -/
theorem angularLogCost_translate {N : ℕ} (hN : 1 ≤ N) {e : Space N} (he : ‖e‖ = 1)
    {x y : ℝ} (hxy : x ≠ y) (a : ℝ) :
    angularLogCost N e (x + a) (y + a) = a + angularLogCost N e x y := by
  have hrs : Real.exp x ≠ Real.exp y := fun h => hxy (Real.exp_injective h)
  have hx : Real.exp (x + a) = Real.exp a * Real.exp x := by rw [Real.exp_add, mul_comm]
  have hy : Real.exp (y + a) = Real.exp a * Real.exp y := by rw [Real.exp_add, mul_comm]
  unfold angularLogCost
  rw [hx, hy, angularLogShell_scale hN he (Real.exp_pos x) (Real.exp_pos y) hrs
    (Real.exp_pos a), Real.log_exp]

end TfcTf000.CriticalLog
end
end


section

/-!
# The actual probability-surface moments used in the angular log calculation

F045 / TF028, original Section 5 preceding (5.2). The unchanged Haar
isometry theorem pays the true spherical moments. Finite polynomial
coefficient comparison and the literal sum of squared coordinates give
the recurrence; its induction gives the source Pochhammer ratio. No
coordinate distribution, moment, angular series or convexity is an oracle.
-/

noncomputable section
open MeasureTheory Set Filter Polynomial InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog
open NewtonRepresentation NewtonAngular

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def angularMoment (N : ℕ) (e : Space N) (n : ℕ) : ℝ :=
  (AlphaZero.sphereCoefficient N)⁻¹ *
    ∫ theta : UnitSphere N, (inner ℝ e theta.1 : ℝ) ^ n ∂angularMeasure N

theorem angularMoment_row_integrable {N : ℕ} (e : Space N) (n : ℕ) :
    Integrable (fun theta : UnitSphere N => (inner ℝ e theta.1 : ℝ) ^ n)
      (angularMeasure N) := by
  have hc : Continuous (fun theta : UnitSphere N => (inner ℝ e theta.1 : ℝ) ^ n) :=
    (continuous_const.inner continuous_subtype_val).pow n
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angularMoment_isometry {N : ℕ} (E : Space N ≃ₗᵢ[ℝ] Space N)
    (e : Space N) (n : ℕ) : angularMoment N (E e) n = angularMoment N e n := by
  unfold angularMoment
  rw [← angular_integral_comp E (fun theta : UnitSphere N =>
    (inner ℝ (E e) theta.1 : ℝ) ^ n)]
  apply congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
  apply integral_congr_ae
  exact Eventually.of_forall fun theta => by
    change (inner ℝ (E e) (sphereMap E theta).1 : ℝ) ^ n =
      (inner ℝ e theta.1 : ℝ) ^ n
    rw [sphereMap_apply_coe, E.inner_map_map]

private theorem angularMoment_eq_of_norm_eq {N : ℕ} {e f : Space N}
    (hef : ‖e‖ = ‖f‖) (n : ℕ) : angularMoment N e n = angularMoment N f n := by
  let E : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (e - f))ᗮ
  have hmap : E e = f := Submodule.reflection_sub hef
  calc
    angularMoment N e n = angularMoment N (E e) n :=
      (angularMoment_isometry E e n).symm
    _ = angularMoment N f n := by rw [hmap]

private theorem angularMoment_smul {N : ℕ} (c : ℝ) (e : Space N) (n : ℕ) :
    angularMoment N (c • e) n = c ^ n * angularMoment N e n := by
  unfold angularMoment
  simp_rw [real_inner_smul_left, mul_pow]
  rw [integral_const_mul]
  ring

theorem angularMoment_zero {N : ℕ} (hN : 1 ≤ N) (e : Space N) :
    angularMoment N e 0 = 1 := by
  unfold angularMoment
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
  rw [AlphaZero.angularMeasure_mass_allN hN]
  exact inv_mul_cancel₀ (AlphaZero.sphereCoefficient_pos hN).ne'

theorem angularMoment_odd_zero {N : ℕ} (e : Space N) (k : ℕ) :
    angularMoment N e (2 * k + 1) = 0 := by
  have hneg : angularMoment N (-e) (2 * k + 1) = angularMoment N e (2 * k + 1) := by
    simpa only [LinearIsometryEquiv.coe_neg] using
      angularMoment_isometry (LinearIsometryEquiv.neg ℝ) e (2 * k + 1)
  have hsmul := angularMoment_smul (-1) e (2 * k + 1)
  have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [neg_one_smul, hp, hneg] at hsmul
  linarith only [hsmul]

private theorem angularMoment_even_norm {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    (v : Space N) (k : ℕ) :
    angularMoment N v (2 * k) = (‖v‖ ^ 2) ^ k * angularMoment N e (2 * k) := by
  have hn : ‖v‖ = ‖‖v‖ • e‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), he, mul_one]
  rw [angularMoment_eq_of_norm_eq hn, angularMoment_smul, pow_mul]

private def angularMixedMoment (N : ℕ) (e f : Space N) (m n : ℕ) : ℝ :=
  (AlphaZero.sphereCoefficient N)⁻¹ *
    ∫ theta : UnitSphere N,
      (inner ℝ e theta.1 : ℝ) ^ m * (inner ℝ f theta.1 : ℝ) ^ n ∂angularMeasure N

private theorem angularMixedMoment_row_integrable {N : ℕ}
    (e f : Space N) (m n : ℕ) :
    Integrable (fun theta : UnitSphere N =>
      (inner ℝ e theta.1 : ℝ) ^ m * (inner ℝ f theta.1 : ℝ) ^ n) (angularMeasure N) := by
  have hc : Continuous (fun theta : UnitSphere N =>
      (inner ℝ e theta.1 : ℝ) ^ m * (inner ℝ f theta.1 : ℝ) ^ n) :=
    ((continuous_const.inner continuous_subtype_val).pow m).mul
      ((continuous_const.inner continuous_subtype_val).pow n)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angularMixedMoment_swap {N : ℕ} (e f : Space N) (m n : ℕ) :
    angularMixedMoment N e f m n = angularMixedMoment N f e n m := by
  unfold angularMixedMoment
  apply congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
  exact integral_congr_ae (Eventually.of_forall fun theta => mul_comm _ _)

private theorem angularMoment_binomial {N : ℕ} (e f : Space N) (a : ℝ) (n : ℕ) :
    angularMoment N (a • f + e) n =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * angularMixedMoment N f e l (n - l) * a ^ l := by
  have hp (theta : UnitSphere N) :
      (inner ℝ (a • f + e) theta.1 : ℝ) ^ n =
        ∑ l ∈ Finset.range (n + 1), a ^ l *
          ((inner ℝ f theta.1 : ℝ) ^ l * (inner ℝ e theta.1 : ℝ) ^ (n - l)) *
            (n.choose l : ℝ) := by
    rw [inner_add_left, real_inner_smul_left, add_pow]
    apply Finset.sum_congr rfl
    intro l hl
    rw [mul_pow]
    ring
  have hI (l : ℕ) : Integrable (fun theta : UnitSphere N => a ^ l *
      ((inner ℝ f theta.1 : ℝ) ^ l * (inner ℝ e theta.1 : ℝ) ^ (n - l)) *
        (n.choose l : ℝ)) (angularMeasure N) :=
    ((angularMixedMoment_row_integrable f e l (n - l)).const_mul (a ^ l)).mul_const _
  unfold angularMoment angularMixedMoment
  rw [integral_congr_ae (Eventually.of_forall hp),
    integral_finsetSum (Finset.range (n + 1)) (fun l hl => hI l)]
  simp_rw [integral_mul_const, integral_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

private theorem angularMixedMoment_orthogonal {N : ℕ} {e f : Space N}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : (inner ℝ f e : ℝ) = 0) (k : ℕ) :
    (2 * (k : ℝ) + 1) * angularMixedMoment N f e 2 (2 * k) =
      angularMoment N e (2 * (k + 1)) := by
  classical
  let n : ℕ := 2 * (k + 1)
  let P : ℝ[X] := ∑ l ∈ Finset.range (n + 1),
    C ((n.choose l : ℝ) * angularMixedMoment N f e l (n - l)) * X ^ l
  let Q : ℝ[X] := (X ^ 2 + 1) ^ (k + 1) * C (angularMoment N e n)
  have hpoly : P = Q := by
    apply Polynomial.funext
    intro a
    have hP : P.eval a = angularMoment N (a • f + e) n := by
      simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using
        (angularMoment_binomial e f a n).symm
    have hnorm : ‖a • f + e‖ ^ 2 = a ^ 2 + 1 := by
      simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hf, he,
        real_inner_smul_left, hef, mul_zero, mul_one, sq_abs, one_pow, add_zero]
    have hM := angularMoment_even_norm he (a • f + e) (k + 1)
    rw [hnorm] at hM
    change angularMoment N (a • f + e) n = (a ^ 2 + 1) ^ (k + 1) *
      angularMoment N e n at hM
    rw [hP]
    simpa only [Q, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] using hM
  have hPc : P.coeff 2 = (n.choose 2 : ℝ) * angularMixedMoment N f e 2 (n - 2) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 2]
    · simp only [if_true, mul_one]
    · intro l hl hl2
      simp only [if_neg hl2.symm, mul_zero]
    · intro hnot
      have hmem : 2 ∈ Finset.range (n + 1) := by
        apply Finset.mem_range.mpr
        dsimp only [n]
        omega
      exact (hnot hmem).elim
  have hQeq : Q = Polynomial.expand ℝ 2 ((X + 1) ^ (k + 1)) *
      C (angularMoment N e n) := by
    simp only [Q, map_pow, map_add, Polynomial.expand_X, map_one]
  have hQc : Q.coeff 2 = ((k : ℝ) + 1) * angularMoment N e n := by
    rw [hQeq, Polynomial.coeff_mul_C]
    have hc : (Polynomial.expand ℝ 2 ((X + 1) ^ (k + 1) : ℝ[X])).coeff 2 =
        ((k : ℝ) + 1) := by
      change (Polynomial.expand ℝ 2 ((X + 1) ^ (k + 1) : ℝ[X])).coeff (1 * 2) = _
      rw [Polynomial.coeff_expand_mul (by norm_num : 0 < (2 : ℕ)),
        Polynomial.coeff_X_add_one_pow, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    rw [hc]
  have hsub : n - 2 = 2 * k := by dsimp only [n]; omega
  have hchoose : (n.choose 2 : ℝ) = ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
    have hnsub : n - 1 = 2 * k + 1 := by dsimp only [n]; omega
    rw [Nat.choose_two_right, hnsub]
    change ((2 * (k + 1) * (2 * k + 1) / 2 : ℕ) : ℝ) = _
    rw [show 2 * (k + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < (2 : ℕ))]
    push_cast
    ring
  have hc := congrArg (fun A : ℝ[X] => A.coeff 2) hpoly
  rw [hPc, hQc, hsub, hchoose] at hc
  apply (mul_left_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0))
  simpa only [mul_assoc, n] using hc

theorem angularMoment_even_recurrence {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (k : ℕ) :
    ((N : ℝ) + 2 * (k : ℝ)) * angularMoment N e (2 * (k + 1)) =
      (2 * (k : ℝ) + 1) * angularMoment N e (2 * k) := by
  classical
  let i : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let a : Space N := ReflectionCenter.axis i
  have ha : ‖a‖ = 1 := ReflectionCenter.axis_norm i
  let F : Fin N → ℝ := fun j => angularMixedMoment N a (ReflectionCenter.axis j) (2 * k) 2
  let M : ℝ := angularMoment N a (2 * (k + 1))
  have hcoord (theta : UnitSphere N) :
      (∑ j : Fin N, (inner ℝ (ReflectionCenter.axis j) theta.1 : ℝ) ^ 2) = 1 := by
    simp only [ReflectionCenter.inner_axis]
    rw [← EuclideanSpace.real_norm_sq_eq]
    have ht : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    rw [ht, one_pow]
  have hsum : (∑ j : Fin N, F j) = angularMoment N a (2 * k) := by
    change (∑ j : Fin N, (AlphaZero.sphereCoefficient N)⁻¹ *
        ∫ theta : UnitSphere N, (inner ℝ a theta.1 : ℝ) ^ (2 * k) *
          (inner ℝ (ReflectionCenter.axis j) theta.1 : ℝ) ^ 2 ∂angularMeasure N) = _
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ
      (fun j hj => angularMixedMoment_row_integrable a (ReflectionCenter.axis j) (2 * k) 2)]
    unfold angularMoment
    apply congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
    apply integral_congr_ae
    exact Eventually.of_forall fun theta => by
      change (∑ j : Fin N, (inner ℝ a theta.1 : ℝ) ^ (2 * k) *
        (inner ℝ (ReflectionCenter.axis j) theta.1 : ℝ) ^ 2) =
        (inner ℝ a theta.1 : ℝ) ^ (2 * k)
      rw [← Finset.mul_sum, hcoord, mul_one]
  have hdiag : F i = M := by
    unfold F angularMixedMoment M angularMoment
    apply congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
    apply integral_congr_ae
    exact Eventually.of_forall fun theta => by
      change (inner ℝ a theta.1 : ℝ) ^ (2 * k) * (inner ℝ a theta.1 : ℝ) ^ 2 =
        (inner ℝ a theta.1 : ℝ) ^ (2 * (k + 1))
      rw [← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
  have hother (j : Fin N) (hj : j ≠ i) : (2 * (k : ℝ) + 1) * F j = M := by
    have hor : (inner ℝ (ReflectionCenter.axis j) a : ℝ) = 0 := by
      change (inner ℝ (ReflectionCenter.axis j) (ReflectionCenter.axis i) : ℝ) = 0
      rw [ReflectionCenter.inner_axis]
      simp only [ReflectionCenter.axis, PiLp.single_apply]
      exact if_neg hj
    have hm := angularMixedMoment_orthogonal ha (ReflectionCenter.axis_norm j) hor k
    rw [angularMixedMoment_swap] at hm
    exact hm
  have hweighted : (∑ j : Fin N, (2 * (k : ℝ) + 1) * F j) =
      ((N : ℝ) + 2 * (k : ℝ)) * M := by
    calc
      (∑ j : Fin N, (2 * (k : ℝ) + 1) * F j) =
          ∑ j : Fin N, (M + if j = i then 2 * (k : ℝ) * M else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hji : j = i
        · rw [hji, hdiag, if_pos rfl]
          ring
        · rw [hother j hji, if_neg hji, add_zero]
      _ = ((N : ℝ) + 2 * (k : ℝ)) * M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
  rw [← Finset.mul_sum, hsum] at hweighted
  have heq (n : ℕ) : angularMoment N a n = angularMoment N e n :=
    angularMoment_eq_of_norm_eq (ha.trans he.symm) n
  change (2 * (k : ℝ) + 1) * angularMoment N a (2 * k) =
    ((N : ℝ) + 2 * (k : ℝ)) * angularMoment N a (2 * (k + 1)) at hweighted
  rw [heq, heq] at hweighted
  exact hweighted.symm

theorem angularMoment_even_product {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (k : ℕ) :
    angularMoment N e (2 * k) =
      ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / ((N : ℝ) + 2 * (j : ℝ)) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, Finset.range_zero, Finset.prod_empty] using angularMoment_zero hN e
  | succ k ih =>
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hden : 0 < (N : ℝ) + 2 * (k : ℝ) := by positivity
    have hrec := angularMoment_even_recurrence hN he k
    rw [Finset.prod_range_succ, ← ih]
    apply (mul_left_cancel₀ hden.ne')
    calc
      ((N : ℝ) + 2 * (k : ℝ)) * angularMoment N e (2 * (k + 1)) =
          (2 * (k : ℝ) + 1) * angularMoment N e (2 * k) := hrec
      _ = ((N : ℝ) + 2 * (k : ℝ)) * (angularMoment N e (2 * k) *
          ((2 * (k : ℝ) + 1) / ((N : ℝ) + 2 * (k : ℝ)))) := by
        field_simp [hden.ne'] <;> ring

theorem angularMoment_even_pochhammer {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (k : ℕ) :
    angularMoment N e (2 * k) =
      (ascPochhammer ℝ k).eval (1 / 2) /
        (ascPochhammer ℝ k).eval ((N : ℝ) / 2) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  induction k with
  | zero => simp only [Nat.mul_zero, angularMoment_zero hN e,
      ascPochhammer_zero, Polynomial.eval_one, div_one]
  | succ k ih =>
    have hD : 0 < (ascPochhammer ℝ k).eval ((N : ℝ) / 2) :=
      ascPochhammer_pos k ((N : ℝ) / 2) (by positivity)
    have hden : 0 < (N : ℝ) + 2 * (k : ℝ) := by positivity
    have hfactor : 0 < (N : ℝ) / 2 + (k : ℝ) := by positivity
    have hrec := angularMoment_even_recurrence hN he k
    rw [ih] at hrec
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    apply (mul_left_cancel₀ hden.ne')
    calc
      ((N : ℝ) + 2 * (k : ℝ)) * angularMoment N e (2 * (k + 1)) =
          (2 * (k : ℝ) + 1) * ((ascPochhammer ℝ k).eval (1 / 2) /
            (ascPochhammer ℝ k).eval ((N : ℝ) / 2)) := hrec
      _ = ((N : ℝ) + 2 * (k : ℝ)) *
          (((ascPochhammer ℝ k).eval (1 / 2) * ((1 : ℝ) / 2 + (k : ℝ))) /
            ((ascPochhammer ℝ k).eval ((N : ℝ) / 2) * ((N : ℝ) / 2 + (k : ℝ)))) := by
        field_simp [hD.ne', hfactor.ne'] <;> ring

end TfcTf000.CriticalLog
end
end
