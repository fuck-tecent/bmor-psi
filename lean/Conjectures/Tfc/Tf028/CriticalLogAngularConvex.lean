import Conjectures.Tfc.Tf028.CriticalLogAngularSeries
import Conjectures.Tfc.Tf028.CriticalLogCurvatureSeries
import Conjectures.Tfc.Tf028.CriticalLogSphericalMoments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The genuine logarithmic sphere diagonal

F045 / TF028, original Section 5. The actual surface moment recurrence
pays a square bound and a summable logarithmic row majorant. The same
moments exclude atoms at either pole. Native real log series and Tonelli
pay the singular diagonal integral. Actual norm bounds then pay dominated
parameter continuity. No sphere cap law or diagonal regularity premise.
The dimension-one interval and dimension-two curvature corner are separate.
-/

noncomputable section
open MeasureTheory Set Filter Polynomial InnerProductSpace
open scoped Topology ENNReal RealInnerProductSpace

namespace TfcTf000.CriticalLog
open NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

private theorem angular_unit_inner_abs_le_one {N : ℕ} {e : Space N}
    (he : ‖e‖ = 1) (theta : UnitSphere N) : |inner ℝ e theta.1| ≤ 1 := by
  have ht : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hb := norm_inner_le_norm (𝕜 := ℝ) e theta.1
  simpa only [he, ht, mul_one, Real.norm_eq_abs] using hb

private theorem angularMoment_even_nonneg {N : ℕ} (hN : 1 ≤ N)
    (e : Space N) (k : ℕ) : 0 ≤ angularMoment N e (2 * k) := by
  unfold angularMoment
  apply mul_nonneg (inv_nonneg.mpr (AlphaZero.sphereCoefficient_pos hN).le)
  exact MeasureTheory.integral_nonneg fun theta => by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg (inner ℝ e theta.1)) k

private theorem angularMoment_integral {N : ℕ} (hN : 1 ≤ N)
    (e : Space N) (n : ℕ) :
    (∫ theta : UnitSphere N, (inner ℝ e theta.1) ^ n ∂angularMeasure N) =
      AlphaZero.sphereCoefficient N * angularMoment N e n := by
  unfold angularMoment
  rw [← mul_assoc, mul_inv_cancel₀ (AlphaZero.sphereCoefficient_pos hN).ne', one_mul]

private theorem angular_square_step {a d u v : ℝ}
    (ha : 0 < a) (had : a + 1 ≤ d) (hu : a * u ^ 2 ≤ 1)
    (hrec : d * v = a * u) : (a + 2) * v ^ 2 ≤ 1 := by
  have hd : 0 ≤ d := by linarith
  have hs : (a + 1) ^ 2 ≤ d ^ 2 :=
    (sq_le_sq₀ (by linarith : 0 ≤ a + 1) hd).mpr had
  have hc : a * (a + 2) ≤ d ^ 2 := by nlinarith only [hs]
  have hr : d ^ 2 * v ^ 2 = a ^ 2 * u ^ 2 := by
    calc
      d ^ 2 * v ^ 2 = (d * v) ^ 2 := (mul_pow d v 2).symm
      _ = (a * u) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hrec
      _ = a ^ 2 * u ^ 2 := mul_pow a u 2
  have hb : a * ((a + 2) * v ^ 2) ≤ a * 1 := by
    calc
      a * ((a + 2) * v ^ 2) = (a * (a + 2)) * v ^ 2 := by ring
      _ ≤ d ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg v)
      _ = a ^ 2 * u ^ 2 := hr
      _ = a * (a * u ^ 2) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hu ha.le
  exact le_of_mul_le_mul_left hb ha

private theorem angularMoment_even_square_bound {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (k : ℕ) :
    (2 * (k : ℝ) + 1) * (angularMoment N e (2 * k)) ^ 2 ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.mul_zero,
      angularMoment_zero hN1 e, one_pow, mul_one, le_refl]
  | succ k ih =>
    have hf : 2 * ((k + 1 : ℕ) : ℝ) + 1 = (2 * (k : ℝ) + 1) + 2 := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [hf]
    exact angular_square_step (by positivity)
      (by linarith only [hNr]) ih (angularMoment_even_recurrence hN1 he k)

private theorem angularMoment_log_majorant {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (n : ℕ) :
    angularMoment N e (2 * (n + 1)) / ((n : ℝ) + 1) ≤
      ((n : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
  let b : ℝ := (n : ℝ) + 1
  let M : ℝ := angularMoment N e (2 * (n + 1))
  have hb : 0 < b := by dsimp only [b]; positivity
  have hM : 0 ≤ M := angularMoment_even_nonneg (by omega : 1 ≤ N) e (n + 1)
  have hsq : b * M ^ 2 ≤ 1 := by
    have hs := angularMoment_even_square_bound hN he (n + 1)
    have hcoef : b ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by
      dsimp only [b]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg M)).trans hs
  have hroot : M * Real.sqrt b ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hM (Real.sqrt_nonneg b)) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hb.le, one_pow]
    simpa only [mul_comm] using hsq
  have hr : b ^ (-3 / 2 : ℝ) = 1 / (b * Real.sqrt b) := by
    rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by ring,
      Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  change M / b ≤ b ^ (-3 / 2 : ℝ)
  rw [hr]
  apply (div_le_div_iff₀ hb (mul_pos hb (Real.sqrt_pos.2 hb))).mpr
  calc
    M * (b * Real.sqrt b) = b * (M * Real.sqrt b) := by ring
    _ ≤ b * 1 := mul_le_mul_of_nonneg_left hroot hb.le
    _ = 1 * b := by ring

theorem angular_sphere_inner_abs_lt_one_ae {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    ∀ᵐ theta : UnitSphere N ∂angularMeasure N,
      |inner ℝ e theta.1| < 1 := by
  let P : Set (UnitSphere N) := {theta | |inner ℝ e theta.1| = 1}
  have hP : MeasurableSet P := by
    exact isClosed_eq
      (continuous_const.inner continuous_subtype_val).abs continuous_const |>.measurableSet
  let S : ℝ := AlphaZero.sphereCoefficient N
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos (by omega : 1 ≤ N)
  let c : ℝ := S⁻¹ * (angularMeasure N).real P
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr hS.le) (show 0 ≤ (angularMeasure N).real P from measureReal_nonneg)
  have hb (k : ℕ) : c ≤ angularMoment N e (2 * k) := by
    have hp (theta : UnitSphere N) :
        P.indicator (fun _ => (1 : ℝ)) theta ≤ (inner ℝ e theta.1) ^ (2 * k) := by
      have hn : 0 ≤ (inner ℝ e theta.1) ^ (2 * k) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) k
      by_cases hx : theta ∈ P
      · rw [Set.indicator_of_mem hx]
        change |inner ℝ e theta.1| = 1 at hx
        have hf : (inner ℝ e theta.1) ^ (2 * k) = 1 := by
          rw [← abs_of_nonneg hn, ← pow_abs, hx, one_pow]
        rw [hf]
      · rw [Set.indicator_of_notMem hx]
        exact hn
    have hi : (angularMeasure N).real P ≤
        AlphaZero.sphereCoefficient N * angularMoment N e (2 * k) := by
      rw [← integral_indicator_one hP, ← angularMoment_integral (by omega : 1 ≤ N) e]
      exact integral_mono ((integrable_const (1 : ℝ)).indicator hP)
        (angularMoment_row_integrable e (2 * k)) hp
    have hi' := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hS.le)
    change S⁻¹ * (angularMeasure N).real P ≤
      S⁻¹ * (S * angularMoment N e (2 * k)) at hi'
    change S⁻¹ * (angularMeasure N).real P ≤ angularMoment N e (2 * k)
    simpa only [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul] using hi'
  have hb2 (k : ℕ) : c ^ 2 ≤ 1 / (2 * (k : ℝ) + 1) := by
    have hM : 0 ≤ angularMoment N e (2 * k) :=
      angularMoment_even_nonneg (by omega : 1 ≤ N) e k
    have hs : c ^ 2 ≤ (angularMoment N e (2 * k)) ^ 2 :=
      (sq_le_sq₀ hc hM).mpr (hb k)
    apply hs.trans
    apply (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 1)).mpr
    have h := angularMoment_even_square_bound hN he k
    nlinarith only [h]
  have hlin : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ)
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlin
  have hc0 : c = 0 := by
    have hsq : c ^ 2 ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hb2)
    nlinarith only [hsq, sq_nonneg c]
  have hreal : (angularMeasure N).real P = 0 := by
    change S⁻¹ * (angularMeasure N).real P = 0 at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero hS.ne')
  have hzero : (angularMeasure N) P = 0 :=
    (measureReal_eq_zero_iff (μ := angularMeasure N) (s := P) (by finiteness)).mp hreal
  have hAE : ∀ᵐ theta : UnitSphere N ∂angularMeasure N, theta ∉ P :=
    ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using hzero)
  filter_upwards [hAE] with theta hx
  apply lt_of_le_of_ne (angular_unit_inner_abs_le_one he theta)
  intro heq
  exact hx heq

theorem angular_sphere_log_sq_gap_integrable {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    Integrable (fun theta : UnitSphere N =>
      Real.log (1 - (inner ℝ e theta.1) ^ 2)) (angularMeasure N) := by
  let F : ℕ → UnitSphere N → ℝ := fun n theta =>
    (inner ℝ e theta.1) ^ (2 * (n + 1)) / ((n : ℝ) + 1)
  let G : UnitSphere N → ℝ := fun theta => -Real.log (1 - (inner ℝ e theta.1) ^ 2)
  have hFnn (n : ℕ) (theta : UnitSphere N) : 0 ≤ F n theta := by
    dsimp only [F]
    apply div_nonneg _ (by positivity)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) (n + 1)
  have hFI (n : ℕ) : Integrable (F n) (angularMeasure N) :=
    (angularMoment_row_integrable e (2 * (n + 1))).div_const ((n : ℝ) + 1)
  have hFs : Summable (fun n : ℕ => ∫ theta : UnitSphere N, F n theta ∂angularMeasure N) := by
    have hpower : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
      have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).comp_injective
        (i := fun n : ℕ => n + 1) (fun a b hab => Nat.add_right_cancel hab)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hs
    apply Summable.of_nonneg_of_le
      (fun n => MeasureTheory.integral_nonneg (hFnn n)) _ (hpower.mul_left (AlphaZero.sphereCoefficient N))
    intro n
    have hvalue : (∫ theta : UnitSphere N, F n theta ∂angularMeasure N) =
        AlphaZero.sphereCoefficient N *
          (angularMoment N e (2 * (n + 1)) / ((n : ℝ) + 1)) := by
      change (∫ theta : UnitSphere N,
        (inner ℝ e theta.1) ^ (2 * (n + 1)) / ((n : ℝ) + 1) ∂angularMeasure N) = _
      rw [integral_div, angularMoment_integral (by omega : 1 ≤ N) e]
      ring
    rw [hvalue]
    exact mul_le_mul_of_nonneg_left (angularMoment_log_majorant hN he n)
      (AlphaZero.sphereCoefficient_pos (by omega : 1 ≤ N)).le
  have hpoint : ∀ᵐ theta : UnitSphere N ∂angularMeasure N,
      HasSum (fun n : ℕ => F n theta) (G theta) := by
    filter_upwards [angular_sphere_inner_abs_lt_one_ae hN he] with theta hx
    have hs : |(inner ℝ e theta.1) ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hh := (sq_lt_sq₀ (abs_nonneg (inner ℝ e theta.1)) zero_le_one).mpr hx
      simpa only [sq_abs, one_pow] using hh
    simpa only [F, G, pow_mul, Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one hs
  have hGm : Measurable G := by
    dsimp only [G]
    fun_prop
  have hGnn : ∀ᵐ theta : UnitSphere N ∂angularMeasure N, 0 ≤ G theta := by
    filter_upwards [hpoint] with theta hx
    rw [← hx.tsum_eq]
    exact tsum_nonneg (fun n => hFnn n theta)
  have hfinite : (∫⁻ theta : UnitSphere N, ENNReal.ofReal (G theta) ∂angularMeasure N) < ∞ := by
    have hseries :
        (fun theta : UnitSphere N => ENNReal.ofReal (G theta)) =ᵐ[angularMeasure N]
          fun theta => ∑' n : ℕ, ENNReal.ofReal (F n theta) := by
      filter_upwards [hpoint] with theta hx
      rw [← hx.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => hFnn n theta) hx.summable
    calc
      (∫⁻ theta : UnitSphere N, ENNReal.ofReal (G theta) ∂angularMeasure N) =
          ∑' n : ℕ, ∫⁻ theta : UnitSphere N, ENNReal.ofReal (F n theta) ∂angularMeasure N := by
        rw [lintegral_congr_ae hseries, lintegral_tsum
          (fun n => (hFI n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
      _ = ∑' n : ℕ, ENNReal.ofReal (∫ theta : UnitSphere N, F n theta ∂angularMeasure N) := by
        apply tsum_congr
        intro n
        exact (ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hFnn n))).symm
      _ = ENNReal.ofReal (∑' n : ℕ, ∫ theta : UnitSphere N, F n theta ∂angularMeasure N) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n => MeasureTheory.integral_nonneg (hFnn n)) hFs).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hGI : Integrable G (angularMeasure N) :=
    ⟨hGm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hGnn).mpr hfinite⟩
  have hneg : Integrable (fun theta : UnitSphere N => -G theta) (angularMeasure N) := hGI.neg
  simpa only [G, neg_neg] using hneg

private theorem angular_unit_distance_sq {N : ℕ} {e : Space N}
    (he : ‖e‖ = 1) (theta : UnitSphere N) (v : ℝ) :
    ‖e - v • theta.1‖ ^ 2 = (1 - v) ^ 2 + v * ‖e - theta.1‖ ^ 2 := by
  have ht : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have h := norm_sub_sq_real e (v • theta.1)
  rw [norm_smul, Real.norm_eq_abs, he, ht, mul_one, real_inner_smul_right] at h
  have hd := norm_sub_sq_real e theta.1
  rw [he, ht] at hd
  linear_combination h - v * hd + sq_abs v

private theorem angular_unit_distance_pos {N : ℕ} {e : Space N}
    (he : ‖e‖ = 1) (theta : UnitSphere N) (hx : |inner ℝ e theta.1| < 1)
    {v : ℝ} (hv : 0 < v) : 0 < ‖e - v • theta.1‖ := by
  have ht : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hd := norm_sub_sq_real e theta.1
  rw [he, ht] at hd
  have hinner : inner ℝ e theta.1 < 1 := (abs_lt.mp hx).2
  have hdpos : 0 < ‖e - theta.1‖ ^ 2 := by nlinarith only [hd, hinner]
  have hp := mul_pos hv hdpos
  have hf := angular_unit_distance_sq he theta v
  nlinarith only [hf, hp, sq_nonneg (1 - v), norm_nonneg (e - v • theta.1)]

theorem angularLogShell_diagonal_row_integrable {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    Integrable (fun theta : UnitSphere N => Real.log ‖e - theta.1‖)
      (angularMeasure N) := by
  have hgap := angular_sphere_log_sq_gap_integrable hN he
  have hm : Measurable (fun theta : UnitSphere N => Real.log ‖e - theta.1‖) := by
    fun_prop
  refine (hgap.abs.add (integrable_const (Real.log 2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [angular_sphere_inner_abs_lt_one_ae hN he] with theta hx
  have ht : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let u : ℝ := inner ℝ e theta.1
  have hu := abs_lt.mp hx
  have hg : 0 < 1 - u ^ 2 := by
    have hh := (sq_lt_sq₀ (abs_nonneg u) zero_le_one).mpr hx
    simp only [sq_abs, one_pow] at hh
    linarith only [hh]
  have hg1 : 1 - u ^ 2 ≤ 1 := by nlinarith only [sq_nonneg u]
  have hd : 0 < ‖e - theta.1‖ := by
    simpa only [one_smul] using angular_unit_distance_pos he theta hx (by norm_num : (0 : ℝ) < 1)
  have hnorm : ‖e - theta.1‖ ≤ 2 := by
    calc
      ‖e - theta.1‖ ≤ ‖e‖ + ‖theta.1‖ := norm_sub_le e theta.1
      _ = 2 := by rw [he, ht]; norm_num
  have hs := norm_sub_sq_real e theta.1
  rw [he, ht] at hs
  have hgs : 1 - u ^ 2 ≤ ‖e - theta.1‖ ^ 2 := by
    dsimp only [u]
    nlinarith only [hs, sq_nonneg (1 - inner ℝ e theta.1)]
  have hloglow : Real.log (1 - u ^ 2) ≤ 2 * Real.log ‖e - theta.1‖ := by
    have hl := Real.log_le_log hg hgs
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have hlognn : Real.log (1 - u ^ 2) ≤ 0 := Real.log_nonpos hg.le hg1
  have hlogup : Real.log ‖e - theta.1‖ ≤ Real.log 2 :=
    Real.log_le_log hd hnorm
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  change ‖Real.log ‖e - theta.1‖‖ ≤ |Real.log (1 - u ^ 2)| + Real.log 2
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hgapabs : |Real.log (1 - u ^ 2)| = -Real.log (1 - u ^ 2) :=
    abs_of_nonpos hlognn
  rw [hgapabs]
  constructor <;> linarith only [hloglow, hlogup, hlognn, htwo]


private theorem angular_log_row_local_norm_bound {N : ℕ} {e : Space N}
    (he : ‖e‖ = 1) (theta : UnitSphere N) (hx : |inner ℝ e theta.1| < 1)
    {v w : ℝ} (hv : 0 < v) (hw : w ∈ Ioo (v / 2) (3 * v / 2)) :
    ‖Real.log ‖e - w • theta.1‖‖ ≤ |Real.log ‖e - theta.1‖| +
      |Real.log (Real.sqrt (v / 2))| + |Real.log (1 + 3 * v / 2)| := by
  let a : ℝ := Real.sqrt (v / 2)
  let d : ℝ := ‖e - theta.1‖
  let D : ℝ := ‖e - w • theta.1‖
  have hv2 : 0 < v / 2 := by linarith only [hv]
  have ha : 0 < a := Real.sqrt_pos.2 hv2
  have hwpos : 0 < w := hv2.trans hw.1
  have hd : 0 < d := by
    simpa only [d, one_smul] using
      angular_unit_distance_pos he theta hx (by norm_num : (0 : ℝ) < 1)
  have hD : 0 < D := angular_unit_distance_pos he theta hx hwpos
  have hs : a ^ 2 * d ^ 2 ≤ D ^ 2 := by
    have ha2 : a ^ 2 = v / 2 := Real.sq_sqrt hv2.le
    have hformula : D ^ 2 = (1 - w) ^ 2 + w * d ^ 2 :=
      angular_unit_distance_sq he theta w
    calc
      a ^ 2 * d ^ 2 = (v / 2) * d ^ 2 := by rw [ha2]
      _ ≤ w * d ^ 2 := mul_le_mul_of_nonneg_right hw.1.le (sq_nonneg d)
      _ ≤ D ^ 2 := by nlinarith only [hformula, sq_nonneg (1 - w)]
  have hlower : a * d ≤ D := by
    apply (sq_le_sq₀ (mul_nonneg ha.le hd.le) hD.le).mp
    simpa only [mul_pow] using hs
  have hupper : D ≤ 1 + 3 * v / 2 := by
    have ht : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    have hnorm : D ≤ 1 + w := by
      have hb := norm_sub_le e (w • theta.1)
      simpa only [D, norm_smul, Real.norm_eq_abs, abs_of_pos hwpos, he, ht, mul_one] using hb
    linarith only [hnorm, hw.2]
  have hloglow : Real.log a + Real.log d ≤ Real.log D := by
    rw [← Real.log_mul ha.ne' hd.ne']
    exact Real.log_le_log (mul_pos ha hd) hlower
  have hlogup : Real.log D ≤ Real.log (1 + 3 * v / 2) :=
    Real.log_le_log hD hupper
  change ‖Real.log D‖ ≤ |Real.log d| + |Real.log a| + |Real.log (1 + 3 * v / 2)|
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith only [hloglow, neg_abs_le (Real.log a), neg_abs_le (Real.log d),
      abs_nonneg (Real.log (1 + 3 * v / 2))]
  · linarith only [hlogup, le_abs_self (Real.log (1 + 3 * v / 2)),
      abs_nonneg (Real.log a), abs_nonneg (Real.log d)]

theorem angularLogShell_unit_continuousAt {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun s : ℝ => angularLogShell N e 1 s) v := by
  let B : UnitSphere N → ℝ := fun theta => |Real.log ‖e - theta.1‖| +
    |Real.log (Real.sqrt (v / 2))| + |Real.log (1 + 3 * v / 2)|
  have hBI : Integrable B (angularMeasure N) := by
    exact ((angularLogShell_diagonal_row_integrable hN he).abs.fun_add
      (integrable_const |Real.log (Real.sqrt (v / 2))|)).fun_add
        (integrable_const |Real.log (1 + 3 * v / 2)|)
  have hm : ∀ᶠ w : ℝ in 𝓝 v,
      AEStronglyMeasurable (fun theta : UnitSphere N => Real.log ‖e - w • theta.1‖)
        (angularMeasure N) := by
    apply Eventually.of_forall
    intro w
    have hh : Measurable (fun theta : UnitSphere N => Real.log ‖e - w • theta.1‖) := by
      fun_prop
    exact hh.aestronglyMeasurable
  have hb : ∀ᶠ w : ℝ in 𝓝 v, ∀ᵐ theta : UnitSphere N ∂angularMeasure N,
      ‖Real.log ‖e - w • theta.1‖‖ ≤ B theta := by
    have hnb : Ioo (v / 2) (3 * v / 2) ∈ 𝓝 v :=
      Ioo_mem_nhds (by linarith only [hv]) (by linarith only [hv])
    filter_upwards [hnb] with w hw
    filter_upwards [angular_sphere_inner_abs_lt_one_ae hN he] with theta hx
    exact angular_log_row_local_norm_bound he theta hx hv hw
  have hc : ∀ᵐ theta : UnitSphere N ∂angularMeasure N,
      ContinuousAt (fun w : ℝ => Real.log ‖e - w • theta.1‖) v := by
    filter_upwards [angular_sphere_inner_abs_lt_one_ae hN he] with theta hx
    have hn : Continuous (fun w : ℝ => ‖e - w • theta.1‖) := by fun_prop
    exact hn.continuousAt.log (angular_unit_distance_pos he theta hx hv).ne'
  have hrow : ContinuousAt
      (fun w : ℝ => ∫ theta : UnitSphere N, Real.log ‖e - w • theta.1‖ ∂angularMeasure N) v :=
    MeasureTheory.continuousAt_of_dominated hm hb hBI hc
  have hresult : ContinuousAt (fun w : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ *
      (∫ theta : UnitSphere N, Real.log ‖e - w • theta.1‖ ∂angularMeasure N)) v :=
    hrow.const_mul (AlphaZero.sphereCoefficient N)⁻¹
  simpa only [angularLogShell, one_smul] using hresult

theorem angularLogShell_row_integrable_all {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun theta : UnitSphere N => Real.log ‖r • e - s • theta.1‖)
      (angularMeasure N) := by
  by_cases hrs : r = s
  · subst s
    have hsum : Integrable
        (fun theta : UnitSphere N => Real.log r + Real.log ‖e - theta.1‖)
        (angularMeasure N) :=
      (integrable_const (Real.log r)).add (angularLogShell_diagonal_row_integrable hN he)
    have hpoint : (fun theta : UnitSphere N => Real.log r + Real.log ‖e - theta.1‖)
        =ᵐ[angularMeasure N] fun theta : UnitSphere N => Real.log ‖r • e - r • theta.1‖ := by
      filter_upwards [angular_sphere_inner_abs_lt_one_ae hN he] with theta hx
      have hd : 0 < ‖e - theta.1‖ := by
        simpa only [one_smul] using
          angular_unit_distance_pos he theta hx (by norm_num : (0 : ℝ) < 1)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        Real.log_mul hr.ne' hd.ne']
    exact hsum.congr hpoint
  · exact angularLogShell_row_integrable he hr hs hrs

theorem angularLogShell_scale_all {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {r s c : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    angularLogShell N e (c * r) (c * s) = Real.log c + angularLogShell N e r s := by
  by_cases hrs : r = s
  · subst s
    have hI : Integrable (fun theta : UnitSphere N => Real.log ‖r • e - r • theta.1‖)
        (angularMeasure N) := angularLogShell_row_integrable_all hN he hr hr
    have hpoint :
        (fun theta : UnitSphere N => Real.log ‖(c * r) • e - (c * r) • theta.1‖)
        =ᵐ[angularMeasure N]
          fun theta : UnitSphere N => Real.log c + Real.log ‖r • e - r • theta.1‖ := by
      filter_upwards [angular_sphere_inner_abs_lt_one_ae hN he] with theta hx
      have hd : 0 < ‖e - theta.1‖ := by
        simpa only [one_smul] using
          angular_unit_distance_pos he theta hx (by norm_num : (0 : ℝ) < 1)
      have hnorm : 0 < ‖r • e - r • theta.1‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_pos hr hd
      have hfactor : (c * r) • e - (c * r) • theta.1 = c • (r • e - r • theta.1) := by
        rw [smul_sub, smul_smul, smul_smul]
      rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
        Real.log_mul hc.ne' hnorm.ne']
    unfold angularLogShell
    calc
      (AlphaZero.sphereCoefficient N)⁻¹ *
          (∫ theta : UnitSphere N, Real.log ‖(c * r) • e - (c * r) • theta.1‖
            ∂angularMeasure N) =
          (AlphaZero.sphereCoefficient N)⁻¹ *
            (∫ theta : UnitSphere N, Real.log c + Real.log ‖r • e - r • theta.1‖
              ∂angularMeasure N) :=
        congrArg (fun v : ℝ => (AlphaZero.sphereCoefficient N)⁻¹ * v)
          (integral_congr_ae hpoint)
      _ = Real.log c + (AlphaZero.sphereCoefficient N)⁻¹ *
          (∫ theta : UnitSphere N, Real.log ‖r • e - r • theta.1‖ ∂angularMeasure N) := by
        rw [integral_add (integrable_const _) hI, integral_const, smul_eq_mul,
          AlphaZero.angularMeasure_mass_allN (by omega : 1 ≤ N)]
        field_simp [(AlphaZero.sphereCoefficient_pos (by omega : 1 ≤ N)).ne'] <;> ring
  · exact angularLogShell_scale (by omega : 1 ≤ N) he hr hs hrs hc

theorem angularLogCost_continuous {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    Continuous (fun xy : ℝ × ℝ => angularLogCost N e xy.1 xy.2) := by
  have hvalue (xy : ℝ × ℝ) : angularLogCost N e xy.1 xy.2 =
      xy.1 + angularLogShell N e 1 (Real.exp (xy.2 - xy.1)) := by
    have hscale := angularLogShell_scale_all hN he (r := 1)
      (s := Real.exp (xy.2 - xy.1)) (c := Real.exp xy.1)
      (by norm_num : (0 : ℝ) < 1) (Real.exp_pos _) (Real.exp_pos _)
    have hsecond : Real.exp xy.1 * Real.exp (xy.2 - xy.1) = Real.exp xy.2 := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_one, hsecond, Real.log_exp] at hscale
    exact hscale
  have hfunctions : (fun xy : ℝ × ℝ => angularLogCost N e xy.1 xy.2) =
      fun xy : ℝ × ℝ => xy.1 + angularLogShell N e 1 (Real.exp (xy.2 - xy.1)) :=
    funext hvalue
  rw [hfunctions]
  apply continuous_iff_continuousAt.mpr
  intro xy
  have harg : ContinuousAt (fun zw : ℝ × ℝ => Real.exp (zw.2 - zw.1)) xy := by
    fun_prop
  have hcomp : ContinuousAt
      (fun zw : ℝ × ℝ => angularLogShell N e 1 (Real.exp (zw.2 - zw.1))) xy :=
    by
      have hunit : ContinuousAt (fun s : ℝ => angularLogShell N e 1 s)
          (Real.exp (xy.2 - xy.1)) :=
        angularLogShell_unit_continuousAt hN he (Real.exp_pos (xy.2 - xy.1))
      exact ContinuousAt.comp' (f := fun zw : ℝ × ℝ => Real.exp (zw.2 - zw.1))
        (x := xy) hunit harg
  exact continuous_fst.continuousAt.add hcomp

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual first and second derivatives of the separated angular log cost

F045 / TF028, original Section 5, equations (5.1) and (5.3).
The actual log series is differentiated on a genuine positive interval.
Its coefficient bound supplies summable geometric derivative majorants.
The literal second theorem differentiates deriv of the actual angular
cost. The actual correlation series supplies its value. The singular
diagonal, the dimension-two corner and classification are separate.
-/

noncomputable section
open Set Filter Polynomial
open scoped Topology

namespace TfcTf000.CriticalLog

private def curvatureSeriesL (h t : ℝ) : ℝ :=
  ∑' n : ℕ, curvatureCoefficient h (n + 1) *
    Real.exp (-2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)

private def curvatureSeriesS (h t : ℝ) : ℝ :=
  ∑' n : ℕ, curvatureCoefficient h (n + 1) *
    Real.exp (-2 * ((n : ℝ) + 1) * t)

private theorem curvature_exp_eq_pow (n : ℕ) (t : ℝ) :
    Real.exp (-2 * ((n : ℝ) + 1) * t) =
      (Real.exp (-2 * t)) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private theorem curvature_exp_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-2 * ((n : ℝ) + 1) * t)) := by
  have hr : ‖Real.exp (-2 * t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs := (summable_geometric_of_norm_lt_one hr).comp_injective
    (i := fun n : ℕ => n + 1)
    (fun a b hab => Nat.add_right_cancel hab)
  apply hs.congr
  intro n
  exact (curvature_exp_eq_pow n t).symm

private theorem curvature_exp_weighted_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * t)) := by
  have hr : ‖Real.exp (-2 * t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hbase : Summable (fun n : ℕ => (n : ℝ) * (Real.exp (-2 * t)) ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs := hbase.comp_injective (i := fun n : ℕ => n + 1)
    (fun a b hab => Nat.add_right_cancel hab)
  apply hs.congr
  intro n
  rw [curvature_exp_eq_pow]
  change ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * t) ^ (n + 1) =
    ((n : ℝ) + 1) * Real.exp (-2 * t) ^ (n + 1)
  rw [Nat.cast_add, Nat.cast_one]

private theorem curvature_exp_antitone (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    Real.exp (-2 * ((n : ℝ) + 1) * t) ≤
      Real.exp (-2 * ((n : ℝ) + 1) * s) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left hst
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem curvature_series_term_norm_bound {h : ℝ} (hh : 0 < h)
    (n : ℕ) (t : ℝ) :
    ‖curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * t)‖ ≤
        Real.exp (-2 * ((n : ℝ) + 1) * t) := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_right (curvatureCoefficient_norm_le_one hh (n + 1))
    (Real.exp_pos _).le).trans_eq (one_mul _)

private theorem curvature_seriesL_summable {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    Summable (fun n : ℕ => curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)) := by
  apply (curvature_exp_summable ht).of_norm_bounded
  intro n
  have hn : 1 ≤ (n : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  calc
    ‖curvatureCoefficient h (n + 1) *
        Real.exp (-2 * ((n : ℝ) + 1) * t)‖ / ((n : ℝ) + 1) ≤
        Real.exp (-2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (curvature_series_term_norm_bound hh n t) (by positivity)
    _ ≤ Real.exp (-2 * ((n : ℝ) + 1) * t) :=
      div_le_self (Real.exp_pos _).le hn

private theorem curvature_seriesS_summable {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    Summable (fun n : ℕ => curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * t)) :=
  (curvature_exp_summable ht).of_norm_bounded (fun n =>
    curvature_series_term_norm_bound hh n t)

private theorem curvature_exp_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-2 * ((n : ℝ) + 1) * s))
      (-2 * ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * t)) t := by
  have hd := (hasDerivAt_const_mul (x := t) (-2 * ((n : ℝ) + 1))).exp
  exact hd.congr_deriv (by ring)

private theorem curvatureSeriesL_hasDerivAt {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => curvatureSeriesL h s)
      (-2 * curvatureSeriesS h t) t := by
  let f : ℕ → ℝ → ℝ := fun n s => curvatureCoefficient h (n + 1) *
    Real.exp (-2 * ((n : ℝ) + 1) * s) / ((n : ℝ) + 1)
  let f' : ℕ → ℝ → ℝ := fun n s => -2 *
    (curvatureCoefficient h (n + 1) * Real.exp (-2 * ((n : ℝ) + 1) * s))
  let u : ℕ → ℝ := fun n => 2 * Real.exp (-2 * ((n : ℝ) + 1) * (t / 2))
  have hu : Summable u := (curvature_exp_summable (half_pos ht)).mul_left 2
  have hmem : t ∈ Ioo (t / 2) (2 * t) := by
    constructor <;> linarith
  have hf (n : ℕ) (y : ℝ) (_hy : y ∈ Ioo (t / 2) (2 * t)) :
      HasDerivAt (f n) (f' n y) y := by
    have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    have hd := ((curvature_exp_hasDerivAt n y).const_mul
      (curvatureCoefficient h (n + 1))).div_const ((n : ℝ) + 1)
    apply hd.congr_deriv
    dsimp only [f']
    field_simp [hn] <;> ring
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (t / 2) (2 * t)) :
      ‖f' n y‖ ≤ u n := by
    change ‖-2 * (curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * y))‖ ≤
        2 * Real.exp (-2 * ((n : ℝ) + 1) * (t / 2))
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (curvature_series_term_norm_bound hh n y)
      (by norm_num : 0 ≤ (2 : ℝ))).trans
        (mul_le_mul_of_nonneg_left (curvature_exp_antitone n hy.1.le)
          (by norm_num : 0 ≤ (2 : ℝ)))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hf hb hmem (curvature_seriesL_summable hh ht) hmem
  simpa only [curvatureSeriesL, curvatureSeriesS, f, f', tsum_mul_left] using hd

private theorem curvatureSeriesS_hasDerivAt {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => curvatureSeriesS h s)
      (curvatureCorrelation h t) t := by
  let f : ℕ → ℝ → ℝ := fun n s => curvatureCoefficient h (n + 1) *
    Real.exp (-2 * ((n : ℝ) + 1) * s)
  let f' : ℕ → ℝ → ℝ := fun n s =>
    -2 * ((n : ℝ) + 1) * curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * s)
  let u : ℕ → ℝ := fun n =>
    2 * (((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * (t / 2)))
  have hu : Summable u :=
    (curvature_exp_weighted_summable (half_pos ht)).mul_left 2
  have hmem : t ∈ Ioo (t / 2) (2 * t) := by
    constructor <;> linarith
  have hf (n : ℕ) (y : ℝ) (_hy : y ∈ Ioo (t / 2) (2 * t)) :
      HasDerivAt (f n) (f' n y) y := by
    have hd := (curvature_exp_hasDerivAt n y).const_mul
      (curvatureCoefficient h (n + 1))
    exact hd.congr_deriv (by dsimp only [f']; ring)
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (t / 2) (2 * t)) :
      ‖f' n y‖ ≤ u n := by
    change ‖-2 * ((n : ℝ) + 1) * curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * y)‖ ≤
        2 * (((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * (t / 2)))
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    have he : 0 ≤ Real.exp (-2 * ((n : ℝ) + 1) * y) := (Real.exp_pos _).le
    calc
      ‖-2 * ((n : ℝ) + 1) * curvatureCoefficient h (n + 1) *
          Real.exp (-2 * ((n : ℝ) + 1) * y)‖ =
          2 * ((n : ℝ) + 1) * ‖curvatureCoefficient h (n + 1)‖ *
            Real.exp (-2 * ((n : ℝ) + 1) * y) := by
        simp only [norm_mul, norm_neg,
          Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
          Real.norm_of_nonneg hn, Real.norm_of_nonneg he]
      _ ≤ 2 * ((n : ℝ) + 1) * 1 * Real.exp (-2 * ((n : ℝ) + 1) * y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (curvatureCoefficient_norm_le_one hh (n + 1))
            (by positivity)) he
      _ = 2 * (((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * y)) := by ring
      _ ≤ 2 * (((n : ℝ) + 1) *
          Real.exp (-2 * ((n : ℝ) + 1) * (t / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (curvature_exp_antitone n hy.1.le) hn)
          (by norm_num : 0 ≤ (2 : ℝ))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hf hb hmem (curvature_seriesS_summable hh ht) hmem
  change HasDerivAt (fun s : ℝ => curvatureSeriesS h s)
    (∑' n : ℕ, -2 * ((n : ℝ) + 1) * curvatureCoefficient h (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * t)) t at hd
  exact hd.congr_deriv (curvatureCorrelation_hasSum hh ht).tsum_eq

private theorem curvatureCoefficient_of_dimension (N n : ℕ) :
    curvatureCoefficient ((N : ℝ) / 2 - 1) n = angularLogCoefficient N n := by
  simp only [curvatureCoefficient, angularLogCoefficient, neg_sub, sub_add_cancel]

private theorem angularLogCost_eq_seriesL {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    angularLogCost N e t 0 =
      t - (1 / 2 : ℝ) * curvatureSeriesL ((N : ℝ) / 2 - 1) t := by
  have hv : 0 < Real.exp (-t) := Real.exp_pos _
  have hv1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hz : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have hfull := angularLogShell_unit_even_hasSum hN he hv hv1
  rw [hz] at hfull
  let F : ℕ → ℝ := fun n => angularLogCoefficient N n *
    (Real.exp (-2 * t)) ^ n / (n : ℝ)
  have hs : Summable F := hfull.summable
  have hf0 : F 0 = 0 := by
    simp only [F, Nat.cast_zero, div_zero]
  have htail : (∑' n : ℕ, F (n + 1)) =
      curvatureSeriesL ((N : ℝ) / 2 - 1) t := by
    unfold curvatureSeriesL
    apply tsum_congr
    intro n
    change angularLogCoefficient N (n + 1) *
      (Real.exp (-2 * t)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
        curvatureCoefficient ((N : ℝ) / 2 - 1) (n + 1) *
          Real.exp (-2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)
    rw [curvatureCoefficient_of_dimension, curvature_exp_eq_pow,
      Nat.cast_add, Nat.cast_one]
  have hsum : (∑' n : ℕ, F n) = curvatureSeriesL ((N : ℝ) / 2 - 1) t := by
    rw [hs.tsum_eq_zero_add, hf0, zero_add, htail]
  have hactual := angularLogCost_series hN he (x := t) (y := 0) ht
  simp only [add_zero, sub_zero] at hactual
  change angularLogCost N e t 0 =
    t / 2 - (-t / 2 + (1 / 2 : ℝ) * ∑' n : ℕ, F n) at hactual
  rw [hsum] at hactual
  calc
    angularLogCost N e t 0 =
        t / 2 - (-t / 2 + (1 / 2 : ℝ) * curvatureSeriesL ((N : ℝ) / 2 - 1) t) :=
      hactual
    _ = t - (1 / 2 : ℝ) * curvatureSeriesL ((N : ℝ) / 2 - 1) t := by ring

theorem angularLogCost_hasDerivAt {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => angularLogCost N e s 0)
      (1 + ∑' n : ℕ,
        curvatureCoefficient ((N : ℝ) / 2 - 1) (n + 1) *
          Real.exp (-2 * ((n : ℝ) + 1) * t)) t := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  have hdL := curvatureSeriesL_hasDerivAt hh ht
  have hd := (hasDerivAt_id' (x := t)).sub (hdL.const_mul (1 / 2 : ℝ))
  have hmain : HasDerivAt
      (fun s : ℝ => s - (1 / 2 : ℝ) * curvatureSeriesL ((N : ℝ) / 2 - 1) s)
      (1 + curvatureSeriesS ((N : ℝ) / 2 - 1) t) t :=
    hd.congr_deriv (by ring)
  exact hmain.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact angularLogCost_eq_seriesL (by omega : 1 ≤ N) he hs)

theorem angularLogCost_secondDerivAt {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => deriv (fun r : ℝ => angularLogCost N e r 0) s)
      (curvatureCorrelation ((N : ℝ) / 2 - 1) t) t := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  have hd := (curvatureSeriesS_hasDerivAt hh ht).const_add (1 : ℝ)
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (angularLogCost_hasDerivAt hN he hs).deriv)

end TfcTf000.CriticalLog
end
end


section

/-!
F045 / TF028, original Section 5. The actual spherical log cost has the
continuous correlation primitive as derivative in dimensions at least three.
Dimension two retains its genuine max corner. The resulting tangent planes
pay joint convexity and coordinate monotonicity. No profile classification,
dimension-one transport, or whole-ground limit is asserted here.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace TfcTf000.CriticalLog

def angularCurvatureSlope (h t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + ∫ s : ℝ in (0 : ℝ)..t, curvatureCorrelation h s

private theorem angular_curvature_slope_continuous {h : ℝ} (hh : 0 < h) :
    Continuous (angularCurvatureSlope h) := by
  have hg : Integrable (curvatureCorrelation h) volume := (curvatureCorrelation_mass hh).1
  have hp : Continuous (fun t : ℝ => ∫ s : ℝ in (0 : ℝ)..t, curvatureCorrelation h s) :=
    hg.continuous_primitive 0
  exact continuous_const.add hp

private theorem angular_curvature_slope_sub {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    angularCurvatureSlope h b - angularCurvatureSlope h a =
      ∫ s : ℝ in a..b, curvatureCorrelation h s := by
  have hg : Integrable (curvatureCorrelation h) volume := (curvatureCorrelation_mass hh).1
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (a := 0) (b := a))
    (hg.intervalIntegrable (a := a) (b := b))
  unfold angularCurvatureSlope
  linear_combination -hsum

private theorem angular_curvature_slope_reflect {h : ℝ} (hh : 0 < h) (t : ℝ) :
    angularCurvatureSlope h (-t) = 1 - angularCurvatureSlope h t := by
  have heven : ∀ s : ℝ, curvatureCorrelation h (-s) = curvatureCorrelation h s :=
    (curvatureCorrelation_mass hh).2.1
  have hpoint : (fun s : ℝ => curvatureCorrelation h (-s)) = curvatureCorrelation h :=
    funext heven
  have hneg := intervalIntegral.integral_comp_neg (f := curvatureCorrelation h)
    (a := (0 : ℝ)) (b := t)
  rw [hpoint, neg_zero] at hneg
  have hsym := intervalIntegral.integral_symm (f := curvatureCorrelation h) (μ := volume) 0 (-t)
  unfold angularCurvatureSlope
  linarith only [hneg, hsym]

private theorem angular_curvature_slope_monotone {h : ℝ} (hh : 0 < h) :
    Monotone (angularCurvatureSlope h) := by
  intro a b hab
  have hnn : ∀ s : ℝ, 0 ≤ curvatureCorrelation h s := (curvatureCorrelation_mass hh).2.2.1
  have hi : 0 ≤ ∫ s : ℝ in a..b, curvatureCorrelation h s :=
    intervalIntegral.integral_nonneg_of_forall hab hnn
  have hsub := angular_curvature_slope_sub hh a b
  linarith only [hi, hsub]

private theorem angular_curvature_slope_bounds {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 ≤ angularCurvatureSlope h t ∧ angularCurvatureSlope h t ≤ 1 := by
  have hdata := curvatureCorrelation_mass hh
  have hg : Integrable (curvatureCorrelation h) volume := hdata.1
  have hnn : ∀ s : ℝ, 0 ≤ curvatureCorrelation h s := hdata.2.2.1
  have hhalf : (∫ s : ℝ in Ioi (0 : ℝ), curvatureCorrelation h s) = 1 / 2 :=
    hdata.2.2.2.2
  have hpositive (s : ℝ) (hs : 0 ≤ s) :
      0 ≤ angularCurvatureSlope h s ∧ angularCurvatureSlope h s ≤ 1 := by
    have hi : 0 ≤ ∫ r : ℝ in (0 : ℝ)..s, curvatureCorrelation h r :=
      intervalIntegral.integral_nonneg_of_forall hs hnn
    have htail : 0 ≤ ∫ r : ℝ in Ioi s, curvatureCorrelation h r :=
      integral_nonneg hnn
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
      (hg.integrableOn (s := Ioi (0 : ℝ))) hs
    rw [hhalf] at hsplit
    unfold angularCurvatureSlope
    constructor <;> linarith only [hi, htail, hsplit]
  by_cases ht : 0 ≤ t
  · exact hpositive t ht
  · have hn := hpositive (-t) (by linarith)
    have hr := angular_curvature_slope_reflect hh t
    constructor <;> linarith only [hn.1, hn.2, hr]

private theorem angular_log_translate_all {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (x y : ℝ) :
    angularLogCost N e x y = y + angularLogCost N e (x - y) 0 := by
  have hscale := angularLogShell_scale_all hN he (r := Real.exp (x - y))
    (s := 1) (c := Real.exp y) (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1)
    (Real.exp_pos _)
  have hfirst : Real.exp y * Real.exp (x - y) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfirst, mul_one, Real.log_exp] at hscale
  simpa only [angularLogCost, Real.exp_zero] using hscale

private theorem angular_log_neg_identity {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (t : ℝ) :
    angularLogCost N e t 0 = t + angularLogCost N e (-t) 0 := by
  rw [angularLogCost_symm he t 0, angular_log_translate_all hN he 0 t, zero_sub]

private theorem angular_log_line_continuous {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (y : ℝ) :
    Continuous (fun x : ℝ => angularLogCost N e x y) := by
  let F : ℝ × ℝ → ℝ := fun xy => angularLogCost N e xy.1 xy.2
  let a : ℝ → ℝ × ℝ := fun x => (x, y)
  have hF : Continuous F := angularLogCost_continuous (N := N) (e := e) hN he
  have ha : Continuous a := continuous_id.prodMk continuous_const
  have hcomp : Continuous (F ∘ a) := hF.comp ha
  exact hcomp

private theorem angular_positive_deriv_limit {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    Tendsto (deriv (fun t : ℝ => angularLogCost N e t 0)) atTop (𝓝 (1 : ℝ)) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  let F : ℝ → ℕ → ℝ := fun t n =>
    curvatureCoefficient ((N : ℝ) / 2 - 1) (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * t)
  let B : ℕ → ℝ := fun n => Real.exp (-2 * ((n : ℝ) + 1))
  have hratio : ‖Real.exp (-2)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hB : Summable B := by
    have hs := (summable_geometric_of_norm_lt_one hratio).comp_injective
      (i := fun n : ℕ => n + 1) (fun a b hab => Nat.add_right_cancel hab)
    apply hs.congr
    intro n
    change Real.exp (-2) ^ (n + 1) = Real.exp (-2 * ((n : ℝ) + 1))
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hterm (n : ℕ) : Tendsto (fun t : ℝ => F t n) atTop (𝓝 (0 : ℝ)) := by
    have hc : -2 * ((n : ℝ) + 1) < 0 := by
      linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * ((n : ℝ) + 1) * t))
        atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop_of_neg hc)
    simpa only [F, mul_zero] using
      hexp.const_mul (curvatureCoefficient ((N : ℝ) / 2 - 1) (n + 1))
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, ‖F t n‖ ≤ B n := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    intro n
    have hc := curvatureCoefficient_norm_le_one hh (n + 1)
    change ‖curvatureCoefficient ((N : ℝ) / 2 - 1) (n + 1) *
      Real.exp (-2 * ((n : ℝ) + 1) * t)‖ ≤ Real.exp (-2 * ((n : ℝ) + 1))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ 1 * Real.exp (-2 * ((n : ℝ) + 1) * t) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * ((n : ℝ) + 1)) := by
        rw [one_mul]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left ht
          (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))
        nlinarith only [hm]
  have hsum : Tendsto (fun t : ℝ => ∑' n : ℕ, F t n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence hB hterm hbound)
  have hresult : Tendsto (fun t : ℝ => 1 + ∑' n : ℕ, F t n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using hsum.const_add 1
  have heq : deriv (fun t : ℝ => angularLogCost N e t 0) =ᶠ[atTop]
      (fun t : ℝ => 1 + ∑' n : ℕ, F t n) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (angularLogCost_hasDerivAt hN he (by linarith : 0 < t)).deriv
  exact (tendsto_congr' heq).mpr hresult

private theorem angular_positive_deriv_primitive {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ => angularLogCost N e s 0) t =
      angularCurvatureSlope ((N : ℝ) / 2 - 1) t := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  have hg : Integrable (curvatureCorrelation ((N : ℝ) / 2 - 1)) volume :=
    (curvatureCorrelation_mass hh).1
  have htail : (∫ s : ℝ in Ioi t, curvatureCorrelation ((N : ℝ) / 2 - 1) s) =
      1 - deriv (fun s : ℝ => angularLogCost N e s 0) t :=
    integral_Ioi_of_hasDerivAt_of_tendsto
      (angularLogCost_secondDerivAt hN he ht).continuousAt.continuousWithinAt
      (fun s hs => angularLogCost_secondDerivAt hN he (ht.trans hs))
      hg.integrableOn (angular_positive_deriv_limit hN he)
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
    (hg.integrableOn (s := Ioi (0 : ℝ))) ht.le
  have hhalf := (curvatureCorrelation_mass hh).2.2.2.2
  rw [hhalf, htail] at hsplit
  unfold angularCurvatureSlope
  linarith only [hsplit]

private theorem angular_hasDerivAt_off_zero {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => angularLogCost N e s 0)
      (angularCurvatureSlope ((N : ℝ) / 2 - 1) t) t := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  have hpositive (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r : ℝ => angularLogCost N e r 0)
        (angularCurvatureSlope ((N : ℝ) / 2 - 1) s) s := by
    have hraw := angularLogCost_hasDerivAt hN he hs
    exact hraw.congr_deriv (hraw.deriv.symm.trans (angular_positive_deriv_primitive hN he hs))
  rcases lt_or_gt_of_ne ht with htneg | htpos
  · have hcomp := (hpositive (-t) (neg_pos.mpr htneg)).comp t ((hasDerivAt_id t).neg)
    have hadd : HasDerivAt (fun s : ℝ => s + angularLogCost N e (-s) 0)
        (1 - angularCurvatureSlope ((N : ℝ) / 2 - 1) (-t)) t := by
      have hraw := (hasDerivAt_id t).add hcomp
      change HasFDerivAt (fun s : ℝ => s + angularLogCost N e (-s) 0)
        (ContinuousLinearMap.toSpanSingleton ℝ
          (1 - angularCurvatureSlope ((N : ℝ) / 2 - 1) (-t))) t
      apply HasFDerivAt.of_isLittleOTVS
      simpa only [Function.comp_def, Pi.add_apply, id_eq, mul_neg_one,
        sub_eq_add_neg, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        using hraw.hasFDerivAt.isLittleOTVS
    have hpoint : (fun s : ℝ => angularLogCost N e s 0) =ᶠ[𝓝 t]
        (fun s : ℝ => s + angularLogCost N e (-s) 0) :=
      Eventually.of_forall (angular_log_neg_identity (by omega : 2 ≤ N) he)
    have h := hadd.congr_of_eventuallyEq hpoint
    rw [angular_curvature_slope_reflect hh t] at h
    simpa only [sub_sub_cancel] using h
  · exact hpositive t htpos

theorem angularLogCost_hasDerivAt_all {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => angularLogCost N e s 0)
      (angularCurvatureSlope ((N : ℝ) / 2 - 1) t) t := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  let f : ℝ → ℝ := fun s => angularLogCost N e s 0
  let g : ℝ → ℝ := angularCurvatureSlope ((N : ℝ) / 2 - 1)
  have hf : Continuous f :=
    angular_log_line_continuous (N := N) (e := e) (by omega : 2 ≤ N) he 0
  have hg : Continuous g := angular_curvature_slope_continuous hh
  have hf0 : ContinuousAt f (0 : ℝ) := hf.continuousAt
  have hg0 : ContinuousAt g (0 : ℝ) := hg.continuousAt
  exact hasDerivAt_of_hasDerivAt_of_ne' (E := ℝ) (f := f) (g := g) (x := (0 : ℝ))
    (fun s hs => angular_hasDerivAt_off_zero hN he hs) hf0 hg0 t

theorem angularLogCost_contDiff_one {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    ContDiff ℝ 1 (fun s : ℝ => angularLogCost N e s 0) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  have hderiv : deriv (fun s : ℝ => angularLogCost N e s 0) =
      angularCurvatureSlope ((N : ℝ) / 2 - 1) :=
    funext (fun t => (angularLogCost_hasDerivAt_all hN he t).deriv)
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (angularLogCost_hasDerivAt_all hN he t).differentiableAt, ?_⟩
  rw [hderiv]
  exact angular_curvature_slope_continuous hh

theorem angularLogCost_deriv_interval {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (a b : ℝ) :
    deriv (fun s : ℝ => angularLogCost N e s 0) b -
    deriv (fun s : ℝ => angularLogCost N e s 0) a =
      ∫ s : ℝ in a..b, curvatureCorrelation ((N : ℝ) / 2 - 1) s := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  rw [(angularLogCost_hasDerivAt_all hN he b).deriv,
    (angularLogCost_hasDerivAt_all hN he a).deriv]
  exact angular_curvature_slope_sub hh a b

theorem angularLogCost_deriv_bounds_mono {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    (∀ t : ℝ, 0 ≤ deriv (fun s : ℝ => angularLogCost N e s 0) t ∧
      deriv (fun s : ℝ => angularLogCost N e s 0) t ≤ 1) ∧
    Monotone (deriv (fun s : ℝ => angularLogCost N e s 0)) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : 0 < (N : ℝ) / 2 - 1 := by linarith
  have hderiv : deriv (fun s : ℝ => angularLogCost N e s 0) =
      angularCurvatureSlope ((N : ℝ) / 2 - 1) :=
    funext (fun t => (angularLogCost_hasDerivAt_all hN he t).deriv)
  rw [hderiv]
  exact ⟨angular_curvature_slope_bounds hh, angular_curvature_slope_monotone hh⟩

private theorem angular_scalar_tangent {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (a b : ℝ) :
    angularLogCost N e a 0 +
      deriv (fun s : ℝ => angularLogCost N e s 0) a * (b - a) ≤
        angularLogCost N e b 0 := by
  have hf : Differentiable ℝ (fun s : ℝ => angularLogCost N e s 0) :=
    fun s => (angularLogCost_hasDerivAt_all hN he s).differentiableAt
  have hc : ConvexOn ℝ univ (fun s : ℝ => angularLogCost N e s 0) :=
    Monotone.convexOn_univ_of_deriv hf (angularLogCost_deriv_bounds_mono hN he).2
  rcases lt_trichotomy a b with hab | heq | hba
  · have hs := hc.deriv_le_slope (mem_univ a) (mem_univ b) hab (hf a)
    rw [slope_def_field] at hs
    have h := (le_div_iff₀ (sub_pos.mpr hab)).mp hs
    linarith only [h]
  · subst b
    simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.slope_le_deriv (mem_univ b) (mem_univ a) hba (hf a)
    rw [slope_def_field] at hs
    have h := (div_le_iff₀ (sub_pos.mpr hba)).mp hs
    nlinarith only [h]

theorem angularLogCost_tangent {N : ℕ} (hN : 3 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (a₁ a₂ b₁ b₂ : ℝ) :
    angularLogCost N e a₁ a₂ +
    deriv (fun s : ℝ => angularLogCost N e s 0) (a₁ - a₂) * (b₁ - a₁) +
    (1 - deriv (fun s : ℝ => angularLogCost N e s 0) (a₁ - a₂)) * (b₂ - a₂) ≤
      angularLogCost N e b₁ b₂ := by
  have h := angular_scalar_tangent hN he (a₁ - a₂) (b₁ - b₂)
  rw [angular_log_translate_all (by omega : 2 ≤ N) he a₁ a₂,
    angular_log_translate_all (by omega : 2 ≤ N) he b₁ b₂]
  nlinarith only [h]

private theorem angular_two_off_diagonal {e : Space 2} (he : ‖e‖ = 1)
    {x y : ℝ} (hxy : x ≠ y) : angularLogCost 2 e x y = max x y := by
  change angularLogShell 2 e (Real.exp x) (Real.exp y) = max x y
  rw [angularLogShell_two_dimensions he (Real.exp_pos _) (Real.exp_pos _)
    (fun h => hxy (Real.exp_injective h))]
  by_cases hle : x ≤ y
  · rw [max_eq_right (Real.exp_le_exp.mpr hle), Real.log_exp, max_eq_right hle]
  · rw [max_eq_left (Real.exp_le_exp.mpr (le_of_not_ge hle)), Real.log_exp,
      max_eq_left (le_of_not_ge hle)]

theorem angularLogCost_two_dimensions_all {e : Space 2} (he : ‖e‖ = 1)
    (x y : ℝ) : angularLogCost 2 e x y = max x y := by
  by_cases hxy : x = y
  · subst x
    have hc : Continuous (fun s : ℝ => angularLogCost 2 e s y) :=
      angular_log_line_continuous (N := 2) (e := e) (by norm_num : 2 ≤ (2 : ℕ)) he y
    have hm : Continuous (fun s : ℝ => max s y) := continuous_id.max continuous_const
    have hEq : (fun s : ℝ => angularLogCost 2 e s y) =ᶠ[𝓝[≠] y]
        (fun s : ℝ => max s y) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact angular_two_off_diagonal he hs
    have hcost : Tendsto (fun s : ℝ => angularLogCost 2 e s y)
        (𝓝[≠] y) (𝓝 (angularLogCost 2 e y y)) :=
      hc.continuousAt.mono_left nhdsWithin_le_nhds
    have hmax : Tendsto (fun s : ℝ => max s y) (𝓝[≠] y) (𝓝 (max y y)) :=
      hm.continuousAt.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hcost (hmax.congr' hEq.symm)
  · exact angular_two_off_diagonal he hxy

theorem angularLogCost_two_dimensions_tangent {e : Space 2} (he : ‖e‖ = 1)
    (a₁ a₂ b₁ b₂ : ℝ) :
    angularLogCost 2 e a₁ a₂ +
    (if a₂ < a₁ then (1 : ℝ) else 0) * (b₁ - a₁) +
    (if a₂ < a₁ then (0 : ℝ) else 1) * (b₂ - a₂) ≤
      angularLogCost 2 e b₁ b₂ := by
  rw [angularLogCost_two_dimensions_all he, angularLogCost_two_dimensions_all he]
  by_cases hlt : a₂ < a₁
  · rw [if_pos hlt, if_pos hlt, max_eq_left hlt.le]
    simp only [one_mul, zero_mul, add_zero]
    linarith only [le_max_left b₁ b₂]
  · rw [if_neg hlt, if_neg hlt, max_eq_right (le_of_not_gt hlt)]
    simp only [zero_mul, one_mul, add_zero]
    linarith only [le_max_right b₁ b₂]

private theorem angular_supporting_weight {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (a₁ a₂ : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ ∀ b₁ b₂ : ℝ,
      angularLogCost N e a₁ a₂ + d * (b₁ - a₁) +
        (1 - d) * (b₂ - a₂) ≤ angularLogCost N e b₁ b₂ := by
  by_cases htwo : N = 2
  · subst N
    refine ⟨if a₂ < a₁ then 1 else 0, ?_, ?_, ?_⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · intro b₁ b₂
      have h := angularLogCost_two_dimensions_tangent he a₁ a₂ b₁ b₂
      split_ifs at h ⊢ <;> simpa only [sub_zero, sub_self] using h
  · have hthree : 3 ≤ N := by omega
    have hd := (angularLogCost_deriv_bounds_mono hthree he).1 (a₁ - a₂)
    exact ⟨deriv (fun s : ℝ => angularLogCost N e s 0) (a₁ - a₂), hd.1, hd.2,
      angularLogCost_tangent hthree he a₁ a₂⟩

theorem angularLogCost_convex_mono {N : ℕ} (hN : 2 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ))
      (fun xy : ℝ × ℝ => angularLogCost N e xy.1 xy.2) ∧
    (∀ a b : ℝ × ℝ, a.1 ≤ b.1 → a.2 ≤ b.2 →
      angularLogCost N e a.1 a.2 ≤ angularLogCost N e b.1 b.2) := by
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro a _ha b _hb x y hx hy hxy
    let c₁ : ℝ := x * a.1 + y * b.1
    let c₂ : ℝ := x * a.2 + y * b.2
    obtain ⟨d, _hd0, _hd1, htangent⟩ := angular_supporting_weight hN he c₁ c₂
    have ha := htangent a.1 a.2
    have hb := htangent b.1 b.2
    change angularLogCost N e c₁ c₂ ≤
      x * angularLogCost N e a.1 a.2 + y * angularLogCost N e b.1 b.2
    have hzero : (x + y) * (angularLogCost N e c₁ c₂ - d * c₁ - (1 - d) * c₂) =
        angularLogCost N e c₁ c₂ - d * c₁ - (1 - d) * c₂ := by
      rw [hxy, one_mul]
    calc
      angularLogCost N e c₁ c₂ =
          x * (angularLogCost N e c₁ c₂ + d * (a.1 - c₁) + (1 - d) * (a.2 - c₂)) +
          y * (angularLogCost N e c₁ c₂ + d * (b.1 - c₁) + (1 - d) * (b.2 - c₂)) := by
        dsimp only [c₁, c₂] at hzero ⊢
        nlinarith only [hzero]
      _ ≤ x * angularLogCost N e a.1 a.2 + y * angularLogCost N e b.1 b.2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left ha hx) (mul_le_mul_of_nonneg_left hb hy)
  · intro a b hab1 hab2
    obtain ⟨d, hd0, hd1, htangent⟩ := angular_supporting_weight hN he a.1 a.2
    have h := htangent b.1 b.2
    have hfirst : 0 ≤ d * (b.1 - a.1) := mul_nonneg hd0 (sub_nonneg.mpr hab1)
    have hsecond : 0 ≤ (1 - d) * (b.2 - a.2) :=
      mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hab2)
    linarith only [h, hfirst, hsecond]

end TfcTf000.CriticalLog
end
end
