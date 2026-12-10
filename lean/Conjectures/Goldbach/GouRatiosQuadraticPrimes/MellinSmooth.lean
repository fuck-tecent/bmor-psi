import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.BasicComplex
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianArith
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianConv
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.AngularWindow
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.FourierMellin
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.Detector
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.LogDerivBound
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.DifferentiatedRatios
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.SingularSeries

/-!
# Mellin inversion, contour shifting, and smooth quadratic-prime asymptotic

Combines `Detector`, `LogDerivBound`, `DifferentiatedRatios`, and `SingularSeries` to prove:
1. `P_X_eq_vertical_integral_two`: Mellin inversion of `P_X` on `Re z = 2`.
2. `P_X_eq_vertical_integral_shift`: Contour shift of `P_X` from `Re z = 2` to `Re z = 2η`.
3. `main_integral_eq_smooth_main_term`: Contour shift of the main integral from `Re z = 2η`
   back to `Re z = 2`, Dirichlet series expansion of `DFun`, Mellin convolution, and isolation
   of the `b = 1` term.
4. `quadratic_smooth`: Smooth quadratic-prime asymptotic for `smoothBump a b (X ^ (-ω))`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped FourierTransform SchwartzMap BigOperators

namespace GouQuadPrimes

noncomputable section

/-! ### Elementary `cpow` and Mellin inversion helpers -/

private lemma sqrt_div_cpow_eq {N X : ℝ} (hN : 0 < N) (hX : 0 < X) (s : ℂ) :
    ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N / X : ℝ) : ℂ) ^ (-s) =
      (X : ℂ) ^ s * (N : ℂ) ^ (-((1 + s) / 2)) := by
  have hr_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hy_pos : 0 < Real.sqrt N / X := div_pos hr_pos hX
  have hr_ne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hy_ne : ((Real.sqrt N / X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hr_exp : ((Real.sqrt N : ℝ) : ℂ)⁻¹ = Complex.exp (-(1 / 2 : ℂ) * (Real.log N : ℂ)) := by
    have h1 : Real.sqrt N = Real.exp ((1 / 2 : ℝ) * Real.log N) := by
      rw [← Real.exp_log hr_pos, Real.log_sqrt hN.le]; ring_nf
    have h2 : ((Real.sqrt N : ℝ) : ℂ) = Complex.exp ((1 / 2 : ℂ) * (Real.log N : ℂ)) := by
      rw [h1, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h2, ← Complex.exp_neg]; congr 1; ring
  rw [hr_exp, Complex.cpow_def_of_ne_zero hy_ne, Complex.cpow_def_of_ne_zero hX_ne,
    Complex.cpow_def_of_ne_zero hN_ne, ← Complex.ofReal_log hy_pos.le,
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hN.le,
    Real.log_div hr_pos.ne' hX.ne', Real.log_sqrt hN.le,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma xiCharZ_nat_eq_xiChar (k : ℕ) (z : GaussianInt) :
    xiCharZ (k : ℤ) z = xiChar k z := by
  unfold xiCharZ xiChar
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have h1 : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [h1, zpow_natCast]

private lemma norm_xiCharZ_of_Q1 (k : ℤ) (z : Q1) : ‖xiCharZ k z.1‖ = 1 := by
  rw [xiCharZ_eq_cexp_angleQ1, Complex.norm_exp]
  simp

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]
  linarith

/-- Mellin inversion for `radialWeight a b v` at any vertical line `σ`. -/
lemma mellinInv_radialWeight_eq {a b v : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : 0 < v) (hv2 : v ≤ 1 / 2) (hgap : 4 * v ≤ b - a) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I) =
      radialWeight a b v y := by
  have hmc : MellinConvergent (radialWeight a b v) (σ : ℂ) := by
    rw [MellinConvergent]
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • radialWeight a b v t)
        (Set.Icc a b) := by
      have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1)) (Set.Icc a b) := fun t ht =>
        (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [lt_of_lt_of_le ha ht.1]))).continuousWithinAt
      exact hc1.smul (radialWeight_contDiff a b v).continuous.continuousOn
    have hint_Ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • radialWeight a b v t)
        (Set.Ioc a b) volume := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hind : Integrable (Set.indicator (Set.Ioc a b)
        (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • radialWeight a b v t)) volume :=
      hint_Ioc.integrable_indicator measurableSet_Ioc
    refine (hind.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun (fun t _ => ?_) measurableSet_Ioi
    by_cases ht : t ∈ Set.Ioo a b
    · simp [Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨ht.1, ht.2.le⟩)]
    · by_cases ht2 : t ∈ Set.Ioc a b
      · simp [Set.indicator_of_mem ht2, radialWeight_eq_zero_of_not_mem hv ht]
      · simp [Set.indicator_of_notMem ht2, radialWeight_eq_zero_of_not_mem hv ht]
  have hvi : Complex.VerticalIntegrable (mellin (radialWeight a b v)) σ := by
    obtain ⟨_, _, hint_all⟩ := integral_norm_mellin_radialWeight_le ha hab σ σ
    have hint_n := (hint_all v hv hv2 hgap σ le_rfl le_rfl).1
    have hdiff := mellin_differentiable_of_compact_pos ha hab (radialWeight_contDiff a b v).continuous
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    have hcont : Continuous (fun t : ℝ => mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact hint_n.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => le_rfl)
  have hinv := mellinInv_mellin_eq σ (radialWeight a b v) hy hmc hvi
    (radialWeight_contDiff a b v).continuous.continuousAt
  simpa [mellinInv, Complex.real_smul, smul_eq_mul] using hinv

/-! ### Mellin representation and contour shift for `P_X` -/

set_option maxHeartbeats 400000 in
/-- Mellin inversion identity for `P_X` along `Re z = 2`. -/
lemma P_X_eq_vertical_integral_two {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {a b v X : ℝ} (ha : 0 < a) (hab : a < b) (hv : 0 < v) (hv2 : v ≤ 1 / 2)
    (hgap : 4 * v ≤ b - a) (hX : 0 < X) :
    P_X a b v X k =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(deriv (L k) ((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2) /
          L k ((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
          (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  obtain ⟨_, _, hint_all⟩ := integral_norm_mellin_radialWeight_le ha hab 2 2
  have hmell_norm_int : Integrable (fun t : ℝ =>
      ‖mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simpa using (hint_all v hv hv2 hgap 2 le_rfl le_rfl).1
  have hdiff_m := mellin_differentiable_of_compact_pos ha hab (radialWeight_contDiff a b v).continuous
    (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
  have hcont_m : Continuous (fun t : ℝ => mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hdiff_m.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  let F : Q1 → ℝ → ℂ := fun z t =>
    (lambdaQ1 z : ℂ) * xiChar k z.1 *
      ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
      (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
      mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I)
  have hF_norm : ∀ z : Q1, ∀ t : ℝ,
      ‖F z t‖ = lambdaQ1 z * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * X ^ (2 : ℝ) *
        ‖mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro z t
    have hNz_pos : (0 : ℝ) < ((z.1.norm.natAbs : ℕ) : ℝ) := by
      exact_mod_cast isQ1_natAbs_norm_pos z.2
    have hre1 : (-((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2)).re = -(3 / 2 : ℝ) := by
      simp [Complex.neg_re, Complex.add_re]; norm_num
    have hre2 : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (lambdaQ1_nonneg z), norm_xiChar (isQ1_ne_zero z.2), mul_one,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNz_pos, hre1,
      Complex.norm_cpow_eq_rpow_re_of_pos hX, hre2]
  have hF_int : ∀ z : Q1, Integrable (F z) := by
    intro z
    have hcont_z : Continuous (F z) := by
      have hNz_ne : ((z.1.norm.natAbs : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (isQ1_natAbs_norm_pos z.2).ne'
      have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
      have hc1 : Continuous (fun t : ℝ =>
          ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2))) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hNz_ne)
      have hc2 : Continuous (fun t : ℝ => (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hX_ne)
      exact ((((continuous_const.mul hc1).mul hc2)).mul hcont_m)
    refine (hmell_norm_int.const_mul
        (lambdaQ1 z * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * X ^ (2 : ℝ))).mono'
      hcont_z.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by rw [hF_norm z t])
  have hsum_coeff : Summable (fun z : Q1 =>
      lambdaQ1 z * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun z => mul_nonneg (lambdaQ1_nonneg z) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun z => ?_) ((summable_Q1_rpow_neg (σ := 5 / 4) (by norm_num)).mul_left 4)
    have hNz_pos : (0 : ℝ) < ((z.1.norm.natAbs : ℕ) : ℝ) := by
      exact_mod_cast isQ1_natAbs_norm_pos z.2
    have hlog := (lambdaQ1_le_log z).trans (log_le_rpow_div hNz_pos (by norm_num : (0 : ℝ) < 1 / 4))
    rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num] at hlog
    calc
      lambdaQ1 z * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (4 * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
            ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hNz_pos.le _)
      _ = 4 * (((z.1.norm.natAbs : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
            ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ = 4 * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_add hNz_pos]; congr 2; norm_num
  have hsum_int : Summable (fun z : Q1 => ∫ t : ℝ, ‖F z t‖) := by
    have heq : (fun z : Q1 => ∫ t : ℝ, ‖F z t‖) = fun z =>
        (lambdaQ1 z * ((z.1.norm.natAbs : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
          (X ^ (2 : ℝ) * ∫ t : ℝ, ‖mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I)‖) := by
      ext z
      simp_rw [hF_norm z, integral_const_mul]
      ring
    rw [heq]
    exact hsum_coeff.mul_right _
  haveI : Countable Q1 := Function.Injective.countable
    (f := fun z : Q1 => (z.1.re, z.1.im)) (fun a b h => Subtype.ext (by
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h))
  have hswap := MeasureTheory.integral_tsum (μ := volume) (fun z => (hF_int z).1) (by
    have hne : ∑' z : Q1, ∫⁻ t : ℝ, ‖F z t‖ₑ =
        ENNReal.ofReal (∑' z : Q1, ∫ t : ℝ, ‖F z t‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun z => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      refine tsum_congr fun z => ?_
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int z)]
    rw [hne]
    exact ENNReal.ofReal_lt_top.ne)
  have hterm_eq : ∀ z : Q1,
      ((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
        xiCharZ (k : ℤ) z.1 * radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F z t := by
    intro z
    have hNz_pos : (0 : ℝ) < ((z.1.norm.natAbs : ℕ) : ℝ) := by
      exact_mod_cast isQ1_natAbs_norm_pos z.2
    have hy_pos : 0 < Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X :=
      div_pos (Real.sqrt_pos.mpr hNz_pos) hX
    rw [← mellinInv_radialWeight_eq ha hab hv hv2 hgap 2 hy_pos, xiCharZ_nat_eq_xiChar]
    rw [← mul_assoc, mul_comm _ ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
    refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
      (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    have hcp := sqrt_div_cpow_eq hNz_pos hX ((2 : ℂ) + (t : ℂ) * Complex.I)
    dsimp only [F]
    rw [Complex.ofReal_natCast] at hcp
    rw [div_eq_mul_inv]
    calc
      (lambdaQ1 z : ℂ) * ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * xiChar k z.1 *
          (((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
            mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I))
        = (lambdaQ1 z : ℂ) * xiChar k z.1 *
            (((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
            mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I) := by ring
      _ = (lambdaQ1 z : ℂ) * xiChar k z.1 *
            ((X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
              ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2))) *
            mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I) := by rw [hcp]
      _ = _ := by ring
  unfold P_X
  simp_rw [hterm_eq]
  rw [tsum_mul_left, ← hswap]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have htsum_t : (∑' z : Q1, F z t) =
      (∑' z : Q1, (lambdaQ1 z : ℂ) * xiChar k z.1 *
        ((z.1.norm.natAbs : ℕ) : ℂ) ^ (-((1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2))) *
        ((X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (radialWeight a b v) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun z => by dsimp only [F]; ring
  rw [htsum_t, (hasSum_neg_logDeriv_L_Q1 hL hk (s := (1 + ((2 : ℂ) + (t : ℂ) * Complex.I)) / 2)
    (by simp [Complex.add_re]; norm_num)).tsum_eq]
  ring

set_option maxHeartbeats 400000 in
/-- Shift `P_X` from `Re z = 2` to `Re z = 2η` under GRH. -/
lemma P_X_eq_vertical_integral_shift {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ}
    (hL : AngleCond L) (hB : BetaCond B)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16)
    {a b v X : ℝ} (ha : 0 < a) (hab : a < b) (hv : 0 < v) (hv2 : v ≤ 1 / 2)
    (hgap : 4 * v ≤ b - a) (hX : 1 ≤ X) :
    P_X a b v X k =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(deriv (L k) ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2) /
          L k ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
          (X : ℂ) ^ ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
          mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I) := by
  have hX_pos : 0 < X := by linarith
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  rw [P_X_eq_vertical_integral_two hL hk ha hab hv hv2 hgap hX_pos]
  refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·) ?_
  let F : ℂ → ℂ := fun z =>
    -(deriv (L k) ((1 + z) / 2) / L k ((1 + z) / 2)) * (X : ℂ) ^ z *
      mellin (radialWeight a b v) z
  have hdiff_F : DifferentiableOn ℂ F {z : ℂ | 2 * η ≤ z.re ∧ z.re ≤ 2} := by
    have hL_ent : Differentiable ℂ (L k) := hL.1 k hk
    have hL'_ent : Differentiable ℂ (deriv (L k)) := hL_ent.deriv
    have hm_ent : Differentiable ℂ (mellin (radialWeight a b v)) :=
      mellin_differentiable_of_compact_pos ha hab (radialWeight_contDiff a b v).continuous
        (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    intro z hz
    have hs_re : 1 / 2 + η ≤ ((1 + z) / 2).re := by
      have : ((1 + z) / 2).re = (1 + z.re) / 2 := by simp [Complex.add_re]
      rw [this]; linarith [hz.1]
    have hL_ne : L k ((1 + z) / 2) ≠ 0 := by
      rcases lt_trichotomy ((1 + z) / 2).re 1 with hlt | heq | hgt
      · intro h0
        have := hGRH k hk ((1 + z) / 2) (by linarith) hlt h0
        linarith
      · have hw : (1 + z) / 2 = 1 + (((1 + z) / 2).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [heq]
        rw [hw]; exact L_ne_zero_of_re_eq_one hL hB hk _
      · exact L_ne_zero_of_one_lt_re hL hk hgt
    have haff : DifferentiableAt ℂ (fun w : ℂ => (1 + w) / 2) z :=
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div_const 2
    have h1 : DifferentiableAt ℂ (fun w : ℂ => -(deriv (L k) ((1 + w) / 2) / L k ((1 + w) / 2))) z :=
      (((hL'_ent _).comp z haff).div ((hL_ent _).comp z haff) hL_ne).neg
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ w) z :=
      differentiableAt_id.const_cpow (Or.inl hX_ne)
    exact ((h1.mul h2).mul (hm_ent z)).differentiableWithinAt
  obtain ⟨C_L, hC_L, hL_bd⟩ := norm_logDeriv_L_le_of_grh hL hB hGRH hη (by linarith)
  obtain ⟨C3, hC3, hm_bd⟩ := norm_mellin_radialWeight_le ha hab (2 * η) 2 3
  let C_tot : ℝ := C_L * (1 + (k : ℝ)) * X ^ (2 : ℝ) * (C3 * v⁻¹ ^ 2)
  have hshift := vertical_contour_shift (F := F) (σ₁ := 2 * η) (σ₂ := 2) (C := C_tot)
    (by linarith) (by dsimp [C_tot]; positivity) hdiff_F (fun σ hσ1 hσ2 t => by
      let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hz_re : z.re = σ := by simp [z]
      have hz_im : z.im = t := by simp [z]
      have hs_re : 1 / 2 + η ≤ ((1 + z) / 2).re := by
        have : ((1 + z) / 2).re = (1 + σ) / 2 := by simp [z, Complex.add_re]
        rw [this]; linarith
      have hs_im : |((1 + z) / 2).im| = |t| / 2 := by
        have : ((1 + z) / 2).im = t / 2 := by simp [z, Complex.add_im]
        rw [this, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      have h1 : ‖-(deriv (L k) ((1 + z) / 2) / L k ((1 + z) / 2))‖ ≤
          C_L * (1 + (k : ℝ)) * (1 + |t|) := by
        rw [norm_neg]
        refine (hL_bd k hk ((1 + z) / 2) hs_re).trans ?_
        rw [hs_im]
        have : 1 + (k : ℝ) + |t| / 2 ≤ (1 + (k : ℝ)) * (1 + |t|) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg t]
        nlinarith
      have h2 : ‖(X : ℂ) ^ z‖ ≤ X ^ (2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hz_re]
        exact Real.rpow_le_rpow_of_exponent_le hX hσ2
      have h3 : ‖mellin (radialWeight a b v) z‖ ≤ C3 * v⁻¹ ^ 2 / (1 + |t|) ^ 3 := by
        have := hm_bd v hv (by linarith) hgap z (by rw [hz_re]; exact hσ1) (by rw [hz_re]; exact hσ2)
        simpa [hz_im] using this
      dsimp only [F]
      rw [norm_mul, norm_mul]
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        have hst : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [abs_nonneg t]
      calc
        ‖-(deriv (L k) ((1 + z) / 2) / L k ((1 + z) / 2))‖ * ‖(X : ℂ) ^ z‖ *
            ‖mellin (radialWeight a b v) z‖
          ≤ (C_L * (1 + (k : ℝ)) * (1 + |t|)) * X ^ (2 : ℝ) * (C3 * v⁻¹ ^ 2 / (1 + |t|) ^ 3) := by gcongr
        _ = C_tot / (1 + |t|) ^ 2 := by
            dsimp only [C_tot]
            have h1t : 1 + |t| ≠ 0 := by positivity
            field_simp [h1t]
        _ ≤ C_tot / (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by dsimp [C_tot]; positivity) (by positivity) hsq)
  have hshift' : (∫ t : ℝ, F ((2 * η : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hshift
  exact hshift'.symm

/-! ### Mellin convolution and main integral evaluation -/

private lemma integral_Ioi_div_eq {F : ℝ → ℂ} {b : ℝ} (hb : 0 < b) :
    ∫ y in Set.Ioi (0 : ℝ), F y / (y : ℂ) =
      ∫ u in Set.Ioi (0 : ℝ), F (b / u) / (u : ℂ) := by
  let g : ℝ → ℝ := fun u => b / u
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, g]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos hb hu
    · intro hy; exact ⟨b / y, div_pos hb hy, div_div_cancel₀ hb.ne'⟩
  have hg_inj : Set.InjOn g (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp [g] at heq
    have h1 := (div_eq_div_iff (ne_of_gt hu₁) (ne_of_gt hu₂)).mp heq
    exact mul_left_cancel₀ hb.ne' h1.symm
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (-b / u ^ 2) (Set.Ioi (0 : ℝ)) u := by
    intro u (hu : 0 < u)
    have h1 : HasDerivAt (fun x : ℝ => b * x⁻¹) (b * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu.ne').const_mul b
    have h2 : HasDerivAt g (-b / u ^ 2) u := by
      convert h1 using 1
      · ext x; simp [g, div_eq_mul_inv]
      · ring
    exact h2.hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj
    (fun y : ℝ => F y / (y : ℂ))
  rw [hg_img] at hsub
  rw [hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have habs : |-b / u ^ 2| = b / u ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos hb (sq_pos_of_pos hu))]
  rw [habs, Complex.real_smul]
  dsimp only [g]
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  push_cast
  field_simp [hb_ne, hu_ne]

private lemma mellin_conv_radialWeight_Hs {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (w : AngularWindowData J δ) {a b_end v : ℝ} (ha : 0 < a) (hab : a < b_end)
    (hv : 0 < v) (hv2 : v ≤ 1 / 2) (hgap : 4 * v ≤ b_end - a) {b : ℕ} (hb : 0 < b) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (b : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
        mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I) =
      ∫ u in Set.Ioi (0 : ℝ), radialWeight a b_end v u * w.Hs ((b : ℝ) / u) / (u : ℂ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  obtain ⟨_, _, hint_all⟩ := integral_norm_mellin_radialWeight_le ha hab 2 2
  have hmell_norm_int : Integrable (fun t : ℝ =>
      ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simpa using (hint_all v hv hv2 hgap 2 le_rfl le_rfl).1
  have hHs_int : IntegrableOn (fun y : ℝ => y * ‖w.Hs y‖) (Set.Ioi (0 : ℝ)) volume := by
    obtain ⟨M, hM⟩ := w.H_compact.isBounded.subset_closedBall (0 : ℝ)
    have hcont : Continuous (fun y : ℝ => y * ‖w.Hs y‖) := continuous_id.mul w.Hs.continuous.norm
    have hsupp : HasCompactSupport (fun y : ℝ => y * ‖w.Hs y‖) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) M) fun y hy => ?_
      have hH_ne : w.H y ≠ 0 := by
        intro h0; apply hy; simp [w.Hs_eq, h0]
      exact hM (subset_tsupport _ hH_ne)
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  let G : ℝ × ℝ → ℂ := fun p =>
    (b : ℂ) ^ (-((2 : ℂ) + (p.1 : ℂ) * Complex.I)) *
      mellin (radialWeight a b_end v) ((2 : ℂ) + (p.1 : ℂ) * Complex.I) *
      ((p.2 : ℂ) ^ (((2 : ℂ) + (p.1 : ℂ) * Complex.I) - 1) * w.Hs p.2)
  have hG_int : Integrable G (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hdiff_m := mellin_differentiable_of_compact_pos ha hab (radialWeight_contDiff a b_end v).continuous
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    have hcont_m : Continuous (fun t : ℝ => mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      hdiff_m.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hmeas_G : AEStronglyMeasurable G (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hm1 : Measurable (fun p : ℝ × ℝ => (b : ℂ) ^ (-((2 : ℂ) + (p.1 : ℂ) * Complex.I))) :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hb_ne)).measurable
      have hm2 : Measurable (fun p : ℝ × ℝ => mellin (radialWeight a b_end v) ((2 : ℂ) + (p.1 : ℂ) * Complex.I)) :=
        (hcont_m.comp continuous_fst).measurable
      have hm3 : Measurable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (((2 : ℂ) + (p.1 : ℂ) * Complex.I) - 1)) :=
        (Complex.continuous_ofReal.comp continuous_snd).measurable.pow
          ((by fun_prop : Continuous (fun p : ℝ × ℝ => ((2 : ℂ) + (p.1 : ℂ) * Complex.I) - 1)).measurable)
      have hm4 : Measurable (fun p : ℝ × ℝ => w.Hs p.2) := (w.Hs.continuous.comp continuous_snd).measurable
      exact ((hm1.mul hm2).mul (hm3.mul hm4)).aestronglyMeasurable
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        ((b : ℝ) ^ (-(2 : ℝ)) * ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (p.1 : ℂ) * Complex.I)‖) *
          (p.2 * ‖w.Hs p.2‖))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (hmell_norm_int.const_mul ((b : ℝ) ^ (-(2 : ℝ)))).mul_prod hHs_int
    refine hprod_int.mono' hmeas_G ?_
    have hae_snd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_snd] with p hp2
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hb_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hp2]
    have hre1 : (-((2 : ℂ) + (p.1 : ℂ) * Complex.I)).re = -2 := by simp
    have hre2 : (((2 : ℂ) + (p.1 : ℂ) * Complex.I) - 1).re = 1 := by simp; norm_num
    rw [hre1, hre2, Real.rpow_one]
  have hLHS_eq : (∫ t : ℝ, (b : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
        mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, ∫ y in Set.Ioi (0 : ℝ), G (t, y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [mellin, smul_eq_mul, ← integral_const_mul, G]
  rw [hLHS_eq, MeasureTheory.integral_integral_swap hG_int, ← integral_const_mul]
  have hinner : ∀ y ∈ Set.Ioi (0 : ℝ),
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, G (t, y) =
        (w.Hs y * radialWeight a b_end v ((b : ℝ) / y)) / (y : ℂ) := by
    intro y (hy : 0 < y)
    have hby_pos : 0 < (b : ℝ) / y := div_pos hb_pos hy
    have hrw : ∀ t : ℝ, G (t, y) =
        (w.Hs y / (y : ℂ)) * (((b : ℝ) / y : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
          mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      intro t
      let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      have hby_ne : (((b : ℝ) / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hby_pos.ne'
      have hcp : (b : ℂ) ^ (-s) * (y : ℂ) ^ (s - 1) =
          (y : ℂ)⁻¹ * (((b : ℝ) / y : ℝ) : ℂ) ^ (-s) := by
        have h1 : (y : ℂ) ^ (s - 1) = (y : ℂ)⁻¹ * (y : ℂ) ^ s := by
          calc
            (y : ℂ) ^ (s - 1) = (y : ℂ) ^ ((-1 : ℂ) + s) := by congr 1; ring
            _ = (y : ℂ) ^ (-1 : ℂ) * (y : ℂ) ^ s := Complex.cpow_add _ _ hy_ne
            _ = (y : ℂ)⁻¹ * (y : ℂ) ^ s := by rw [Complex.cpow_neg_one]
        rw [h1]
        have h2 : (b : ℂ) ^ (-s) * (y : ℂ) ^ s = (((b : ℝ) / y : ℝ) : ℂ) ^ (-s) := by
          rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.cpow_def_of_ne_zero hy_ne,
            Complex.cpow_def_of_ne_zero hby_ne, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hb_pos.le, ← Complex.ofReal_log hy.le,
            ← Complex.ofReal_log hby_pos.le, Real.log_div hb_pos.ne' hy.ne', ← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          (b : ℂ) ^ (-s) * ((y : ℂ)⁻¹ * (y : ℂ) ^ s) = (y : ℂ)⁻¹ * ((b : ℂ) ^ (-s) * (y : ℂ) ^ s) := by ring
          _ = (y : ℂ)⁻¹ * (((b : ℝ) / y : ℝ) : ℂ) ^ (-s) := by rw [h2]
      dsimp only [G]
      calc
        (b : ℂ) ^ (-s) * mellin (radialWeight a b_end v) s * ((y : ℂ) ^ (s - 1) * w.Hs y)
          = w.Hs y * ((b : ℂ) ^ (-s) * (y : ℂ) ^ (s - 1)) * mellin (radialWeight a b_end v) s := by ring
        _ = w.Hs y * ((y : ℂ)⁻¹ * (((b : ℝ) / y : ℝ) : ℂ) ^ (-s)) * mellin (radialWeight a b_end v) s := by
            rw [hcp]
        _ = (w.Hs y / (y : ℂ)) * (((b : ℝ) / y : ℝ) : ℂ) ^ (-s) * mellin (radialWeight a b_end v) s := by
            rw [div_eq_mul_inv]; ring
    simp_rw [hrw, mul_assoc]
    have hinv := mellinInv_radialWeight_eq ha hab hv hv2 hgap 2 hby_pos
    simp only [Complex.ofReal_ofNat] at hinv
    rw [integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_assoc, hinv]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner]
  have hsub := integral_Ioi_div_eq (F := fun y : ℝ => w.Hs y * radialWeight a b_end v ((b : ℝ) / y)) hb_pos
  rw [hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have hdiv : (b : ℝ) / ((b : ℝ) / u) = u := by field_simp [hb_pos.ne', hu.ne']
  rw [hdiv, mul_comm]

set_option maxHeartbeats 400000 in
/-- Contour shift `2η → 2` and `b = 1` isolation for the main integral (`eqc:main-integral`). -/
lemma main_integral_eq_smooth_main_term {B : ℂ → ℂ} (hB : BetaCond B)
    {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 16) (w : AngularWindowData J δ)
    {a b_end v : ℝ} (ha : 1 - w.r₀ / 4 ≤ a) (hab : a < b_end) (hb_end : b_end ≤ 1 + w.r₀ / 4)
    (hv : 0 < v) (hv2 : v ≤ 1 / 2) (hgap : 4 * v ≤ b_end - a)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, mellin (radialWeight a b_end v) ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
        DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I) =
      (SConst : ℂ) * ((∫ u in Set.Ioi (0 : ℝ), smoothBump a b_end v u : ℝ) : ℂ) := by
  have hr0_le : w.r₀ ≤ 1 / 64 := by linarith [w.hr₀_le]
  have ha_ge : 3 / 4 < a := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_lt : b_end < 5 / 4 := by linarith
  obtain ⟨hDHs_diff, hDHs_dec⟩ := DHsFun_holomorphic_and_decay hB hδ0 (by linarith) w
  -- Step 1: Shift contour `2η → 2`
  have hshift : (∫ t : ℝ, mellin (radialWeight a b_end v) ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
        DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        DHsFun B w ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hdiff_m := mellin_differentiable_of_compact_pos ha_pos hab (radialWeight_contDiff a b_end v).continuous
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    have hdiff_prod : DifferentiableOn ℂ
        (fun z : ℂ => mellin (radialWeight a b_end v) z * DHsFun B w z)
        {z : ℂ | 2 * η ≤ z.re ∧ z.re ≤ 2} :=
      hdiff_m.differentiableOn.mul (hDHs_diff.mono fun z hz => show 0 < z.re by linarith [hz.1])
    obtain ⟨Cm, hCm, hm_bd⟩ := norm_mellin_radialWeight_le ha_pos hab (2 * η) 2 0
    obtain ⟨Cd, hCd, hd_bd⟩ := hDHs_dec (σ₂ := 2) (by positivity : (0 : ℝ) < 2 * η) (by linarith) 2
    have hvs := vertical_contour_shift
      (F := fun z : ℂ => mellin (radialWeight a b_end v) z * DHsFun B w z)
      (σ₁ := 2 * η) (σ₂ := 2) (C := Cm * Cd)
      (by linarith) (by positivity : 0 ≤ Cm * Cd) hdiff_prod
      (fun σ hσ1 hσ2 t => by
        let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
        have hz_re : z.re = σ := by simp [z]
        have hz_im : z.im = t := by simp [z]
        have h1 : ‖mellin (radialWeight a b_end v) z‖ ≤ Cm := by
          have := hm_bd v hv (by linarith) hgap z (by rw [hz_re]; exact hσ1) (by rw [hz_re]; exact hσ2)
          simpa using this
        have h2 : ‖DHsFun B w z‖ ≤ Cd / (1 + |t|) ^ 2 := by
          have := hd_bd z (by rw [hz_re]; exact hσ1) (by rw [hz_re]; exact hσ2)
          simpa [hz_im] using this
        have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
          have hst : |t| ^ 2 = t ^ 2 := sq_abs t; nlinarith [abs_nonneg t]
        rw [norm_mul]
        calc
          ‖mellin (radialWeight a b_end v) z‖ * ‖DHsFun B w z‖
            ≤ Cm * (Cd / (1 + |t|) ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) hCm.le
          _ = Cm * Cd / (1 + |t|) ^ 2 := by ring
          _ ≤ Cm * Cd / (1 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hvs
  rw [hshift]
  -- Step 2: Expand `DHsFun` on `Re z = 2` via `DFun_hasSum_SB` and swap `∑'_b` and `∫_t`
  let F : ℕ → ℝ → ℂ := fun b t =>
    (SB b : ℂ) * (b : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
      mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
      mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)
  obtain ⟨Cm, hCm, hm_bd⟩ := norm_mellin_radialWeight_le ha_pos hab 2 2 0
  obtain ⟨Ch, hCh, hh_bd⟩ := mellin_Hs_rapid_decay hδ0 (by linarith) w 2 2 2
  have hprod_int : Integrable (fun t : ℝ =>
      ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)‖) := by
    have hdiff_m := mellin_differentiable_of_compact_pos ha_pos hab (radialWeight_contDiff a b_end v).continuous
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    have hdiff_h := mellin_Hs_differentiable hδ0 (by linarith) w
    have hcont : Continuous (fun t : ℝ =>
        ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)‖) :=
      ((hdiff_m.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul
        (hdiff_h.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).norm
    refine (integrable_inv_one_add_sq.const_mul (Cm * Ch)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    have h1 : ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Cm := by
      simpa using hm_bd v hv (by linarith) hgap ((2 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
    have h2 : ‖mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Ch / (1 + |t|) ^ 2 := by
      simpa using hh_bd ((2 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by have := sq_abs t; nlinarith [abs_nonneg t]
    calc
      ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ Cm * (Ch / (1 + |t|) ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) hCm.le
      _ ≤ Cm * Ch / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = Cm * Ch * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hF_norm_le : ∀ b : ℕ, ∀ t : ℝ,
      ‖F b t‖ ≤ (if b = 0 then 0 else SB b * (b : ℝ) ^ (-(2 : ℝ))) *
        ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro b t
    dsimp only [F]
    by_cases hb0 : b = 0
    · subst hb0; simp [SB_zero]
    · simp only [hb0, ↓reduceIte]
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
      rw [mul_assoc ((SB b : ℂ) * _), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (SB_nonneg b), ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
      have hre : (-((2 : ℂ) + (t : ℂ) * Complex.I)).re = -2 := by simp
      rw [hre]
  have hF_int : ∀ b : ℕ, Integrable (F b) := by
    intro b
    by_cases hb0 : b = 0
    · subst hb0; have : F 0 = fun _ => 0 := by ext t; simp [F, SB_zero]
      rw [this]; exact integrable_zero _ _ _
    · have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      have hdiff_m := mellin_differentiable_of_compact_pos ha_pos hab (radialWeight_contDiff a b_end v).continuous
        (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
      have hdiff_h := mellin_Hs_differentiable hδ0 (by linarith) w
      have hcont : Continuous (F b) :=
        ((continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hb_ne))).mul
          (hdiff_m.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).mul
          (hdiff_h.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      exact (hprod_int.const_mul _).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall (hF_norm_le b))
  have hsum_SB : Summable (fun b : ℕ => if b = 0 then (0 : ℝ) else SB b * (b : ℝ) ^ (-(2 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun b => by split_ifs; exact le_rfl; exact mul_nonneg (SB_nonneg b) (Real.rpow_nonneg (Nat.cast_nonneg b) _))
      (fun b => ?_) ((summable_nat_rpow_neg (σ := 7 / 4) (by norm_num)).mul_left SConst)
    by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [hb0, ↓reduceIte]
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
      calc
        SB b * (b : ℝ) ^ (-(2 : ℝ)) ≤ (SConst * (b : ℝ) ^ (1 / 4 : ℝ)) * (b : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (SB_le b) (Real.rpow_nonneg hb_pos.le _)
        _ = SConst * ((b : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (-(2 : ℝ))) := by ring
        _ = SConst * (b : ℝ) ^ (-(7 / 4 : ℝ)) := by rw [← Real.rpow_add hb_pos]; congr 2; norm_num
  have hsum_int : Summable (fun b : ℕ => ∫ t : ℝ, ‖F b t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun b => ?_)
      (hsum_SB.mul_right (∫ t : ℝ, ‖mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)‖))
    rw [← integral_const_mul]
    exact integral_mono (hF_int b).norm (hprod_int.const_mul _) (hF_norm_le b)
  have hswap := MeasureTheory.integral_tsum (μ := volume) (fun b => (hF_int b).1) (by
    have hne : ∑' b : ℕ, ∫⁻ t : ℝ, ‖F b t‖ₑ = ENNReal.ofReal (∑' b : ℕ, ∫ t : ℝ, ‖F b t‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun b => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      refine tsum_congr fun b => ?_
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int b)]
    rw [hne]; exact ENNReal.ofReal_lt_top.ne)
  have hpointwise : ∀ t : ℝ,
      mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        DHsFun B w ((2 : ℂ) + (t : ℂ) * Complex.I) = ∑' b : ℕ, F b t := by
    intro t
    have hne1 : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [DHsFun_eq_of_ne_one B w hne1]
    have hhas := DFun_hasSum_SB hB (z := (2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num)
    rw [← hhas.tsum_eq, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun b => by dsimp only [F]; ring
  simp_rw [hpointwise]
  rw [hswap, ← tsum_mul_left]
  -- Step 3: Every term `b ≠ 1` vanishes, and `b = 1` gives `SConst * ∫ smoothBump`
  have hvanish : ∀ b : ℕ, b ≠ 1 → ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F b t = 0 := by
    intro b hb1
    by_cases hb0 : b = 0
    · subst hb0; simp [F, SB_zero]
    · have hb_ge2 : 2 ≤ b := by omega
      have hb_pos : 0 < b := by omega
      have hfactor : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F b t =
          (SB b : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, (b : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
              mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
              mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
        have hF_pull : ∀ t : ℝ, F b t = (SB b : ℂ) *
            ((b : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
              mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
              mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)) := fun t => by
          dsimp only [F]; ring
        simp_rw [hF_pull]
        rw [integral_const_mul]; ring
      rw [hfactor, mellin_conv_radialWeight_Hs hδ0 (by linarith) w ha_pos hab hv hv2 hgap hb_pos]
      have hzero : ∀ u ∈ Set.Ioi (0 : ℝ), radialWeight a b_end v u * w.Hs ((b : ℝ) / u) / (u : ℂ) = 0 := by
        intro u (hu : 0 < u)
        by_cases hmem : u ∈ Set.Ioo a b_end
        · have hH0 : w.H ((b : ℝ) / u) = 0 := by
            by_contra hne
            have hsup := w.H_supp ((b : ℝ) / u) hne
            rw [abs_of_pos (div_pos (Nat.cast_pos.mpr hb_pos) hu)] at hsup
            have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge2
            have hu_lt : u < 5 / 4 := lt_trans hmem.2 hb_lt
            have hdiv_lt : (b : ℝ) / u < 17 / 16 := lt_of_lt_of_le hsup.2 (by linarith)
            have hmul : (b : ℝ) = u * ((b : ℝ) / u) := by field_simp [hu.ne']
            nlinarith
          simp [w.Hs_eq, hH0]
        · simp [radialWeight_eq_zero_of_not_mem hv hmem]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, mul_zero]
  rw [tsum_eq_single 1 hvanish]
  have h1_pull : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F 1 t =
      (SConst : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ((1 : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
          mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hF1 : ∀ t : ℝ, F 1 t = (SConst : ℂ) *
        (((1 : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) *
          mellin (radialWeight a b_end v) ((2 : ℂ) + (t : ℂ) * Complex.I) *
          mellin (fun u : ℝ => w.Hs u) ((2 : ℂ) + (t : ℂ) * Complex.I)) := fun t => by
      dsimp only [F]; rw [SB_one]; ring
    simp_rw [hF1]
    rw [integral_const_mul]; ring
  rw [h1_pull, mellin_conv_radialWeight_Hs hδ0 (by linarith) w ha_pos hab hv hv2 hgap zero_lt_one]
  congr 1
  have h1_integrand : ∀ u ∈ Set.Ioi (0 : ℝ),
      radialWeight a b_end v u * w.Hs (((1 : ℕ) : ℝ) / u) / (u : ℂ) =
        ((smoothBump a b_end v u : ℝ) : ℂ) := by
    intro u (hu : 0 < u)
    by_cases hmem : u ∈ Set.Ioo a b_end
    · have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have hnear : |((1 : ℕ) : ℝ) / u - 1| ≤ w.r₀ := by
        rw [Nat.cast_one, show (1 : ℝ) / u - 1 = (1 - u) / u by field_simp [hu.ne'],
          abs_div, abs_of_pos hu, div_le_iff₀ hu]
        have h1 : |1 - u| ≤ w.r₀ / 4 := abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        have h2 : 3 / 4 < u := lt_trans ha_ge hmem.1
        nlinarith [w.hr₀_pos]
      have hH1 : w.H (((1 : ℕ) : ℝ) / u) = 1 := w.H_one_near_one _ hnear
      rw [w.Hs_eq, hH1, Complex.ofReal_one, mul_one, radialWeight]
      field_simp [hu_ne]
    · simp [radialWeight_eq_zero_of_not_mem hv hmem, smoothBump_eq_zero_of_not_mem hv hmem]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h1_integrand]
  simpa using (integral_ofReal (𝕜 := ℂ) (f := smoothBump a b_end v)
    (μ := volume.restrict (Set.Ioi (0 : ℝ))))

/-! ### Smooth quadratic-prime asymptotic (`eqc:quadratic-smooth`) -/

private lemma sum_g_norm_weighted_le {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K →
      Summable (fun k : ℕ => ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) ∧
      (∑' k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) ≤ C * K ^ 3 := by
  obtain ⟨C3, hC3, hbd3⟩ := schwartz_rapid_decay w.g 3
  have hsum2 : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) :=
    summable_nat_rpow_neg (σ := 2) (by norm_num)
  let Z2 : ℝ := ∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))
  have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun k => by split_ifs <;> positivity
  refine ⟨2 * C3 * Z2 + 1, by positivity, fun K hK => ?_⟩
  have hKpos : 0 < K := by linarith
  have hpt : ∀ k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ)) ≤
      (2 * C3 * K ^ 3) * (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(2 : ℝ))) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [w.g_zero]
    · simp only [hk0, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have h3 := hbd3 ((k : ℝ) / K)
      have hpow : ((k : ℝ) / K) ^ 3 ≤ (1 + |(k : ℝ) / K|) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by rw [abs_of_pos (div_pos hk_pos hKpos)]; linarith) 3
      have h3' : ((k : ℝ) / K) ^ 3 * ‖w.g ((k : ℝ) / K)‖ ≤ C3 :=
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans h3
      have hg_le : ‖w.g ((k : ℝ) / K)‖ ≤ C3 * K ^ 3 / (k : ℝ) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h3' (show 0 ≤ K ^ 3 by positivity)
        have hsimp : ((k : ℝ) / K) ^ 3 * ‖w.g ((k : ℝ) / K)‖ * K ^ 3 =
            ‖w.g ((k : ℝ) / K)‖ * (k : ℝ) ^ 3 := by field_simp [hKpos.ne']
        linarith
      have h1k : 1 + (k : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hk2 : (k : ℝ) / (k : ℝ) ^ 3 = (k : ℝ) ^ (-(2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_neg hk_pos.le]
        calc
          (k : ℝ) * (k : ℝ) ^ (-((3 : ℕ) : ℝ)) = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(3 : ℝ)) := by
            rw [Real.rpow_one]; norm_num
          _ = (k : ℝ) ^ ((1 : ℝ) + -(3 : ℝ)) := (Real.rpow_add hk_pos _ _).symm
          _ = (k : ℝ) ^ (-(2 : ℝ)) := by norm_num
      calc
        ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))
          ≤ (C3 * K ^ 3 / (k : ℝ) ^ 3) * (2 * (k : ℝ)) :=
            mul_le_mul hg_le h1k (by positivity) (by positivity)
        _ = (2 * C3 * K ^ 3) * ((k : ℝ) / (k : ℝ) ^ 3) := by ring
        _ = (2 * C3 * K ^ 3) * (k : ℝ) ^ (-(2 : ℝ)) := by rw [hk2]
  have hs : Summable (fun k : ℕ => ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hsum2.mul_left (2 * C3 * K ^ 3))
  refine ⟨hs, ?_⟩
  have hts := hs.tsum_le_tsum hpt (hsum2.mul_left (2 * C3 * K ^ 3))
  rw [tsum_mul_left] at hts
  change (∑' k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) ≤ (2 * C3 * Z2 + 1) * K ^ 3
  have hK3 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private lemma tail_rpow_neg_four_le {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t : ℝ => (1 + |t|)⁻¹ ^ 4) (Set.Icc (-T) T)ᶜ volume ∧
    (∫ t in (Set.Icc (-T) T)ᶜ, (1 + |t|)⁻¹ ^ 4) ≤ T ^ (-(3 : ℝ)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hcont : Continuous (fun t : ℝ => (1 + |t|)⁻¹ ^ 4) :=
    ((continuous_const.add continuous_abs).inv₀ fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + |t|)).pow 4
  have hpt : ∀ t : ℝ, T < |t| → (1 + |t|)⁻¹ ^ 4 ≤ |t| ^ (-(4 : ℝ)) := by
    intro t ht
    have ht_pos : 0 < |t| := lt_trans hT_pos ht
    rw [inv_pow, show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ht_pos.le (by linarith) 4)
  have hint_pos : IntegrableOn (fun t : ℝ => (1 + |t|)⁻¹ ^ 4) (Set.Ioi T) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hT_pos).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
    rw [Real.norm_of_nonneg (by positivity)]
    have habs : |t| = t := abs_of_pos (lt_trans hT_pos ht)
    simpa [habs] using hpt t (by rwa [habs])
  have hint_neg : IntegrableOn (fun t : ℝ => (1 + |t|)⁻¹ ^ 4) (Set.Iio (-T)) volume := by
    have hpre := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ => (1 + |t|)⁻¹ ^ 4) (s := Set.Iio (-T))
    have hpre_set : (fun x : ℝ => -x) ⁻¹' Set.Iio (-T) = Set.Ioi T := by
      ext x; simp [Set.mem_Iio, Set.mem_Ioi]
    rw [hpre_set] at hpre
    exact hpre.mp (hint_pos.congr_fun (fun t _ => by simp) measurableSet_Ioi)
  have hcompl : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not
    constructor
    · intro h; by_cases h1 : t < -T; exact Or.inl h1; exact Or.inr (h (le_of_not_gt h1))
    · rintro (h | h) h1; linarith; exact h
  refine ⟨by rw [hcompl]; exact hint_neg.union hint_pos, ?_⟩
  rw [hcompl, setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at ht1 ht2; linarith) measurableSet_Ioi
    hint_neg hint_pos]
  have heval : ∫ t in Set.Ioi T, t ^ (-(4 : ℝ)) = T ^ (-(3 : ℝ)) / 3 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hT_pos]
    have h1 : -(4 : ℝ) + 1 = -(3 : ℝ) := by norm_num
    rw [h1]; ring
  have hpos_le : ∫ t in Set.Ioi T, (1 + |t|)⁻¹ ^ 4 ≤ T ^ (-(3 : ℝ)) / 3 := by
    rw [← heval]
    refine setIntegral_mono_on hint_pos
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hT_pos) measurableSet_Ioi fun t (ht : T < t) => ?_
    have habs : |t| = t := abs_of_pos (lt_trans hT_pos ht)
    simpa [habs] using hpt t (by rwa [habs])
  have hneg_le : ∫ t in Set.Iio (-T), (1 + |t|)⁻¹ ^ 4 ≤ T ^ (-(3 : ℝ)) / 3 := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    have heq : (fun t : ℝ => (1 + |-t|)⁻¹ ^ 4) = fun t => (1 + |t|)⁻¹ ^ 4 := by ext t; simp
    rw [heq]; exact hpos_le
  have hnn : 0 ≤ T ^ (-(3 : ℝ)) := Real.rpow_nonneg hT_pos.le _
  linarith

set_option maxHeartbeats 800000 in
private lemma quadratic_smooth_I_X {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {ω : ℝ}
    (hω0 : 0 < ω) (hω_le : ω ≤ 1 / 2)
    (hL : AngleCond L) (hB : BetaCond B) (hRC : RatiosCond L B ω)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    (w : AngularWindowData 15 (1 / 16))
    {a b : ℝ} (ha : 1 - w.r₀ / 4 ≤ a) (hab : a < b) (hb : b ≤ 1 + w.r₀ / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let v : ℝ := X ^ (-ω)
        ‖I_X w a b v X -
          ((Real.pi / 2 : ℝ) : ℂ) * (X : ℂ) * (SConst : ℂ) *
            ((∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u : ℝ) : ℂ)‖ ≤
        C * X ^ (1 - ω + ε) := by
  have hr0_le : w.r₀ ≤ 1 / 64 := by linarith [w.hr₀_le]
  have ha_pos : 0 < a := by linarith
  let η : ℝ := min (1 / 32) (min (ω / 4) (ε / 8))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη_le : η ≤ 1 / 16 := le_trans (min_le_left _ _) (by norm_num)
  have hη_ω : η ≤ ω / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
  have h2η_ε : 2 * η ≤ ε / 4 := by
    have : η ≤ ε / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨C_wd, K_wd, hC_wd, hK_wd, hwd⟩ := weighted_derivative hω0 hω_le hL hB hRC hGRH
    hη hη_le hη_ω (τ := 5 / 8) (by norm_num) (by norm_num) (J := 15) (by norm_num) w
    (ε := ε / 4) (by positivity)
  obtain ⟨C_L, hC_L, hL_bd⟩ := norm_logDeriv_L_le_of_grh hL hB hGRH hη (by linarith)
  obtain ⟨C_g, hC_g, hg_sum⟩ := sum_g_norm_weighted_le w
  obtain ⟨C_int, hC_int, hint_m⟩ := integral_norm_mellin_radialWeight_le ha_pos hab (2 * η) 2
  obtain ⟨C_tail, hC_tail, htail_m⟩ := tail_integral_mellin_radialWeight_le ha_pos hab (2 * η) 2 1 48 (by omega)
  obtain ⟨C_m0, hC_m0, hm0⟩ := norm_mellin_radialWeight_le ha_pos hab (2 * η) 2 0
  obtain ⟨C_m3, hC_m3, hm3⟩ := norm_mellin_radialWeight_le ha_pos hab (2 * η) 2 3
  obtain ⟨_, hDHs_dec⟩ := DHsFun_holomorphic_and_decay hB (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) w
  obtain ⟨C_d4, hC_d4, hd4⟩ := hDHs_dec (σ₂ := 2) (by positivity : (0 : ℝ) < 2 * η) (by linarith) 4
  let X₀ : ℝ := max (max 2 K_wd) ((max 2 (4 / (b - a))) ^ (1 / ω))
  have hX₀_ge2 : 2 ≤ X₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  let C1 : ℝ := (1 / (2 * Real.pi)) * C_wd * (2 ^ (1 - ω + ε / 4)) * C_int * (8 / ε)
  let C2 : ℝ := (1 / (2 * Real.pi)) * (8 * C_g * C_L * C_tail + 2 * C_m0 * C_d4)
  refine ⟨C1 + C2 + 1, X₀, by dsimp [C1, C2]; positivity, hX₀_ge2, fun X hX => ?_⟩
  intro v
  have hX2 : 2 ≤ X := le_trans hX₀_ge2 hX
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  let K : ℝ := Real.pi * X / 2
  have hK_ge_X : X ≤ K := by dsimp [K]; nlinarith [Real.pi_gt_three]
  have hK_le_2X : K ≤ 2 * X := by dsimp [K]; nlinarith [Real.pi_lt_four]
  have hK_ge_Kwd : K_wd ≤ K := le_trans (le_trans (le_max_right 2 K_wd) (le_max_left _ _)) (le_trans hX hK_ge_X)
  have hK_ge2 : 2 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have hK_ge1 : 1 ≤ K := by linarith
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hX_pos (-ω)
  have hX_ω_ge : max 2 (4 / (b - a)) ≤ X ^ ω := by
    have hpow : (max 2 (4 / (b - a))) ^ (1 / ω) ≤ X := le_trans (le_max_right _ _) hX
    have h1 := Real.rpow_le_rpow (by positivity) hpow hω0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hω0.ne', Real.rpow_one] at h1
    exact h1
  have hv_inv : v⁻¹ = X ^ ω := by
    dsimp only [v]; rw [Real.rpow_neg hX_pos.le, inv_inv]
  have hv2 : v ≤ 1 / 2 := by
    have h1 : 2 ≤ v⁻¹ := by rw [hv_inv]; exact le_trans (le_max_left _ _) hX_ω_ge
    rw [le_inv_comm₀ zero_lt_two hv_pos] at h1; linarith
  have hgap : 4 * v ≤ b - a := by
    have h1 : 4 / (b - a) ≤ v⁻¹ := by rw [hv_inv]; exact le_trans (le_max_right _ _) hX_ω_ge
    have hba : 0 < b - a := by linarith
    rw [div_le_iff₀ hba, inv_mul_eq_div, le_div_iff₀ hv_pos] at h1
    linarith
  have hv1 : v ≤ 1 := by linarith
  let T : ℝ := K ^ (5 / 8 : ℝ)
  have hT1 : 1 ≤ T := Real.one_le_rpow hK_ge1 (by norm_num)
  have hT_pos : 0 < T := by linarith
  -- Step 1: Express `I_X w a b v X` as `(1 / (2π)) * ∫ t : ℝ, ∑' k, F k t`
  let F : ℕ → ℝ → ℂ := fun k t =>
    if k = 0 then 0 else
      w.g ((k : ℝ) / K) *
        (-(deriv (L k) ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2) /
          L k ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
          (X : ℂ) ^ ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
          mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I))
  have hdiff_m := mellin_differentiable_of_compact_pos ha_pos hab (radialWeight_contDiff a b v).continuous
    (fun u hu => radialWeight_eq_zero_of_not_mem hv_pos hu)
  have hm_w1_int : Integrable (fun t : ℝ =>
      ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) := by
    have hcont : Continuous (fun t : ℝ =>
        ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) :=
      ((hdiff_m.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm).mul
        (continuous_const.add continuous_abs)
    refine (integrable_inv_one_add_sq.const_mul (C_m3 * v⁻¹ ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    have h3 := hm3 v hv_pos hv1 hgap ((2 * η : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      show (3 : ℕ) - 1 = 2 by rfl] at h3
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by have := sq_abs t; nlinarith [abs_nonneg t]
    have h1t_ne : 1 + |t| ≠ 0 := by positivity
    calc
      ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)
        ≤ (C_m3 * v⁻¹ ^ 2 / (1 + |t|) ^ 3) * (1 + |t|) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = C_m3 * v⁻¹ ^ 2 / (1 + |t|) ^ 2 := by field_simp [h1t_ne]
      _ ≤ C_m3 * v⁻¹ ^ 2 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = C_m3 * v⁻¹ ^ 2 * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hF_norm_le : ∀ k : ℕ, ∀ t : ℝ,
      ‖F k t‖ ≤ (‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) * (C_L * X ^ (2 * η)) *
        (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) := by
    intro k t
    dsimp only [F]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, norm_zero]; positivity
    · simp only [hk0, ↓reduceIte, norm_mul, norm_neg]
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      let z : ℂ := (2 * η : ℂ) + (t : ℂ) * Complex.I
      have hs_re : 1 / 2 + η ≤ ((1 + z) / 2).re := by
        have : ((1 + z) / 2).re = (1 + 2 * η) / 2 := by simp [z, Complex.add_re]
        rw [this]; linarith
      have hs_im : |((1 + z) / 2).im| = |t| / 2 := by
        have : ((1 + z) / 2).im = t / 2 := by simp [z, Complex.add_im]
        rw [this, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      have h1 : ‖deriv (L k) ((1 + z) / 2) / L k ((1 + z) / 2)‖ ≤ C_L * (1 + (k : ℝ)) * (1 + |t|) := by
        refine (hL_bd k hk_pos ((1 + z) / 2) hs_re).trans ?_
        rw [hs_im, mul_assoc]
        have hlin : 1 + (k : ℝ) + |t| / 2 ≤ (1 + (k : ℝ)) * (1 + |t|) := by
          have hk0' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have ht0' : (0 : ℝ) ≤ |t| := abs_nonneg t
          have hkt : (0 : ℝ) ≤ (k : ℝ) * |t| := mul_nonneg hk0' ht0'
          have hexp : (1 + (k : ℝ)) * (1 + |t|) = 1 + (k : ℝ) + |t| + (k : ℝ) * |t| := by ring
          linarith
        exact mul_le_mul_of_nonneg_left hlin hC_L.le
      have h2 : ‖(X : ℂ) ^ z‖ = X ^ (2 * η) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        simp [z]
      rw [h2]
      calc
        ‖w.g ((k : ℝ) / K)‖ * (‖deriv (L k) ((1 + z) / 2) / L k ((1 + z) / 2)‖ * X ^ (2 * η) *
            ‖mellin (radialWeight a b v) z‖)
          ≤ ‖w.g ((k : ℝ) / K)‖ * ((C_L * (1 + (k : ℝ)) * (1 + |t|)) * X ^ (2 * η) *
            ‖mellin (radialWeight a b v) z‖) := by gcongr
        _ = (‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) * (C_L * X ^ (2 * η)) *
            (‖mellin (radialWeight a b v) z‖ * (1 + |t|)) := by ring
  have hF_int : ∀ k : ℕ, Integrable (F k) := by
    intro k
    by_cases hk0 : k = 0
    · have : F k = fun _ => 0 := by ext t; simp [F, hk0]
      rw [this]; exact integrable_zero _ _ _
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hcont_k : Continuous (F k) := by
        have h1 : Continuous (fun t : ℝ => -(deriv (L k) ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2) /
            L k ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2))) := by
          have hL_ent := hL.1 k hk_pos
          let g_aff : ℝ → ℂ := fun t => (1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2
          have hg_aff : Continuous g_aff := by fun_prop
          refine Continuous.neg (Continuous.div (hL_ent.deriv.continuous.comp hg_aff)
            (hL_ent.continuous.comp hg_aff) fun t => ?_)
          have hs_re : 1 / 2 + η ≤ (g_aff t).re := by
            have : (g_aff t).re = (1 + 2 * η) / 2 := by
              simp [g_aff, Complex.add_re]
            rw [this]; linarith
          rcases lt_trichotomy (g_aff t).re 1 with hlt | heq | hgt
          · intro h0; have := hGRH k hk_pos (g_aff t) (by linarith) hlt h0; linarith
          · have hw : g_aff t = 1 + ((g_aff t).im : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [heq]
            change L k (g_aff t) ≠ 0
            rw [hw]; exact L_ne_zero_of_re_eq_one hL hB hk_pos _
          · exact L_ne_zero_of_one_lt_re hL hk_pos hgt
        have h2 : Continuous (fun t : ℝ => (X : ℂ) ^ ((2 * η : ℂ) + (t : ℂ) * Complex.I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hX_ne)
        have h3 : Continuous (fun t : ℝ => mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)) :=
          hdiff_m.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have heq : F k = fun t : ℝ => w.g ((k : ℝ) / K) * (-(deriv (L k) ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2) /
            L k ((1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
            (X : ℂ) ^ ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
            mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)) := by ext t; simp [F, hk0]
        rw [heq]
        exact continuous_const.mul ((h1.mul h2).mul h3)
      exact (hm_w1_int.const_mul _).mono' hcont_k.aestronglyMeasurable
        (Filter.Eventually.of_forall (hF_norm_le k))
  have hsum_int : Summable (fun k : ℕ => ∫ t : ℝ, ‖F k t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (((hg_sum K hK_ge1).1.mul_right (C_L * X ^ (2 * η))).mul_right
        (∫ t : ℝ, ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)))
    rw [← integral_const_mul]
    exact integral_mono (hF_int k).norm (hm_w1_int.const_mul _) (hF_norm_le k)
  have hswap := MeasureTheory.integral_tsum (μ := volume) (fun k => (hF_int k).1) (by
    have hne : ∑' k : ℕ, ∫⁻ t : ℝ, ‖F k t‖ₑ = ENNReal.ofReal (∑' k : ℕ, ∫ t : ℝ, ‖F k t‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      refine tsum_congr fun k => ?_
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)]
    rw [hne]; exact ENNReal.ofReal_lt_top.ne)
  have hIX_eq : I_X w a b v X = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, ∑' k : ℕ, F k t := by
    unfold I_X
    have hterm : ∀ k : ℕ, (if k = 0 then (0 : ℂ) else w.g ((k : ℝ) / K) * P_X a b v X k) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F k t := by
      intro k
      by_cases hk0 : k = 0
      · simp [hk0, F]
      · simp only [hk0, ↓reduceIte, F]
        rw [P_X_eq_vertical_integral_shift hL hB hGRH (Nat.pos_of_ne_zero hk0) hη hη_le
          ha_pos hab hv_pos hv2 hgap hX1, ← mul_assoc, mul_comm (w.g ((k : ℝ) / K)),
          mul_assoc, ← integral_const_mul]
    have hK_def : Real.pi * X / 2 = K := rfl
    simp_rw [hK_def, hterm]
    rw [tsum_mul_left, ← hswap]
  -- Step 2: Express the main term as `(1 / (2π)) * ∫ t : ℝ, K * mellin W z_t * DHsFun B w z_t`
  let M_int : ℝ → ℂ := fun t =>
    (K : ℂ) * mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
      DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)
  have hmain_eq : ((Real.pi / 2 : ℝ) : ℂ) * (X : ℂ) * (SConst : ℂ) *
        ((∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, M_int t := by
    have h1 := main_integral_eq_smooth_main_term hB (by norm_num : (0 : ℝ) < 1 / 16) le_rfl w
      ha hab hb hv_pos hv2 hgap hη hη_le
    have hKeq : (K : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * (X : ℂ) := by dsimp [K]; push_cast; ring
    have hM_pull : (∫ t : ℝ, M_int t) = (K : ℂ) * ∫ t : ℝ,
        mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I) *
          DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp [M_int]; ring)
    symm
    rw [hM_pull, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_assoc, h1, hKeq]
    ring
  have hFsum_int : Integrable (fun t : ℝ => ∑' k : ℕ, F k t) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => ∑' k : ℕ, F k t) volume :=
      AEStronglyMeasurable.tsum (fun k => (hF_int k).1)
    refine (hm_w1_int.const_mul (C_g * K ^ 3 * C_L * X ^ (2 * η))).mono' hmeas
      (Filter.Eventually.of_forall fun t => ?_)
    have hsumm_t : Summable (fun k : ℕ => ‖F k t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hF_norm_le k t)
        (((hg_sum K hK_ge1).1.mul_right _).mul_right _)
    refine (norm_tsum_le_tsum_norm hsumm_t).trans ?_
    have hts := hsumm_t.tsum_le_tsum (fun k => hF_norm_le k t) (((hg_sum K hK_ge1).1.mul_right _).mul_right _)
    rw [tsum_mul_right, tsum_mul_right] at hts
    have hgs := (hg_sum K hK_ge1).2
    refine hts.trans ?_
    have hnn : 0 ≤ C_L * X ^ (2 * η) * (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) :=
      by positivity
    calc
      (∑' k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) * (C_L * X ^ (2 * η)) *
          (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|))
        = (∑' k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) *
            (C_L * X ^ (2 * η) * (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|))) := by ring
      _ ≤ (C_g * K ^ 3) *
            (C_L * X ^ (2 * η) * (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|))) :=
          mul_le_mul_of_nonneg_right hgs hnn
      _ = _ := by ring
  have hMint_int : Integrable M_int := by
    obtain ⟨hDHs_diff, _⟩ := DHsFun_holomorphic_and_decay hB (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) w
    have hcont : Continuous M_int := by
      have hc_d : Continuous (fun t : ℝ => DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)) := by
        have hmaps : Set.MapsTo (fun t : ℝ => (2 * η : ℂ) + (t : ℂ) * Complex.I) Set.univ {z : ℂ | 0 < z.re} :=
          fun t _ => by simp; positivity
        exact continuousOn_univ.mp (hDHs_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hmaps)
      exact (continuous_const.mul (hdiff_m.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).mul hc_d
    refine (integrable_inv_one_add_sq.const_mul (K * C_m0 * C_d4)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [M_int]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
    have h1 : ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_m0 := by
      simpa using hm0 v hv_pos hv1 hgap ((2 * η : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
    have h2 : ‖DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_d4 / (1 + |t|) ^ 4 := by
      simpa using hd4 ((2 * η : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 4 := by
      have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have hsq2 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by have := sq_abs t; nlinarith [abs_nonneg t]
      have hsq4 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 4 := by nlinarith
      linarith
    calc
      K * ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ K * C_m0 * (C_d4 / (1 + |t|) ^ 4) := by gcongr
      _ = K * C_m0 * C_d4 / (1 + |t|) ^ 4 := by ring
      _ ≤ K * C_m0 * C_d4 / (1 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = K * C_m0 * C_d4 * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  -- Step 3: Split the difference integral into `Icc (-T) T` and `(Icc (-T) T)ᶜ`
  rw [hIX_eq, hmain_eq, ← mul_sub, ← integral_sub hFsum_int hMint_int, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdiff_int : Integrable (fun t : ℝ => (∑' k : ℕ, F k t) - M_int t) := hFsum_int.sub hMint_int
  have hsplit := (integral_add_compl measurableSet_Icc hdiff_int (s := Set.Icc (-T) T)).symm
  rw [hsplit]
  -- Bound the main range `Icc (-T) T`
  have hmain_bd : (1 / (2 * Real.pi)) * ‖∫ t in Set.Icc (-T) T, ((∑' k : ℕ, F k t) - M_int t)‖ ≤
      C1 * X ^ (1 - ω + ε) := by
    have hpt_main : ∀ t ∈ Set.Icc (-T) T,
        ‖(∑' k : ℕ, F k t) - M_int t‖ ≤
          (C_wd * K ^ (1 - ω + ε / 4) * X ^ (2 * η)) *
            ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ := by
      intro t ht
      have ht_abs : |t| ≤ T := abs_le.mpr ht
      have ht2_abs : |t / 2| ≤ K ^ (5 / 8 : ℝ) := by
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith [abs_nonneg t]
      let r : ℂ := (η : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
      let z : ℂ := (2 * η : ℂ) + (t : ℂ) * Complex.I
      have h2r : 2 * r = z := by dsimp [r, z]; push_cast; ring
      have hhalf_r : (1 + z) / 2 = 1 / 2 + r := by dsimp [r, z]; push_cast; ring
      have hsum_pull : (∑' k : ℕ, F k t) =
          (∑' k : ℕ, if k = 0 then (0 : ℂ) else
            w.g ((k : ℝ) / K) * (-(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r)))) *
          ((X : ℂ) ^ z * mellin (radialWeight a b v) z) := by
        rw [← tsum_mul_right]
        refine tsum_congr fun k => ?_
        by_cases hk0 : k = 0
        · simp [F, hk0]
        · simp only [F, hk0, ↓reduceIte]
          rw [show (1 + ((2 * η : ℂ) + (t : ℂ) * Complex.I)) / 2 = 1 / 2 + r from hhalf_r]
          dsimp only [z]; ring
      have hMint_eq : M_int t =
          ((K : ℂ) * ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * CFun B r *
            mellin (fun u : ℝ => w.g u) (1 - 2 * r)) *
          ((X : ℂ) ^ z * mellin (radialWeight a b v) z) := by
        have hpiK : Real.pi / (2 * K) = X⁻¹ := by
          dsimp [K]; field_simp [Real.pi_ne_zero, hX_pos.ne']
        have hcancel : ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * (X : ℂ) ^ z = 1 := by
          rw [h2r, hpiK, ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hX_pos.le) hX_pos.le,
            ← Complex.ofReal_mul, inv_mul_cancel₀ hX_pos.ne', Complex.ofReal_one, Complex.one_cpow]
        have hz0 : 0 < z.re := by simp [z]; positivity
        have hz1 : z.re < 1 := by simp [z]; linarith
        have hz_ne1 : z ≠ 1 := by intro h; rw [h] at hz1; simp at hz1
        have hfe := CFun_mul_mellin_g_eq_DFun_mul_mellin_Hs (B := B) w hz0 hz1
        have hr_eq : z / 2 = r := by rw [← h2r]; ring
        rw [hr_eq] at hfe
        dsimp only [M_int]
        rw [DHsFun_eq_of_ne_one B w hz_ne1, ← hfe]
        calc
          (K : ℂ) * mellin (radialWeight a b v) z * (CFun B r * mellin (fun u : ℝ => w.g u) (1 - z))
            = (K : ℂ) * 1 * CFun B r * mellin (fun u : ℝ => w.g u) (1 - z) * mellin (radialWeight a b v) z := by ring
          _ = (K : ℂ) * (((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * (X : ℂ) ^ z) * CFun B r *
                mellin (fun u : ℝ => w.g u) (1 - z) * mellin (radialWeight a b v) z := by rw [hcancel]
          _ = _ := by rw [h2r]; ring
      rw [hsum_pull, hMint_eq, ← sub_mul, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show z.re = 2 * η by simp [z]]
      have hwd_t := hwd K hK_ge_Kwd (t / 2) ht2_abs
      calc
        ‖_‖ * (X ^ (2 * η) * ‖mellin (radialWeight a b v) z‖)
          ≤ (C_wd * K ^ (1 - ω + ε / 4)) * (X ^ (2 * η) * ‖mellin (radialWeight a b v) z‖) :=
            mul_le_mul_of_nonneg_right hwd_t (by positivity)
        _ = (C_wd * K ^ (1 - ω + ε / 4) * X ^ (2 * η)) * ‖mellin (radialWeight a b v) z‖ := by ring
    have hint_m_2η := hint_m v hv_pos hv2 hgap (2 * η) le_rfl (by linarith)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hint_m_2η
    have hnorm_le : ‖∫ t in Set.Icc (-T) T, ((∑' k : ℕ, F k t) - M_int t)‖ ≤
        (C_wd * K ^ (1 - ω + ε / 4) * X ^ (2 * η)) * (C_int * Real.log (2 / v)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := setIntegral_mono_on hdiff_int.integrableOn.norm
        (hint_m_2η.1.const_mul (C_wd * K ^ (1 - ω + ε / 4) * X ^ (2 * η))).integrableOn
        measurableSet_Icc hpt_main
      rw [integral_const_mul] at hmono
      refine hmono.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (setIntegral_le_integral hint_m_2η.1 (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans ?_
      exact hint_m_2η.2
    have hKpow : K ^ (1 - ω + ε / 4) ≤ 2 ^ (1 - ω + ε / 4) * X ^ (1 - ω + ε / 4) := by
      calc
        K ^ (1 - ω + ε / 4) ≤ (2 * X) ^ (1 - ω + ε / 4) :=
          Real.rpow_le_rpow hK_pos.le hK_le_2X (by linarith)
        _ = 2 ^ (1 - ω + ε / 4) * X ^ (1 - ω + ε / 4) :=
          Real.mul_rpow (by norm_num) hX_pos.le
    have hlog_bd : Real.log (2 / v) ≤ (8 / ε) * X ^ (ε / 4) := by
      have h2v : 2 / v ≤ X ^ 2 := by
        rw [div_eq_mul_inv, hv_inv]
        have hXw : X ^ ω ≤ X := by
          calc X ^ ω ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
            _ = X := Real.rpow_one X
        calc
          2 * X ^ ω ≤ X * X := mul_le_mul hX2 hXw (Real.rpow_nonneg hX_pos.le _) hX_pos.le
          _ = X ^ 2 := by ring
      calc
        Real.log (2 / v) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h2v
        _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * ((1 / (ε / 4)) * X ^ (ε / 4)) := by gcongr; exact log_le_rpow_div hX_pos (by positivity)
        _ = (8 / ε) * X ^ (ε / 4) := by field_simp [hε.ne']; ring
    have hexp_le : X ^ (1 - ω + ε / 4) * X ^ (2 * η) * X ^ (ε / 4) ≤ X ^ (1 - ω + ε) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hlog_nn : 0 ≤ Real.log (2 / v) := by
      refine Real.log_nonneg ?_
      rw [div_eq_mul_inv, hv_inv]
      have : 1 ≤ X ^ ω := Real.one_le_rpow hX1 hω0.le
      linarith
    calc
      (1 / (2 * Real.pi)) * ‖∫ t in Set.Icc (-T) T, ((∑' k : ℕ, F k t) - M_int t)‖
        ≤ (1 / (2 * Real.pi)) * ((C_wd * K ^ (1 - ω + ε / 4) * X ^ (2 * η)) * (C_int * Real.log (2 / v))) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ((C_wd * (2 ^ (1 - ω + ε / 4) * X ^ (1 - ω + ε / 4)) * X ^ (2 * η)) *
            (C_int * ((8 / ε) * X ^ (ε / 4)))) := by gcongr
      _ = C1 * (X ^ (1 - ω + ε / 4) * X ^ (2 * η) * X ^ (ε / 4)) := by dsimp [C1]; ring
      _ ≤ C1 * X ^ (1 - ω + ε) := mul_le_mul_of_nonneg_left hexp_le (by dsimp [C1]; positivity)
  -- Bound the high-frequency tail `(Icc (-T) T)ᶜ`
  have htail_bd : (1 / (2 * Real.pi)) * ‖∫ t in (Set.Icc (-T) T)ᶜ, ((∑' k : ℕ, F k t) - M_int t)‖ ≤
      C2 * X ^ (1 - ω + ε) := by
    have htail_m_2η := htail_m v hv_pos hv1 hgap (2 * η) le_rfl (by linarith) T hT1
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at htail_m_2η
    have htail_r4 := tail_rpow_neg_four_le hT1
    have hpt_tail : ∀ t ∈ (Set.Icc (-T) T)ᶜ,
        ‖(∑' k : ℕ, F k t) - M_int t‖ ≤
          (C_g * K ^ 3 * C_L * X ^ (2 * η)) *
            (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) +
          (K * C_m0 * C_d4) * (1 + |t|)⁻¹ ^ 4 := by
      intro t _
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have hsumm_t : Summable (fun k : ℕ => ‖F k t‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hF_norm_le k t)
            (((hg_sum K hK_ge1).1.mul_right _).mul_right _)
        refine (norm_tsum_le_tsum_norm hsumm_t).trans ?_
        have hts := hsumm_t.tsum_le_tsum (fun k => hF_norm_le k t) (((hg_sum K hK_ge1).1.mul_right _).mul_right _)
        rw [tsum_mul_right, tsum_mul_right] at hts
        have hgs := (hg_sum K hK_ge1).2
        have hnn : 0 ≤ C_L * X ^ (2 * η) * (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) :=
          by positivity
        refine hts.trans ?_
        calc
          (∑' k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) * (C_L * X ^ (2 * η)) *
              (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|))
            = (∑' k : ℕ, ‖w.g ((k : ℝ) / K)‖ * (1 + (k : ℝ))) *
                (C_L * X ^ (2 * η) * (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|))) := by ring
          _ ≤ (C_g * K ^ 3) *
                (C_L * X ^ (2 * η) * (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|))) :=
              mul_le_mul_of_nonneg_right hgs hnn
          _ = _ := by ring
      · dsimp only [M_int]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
        have h1 : ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_m0 := by
          simpa using hm0 v hv_pos hv1 hgap ((2 * η : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
        have h2 : ‖DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_d4 / (1 + |t|) ^ 4 := by
          simpa using hd4 ((2 * η : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
        calc
          K * ‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖DHsFun B w ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ K * C_m0 * (C_d4 / (1 + |t|) ^ 4) := by gcongr
          _ = (K * C_m0 * C_d4) * (1 + |t|)⁻¹ ^ 4 := by rw [inv_pow, div_eq_mul_inv]; ring
    have hnorm_tail : ‖∫ t in (Set.Icc (-T) T)ᶜ, ((∑' k : ℕ, F k t) - M_int t)‖ ≤
        (C_g * K ^ 3 * C_L * X ^ (2 * η)) * (C_tail * v⁻¹ ^ 47 * T ^ ((1 : ℝ) + 1 - 48)) +
          (K * C_m0 * C_d4) * T ^ (-(3 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint1 : IntegrableOn (fun t : ℝ => (C_g * K ^ 3 * C_L * X ^ (2 * η)) *
          (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)))
          (Set.Icc (-T) T)ᶜ volume :=
        (htail_m_2η.1.congr_fun (fun t _ => by rw [pow_one]) measurableSet_Icc.compl).const_mul _
      have hint2 : IntegrableOn (fun t : ℝ => (K * C_m0 * C_d4) * (1 + |t|)⁻¹ ^ 4)
          (Set.Icc (-T) T)ᶜ volume := htail_r4.1.const_mul (K * C_m0 * C_d4)
      have hint12 : IntegrableOn (fun t : ℝ =>
          (C_g * K ^ 3 * C_L * X ^ (2 * η)) *
            (‖mellin (radialWeight a b v) ((2 * η : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|)) +
          (K * C_m0 * C_d4) * (1 + |t|)⁻¹ ^ 4) (Set.Icc (-T) T)ᶜ volume :=
        hint1.add hint2
      have hmono := setIntegral_mono_on hdiff_int.integrableOn.norm hint12
        measurableSet_Icc.compl hpt_tail
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hmono
      refine hmono.trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [pow_one] using htail_m_2η.2
      · exact mul_le_mul_of_nonneg_left htail_r4.2 (by positivity)
    have hterm1_le : (C_g * K ^ 3 * C_L * X ^ (2 * η)) * (C_tail * v⁻¹ ^ 47 * T ^ ((1 : ℝ) + 1 - 48)) ≤
        8 * C_g * C_L * C_tail * X ^ (1 - ω + ε) := by
      have hK3 : K ^ 3 ≤ 8 * X ^ (3 : ℝ) := by
        calc
          K ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le_2X 3
          _ = 8 * X ^ 3 := by ring
          _ = 8 * X ^ (3 : ℝ) := by rw [← Real.rpow_natCast X 3]; norm_num
      have hv47 : v⁻¹ ^ 47 ≤ X ^ (47 / 2 : ℝ) := by
        rw [hv_inv, ← Real.rpow_natCast (X ^ ω) 47, ← Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
      have hT46 : T ^ ((1 : ℝ) + 1 - 48) ≤ X ^ (-(115 / 4 : ℝ)) := by
        dsimp only [T]
        rw [← Real.rpow_mul hK_pos.le]
        have heq : (5 / 8 : ℝ) * ((1 : ℝ) + 1 - 48) = -(115 / 4 : ℝ) := by norm_num
        rw [heq]
        exact Real.rpow_le_rpow_of_nonpos hX_pos hK_ge_X (by norm_num)
      have hexp : X ^ (3 : ℝ) * X ^ (2 * η) * X ^ (47 / 2 : ℝ) * X ^ (-(115 / 4 : ℝ)) ≤ X ^ (1 - ω + ε) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      calc
        (C_g * K ^ 3 * C_L * X ^ (2 * η)) * (C_tail * v⁻¹ ^ 47 * T ^ ((1 : ℝ) + 1 - 48))
          ≤ (C_g * (8 * X ^ (3 : ℝ)) * C_L * X ^ (2 * η)) *
              (C_tail * X ^ (47 / 2 : ℝ) * X ^ (-(115 / 4 : ℝ))) := by gcongr
        _ = (8 * C_g * C_L * C_tail) * (X ^ (3 : ℝ) * X ^ (2 * η) * X ^ (47 / 2 : ℝ) * X ^ (-(115 / 4 : ℝ))) := by ring
        _ ≤ (8 * C_g * C_L * C_tail) * X ^ (1 - ω + ε) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 8 * C_g * C_L * C_tail * X ^ (1 - ω + ε) := by ring
    have hterm2_le : (K * C_m0 * C_d4) * T ^ (-(3 : ℝ)) ≤ 2 * C_m0 * C_d4 * X ^ (1 - ω + ε) := by
      have hKT : K * T ^ (-(3 : ℝ)) ≤ 2 * X ^ (1 - ω + ε) := by
        have hT3 : T ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
        have hK_le : K * T ^ (-(3 : ℝ)) ≤ 2 * X ^ (1 : ℝ) * X ^ (-(15 / 8 : ℝ)) := by
          have hT3' : T ^ (-(3 : ℝ)) ≤ X ^ (-(15 / 8 : ℝ)) := by
            dsimp only [T]
            rw [← Real.rpow_mul hK_pos.le, show (5 / 8 : ℝ) * -(3 : ℝ) = -(15 / 8 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_nonpos hX_pos hK_ge_X (by norm_num)
          rw [Real.rpow_one]
          exact mul_le_mul hK_le_2X hT3' (Real.rpow_nonneg hT_pos.le _) (by positivity)
        refine hK_le.trans ?_
        rw [mul_assoc, ← Real.rpow_add hX_pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by norm_num)
      calc
        (K * C_m0 * C_d4) * T ^ (-(3 : ℝ)) = (C_m0 * C_d4) * (K * T ^ (-(3 : ℝ))) := by ring
        _ ≤ (C_m0 * C_d4) * (2 * X ^ (1 - ω + ε)) := mul_le_mul_of_nonneg_left hKT (by positivity)
        _ = 2 * C_m0 * C_d4 * X ^ (1 - ω + ε) := by ring
    calc
      (1 / (2 * Real.pi)) * ‖∫ t in (Set.Icc (-T) T)ᶜ, ((∑' k : ℕ, F k t) - M_int t)‖
        ≤ (1 / (2 * Real.pi)) * ((C_g * K ^ 3 * C_L * X ^ (2 * η)) * (C_tail * v⁻¹ ^ 47 * T ^ ((1 : ℝ) + 1 - 48)) +
            (K * C_m0 * C_d4) * T ^ (-(3 : ℝ))) := mul_le_mul_of_nonneg_left hnorm_tail (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * (8 * C_g * C_L * C_tail * X ^ (1 - ω + ε) +
            2 * C_m0 * C_d4 * X ^ (1 - ω + ε)) := by gcongr
      _ = C2 * X ^ (1 - ω + ε) := by dsimp [C2]; ring
  calc
    (1 / (2 * Real.pi)) * ‖(∫ t in Set.Icc (-T) T, ((∑' k : ℕ, F k t) - M_int t)) +
        ∫ t in (Set.Icc (-T) T)ᶜ, ((∑' k : ℕ, F k t) - M_int t)‖
      ≤ (1 / (2 * Real.pi)) * ‖∫ t in Set.Icc (-T) T, ((∑' k : ℕ, F k t) - M_int t)‖ +
        (1 / (2 * Real.pi)) * ‖∫ t in (Set.Icc (-T) T)ᶜ, ((∑' k : ℕ, F k t) - M_int t)‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ C1 * X ^ (1 - ω + ε) + C2 * X ^ (1 - ω + ε) := add_le_add hmain_bd htail_bd
    _ = (C1 + C2) * X ^ (1 - ω + ε) := by ring
    _ ≤ (C1 + C2 + 1) * X ^ (1 - ω + ε) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)

/-- Smooth quadratic-prime asymptotic for `smoothBump a b (X ^ (-ω))` (`eqc:quadratic-smooth`). -/
theorem quadratic_smooth {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {ω : ℝ}
    (hω0 : 0 < ω) (hω_le : ω ≤ 1 / 2)
    (hL : AngleCond L) (hB : BetaCond B) (hRC : RatiosCond L B ω)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    (w : AngularWindowData 15 (1 / 16))
    {a b : ℝ} (ha : 1 - w.r₀ / 4 ≤ a) (hab : a < b) (hb : b ≤ 1 + w.r₀ / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let v : ℝ := X ^ (-ω)
        |(∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
            ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / X)) -
          X * SConst * ∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u| ≤
        C * X ^ (1 - ω + ε) := by
  obtain ⟨C_I, X_I, hC_I, hX_I, hI⟩ := quadratic_smooth_I_X hω0 hω_le hL hB hRC hGRH w ha hab hb hε
  obtain ⟨C_det, hC_det, hdet⟩ := detector_approx (by norm_num : (0 : ℝ) < 1 / 16) le_rfl w ha hab hb
  let X₀ : ℝ := max (max X_I (max 64 (64 / w.r₀))) ((4 / (b - a)) ^ (1 / ω))
  have hX₀_ge2 : 2 ≤ X₀ := le_trans hX_I (le_trans (le_max_left _ _) (le_max_left _ _))
  let C_tot : ℝ := (2 / Real.pi) * (C_I + C_det * (1 / ε)) + 1
  refine ⟨C_tot, X₀, by dsimp [C_tot]; positivity, hX₀_ge2, fun X hX => ?_⟩
  intro v
  have hX_I_le : X_I ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_det : max 64 (64 / w.r₀) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2 : 2 ≤ X := le_trans hX_I hX_I_le
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hX_pos (-ω)
  have hv_inv : v⁻¹ = X ^ ω := by dsimp only [v]; rw [Real.rpow_neg hX_pos.le, inv_inv]
  have hgap : 4 * v ≤ b - a := by
    have hpow : (4 / (b - a)) ^ (1 / ω) ≤ X := le_trans (le_max_right _ _) hX
    have hba : 0 < b - a := by linarith
    have h1 := Real.rpow_le_rpow (by positivity) hpow hω0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hω0.ne', Real.rpow_one, ← hv_inv,
      div_le_iff₀ hba, inv_mul_eq_div, le_div_iff₀ hv_pos] at h1
    linarith
  have h1 := hI X hX_I_le
  have h2 := hdet v X hv_pos hgap hX_det
  have hcomb : ‖((Real.pi / 2 : ℝ) : ℂ) *
      ((((∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
            ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / X)) -
          X * SConst * ∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u : ℝ) : ℂ))‖ ≤
      C_I * X ^ (1 - ω + ε) + C_det * v⁻¹ * Real.log X / X := by
    have heq : ((Real.pi / 2 : ℝ) : ℂ) *
        ((((∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
              ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / X)) -
            X * SConst * ∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u : ℝ) : ℂ)) =
        (((Real.pi / 2 : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
              ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
                ((smoothBump a b v ((n : ℝ) / X) : ℝ) : ℂ) -
          I_X w a b v X) +
        (I_X w a b v X -
          ((Real.pi / 2 : ℝ) : ℂ) * (X : ℂ) * (SConst : ℂ) *
            ((∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev]
    linarith
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs] at hcomb
  have hdet_le : C_det * v⁻¹ * Real.log X / X ≤ C_det * (1 / ε) * X ^ (1 - ω + ε) := by
    rw [hv_inv]
    have hlog := log_le_rpow_div hX_pos hε
    have hpow : X ^ ω * X ^ ε / X ≤ X ^ (1 - ω + ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one X, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc
      C_det * X ^ ω * Real.log X / X
        ≤ C_det * X ^ ω * ((1 / ε) * X ^ ε) / X := by gcongr
      _ = C_det * (1 / ε) * (X ^ ω * X ^ ε / X) := by ring
      _ ≤ C_det * (1 / ε) * X ^ (1 - ω + ε) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpi_pos : 0 < Real.pi / 2 := by positivity
  have hsum_le : C_I * X ^ (1 - ω + ε) + C_det * v⁻¹ * Real.log X / X ≤
      (C_I + C_det * (1 / ε)) * X ^ (1 - ω + ε) := by linarith
  have hdiv := (le_div_iff₀' hpi_pos).mpr (hcomb.trans hsum_le)
  refine hdiv.trans ?_
  rw [div_eq_mul_inv, inv_div]
  have hnn : 0 ≤ X ^ (1 - ω + ε) := Real.rpow_nonneg hX_pos.le _
  dsimp only [C_tot]
  nlinarith

end

end GouQuadPrimes
