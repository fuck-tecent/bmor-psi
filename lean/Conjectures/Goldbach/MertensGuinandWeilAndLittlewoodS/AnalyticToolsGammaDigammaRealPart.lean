import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaTranslatedPartialFractions
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCounting
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsSelbergKernel
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionShiftedMangoldtMean
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaStirling
-- Ported from AnalyticNumberTheory.AnalyticTools.Gamma.DigammaRealPart in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.RiemannZeta

theorem deriv_xi_half : deriv xi (1 / 2 : ℂ) = 0 := by
  let c : ℂ := 1 / 2
  have hc : 1 - c = c := by dsimp [c]; norm_num
  have hlin := (hasDerivAt_const c (1 : ℂ)).sub (hasDerivAt_id' c)
  have h := (differentiable_xi (1-c)).hasDerivAt.comp c hlin
  change HasDerivAt (fun w : ℂ => xi (1-w)) (deriv xi (1-c)*(0-1)) c at h
  rw [show (fun w : ℂ => xi (1-w)) = xi from funext xi_one_sub, hc] at h
  have he := h.deriv
  change deriv xi c = 0
  linear_combination (1/2 : ℂ)*he

theorem ZetaZeroEnumeration.exists_logDeriv_xi_centered (Z : ZetaZeroEnumeration) :
    ∃ B : ℂ, ∀ {s : ℂ}, s ≠ 0 → xi s ≠ 0 →
      deriv xi s / xi s = B + ∑' n, centeredPole (Z.zero n) s := by
  obtain ⟨a, B, ha, hf, hm, hsum, _, H⟩ := exists_hadamard_factorization_xi
  have hA : Summable fun n => (‖a n‖^2)⁻¹ := by
    convert hsum using 1
    ext n
    rw [Real.rpow_neg (norm_nonneg _)]
    norm_num
  let W : ZetaZeroEnumeration := ⟨a, ha, hf, hm, hA⟩
  refine ⟨B, fun {s} hs hxi => ?_⟩
  have hw (n : ℕ) : s ≠ W.zero n := by
    intro he
    have hz := W.mem_strip n
    rw [criticalStripZeros_eq_xi_zeros] at hz
    exact hxi (he ▸ hz)
  have hwSum := (W.hasSum_distinct (f := fun ρ => centeredPole ρ s) (W.summable_centered s).hasSum).tsum_eq
  have hzSum := (Z.hasSum_distinct (f := fun ρ => centeredPole ρ s) (Z.summable_centered s).hasSum).tsum_eq
  rw [H s hs hxi, ← hzSum, hwSum]
  congr 1
  exact tsum_congr fun n => (centeredPole_eq (W.zero_ne_zero n) (hw n)).symm

def ZetaZeroEnumeration.poissonMass (Z : ZetaZeroEnumeration) (s : ℂ) : ℝ :=
  (s.re-1/2) * ∑' n, (‖Z.zero n-s‖^2)⁻¹

theorem ZetaZeroEnumeration.re_logDeriv_xi_eq_poissonMass (Z : ZetaZeroEnumeration)
    (hRH : RiemannHypothesisProp) {s : ℂ} (hs : s ≠ 0) (hxi : xi s ≠ 0) :
    (deriv xi s / xi s).re = Z.poissonMass s := by
  let c : ℂ := 1 / 2
  have hc : xi c ≠ 0 := by simpa [c] using xi_ne_zero_ofReal (1/2)
  have hn {z : ℂ} (hz : xi z ≠ 0) (n : ℕ) : z ≠ Z.zero n := by
    intro he
    have h := Z.mem_strip n
    rw [criticalStripZeros_eq_xi_zeros] at h
    exact hz (he ▸ h)
  obtain ⟨B, H⟩ := Z.exists_logDeriv_xi_centered
  have hdiff := congrArg Complex.re (congrArg₂ (· - ·) (H hs hxi) (H (s := c) (by norm_num [c]) hc))
  have hsum := (Z.summable_centered s).hasSum.sub (Z.summable_centered c).hasSum
  have hreal := Complex.hasSum_re hsum
  have ht (n : ℕ) : (centeredPole (Z.zero n) s - centeredPole (Z.zero n) c).re =
      (s.re-1/2) * (‖Z.zero n-s‖^2)⁻¹ := by
    have hr := riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)
    rw [centeredPole_eq (Z.zero_ne_zero n) (hn hxi n), centeredPole_eq (Z.zero_ne_zero n) (hn hc n)]
    simp only [add_sub_add_right_eq_sub, Complex.sub_re, one_div, Complex.inv_re,
      Complex.normSq_eq_norm_sq, hr, norm_sub_rev s (Z.zero n)]
    norm_num [c, div_eq_mul_inv]
  have hmass : Z.poissonMass s =
      ((∑' n, centeredPole (Z.zero n) s) - ∑' n, centeredPole (Z.zero n) c).re := by
    unfold ZetaZeroEnumeration.poissonMass
    rw [← tsum_mul_left]
    exact (hreal.congr_fun (fun n => (ht n).symm)).tsum_eq
  rw [hmass]
  simp only [c, deriv_xi_half, zero_div, sub_zero, add_sub_add_left_eq_sub] at hdiff
  exact hdiff

end AnalyticNumberTheory.RiemannZeta

end

end

section


noncomputable section

namespace AnalyticNumberTheory.RiemannZeta

theorem re_trivialZetaZero (n : ℕ) : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
  simp [trivialZetaZero,Complex.mul_re]

theorem one_le_norm_trivialZetaZero (n : ℕ) : 1 ≤ ‖trivialZetaZero n‖ := by
  have H := Complex.abs_re_le_norm (trivialZetaZero n)
  rw [re_trivialZetaZero,abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])] at H
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem exp_re_trivialZetaZero_le_half_pow (n : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    Real.exp ((trivialZetaZero n).re*v) ≤ (1/2:ℝ)^(n+1) := by
  have he : Real.exp (-2*v) ≤ 1/2 := by
    rw [show -2*v = -(2*v) by ring,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (2*v)])
  rw [re_trivialZetaZero,show -2*((n:ℝ)+1)*v = ((n+1:ℕ):ℝ)*(-2*v) by push_cast; ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _

end AnalyticNumberTheory.RiemannZeta

end

end

section


noncomputable section

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

theorem norm_selbergMangoldt_sum_le {s : ℂ} (hs : 0 ≤ s.re) {u : ℝ} (hu : 0 < u) :
    ‖logTaperedSum (powMul (-s) (fun n => (Λ n : ℂ))) u‖ ≤ (Real.log 4+4) * Real.exp (u+u) := by
  apply (norm_logTaperedSum_le _ hu).trans
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self (Real.exp_pos (u+u)).le)
  rw [psi_eq_sum_Icc]
  apply sum_le_sum
  intro n hn
  have hn₁ := (mem_Icc.mp hn).1
  rw [powMul, ite_eq_right (Nat.ne_of_gt hn₁), norm_mul, Complex.norm_natCast_cpow_of_pos hn₁,
    Complex.neg_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn₁) (neg_nonpos.mpr hs))

private theorem selberg_pole_bound {s : ℂ} (hs : 0 ≤ s.re) (ht : 1 ≤ |s.im|) {u : ℝ} (hu : 1 ≤ u) :
    ‖logarithmicPoleSlope (1-s) u u‖ ≤ 2 * Real.exp (u+u) := by
  have hu₀ := zero_lt_one.trans_le hu
  have ht₀ : s.im ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ht)
  have H := norm_logarithmicPoleSlope_le_height (ω := 1-s) (by simpa using ht₀) u hu₀.ne'
  simp only [Complex.sub_re, Complex.one_re, abs_of_pos hu₀, Complex.sub_im, Complex.one_im,
    zero_sub, even_two.neg_pow] at H
  have hr : Real.exp ((1-s.re)*u) ≤ Real.exp u := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hs hu₀.le]
  have hden : 1 ≤ u * s.im^2 := by
    apply one_le_mul_of_one_le_of_one_le hu
    nlinarith only [sq_abs s.im, ht, sq_nonneg (|s.im|-1)]
  refine H.trans ((div_le_self (by positivity) hden).trans ?_)
  have hx := Real.one_le_exp_iff.mpr hu₀.le
  calc
    _ ≤ Real.exp u * (Real.exp u+Real.exp u) := by gcongr
    _ = 2 * Real.exp (u+u) := by rw [Real.exp_add]; ring

theorem selberg_trivial_bound {s : ℂ} (hs : 0 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖∑' n, logarithmicPoleSlope (trivialZetaZero n-s) u u‖ ≤ 2 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (1:ℝ)
  apply (tsum_of_norm_bounded hg ?_).trans_eq (by norm_num)
  intro n
  have hr : (trivialZetaZero n-s).re ≤ (trivialZetaZero n).re := by rw [Complex.sub_re]; linarith
  have ht : (trivialZetaZero n).re ≤ -2 := by rw [re_trivialZetaZero]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm : 1 ≤ ‖trivialZetaZero n-s‖ := by
    have hb := Complex.abs_re_le_norm (trivialZetaZero n-s)
    linarith [neg_le_abs (trivialZetaZero n-s).re]
  have he (v : ℝ) (hv : 1 ≤ v) : Real.exp ((trivialZetaZero n-s).re*v) ≤ (1/2 : ℝ)^(n+1) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hv))).trans
      (exp_re_trivialZetaZero_le_half_pow n hv)
  apply (norm_logarithmicPoleSlope_le_endpoints (norm_pos_iff.mp (zero_lt_one.trans_le hnorm)) u
    (zero_lt_one.trans_le hu).ne').trans
  refine (div_le_self (by positivity) hnorm).trans ?_
  exact (add_le_add (he _ (by linarith)) (he _ hu)).trans_eq (by rw [pow_succ]; ring)

theorem norm_selberg_zero_sum_le (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesisProp)
    (s : ℂ) {u : ℝ} (hu : 0 < u) (hδu : 2 ≤ (s.re-1/2)*u) :
    ‖∑' n, logarithmicPoleSlope (Z.zero n-s) u u‖ ≤ Real.exp (-((s.re-1/2)*u)) * Z.poissonMass s := by
  have H := (Z.summable_inv_sq_sub s).hasSum.mul_left (Real.exp (-((s.re-1/2)*u)) * (s.re-1/2))
  refine (tsum_of_norm_bounded H (fun n => norm_selbergKernel_le_poisson (by
    rw [Complex.sub_re, riemannHypothesisProp_iff_criticalStripZeros.mp hRH _ (Z.mem_strip n)]
    ring) hu hδu)).trans_eq ?_
  unfold ZetaZeroEnumeration.poissonMass
  ring

theorem norm_logDeriv_selberg_le (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesisProp)
    {s : ℂ} (hs : 1/2 < s.re) (ht : 1 ≤ |s.im|) {u : ℝ} (hu : 1 ≤ u) (hδu : 2 ≤ (s.re-1/2)*u) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤
      (Real.log 4+8) * Real.exp (u+u) + Real.exp (-((s.re-1/2)*u)) * Z.poissonMass s := by
  have hs₀ : 0 ≤ s.re := by linarith
  have hs₁ : s ≠ 1 := fun he => by rw [he, Complex.one_im, abs_zero] at ht; linarith
  have hζ := riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH s hs
  have hu₀ := zero_lt_one.trans_le hu
  have H := congrArg norm (selberg_logDeriv_explicit_formula Z hs₁ hζ hu₀)
  rw [neg_div, norm_neg] at H
  rw [H]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
    (norm_selberg_zero_sum_le Z hRH s hu₀ hδu))) (selberg_trivial_bound hs₀ hu)).trans ?_
  linarith [norm_selbergMangoldt_sum_le hs₀ hu₀, selberg_pole_bound hs₀ ht hu,
    Real.one_le_exp_iff.mpr (show 0 ≤ u+u by linarith)]

end AnalyticNumberTheory.PrimeDistribution

end

end

section


noncomputable section

open Complex

namespace AnalyticNumberTheory.AnalyticTools.Gamma

theorem abs_re_digamma_sub_log_height_le (A : ℝ) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ z : ℂ, |z.re| ≤ A → 1 ≤ |z.im| →
      |(digamma z).re - Real.log (|z.im|)| ≤ C / |z.im| := by
  let K : ℝ := 1/2 + (1 + 8 * ((max |(-A)| |A|)^2+1)^(3/2 : ℝ))/12
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K+A, add_pos_of_pos_of_nonneg hK hA, ?_⟩
  intro z hz ht
  have ht₀ := zero_lt_one.trans_le ht
  have hnorm := Complex.abs_im_le_norm z
  have hn₀ := ht₀.trans_le hnorm
  have h₁ := norm_digamma_sub_log_strip_le (Set.mem_Icc.mpr (abs_le.mp hz)) ht
  rw [Complex.re_add_im] at h₁
  have herr : |(digamma z).re - Real.log ‖z‖| ≤ K / |z.im| := by
    simpa only [Complex.sub_re, Complex.log_re] using (Complex.abs_re_le_norm _).trans h₁
  have hn := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz (le_refl |z.im|))
  have hlog : |Real.log ‖z‖ - Real.log (|z.im|)| ≤ A / |z.im| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht₀ hnorm))]
    have h := Real.log_le_sub_one_of_pos (div_pos hn₀ ht₀)
    rw [Real.log_div hn₀.ne' ht₀.ne'] at h
    calc
      _ ≤ ‖z‖ / |z.im| - 1 := h
      _ ≤ (A + |z.im|) / |z.im| - 1 := by gcongr
      _ = A / |z.im| := by rw [add_div, div_self ht₀.ne']; ring
  calc
    _ ≤ |(digamma z).re - Real.log ‖z‖| + |Real.log ‖z‖ - Real.log (|z.im|)| := abs_sub_le ..
    _ ≤ K / |z.im| + A / |z.im| := add_le_add herr hlog
    _ = (K+A) / |z.im| := (add_div ..).symm

end AnalyticNumberTheory.AnalyticTools.Gamma

end

end
