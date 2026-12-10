import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base

/-! KTM: the cutoff `ψ` of (3.5) as a Fourier series on `[-16, 16]` (period 40), with
coefficients `O((1 + n²)^{-3})` (six integrations by parts).  This is what makes the factor
`ψ(t / (NY))` of the kernel separable when condition (c) is dropped (Proposition 10.3(i),
step (3)): `t / (NY) = x - x'` with `x, x' ∈ [0, 16]`, and `ee(n (x - x') / 40)` factors. -/

noncomputable section
open MeasureTheory

namespace KcSec10.MajW
namespace PsiAux

/-- Left end of the period interval. -/
def pa : ℝ := -20

/-- The period. -/
def pP : ℝ := 40

theorem pP_pos : 0 < pP := by unfold pP; norm_num

theorem phab : pa < pa + pP := by unfold pa pP; norm_num

/-- Trivial bound for a Fourier coefficient on the period interval. -/
theorem pcoeff_le (f : ℝ → ℂ) (M : ℝ) (hM : ∀ x ∈ Set.Icc pa (pa + pP), ‖f x‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn phab f n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral, norm_smul, add_sub_cancel_left]
  have hI : ‖∫ x in pa..pa + pP, fourier (-n) (x : AddCircle pP) • f x‖ ≤ M * |pa + pP - pa| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le phab.le] at hx
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hM x ⟨hx.1.le, hx.2⟩
  rw [add_sub_cancel_left, abs_of_pos pP_pos] at hI
  have hP := pP_pos
  rw [norm_div, norm_one, Real.norm_eq_abs, abs_of_pos hP]
  calc 1 / pP * ‖∫ x in pa..pa + pP, fourier (-n) (x : AddCircle pP) • f x‖
      ≤ 1 / pP * (M * pP) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = M := by field_simp

/-- One integration by parts. -/
theorem pcoeff_ibp (f f' : ℝ → ℂ) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (h0 : f pa = 0) (h1' : f (pa + pP) = 0) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn phab f n‖ ≤ pP / (2 * Real.pi * |(n : ℝ)|) * ‖fourierCoeffOn phab f' n‖ := by
  rw [fourierCoeffOn_of_hasDerivAt phab hn (fun x _ => hd x) (hc.intervalIntegrable _ _), h0, h1',
    sub_self, mul_zero, zero_sub,
    show ((pa + pP : ℝ) : ℂ) - (pa : ℂ) = (pP : ℂ) by push_cast; ring]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have habs : 0 < |(n : ℝ)| := abs_pos.mpr hn'
  have hnorm : ‖(-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))‖ = 2 * Real.pi * |(n : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two, Complex.norm_intCast]
    ring
  rw [norm_mul, norm_neg, norm_mul, norm_div, norm_one, hnorm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pP_pos]
  have : 0 < 2 * Real.pi * |(n : ℝ)| := by positivity
  rw [div_mul_eq_mul_div, one_mul]
  apply le_of_eq
  ring

section
variable (ψ : ℝ → ℝ)

/-- The complexified iterated derivatives. -/
def fj (j : ℕ) (x : ℝ) : ℂ := ((iteratedDeriv j ψ x : ℝ) : ℂ)

variable {ψ}

theorem fj_hasDeriv (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fj ψ j) (fj ψ (j + 1) x) x := by
  have hd : Differentiable ℝ (iteratedDeriv j ψ) :=
    hψ.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
  have h1 : HasDerivAt (iteratedDeriv j ψ) (iteratedDeriv (j + 1) ψ x) x := by
    rw [iteratedDeriv_succ]; exact (hd x).hasDerivAt
  exact h1.ofReal_comp

theorem fj_cont (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j : ℕ) : Continuous (fj ψ j) :=
  Complex.continuous_ofReal.comp (hψ.continuous_iteratedDeriv j (by exact_mod_cast le_top))

theorem fj_zero (h0 : ∀ u, 5 ≤ |u| → ψ u = 0) (j : ℕ) {x : ℝ} (hx : 6 ≤ |x|) : fj ψ j x = 0 := by
  have hev : ψ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    have : ∀ᶠ y in nhds x, 5 < |y| :=
      (continuous_abs.continuousAt (x := x)).eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with y hy
    exact h0 y hy.le
  unfold fj
  rw [Filter.EventuallyEq.iteratedDeriv_eq j hev, iteratedDeriv_const]
  split_ifs <;> simp

theorem fj_left (h0 : ∀ u, 5 ≤ |u| → ψ u = 0) (j : ℕ) : fj ψ j pa = 0 :=
  fj_zero h0 j (by unfold pa; norm_num [abs_of_neg])

theorem fj_right (h0 : ∀ u, 5 ≤ |u| → ψ u = 0) (j : ℕ) : fj ψ j (pa + pP) = 0 :=
  fj_zero h0 j (by unfold pa pP; norm_num)

theorem coeff_iter (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h0 : ∀ u, 5 ≤ |u| → ψ u = 0) {n : ℤ}
    (hn : n ≠ 0) (j : ℕ) :
    ‖fourierCoeffOn phab (fj ψ 0) n‖ ≤
      (pP / (2 * Real.pi * |(n : ℝ)|)) ^ j * ‖fourierCoeffOn phab (fj ψ j) n‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hq : (0 : ℝ) ≤ pP / (2 * Real.pi * |(n : ℝ)|) := by have := pP_pos; positivity
    have e := pcoeff_ibp (fj ψ j) (fj ψ (j + 1)) (fj_hasDeriv hψ j) (fj_cont hψ (j + 1))
      (fj_left h0 j) (fj_right h0 j) hn
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left e (pow_nonneg hq _))

end

theorem int_pow6 {n : ℤ} (hn : n ≠ 0) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    (K / |(n : ℝ)|) ^ 6 * M ≤ 8 * K ^ 6 * M / (1 + (n : ℝ) ^ 2) ^ 3 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : 0 < |(n : ℝ)| := abs_pos.mpr hn'
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have := Int.one_le_abs hn
    rw [← Int.cast_abs]; exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
  rw [hsq, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (1 + |(n : ℝ)| ^ 2) ^ 3 ≤ 8 * |(n : ℝ)| ^ 6 := by
    have : 1 + |(n : ℝ)| ^ 2 ≤ 2 * |(n : ℝ)| ^ 2 := by nlinarith
    calc (1 + |(n : ℝ)| ^ 2) ^ 3 ≤ (2 * |(n : ℝ)| ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * |(n : ℝ)| ^ 6 := by ring
  have hKM : 0 ≤ K ^ 6 * M := by positivity
  calc K ^ 6 * M * (1 + |(n : ℝ)| ^ 2) ^ 3 ≤ K ^ 6 * M * (8 * |(n : ℝ)| ^ 6) :=
        mul_le_mul_of_nonneg_left h2 hKM
    _ = 8 * K ^ 6 * M * |(n : ℝ)| ^ 6 := by ring

end PsiAux

set_option maxHeartbeats 1000000 in
open PsiAux in
/-- `ψ(x) = Σ_n c_n ee(n x / 40)` on `[-16, 16]`, with `‖c_n‖ ≤ CP / (1 + n²)³`. -/
theorem psi_sep (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h0 : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ CP : ℝ, 0 < CP ∧ ∃ c : ℤ → ℂ, (∀ n : ℤ, ‖c n‖ ≤ CP / (1 + (n : ℝ) ^ 2) ^ 3) ∧
      ∀ x : ℝ, -16 ≤ x → x ≤ 16 →
        HasSum (fun n : ℤ => c n * KcMaj.ee ((n : ℝ) * x / 40)) ((ψ x : ℝ) : ℂ) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := pa) (b := pa + pP)).exists_bound_of_continuousOn
    (fj_cont hψ 0).continuousOn
  obtain ⟨M6, hM6⟩ := (isCompact_Icc (a := pa) (b := pa + pP)).exists_bound_of_continuousOn
    (fj_cont hψ 6).continuousOn
  set K := pP / (2 * Real.pi) with hK
  have hK0 : 0 ≤ K := by have := pP_pos; positivity
  set M0' := |M0| with hM0'
  set M6' := |M6| with hM6'
  set CP : ℝ := 1 + 8 * M0' + 8 * K ^ 6 * M6' with hCP
  have hCP0 : 0 < CP := by positivity
  have : Fact (0 < pP) := ⟨pP_pos⟩
  let F : C(AddCircle pP, ℂ) := ⟨AddCircle.liftIco pP pa (fj ψ 0),
    AddCircle.liftIco_continuous (by rw [fj_left h0, fj_right h0]) (fj_cont hψ 0).continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff (⇑F) n = fourierCoeffOn phab (fj ψ 0) n := fun n =>
    fourierCoeff_liftIco_eq (fj ψ 0) n
  have hb : ∀ n : ℤ, ‖fourierCoeff (⇑F) n‖ ≤ CP / (1 + (n : ℝ) ^ 2) ^ 3 := by
    intro n
    rw [hcoef]
    by_cases hn : n = 0
    · subst hn
      refine (pcoeff_le _ M0' (fun x hx => (hM0 x hx).trans (le_abs_self _)) 0).trans ?_
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow, div_one]
      have : 0 ≤ 8 * K ^ 6 * M6' := by positivity
      have : 0 ≤ M0' := abs_nonneg _
      linarith
    · have e1 := coeff_iter hψ h0 hn 6
      have e2 := pcoeff_le (fj ψ 6) M6' (fun x hx => (hM6 x hx).trans (le_abs_self _)) n
      have hq : pP / (2 * Real.pi * |(n : ℝ)|) = K / |(n : ℝ)| := by rw [hK]; field_simp
      rw [hq] at e1
      have e3 : ‖fourierCoeffOn phab (fj ψ 0) n‖ ≤ (K / |(n : ℝ)|) ^ 6 * M6' :=
        e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
      refine e3.trans ((int_pow6 hn hK0 (abs_nonneg _)).trans ?_)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ 8 * M0' := by positivity
      linarith
  have hsum : Summable (fourierCoeff (⇑F)) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => CP * (1 / (n : ℝ) ^ 2))
      ((Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    refine (hb n).trans ?_
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h2 : 0 < (n : ℝ) ^ 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) h2]
    have h3 : (n : ℝ) ^ 2 ≤ (1 + (n : ℝ) ^ 2) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left h3 hCP0.le
  refine ⟨CP, hCP0, fun n => fourierCoeff (⇑F) n, hb, fun x hx1 hx2 => ?_⟩
  have hs := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle pP)
  have hxI : x ∈ Set.Ico pa (pa + pP) := by
    unfold pa pP; constructor <;> linarith
  have hFx : F (x : AddCircle pP) = ((ψ x : ℝ) : ℂ) := by
    show AddCircle.liftIco pP pa (fj ψ 0) (x : AddCircle pP) = _
    rw [AddCircle.liftIco_coe_apply hxI]
    simp [fj]
  rw [hFx] at hs
  convert hs using 1
  funext n
  rw [smul_eq_mul, fourier_coe_apply]
  congr 1
  unfold KcMaj.ee pP
  congr 1
  push_cast
  ring

end KcSec10.MajW
