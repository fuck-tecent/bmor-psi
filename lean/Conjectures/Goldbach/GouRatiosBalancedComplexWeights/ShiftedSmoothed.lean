import Mathlib
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.ShiftedGamma
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ExactCharacter
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ContourBase
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PolynomialDecay
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Noncoprime
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaPairIntegrable

open scoped Topology Classical
open Complex Real Set Filter MeasureTheory ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityProgression
open GouSmoothedBounds GouLaplaceDecay GouMellinSelector GouAveraging GouAverageSeries
open GouInductionError GouConductorDecomposition GouConductorProjection

namespace GouComplexWeights
noncomputable section

def smoothedTwistW {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (α z : ℂ) : ℂ :=
  ∑' n : ℕ, (χ (n : ZMod q) * (vonMangoldt n : ℂ) * (n : ℂ) ^ (-α)) * Complex.exp (-(z * n))

def gammaKernelW (α z s : ℂ) : ℂ := gammaKernel z (s - α)

def twistIntegrandW {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (α z s : ℂ) : ℂ :=
  -logDeriv χ.LFunction s * gammaKernelW α z s

theorem norm_cpow_neg_le_one {α : ℂ} (hα : 0 ≤ α.re) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ) ^ (-α)‖ ≤ 1 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hα)

theorem norm_weightW_le {α : ℂ} (hα : 0 ≤ α.re) {N : ℝ} (hN : 32 ≤ N) (v : ℝ) (n : ℕ) :
    ‖(vonMangoldt n : ℂ) * (n : ℂ) ^ (-α) * Complex.exp (-(scaled N v * n))‖ ≤
      ‖mangoldtWeight (N / 20) n‖ := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [damped_norm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg, Complex.norm_exp]
    have he : (-(scaled N v * (n : ℂ))).re = -(n : ℝ) / (N / 20) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero, scaled_re (by linarith : 0 < N)]
      ring
    rw [he]
    have hc := norm_cpow_neg_le_one hα hn
    calc
      vonMangoldt n * ‖(n : ℂ) ^ (-α)‖ * Real.exp (-(n : ℝ) / (N / 20))
          ≤ vonMangoldt n * 1 * Real.exp (-(n : ℝ) / (N / 20)) := by gcongr
      _ = _ := by ring

theorem continuous_smoothedW (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {α : ℂ} (hα : 0 ≤ α.re) {N : ℝ} (hN : 32 ≤ N) :
    Continuous (fun v : ℝ => smoothedTwistW χ α (scaled N v)) := by
  have hx : 1 ≤ N / 20 := by linarith
  have hs := mangoldtWeight_summable hx
  unfold smoothedTwistW
  apply continuous_tsum (u := fun n => ‖mangoldtWeight (N / 20) n‖)
  · intro n
    unfold scaled rate
    fun_prop
  · exact hs
  · intro n v
    rw [mul_assoc (χ (n : ZMod q)), mul_assoc (χ (n : ZMod q)), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (by simpa only [mul_assoc] using norm_weightW_le hα hN v n)

theorem changeLevel_bound_W {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) {α : ℂ} (hα : 0 ≤ α.re) {N : ℝ} (hN : 32 ≤ N) (v : ℝ) :
    ‖smoothedTwistW (χ.changeLevel hd) α (scaled N v) - smoothedTwistW χ α (scaled N v)‖ ≤
      (Real.log q / Real.log 2) * (Real.log (N / 20) + 1) := by
  let w : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * (n : ℂ) ^ (-α) * Complex.exp (-(scaled N v * n))
  have hx : 1 ≤ N / 20 := by linarith
  have hw (n : ℕ) : ‖w n‖ ≤ ‖mangoldtWeight (N / 20) n‖ := norm_weightW_le hα hN v n
  have hs : Summable (fun n => ‖w n‖) :=
    (mangoldtWeight_summable hx).of_nonneg_of_le (fun _ => norm_nonneg _) hw
  have hunit (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) :
      Summable (fun n : ℕ => ψ (n : ZMod r) * w n) :=
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _))).of_norm
  have h1 := hunit q (χ.changeLevel hd)
  have h2 := hunit d χ
  have heq (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) :
      smoothedTwistW ψ α (scaled N v) = ∑' n : ℕ, ψ (n : ZMod r) * w n := by
    unfold smoothedTwistW w
    exact tsum_congr fun n => by ring
  rw [heq, heq, ← h1.tsum_sub h2]
  have hbm : ‖∑' n : ℕ, ((χ.changeLevel hd) (n : ZMod q) * w n - χ (n : ZMod d) * w n)‖ ≤
      badMass q (N / 20) := by
    apply (norm_tsum_le_tsum_norm (h1.sub h2).norm).trans
    apply (h1.sub h2).norm.tsum_le_tsum _ (badMass_summable q hx)
    intro n
    by_cases h : n.Coprime q
    · have hc : (χ.changeLevel hd) (n : ZMod q) = χ (n : ZMod d) := by
        simpa using χ.changeLevel_eq_cast_of_dvd' hd (show IsCoprime (n : ℤ) (q : ℤ) from h.cast)
      change ‖(χ.changeLevel hd) (n : ZMod q) * w n - χ (n : ZMod d) * w n‖ ≤
        if n.Coprime q then 0 else _
      rw [hc, sub_self, norm_zero, if_pos h]
    · have hz := MulChar.map_nonunit (χ.changeLevel hd) (mt (ZMod.isUnit_iff_coprime n q).mp h)
      simp only [hz, zero_mul, zero_sub, norm_neg, norm_mul, ite_eq_right h]
      calc
        ‖χ (n : ZMod d)‖ * ‖w n‖ ≤ 1 * ‖mangoldtWeight (N / 20) n‖ :=
          mul_le_mul (χ.norm_le_one _) (hw n) (norm_nonneg _) zero_le_one
        _ = _ := by rw [one_mul, damped_norm]
  exact hbm.trans (badMass_bound q hx)

theorem exp_inversion_W {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) :
    mellinInv 2 (gammaKernel z) v = Complex.exp (-(z * v)) := by
  let f := fun t : ℝ => Complex.exp (-(z * t))
  have hr (t : ℝ) : mellin f (vertical 2 t) = gammaKernel z (vertical 2 t) :=
    exp_hasMellin_right (by simp [vertical]) hz
  have hInt : MellinConvergent f 2 := by
    have hg : IntegrableOn (fun t : ℝ => t * Real.exp (-(z.re * t))) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ)) (b := z.re)
        (by norm_num) zero_lt_one hz
    apply hg.mono'
    · dsimp [f]; fun_prop
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    norm_num [f, smul_eq_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    rw [abs_of_pos ht]
  have hvInt : VerticalIntegrable (mellin f) 2 := by
    change Integrable (fun t : ℝ => mellin f (vertical 2 t))
    simp_rw [hr]
    exact gammaKernel_vertical_integrable hz (by norm_num) (by norm_num)
  have hh := mellinInv_mellin_eq 2 f hv hInt hvInt (by dsimp [f]; fun_prop)
  unfold mellinInv at hh ⊢
  simpa only [show ∀ t : ℝ, mellin f (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
    gammaKernel z (((2 : ℝ) : ℂ) + (t : ℂ) * I) from hr] using hh

theorem smoothedTwistW_eq_right_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {α z : ℂ} (hα : 0 ≤ α.re) (hz : 0 < z.re) :
    smoothedTwistW χ α z = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
      twistIntegrandW χ α z (vertical (2 + α.re) t) := by
  let σR : ℝ := 2 + α.re
  let a := fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : LSeriesSummable a (σR : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp [σR]; linarith)
  have hshift (t : ℝ) : vertical σR t - α = vertical 2 (t - α.im) := by
    apply Complex.ext <;> simp [vertical, σR]
  have hV : Integrable (fun t : ℝ => gammaKernelW α z (vertical σR t)) := by
    have hbase := (gammaKernel_vertical_integrable hz (σ := 2) (by norm_num) (by norm_num)).comp_sub_right α.im
    exact hbase.congr (Eventually.of_forall fun t => by
      dsimp only [Function.comp_apply, gammaKernelW, vertical]
      congr 1
      apply Complex.ext <;> simp [σR])
  let F := fun (n : ℕ) (t : ℝ) =>
    LSeries.term a (vertical σR t) n * gammaKernelW α z (vertical σR t)
  let b := fun n : ℕ => ‖LSeries.term a (σR : ℂ) n‖
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = b n * ‖gammaKernelW α z (vertical σR t)‖ := by
    simp [F, b, LSeries.norm_term_eq, vertical]
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) := by
    apply AEStronglyMeasurable.mul _ hV.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    simp only [LSeries.term_def₀ ha₀, vertical]
    fun_prop
  have hi (n : ℕ) : Integrable (F n) :=
    (hV.norm.const_mul (b n)).mono' (hmeas n) (Eventually.of_forall fun t => (hnorm n t).le)
  have hs : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact ha.norm.mul_right _
  have hsum (t : ℝ) : (∑' n, F n t) = twistIntegrandW χ α z (vertical σR t) := by
    rw [show (∑' n, F n t) = _ from tsum_mul_right]
    change LSeries a (vertical σR t) * _ = _
    have ht : 1 < (vertical σR t).re := by simp [vertical, σR]; linarith
    rw [twistIntegrandW, logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ht,
      DirichletCharacter.LFunction_eq_LSeries χ ht, ← neg_div,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ht]
    rfl
  have hsingle (n : ℕ) :
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, F n t) = a n * (n : ℂ) ^ (-α) * Complex.exp (-(z * n)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, ha₀]
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have he (t : ℝ) : F n t = (a n * (n : ℂ) ^ (-α)) *
        (((n : ℝ) : ℂ) ^ (-vertical 2 (t - α.im)) * gammaKernel z (vertical 2 (t - α.im))) := by
      have hv : vertical σR t = α + vertical 2 (t - α.im) := by
        rw [← hshift t]; ring
      simp only [F, LSeries.term_def₀ ha₀, gammaKernelW, hshift, Complex.ofReal_natCast]
      rw [hv, neg_add, Complex.cpow_add _ _ hnc]
      ring
    simp_rw [he]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ => ((n : ℝ) : ℂ) ^ (-vertical 2 u) * gammaKernel z (vertical 2 u)) α.im]
    have h := exp_inversion_W hz hp
    rw [← Complex.ofReal_natCast, ← h]
    unfold mellinInv
    rw [mul_smul_comm]
    rfl
  have h := (hasSum_integral_of_summable_integral_norm hi hs).const_smul (1 / (2 * Real.pi) : ℝ)
  simp_rw [hsingle, hsum] at h
  exact h.tsum_eq

theorem logDeriv_right_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv χ.LFunction s‖ ≤ M := by
  let a := fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)
  have ha : LSeriesSummable a 2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term a 2 n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro s hs
  have hs1 : 1 < s.re := by linarith
  have he : -logDeriv χ.LFunction s = LSeries a s := by
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1,
      DirichletCharacter.LFunction_eq_LSeries χ hs1, ← neg_div,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1]
    rfl
  rw [← norm_neg, he]
  have hss : LSeriesSummable a s := ha.of_re_le_re (by simpa using hs)
  apply (norm_tsum_le_tsum_norm hss.norm).trans
  apply hss.norm.tsum_le_tsum _ ha.norm
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [ite_eq_right hn, Complex.re_ofNat]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hden : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hn1 hs
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden

theorem twistIntegrandW_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) {α z : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2) (hz : 0 < z.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (1 / 2 + η) (2 + α.re), ∀ y : ℝ, 2 ≤ |y| →
      ‖twistIntegrandW χ α z ((x : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2) := by
  obtain ⟨K, hK, hG⟩ := gamma_strip_upper_sq hη (by linarith : η ≤ 2) (by norm_num)
  obtain ⟨MR, hMR, hR⟩ := logDeriv_right_bound χ
  have hzn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  let a : ℝ := z.re / ‖z‖
  have ha : 0 < a := div_pos hz hzn
  obtain ⟨KP, hKP, hPoly⟩ := GouPolynomialDecay.fourth_exp_decay ha
  let bz : ℝ := max (‖z‖ ^ (-η)) (‖z‖ ^ (-(2 : ℝ)))
  have hbz : 0 < bz := lt_of_lt_of_le (Real.rpow_pos_of_pos hzn _) (le_max_left _ _)
  let CL : ℝ := max (2 * GouLogDerivBound.ldC η * (q : ℝ)) MR + 1
  have hCL : 0 < CL := by
    have : 0 ≤ max (2 * GouLogDerivBound.ldC η * (q : ℝ)) MR :=
      le_max_of_le_right hMR
    linarith
  let Ctot : ℝ := CL * K * (1 + |α.im|) ^ 2 * bz * Real.exp (a * |α.im|) * KP
  refine ⟨Ctot, by positivity, ?_⟩
  intro x hx y hy
  let s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hsr : s.re = x := by simp [s]
  have hsi : s.im = y := by simp [s]
  have hld : ‖logDeriv χ.LFunction s‖ ≤ CL * (1 + |y|) := by
    by_cases hx2 : x ≤ 2
    · have hdist : 1 / 4 ≤ ‖s - 1‖ := by
        have hi := Complex.abs_im_le_norm (s - 1)
        rw [Complex.sub_im, hsi, Complex.one_im, sub_zero] at hi
        linarith
      have hl := GouLogDerivBound.logDeriv_strip χ hprim hGRH hη (by rw [hsr]; exact hx.1)
        (by rw [hsr]; exact hx2) hdist
      rw [hsi] at hl
      have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
      have hlog : Real.log ((q : ℝ) * (2 + |y|)) ≤ 2 * (q : ℝ) * (1 + |y|) := by
        have hh := Real.log_le_sub_one_of_pos (show 0 < (q : ℝ) * (2 + |y|) by positivity)
        nlinarith [mul_nonneg hq.le (abs_nonneg y)]
      have hC0 := GouLogDerivBound.ldC_pos hη
      have hle : 2 * GouLogDerivBound.ldC η * (q : ℝ) ≤ CL :=
        (le_max_left _ _).trans (by linarith)
      calc
        ‖logDeriv χ.LFunction s‖ ≤ GouLogDerivBound.ldC η * (2 * (q : ℝ) * (1 + |y|)) :=
          hl.trans (mul_le_mul_of_nonneg_left hlog hC0.le)
        _ = (2 * GouLogDerivBound.ldC η * (q : ℝ)) * (1 + |y|) := by ring
        _ ≤ CL * (1 + |y|) := mul_le_mul_of_nonneg_right hle (by positivity)
    · have h2 : 2 ≤ s.re := by rw [hsr]; linarith
      have hle : MR ≤ CL := (le_max_right _ _).trans (by linarith)
      calc
        ‖logDeriv χ.LFunction s‖ ≤ MR := hR s h2
        _ ≤ CL := hle
        _ ≤ CL * (1 + |y|) := le_mul_of_one_le_right hCL.le (by linarith [abs_nonneg y])
  have hure : η ≤ (s - α).re ∧ (s - α).re ≤ 2 := by
    simp only [Complex.sub_re, hsr]; constructor <;> linarith [hx.1, hx.2]
  have hg := hG (s - α) hure.1 hure.2
  have hg' : ‖Complex.Gamma (s - α)‖ ≤
      (K * (1 + |(s - α).im|) ^ 2) * Real.exp (-Real.pi * |(s - α).im| / 2) := by
    convert hg using 1; ring
  have hdamp := gammaKernel_damping hz (by positivity) hg'
  have hzpow : ‖z‖ ^ (-(s - α).re) ≤ bz := by
    rcases le_total 1 ‖z‖ with hN | hN
    · exact (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hure.1)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hzn hN (neg_le_neg hure.2)).trans (le_max_right _ _)
  have him : (s - α).im = y - α.im := by rw [Complex.sub_im, hsi]
  rw [him] at hdamp
  have hp1 : 1 + |y - α.im| ≤ (1 + |α.im|) * (1 + |y|) := by
    nlinarith [abs_sub y α.im, abs_nonneg y, abs_nonneg α.im]
  have htri : |y| - |α.im| ≤ |y - α.im| := by
    have hh := abs_add_le (y - α.im) α.im
    have he : y - α.im + α.im = y := by ring
    rw [he] at hh; linarith
  have hexp : Real.exp (-a * |y - α.im|) ≤ Real.exp (a * |α.im|) * Real.exp (-a * |y|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hker : ‖gammaKernelW α z s‖ ≤
      K * (1 + |α.im|) ^ 2 * bz * Real.exp (a * |α.im|) * (1 + |y|) ^ 2 * Real.exp (-a * |y|) := by
    unfold gammaKernelW
    calc
      ‖gammaKernel z (s - α)‖
          ≤ K * (1 + |y - α.im|) ^ 2 * ‖z‖ ^ (-(s - α).re) * Real.exp (-a * |y - α.im|) := by
        simpa only [a, neg_mul] using hdamp
      _ ≤ K * ((1 + |α.im|) * (1 + |y|)) ^ 2 * bz *
          (Real.exp (a * |α.im|) * Real.exp (-a * |y|)) := by gcongr
      _ = _ := by ring
  have h4 : (1 + |y|) ^ 3 ≤ (1 + |y|) ^ 4 :=
    pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by omega)
  have hpd := hPoly y (by linarith)
  rw [twistIntegrandW, norm_mul, norm_neg]
  calc
    ‖logDeriv χ.LFunction s‖ * ‖gammaKernelW α z s‖
        ≤ (CL * (1 + |y|)) * (K * (1 + |α.im|) ^ 2 * bz * Real.exp (a * |α.im|) *
          (1 + |y|) ^ 2 * Real.exp (-a * |y|)) :=
      mul_le_mul hld hker (norm_nonneg _) (by positivity)
    _ = CL * K * (1 + |α.im|) ^ 2 * bz * Real.exp (a * |α.im|) *
        ((1 + |y|) ^ 3 * Real.exp (-a * |y|)) := by ring
    _ ≤ CL * K * (1 + |α.im|) ^ 2 * bz * Real.exp (a * |α.im|) *
        ((1 + |y|) ^ 4 * Real.exp (-a * |y|)) := by gcongr
    _ ≤ CL * K * (1 + |α.im|) ^ 2 * bz * Real.exp (a * |α.im|) * (KP / (1 + y ^ 2)) :=
      mul_le_mul_of_nonneg_left hpd (by positivity)
    _ = Ctot / (1 + y ^ 2) := by dsimp [Ctot]; ring

theorem twistIntegrandW_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1 / 2)
    {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≠ 1) {α z : ℂ} (hα : α.re < σ) (hz : 0 < z.re) :
    Continuous (fun t : ℝ => twistIntegrandW χ α z (vertical σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s := vertical σ t
  have hsr : s.re = σ := by simp [s, vertical]
  have hne : s ≠ 1 := by intro h; rw [h] at hsr; exact hσ1 (by simpa using hsr.symm)
  have hL : χ.LFunction s ≠ 0 := by
    intro h0
    by_cases h1 : s.re < 1
    · have := hGRH s (by rw [hsr]; linarith) h1 h0
      rw [hsr] at this; linarith
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne) (not_lt.mp h1) h0
  have han : AnalyticAt ℂ χ.LFunction s := by
    have h : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
      (show DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) from fun w hw =>
        (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt).analyticOnNhd
        isOpen_compl_singleton
    exact h s hne
  have hW : AnalyticAt ℂ (gammaKernelW α z) s :=
    (gammaKernel_analyticAt hz (by simp only [Complex.sub_re, hsr]; linarith)).comp
      (analyticAt_id.sub analyticAt_const)
  have hA : AnalyticAt ℂ (twistIntegrandW χ α z) s := (han.deriv.div han hL).neg.mul hW
  exact hA.continuousAt.comp (f := fun u : ℝ => vertical σ u) (by unfold vertical; fun_prop)

set_option maxHeartbeats 1200000 in
theorem smoothedTwistW_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) {α z : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2)
    (hz : 0 < z.re) :
    Integrable (fun t : ℝ => twistIntegrandW χ α z (vertical (1 / 2 + η) t)) ∧
    smoothedTwistW χ α z - (if χ = 1 then gammaKernel z (1 - α) else 0) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, twistIntegrandW χ α z (vertical (1 / 2 + η) t) := by
  let a : ℝ := 1 / 2 + η
  let b : ℝ := 2 + α.re
  let F : ℂ → ℂ := twistIntegrandW χ α z
  let W : ℂ → ℂ := gammaKernelW α z
  obtain ⟨C, hC, hdec⟩ := twistIntegrandW_decay χ hprim hGRH hη hη' hα0 hα1 hz
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hW_an (s : ℂ) (hs : a ≤ s.re) : AnalyticAt ℂ W s :=
    (gammaKernel_analyticAt hz (by simp only [Complex.sub_re]; dsimp [a] at hs; linarith)).comp
      (analyticAt_id.sub analyticAt_const)
  have hIa : Integrable (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I)) :=
    GouPolynomialDecay.integrable_of_decay
      (twistIntegrandW_continuous χ hGRH (by dsimp [a]; linarith) ha1.ne (by dsimp [a]; linarith) hz)
      (fun y hy => hdec a ⟨le_rfl, by dsimp [a, b]; linarith⟩ y hy)
  have hIb : Integrable (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I)) :=
    GouPolynomialDecay.integrable_of_decay
      (twistIntegrandW_continuous χ hGRH (by dsimp [b]; linarith) hb1.ne' (by dsimp [b]; linarith) hz)
      (fun y hy => hdec b ⟨by dsimp [a, b]; linarith, le_rfl⟩ y hy)
  have hshift : (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)) +
        (2 * (Real.pi : ℂ)) * (if χ = 1 then gammaKernel z (1 - α) else 0) := by
    by_cases hχ : χ = 1
    · subst χ
      let L1 : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ q
      let g : ℂ → ℂ := fun s => -logDeriv L1 s * W s + dslope W 1 s
      have hL1_an (s : ℂ) : AnalyticAt ℂ L1 s :=
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).analyticAt s
      have hL1_ne (s : ℂ) (hs : a ≤ s.re) : L1 s ≠ 0 := by
        by_cases hs1 : s = 1
        · subst hs1; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
        · have he : L1 s = (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s :=
            Function.update_of_ne hs1 _ _
          rw [he]
          refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
          intro h0
          by_cases hlt : s.re < 1
          · have := hGRH s (by dsimp [a] at hs; linarith) hlt h0
            dsimp [a] at hs; linarith
          · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q)
              (.inr hs1) (not_lt.mp hlt) h0
      have hg_an (s : ℂ) (hs : a ≤ s.re) : AnalyticAt ℂ g s :=
        (((hL1_an s).deriv.div (hL1_an s) (hL1_ne s hs)).neg.mul (hW_an s hs)).add
          ((hW_an s hs).dslope 1)
      have hfg (s : ℂ) (hs0 : a ≤ s.re) (_ : s.re ≤ b) (hs1 : s ≠ 1) :
          F s = g s + gammaKernel z (1 - α) / (s - 1) := by
        have hLne : (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
          have h1 := hL1_ne s hs0
          have he : L1 s = (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s :=
            Function.update_of_ne hs1 _ _
          rw [he] at h1
          exact right_ne_zero_of_mul h1
        have hL1_eq : L1 s = (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s :=
          Function.update_of_ne hs1 _ _
        have hL1_deriv : deriv L1 s =
            (s - 1) * deriv (1 : DirichletCharacter ℂ q).LFunction s +
              (1 : DirichletCharacter ℂ q).LFunction s := by
          simpa [L1] using DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1
        have hdsl : dslope W 1 s = (W s - W 1) / (s - 1) := by
          rw [dslope_of_ne _ hs1, slope_def_field]
        have hW1 : W 1 = gammaKernel z (1 - α) := rfl
        have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        dsimp only [F, g, twistIntegrandW]
        rw [logDeriv_apply, logDeriv_apply, hL1_deriv, hL1_eq, hdsl, hW1]
        field_simp [hsub, hLne]
        ring
      have hh := GouContourBase.vertical_integral_eq_of_simplePole
        (f := F) (g := g) (p := 1) (r := gammaKernel z (1 - α)) (A := 2)
        (by simpa using ha1) (by simpa using hb1) hC.le
        (fun s hs => (hg_an s hs.1).continuousAt.continuousWithinAt)
        (fun s hs _ _ => (hg_an s hs.le).differentiableAt)
        hfg hIa hIb hdec
      simpa only [ite_true] using hh
    · have hF_an (s : ℂ) (hs : a ≤ s.re) : AnalyticAt ℂ F s := by
        have hL : AnalyticAt ℂ χ.LFunction s :=
          (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
        have hLne : χ.LFunction s ≠ 0 := by
          intro h0
          by_cases hlt : s.re < 1
          · have := hGRH s (by dsimp [a] at hs; linarith) hlt h0
            dsimp [a] at hs; linarith
          · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hlt) h0
        exact (hL.deriv.div hL hLne).neg.mul (hW_an s hs)
      have hh := GouContourBase.vertical_integral_eq_of_simplePole
        (f := F) (g := F) (p := 1) (r := 0) (A := 2)
        (by simpa using ha1) (by simpa using hb1) hC.le
        (fun s hs => (hF_an s hs.1).continuousAt.continuousWithinAt)
        (fun s hs _ _ => (hF_an s hs.le).differentiableAt)
        (fun _ _ _ _ => by simp) hIa hIb hdec
      simpa only [hχ, ite_false] using hh
  refine ⟨hIa, ?_⟩
  rw [smoothedTwistW_eq_right_integral χ hα0 hz]
  change (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) - _ =
    (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)
  rw [hshift, Complex.real_smul, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set A := ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)
  set m := if χ = 1 then gammaKernel z (1 - α) else 0
  push_cast
  field_simp [hpi]
  ring

theorem primitive_scaled_bound_W (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ α : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 →
      ∀ N v : ℝ, 32 ≤ N → |v| ≤ 2 * Real.pi →
        ‖smoothedTwistW χ α (scaled N v) -
            (if χ = 1 then gammaKernel (scaled N v) (1 - α) else 0)‖ ≤
          B * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) := by
  obtain ⟨KG, hKG, hG⟩ := gamma_strip_upper hη (show η ≤ 1 / 2 + η by linarith) (by linarith)
  let I0 : ℝ := ∫ t : ℝ, (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 3) * |t|)
  have hI0_int : Integrable (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 3) * |t|)) := by
    simpa only [neg_mul] using GouGammaPairIntegrable.poly_exp_integrable (show 0 < Real.pi / 3 by positivity)
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun t => by positivity
  let Cld : ℝ := GouLogDerivBound.ldC η
  have hCld : 0 < Cld := GouLogDerivBound.ldC_pos hη
  refine ⟨Cld * KG * (1 + I0), by positivity, ?_⟩
  intro q _ χ hp α hα0 hα1 N v hN hv
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hz : 0 < (scaled N v).re := by rw [scaled_re hN0]; positivity
  obtain ⟨hInt, heq⟩ := smoothedTwistW_line χ hp (hGRH q χ) hη (by linarith) hα0 hα1 hz
  rw [heq, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hpi_le : (1 / (2 * Real.pi) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hpt (t : ℝ) :
      ‖twistIntegrandW χ α (scaled N v) (vertical (1 / 2 + η) (t + α.im))‖ ≤
        Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) *
          ((1 + |t|) ^ 2 * Real.exp (-(Real.pi / 3) * |t|)) := by
    let s : ℂ := vertical (1 / 2 + η) (t + α.im)
    let u : ℂ := s - α
    have hsr : s.re = 1 / 2 + η := by simp [s, vertical]
    have hsi : s.im = t + α.im := by simp [s, vertical]
    have hur : u.re = 1 / 2 + η - α.re := by simp [u, hsr]
    have hui : u.im = t := by simp [u, hsi]
    have hdist : 1 / 4 ≤ ‖s - 1‖ := by
      have hh := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsr, Complex.one_re, abs_of_neg (by linarith)] at hh
      linarith
    have hld := GouLogDerivBound.logDeriv_strip χ hp (hGRH q χ) hη (by rw [hsr]) (by rw [hsr]; linarith) hdist
    rw [hsi] at hld
    have hlog_le : Real.log ((q : ℝ) * (2 + |t + α.im|)) ≤
        (Real.log (4 * (q : ℝ)) + 2 + |α.im|) * (1 + |t|) := by
      have h1 : Real.log ((q : ℝ) * (2 + |t + α.im|)) =
          Real.log (q : ℝ) + Real.log (2 + |t + α.im|) :=
        Real.log_mul (by positivity) (by positivity)
      have h2 : Real.log (q : ℝ) ≤ Real.log (4 * (q : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have h3 : Real.log (2 + |t + α.im|) ≤ 1 + |t + α.im| := by
        have := Real.log_le_sub_one_of_pos (show 0 < 2 + |t + α.im| by positivity)
        linarith
      have h4 : |t + α.im| ≤ |t| + |α.im| := abs_add_le t α.im
      have h5 : 0 ≤ Real.log (4 * (q : ℝ)) := Real.log_nonneg (by linarith)
      nlinarith [abs_nonneg t, abs_nonneg α.im]
    have hga := hG u (by rw [hur]; linarith) (by rw [hur]; linarith)
    rw [hui] at hga
    have hrate := rate_power_bound hv u (by rw [hur]; linarith)
    rw [hui] at hrate
    have hNpow : N ^ u.re ≤ N ^ (1 / 2 + η) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hur]; linarith)
    have hexp : Real.exp (-(Real.pi / 2) * |t|) * Real.exp (Real.pi / 6 * |t|) =
        Real.exp (-(Real.pi / 3) * |t|) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlog_nonneg : 0 ≤ Real.log (4 * (q : ℝ)) + 2 + |α.im| := by
      have := Real.log_nonneg (show 1 ≤ 4 * (q : ℝ) by linarith)
      linarith [abs_nonneg α.im]
    change ‖-logDeriv χ.LFunction s * (Complex.Gamma u * (scaled N v) ^ (-u))‖ ≤ _
    rw [GouMellinLaplace.scaled_power hN0, norm_mul, norm_neg, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    calc
      ‖logDeriv χ.LFunction s‖ * (‖Complex.Gamma u‖ * (N ^ u.re * ‖rate v ^ (-u)‖))
          ≤ (Cld * ((Real.log (4 * (q : ℝ)) + 2 + |α.im|) * (1 + |t|))) *
            ((KG * (1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) *
              (N ^ (1 / 2 + η) * Real.exp (Real.pi / 6 * |t|))) := by
        gcongr
        exact hld.trans (mul_le_mul_of_nonneg_left hlog_le hCld.le)
      _ = Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) *
          ((1 + |t|) ^ 2 * (Real.exp (-(Real.pi / 2) * |t|) * Real.exp (Real.pi / 6 * |t|))) := by
          ring
      _ = _ := by rw [hexp]
  have hint_bound : ‖∫ y : ℝ, twistIntegrandW χ α (scaled N v) (vertical (1 / 2 + η) y)‖ ≤
      Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) * I0 := by
    rw [← integral_add_right_eq_self (fun y : ℝ =>
      twistIntegrandW χ α (scaled N v) (vertical (1 / 2 + η) y)) α.im]
    calc
      _ ≤ ∫ t : ℝ, ‖twistIntegrandW χ α (scaled N v) (vertical (1 / 2 + η) (t + α.im))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) *
            ((1 + |t|) ^ 2 * Real.exp (-(Real.pi / 3) * |t|)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hI0_int.const_mul _) (Eventually.of_forall hpt)
      _ = Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) * I0 :=
        integral_const_mul _ _
  have hlog_nn : 0 ≤ Real.log (4 * (q : ℝ)) + 2 + |α.im| := by
    have := Real.log_nonneg (show 1 ≤ 4 * (q : ℝ) by linarith)
    linarith [abs_nonneg α.im]
  calc
    (1 / (2 * Real.pi)) * ‖∫ y : ℝ, twistIntegrandW χ α (scaled N v) (vertical (1 / 2 + η) y)‖
        ≤ 1 * (Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) * I0) :=
      mul_le_mul hpi_le hint_bound (norm_nonneg _) zero_le_one
    _ ≤ Cld * KG * (1 + I0) * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) := by
      have hnn : 0 ≤ Cld * KG * N ^ (1 / 2 + η) * (Real.log (4 * (q : ℝ)) + 2 + |α.im|) := by
        positivity
      nlinarith

def fullPairsW (N : ℕ) [NeZero N] (α β z : ℂ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, χ (-1) * smoothedTwistW χ α z * smoothedTwistW χ⁻¹ β z

def pairsW (q : ℕ) (α β z : ℂ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive),
      ψ (-1) * smoothedTwistW ψ α z * smoothedTwistW ψ⁻¹ β z

theorem pairsW_eq (q : ℕ) [NeZero q] (α β z : ℂ) :
    pairsW q α β z =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive),
        ψ (-1) * smoothedTwistW ψ α z * smoothedTwistW ψ⁻¹ β z := by
  rw [pairsW, dif_neg (NeZero.ne q)]

theorem fullPairsW_continuous (N : ℕ) [NeZero N] {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re)
    (hN : 32 ≤ N) : Continuous (fun p : ℝ × ℝ => fullPairsW N α β (scaled N (freq p))) := by
  unfold fullPairsW
  apply continuous_finsetSum
  intro χ _
  have hf : Continuous freq := by unfold freq; fun_prop
  exact (continuous_const.mul ((continuous_smoothedW N χ hα (by exact_mod_cast hN)).comp hf)).mul
    ((continuous_smoothedW N χ⁻¹ hβ (by exact_mod_cast hN)).comp hf)

theorem pairsW_continuous (N q : ℕ) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) (hN : 32 ≤ N) :
    Continuous (fun p : ℝ × ℝ => pairsW q α β (scaled N (freq p))) := by
  by_cases hq : q = 0
  · simp only [hq, pairsW, dif_pos rfl]; exact continuous_const
  · letI : NeZero q := ⟨hq⟩
    simp only [pairsW_eq]
    apply continuous_finsetSum
    intro χ _
    have hf : Continuous freq := by unfold freq; fun_prop
    exact (continuous_const.mul ((continuous_smoothedW q χ hα (by exact_mod_cast hN)).comp hf)).mul
      ((continuous_smoothedW q χ⁻¹ hβ (by exact_mod_cast hN)).comp hf)

def envelopeW (B η N t : ℝ) : ℝ := B * N ^ (1 / 2 + η) * (Real.log (4 * N) + 2 + t)

theorem envelopeW_nonneg {B η N t : ℝ} (hB : 0 ≤ B) (hN : 32 ≤ N) (ht : 0 ≤ t) :
    0 ≤ envelopeW B η N t := by
  have hl := Real.log_nonneg (show 1 ≤ 4 * N by linarith)
  unfold envelopeW
  positivity

theorem all_induction_bound_W (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ B Kp : ℝ, 0 < B ∧ 0 < Kp ∧ ∀ (N : ℕ) [NeZero N], 32 ≤ N →
      ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ∀ v : ℝ, |v| ≤ 2 * Real.pi →
        ‖fullPairsW N α β (scaled N v) - ∑ q ∈ N.divisors, pairsW q α β (scaled N v)‖ ≤
          (N.totient : ℝ) * omission N * (2 * envelopeW B η N |α.im| + omission N) +
            2 * Kp * omission N * N := by
  obtain ⟨B, hB, hb⟩ := primitive_scaled_bound_W hGRH hη hη1
  obtain ⟨Kp, hKp, hPole⟩ := principalPole_bound
  refine ⟨B, Kp, hB, hKp, ?_⟩
  intro N _ hN α β hα0 hα1 hβ0 hβ1 him v hv
  have hNR : 32 ≤ (N : ℝ) := by exact_mod_cast hN
  have hβim : |β.im| = |α.im| := by
    have : β.im = -α.im := by linarith
    rw [this, abs_neg]
  have hD := omission_nonneg hNR
  have hE := envelopeW_nonneg (η := η) hB.le hNR (abs_nonneg α.im)
  have hprim_bd (q : ℕ) [NeZero q] (hqN : q ≤ N) (ψ : DirichletCharacter ℂ q) (hp : ψ.IsPrimitive)
      (γ : ℂ) (hγ0 : 0 ≤ γ.re) (hγ1 : γ.re ≤ 1 / 2) (hγim : |γ.im| = |α.im|) :
      ‖smoothedTwistW ψ γ (scaled N v)‖ ≤
        envelopeW B η N |α.im| + (if q = 1 then Kp * (N : ℝ) else 0) := by
    have hh := hb q ψ hp γ hγ0 hγ1 N v hNR hv
    rw [hγim] at hh
    have hl : Real.log (4 * (q : ℝ)) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by have := NeZero.pos q; positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqN) (by norm_num))
    have hpole_bd : ‖(if ψ = 1 then gammaKernel (scaled N v) (1 - γ) else 0)‖ ≤
        if q = 1 then Kp * (N : ℝ) else 0 := by
      by_cases hψ : ψ = 1
      · have hq1 : q = 1 := by simpa [hψ, DirichletCharacter.conductor_one] using hp.symm
        simp only [hψ, hq1, ite_true]
        exact hPole γ hγ0 hγ1 N v hNR hv
      · simp only [hψ, ite_false, norm_zero]
        split_ifs <;> positivity
    exact (norm_le_norm_sub_add (smoothedTwistW ψ γ (scaled N v)) _).trans
      (add_le_add (hh.trans (by unfold envelopeW; gcongr)) hpole_bd)
  unfold fullPairsW
  rw [← sum_induced N, ← Finset.sum_sub_distrib]
  have hqterm (q : ℕ) (hq : q ∈ N.divisors) :
      ‖inducedSum N (fun χ => χ (-1) * smoothedTwistW χ α (scaled N v) *
          smoothedTwistW χ⁻¹ β (scaled N v)) q - pairsW q α β (scaled N v)‖ ≤
        (count q : ℝ) * omission N * (2 * envelopeW B η N |α.im| + omission N) +
          (if q = 1 then 2 * Kp * omission N * (N : ℝ) else 0) := by
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    have hd := Nat.dvd_of_mem_divisors hq
    have hqN := Nat.le_of_dvd (NeZero.pos N) hd
    rw [inducedSum, dif_pos hd, pairsW_eq, ← Finset.sum_sub_distrib]
    have hP0 : 0 ≤ (if q = 1 then Kp * (N : ℝ) else 0) := by split_ifs <;> positivity
    have hsum_le :
        ‖∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive),
          ((ψ.changeLevel hd) (-1) * smoothedTwistW (ψ.changeLevel hd) α (scaled N v) *
              smoothedTwistW (ψ.changeLevel hd)⁻¹ β (scaled N v) -
            ψ (-1) * smoothedTwistW ψ α (scaled N v) * smoothedTwistW ψ⁻¹ β (scaled N v))‖ ≤
          (count q : ℝ) * omission N * (2 * (envelopeW B η N |α.im| +
            (if q = 1 then Kp * (N : ℝ) else 0)) + omission N) := by
      calc
        _ ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive),
            omission N * (2 * (envelopeW B η N |α.im| +
              (if q = 1 then Kp * (N : ℝ) else 0)) + omission N) := by
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro ψ hψ
          have hp := (Finset.mem_filter.mp hψ).2
          have he : (ψ.changeLevel hd) (-1) * smoothedTwistW (ψ.changeLevel hd) α (scaled N v) *
                smoothedTwistW (ψ.changeLevel hd)⁻¹ β (scaled N v) -
              ψ (-1) * smoothedTwistW ψ α (scaled N v) * smoothedTwistW ψ⁻¹ β (scaled N v) =
              ψ (-1) * (smoothedTwistW (ψ.changeLevel hd) α (scaled N v) *
                smoothedTwistW (ψ⁻¹.changeLevel hd) β (scaled N v) -
                smoothedTwistW ψ α (scaled N v) * smoothedTwistW ψ⁻¹ β (scaled N v)) := by
            rw [GouDelta.level_neg_one, MonoidHom.map_inv]
            ring
          rw [he, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans
            (product_difference hD (add_nonneg hE hP0)
              (changeLevel_bound_W hd ψ hα0 hNR v)
              (changeLevel_bound_W hd ψ⁻¹ hβ0 hNR v)
              (hprim_bd q hqN ψ hp α hα0 hα1 rfl)
              (hprim_bd q hqN ψ⁻¹ hp.inv β hβ0 hβ1 hβim))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, count_eq]; ring
    apply hsum_le.trans_eq
    by_cases hq1 : q = 1
    · simp [hq1, count]; ring
    · simp [hq1]
  calc
    _ ≤ ∑ q ∈ N.divisors, ((count q : ℝ) * omission N * (2 * envelopeW B η N |α.im| + omission N) +
          (if q = 1 then 2 * Kp * omission N * (N : ℝ) else 0)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hqterm)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have hc : (∑ q ∈ N.divisors, (count q : ℝ)) = N.totient := by
        have hh := congrArg Complex.re (count_sum N)
        simpa using hh
      rw [hc]
      simp [Nat.one_mem_divisors.mpr (NeZero.ne N)]

theorem integrated_induction_W (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ B Kp : ℝ, 0 < B ∧ 0 < Kp ∧ ∀ (N : ℕ) [NeZero N], 32 ≤ N →
      ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        ‖average (fun p => fullPairsW N α β (scaled N (freq p))) -
            average (fun p => ∑ q ∈ N.divisors, pairsW q α β (scaled N (freq p)))‖ ≤
          Real.exp 20 * ((N.totient : ℝ) * omission N * (2 * envelopeW B η N |α.im| + omission N) +
            2 * Kp * omission N * N) := by
  obtain ⟨B, Kp, hB, hKp, hb⟩ := all_induction_bound_W hGRH hη hη1
  refine ⟨B, Kp, hB, hKp, ?_⟩
  intro N _ hN α β hα0 hα1 hβ0 hβ1 him
  rw [GouAveraging.average_sub (fullPairsW_continuous N hα0 hβ0 hN)
    (continuous_finsetSum _ (fun q _ => pairsW_continuous N q hα0 hβ0 hN))]
  apply average_bound
  filter_upwards [freq_bound_ae] with p hp
  exact hb N hN α β hα0 hα1 hβ0 hβ1 him (freq p) hp

def weightedConv (N : ℕ) (α β : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (N - 1),
    (vonMangoldt m : ℂ) * (vonMangoldt (N - m) : ℂ) *
      (m : ℂ) ^ (-α) * ((N - m : ℕ) : ℂ) ^ (-β)

def weightedCoprimeConv (N : ℕ) (α β : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1),
    if (N - m).Coprime N then
      (vonMangoldt m : ℂ) * (vonMangoldt (N - m) : ℂ) *
        (m : ℂ) ^ (-α) * ((N - m : ℕ) : ℂ) ^ (-β)
    else 0

theorem weightedConv_eq_range {N : ℕ} (hN : 2 ≤ N) (α β : ℂ) :
    weightedConv N α β = ∑ m ∈ Finset.range (N + 1),
      (vonMangoldt m : ℂ) * (vonMangoldt (N - m) : ℂ) *
        (m : ℂ) ^ (-α) * ((N - m : ℕ) : ℂ) ^ (-β) := by
  unfold weightedConv
  apply Finset.sum_subset
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m hm hnot
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    have hcase : m = 0 ∨ m = N := by omega
    rcases hcase with rfl | rfl
    · simp
    · simp

theorem noncoprime_diff_W {N : ℕ} (hN : 2 ≤ N) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    ‖weightedConv N α β - weightedCoprimeConv N α β‖ ≤
      Real.log N * (Real.log N / Real.log 2 * Real.log N) := by
  rw [weightedConv_eq_range hN, weightedCoprimeConv, ← Finset.sum_sub_distrib]
  have h1 : ‖∑ m ∈ Finset.range (N + 1),
      ((vonMangoldt m : ℂ) * (vonMangoldt (N - m) : ℂ) * (m : ℂ) ^ (-α) * ((N - m : ℕ) : ℂ) ^ (-β) -
        if (N - m).Coprime N then
          (vonMangoldt m : ℂ) * (vonMangoldt (N - m) : ℂ) * (m : ℂ) ^ (-α) * ((N - m : ℕ) : ℂ) ^ (-β)
        else 0)‖ ≤
      GouNoncoprime.convolution N - GouExactCharacter.coprimeConvolution N := by
    rw [GouNoncoprime.convolution, GouExactCharacter.coprimeConvolution, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro m _
    split_ifs with hcop
    · simp
    · rw [sub_zero, sub_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hnm0 : N - m = 0
        · rw [hnm0]; simp
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
            abs_of_nonneg vonMangoldt_nonneg]
          have hma := norm_cpow_neg_le_one hα hm0
          have hnb := norm_cpow_neg_le_one hβ hnm0
          calc
            vonMangoldt m * vonMangoldt (N - m) * ‖(m : ℂ) ^ (-α)‖ * ‖((N - m : ℕ) : ℂ) ^ (-β)‖
                ≤ vonMangoldt m * vonMangoldt (N - m) * 1 * 1 := by gcongr
            _ = _ := by ring
  exact h1.trans (GouNoncoprime.convolution_difference N (by omega)).2

theorem exact_character_average_W (N : ℕ) [NeZero N] (hN : 32 ≤ N)
    {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    average (fun p => fullPairsW N α β (scaled N (freq p))) =
      (N.totient : ℂ) * weightedCoprimeConv N α β := by
  have hNR : 32 ≤ (N : ℝ) := by exact_mod_cast hN
  let termW : ∀ (χ : DirichletCharacter ℂ N) (γ : ℂ), (ℝ × ℝ) → ℕ → ℂ := fun χ γ p n =>
    χ (n : ZMod N) * (vonMangoldt n : ℂ) * (n : ℂ) ^ (-γ) * Complex.exp (-(scaled N (freq p) * n))
  let pairTermW : (ℝ × ℝ) → ℕ × ℕ → ℂ := fun p k =>
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * termW χ α p k.1 * termW χ⁻¹ β p k.2
  have htnorm (χ : DirichletCharacter ℂ N) (γ : ℂ) (hγ : 0 ≤ γ.re) (p : ℝ × ℝ) (n : ℕ) :
      ‖termW χ γ p n‖ ≤ ‖mangoldtWeight ((N : ℝ) / 20) n‖ := by
    dsimp [termW]
    rw [mul_assoc (χ (n : ZMod N)), mul_assoc (χ (n : ZMod N)), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (by simpa only [mul_assoc] using norm_weightW_le hγ hNR (freq p) n)
  have htsum (χ : DirichletCharacter ℂ N) (γ : ℂ) (hγ : 0 ≤ γ.re) (p : ℝ × ℝ) :
      Summable (fun n => ‖termW χ γ p n‖) :=
    (mangoldtWeight_summable (show 1 ≤ (N : ℝ) / 20 by linarith)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (htnorm χ γ hγ p)
  have hseries (p : ℝ × ℝ) : fullPairsW N α β (scaled N (freq p)) = ∑' k : ℕ × ℕ, pairTermW p k := by
    have hs (χ : DirichletCharacter ℂ N) :
        Summable (fun k : ℕ × ℕ => χ (-1) * termW χ α p k.1 * termW χ⁻¹ β p k.2) := by
      have hh := ((htsum χ α hα p).mul_norm (htsum χ⁻¹ β hβ p)).of_norm.mul_left (χ (-1))
      simpa only [mul_assoc] using hh
    dsimp [pairTermW, fullPairsW]
    rw [Summable.tsum_finsetSum (fun χ _ => hs χ)]
    apply Finset.sum_congr rfl
    intro χ _
    rw [show (fun k : ℕ × ℕ => χ (-1) * termW χ α p k.1 * termW χ⁻¹ β p k.2) =
        (fun k => χ (-1) * (termW χ α p k.1 * termW χ⁻¹ β p k.2)) by funext k; ring,
      tsum_mul_left,
      ← tsum_mul_tsum_of_summable_norm (htsum χ α hα p) (htsum χ⁻¹ β hβ p)]
    simp only [smoothedTwistW, termW, mul_assoc]
  have hptcont (k : ℕ × ℕ) : Continuous (fun p => pairTermW p k) := by
    dsimp [pairTermW, termW]
    unfold scaled rate freq
    fun_prop
  have hptbd (p : ℝ × ℝ) (k : ℕ × ℕ) :
      ‖pairTermW p k‖ ≤ (N.totient : ℝ) * ‖mangoldtWeight ((N : ℝ) / 20) k.1‖ *
        ‖mangoldtWeight ((N : ℝ) / 20) k.2‖ := by
    dsimp [pairTermW]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ N,
            ‖mangoldtWeight ((N : ℝ) / 20) k.1‖ * ‖mangoldtWeight ((N : ℝ) / 20) k.2‖ := by
        apply Finset.sum_le_sum
        intro χ _
        rw [norm_mul, norm_mul]
        exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
          (htnorm χ α hα p k.1)) (htnorm χ⁻¹ β hβ p k.2) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        ring
  have hptavg (k : ℕ × ℕ) :
      average (fun p => pairTermW p k) =
        if k.1 + k.2 = N then
          (N.totient : ℂ) * (if k.2.Coprime N then
            (vonMangoldt k.1 : ℂ) * (vonMangoldt k.2 : ℂ) * (k.1 : ℂ) ^ (-α) * (k.2 : ℂ) ^ (-β)
          else 0)
        else 0 := by
    have he (p : ℝ × ℝ) : pairTermW p k =
        ((∑ χ : DirichletCharacter ℂ N, χ (-1) * χ (k.1 : ZMod N) * χ⁻¹ (k.2 : ZMod N)) *
          (vonMangoldt k.1 : ℂ) * (vonMangoldt k.2 : ℂ) * (k.1 : ℂ) ^ (-α) * (k.2 : ℂ) ^ (-β)) *
          Complex.exp (-(scaled N (freq p) * ((k.1 + k.2 : ℕ) : ℂ))) := by
      dsimp [pairTermW, termW]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Nat.cast_add, mul_add, neg_add, Complex.exp_add]
      ring
    simp_rw [he, GouOrthogonality.parity_sum]
    have hav (c : ℂ) (f : (ℝ × ℝ) → ℂ) : average (fun p => c * f p) = c * average f := by
      unfold GouAveraging.average
      simp_rw [mul_left_comm (phase _) c]
      rw [integral_const_mul]
      ring
    rw [hav]
    have havg := average_exp (N : ℝ) ((k.1 + k.2 : ℕ) : ℝ)
    simp only [Complex.ofReal_natCast] at havg
    rw [havg]
    have hsel := GouExactSelector.select_multiple (m := k.1) (n := k.2) (NeZero.pos N)
    have hz := congrArg (fun x : ℝ => if k.2.Coprime N then
      (N.totient : ℂ) * (vonMangoldt k.1 : ℂ) * (vonMangoldt k.2 : ℂ) *
        (k.1 : ℂ) ^ (-α) * (k.2 : ℂ) ^ (-β) * (x : ℂ) else 0) hsel
    split_ifs at hz ⊢ <;> simp_all <;> ring
  have hs := mangoldtWeight_summable (show 1 ≤ (N : ℝ) / 20 by linarith)
  have hp := ((hs.mul_norm hs).mul_left (N.totient : ℝ))
  simp only [norm_mul, mul_assoc] at hp
  simp_rw [hseries]
  rw [average_tsum (fun k p => pairTermW p k)
    (fun k => (N.totient : ℝ) * ‖mangoldtWeight ((N : ℝ) / 20) k.1‖ *
      ‖mangoldtWeight ((N : ℝ) / 20) k.2‖)
    hptcont (by simpa only [mul_assoc] using hp)
    (fun k => Eventually.of_forall fun p => hptbd p k)]
  simp_rw [hptavg]
  rw [GouExactCharacter.pair_tsum N (fun m n => (N.totient : ℂ) *
    (if n.Coprime N then (vonMangoldt m : ℂ) * (vonMangoldt n : ℂ) * (m : ℂ) ^ (-α) * (n : ℂ) ^ (-β) else 0)),
    ← Finset.mul_sum]
  rfl

end
end GouComplexWeights
