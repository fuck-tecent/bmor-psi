import Conjectures.TriangleLogSaving.R03aV2
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisJensen
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisRectangleIntegrals
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Gamma.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Complex Real MeasureTheory Filter Set AnalyticNumberTheory.AnalyticTools.Gamma AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open scoped Topology ComplexConjugate

namespace R03cV2Proof

def C0Fn (p : ℂ) : ℂ :=
  if p = 1 / 4 ∨ p = 3 / 4 then (1 / 2 : ℂ)
  else Complex.cos (2 * (π : ℂ) * (p ^ 2 - p - 1 / 16)) / Complex.cos (2 * (π : ℂ) * p)

def C0Num (p : ℂ) : ℂ := Complex.cos (2 * (π : ℂ) * (p ^ 2 - p - 1 / 16))
def C0Den (p : ℂ) : ℂ := Complex.cos (2 * (π : ℂ) * p)

lemma C0Num_hasDerivAt (p : ℂ) :
    HasDerivAt C0Num (-Complex.sin (2 * (π : ℂ) * (p ^ 2 - p - 1 / 16)) * (2 * (π : ℂ) * (2 * p - 1))) p := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * (π : ℂ) * (w ^ 2 - w - 1 / 16)) (2 * (π : ℂ) * (2 * p - 1)) p := by
    have hp2 : HasDerivAt (fun w : ℂ => w ^ 2 - w - 1 / 16) (2 * p - 1) p := by
      simpa using (((hasDerivAt_pow 2 p).sub (hasDerivAt_id p)).sub_const (1 / 16 : ℂ))
    simpa using hp2.const_mul (2 * (π : ℂ))
  exact (Complex.hasDerivAt_cos _).comp p h1

lemma C0Den_hasDerivAt (p : ℂ) :
    HasDerivAt C0Den (-Complex.sin (2 * (π : ℂ) * p) * (2 * (π : ℂ))) p := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * (π : ℂ) * w) (2 * (π : ℂ)) p := by
    simpa using (hasDerivAt_id p).const_mul (2 * (π : ℂ))
  exact (Complex.hasDerivAt_cos _).comp p h1

lemma C0Den_eq_zero_iff (p : ℂ) : C0Den p = 0 ↔ ∃ k : ℤ, p = (2 * (k : ℂ) + 1) / 4 := by
  dsimp [C0Den]
  rw [Complex.cos_eq_zero_iff]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      p = (2 * (π : ℂ) * p) / (2 * (π : ℂ)) := by field_simp [hpi]
      _ = ((2 * (k : ℂ) + 1) * (π : ℂ) / 2) / (2 * (π : ℂ)) := by rw [hk]
      _ = (2 * (k : ℂ) + 1) / 4 := by field_simp [hpi]; ring
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp [hpi]; ring

lemma C0Fn_analyticAt {p : ℂ} (hp1 : -1 / 8 < p.re) (hp2 : p.re < 9 / 8) :
    AnalyticAt ℂ C0Fn p := by
  have hNum_an : ∀ w : ℂ, AnalyticAt ℂ C0Num w := fun w => Differentiable.analyticAt (fun u => (C0Num_hasDerivAt u).differentiableAt) w
  have hDen_an : ∀ w : ℂ, AnalyticAt ℂ C0Den w := fun w => Differentiable.analyticAt (fun u => (C0Den_hasDerivAt u).differentiableAt) w
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_pole : ∀ (p0 n0 d0 : ℂ), (p0 = 1 / 4 ∨ p0 = 3 / 4) →
      C0Num p0 = 0 → C0Den p0 = 0 → deriv C0Num p0 = n0 → deriv C0Den p0 = d0 →
      n0 / d0 = 1 / 2 → d0 ≠ 0 → AnalyticAt ℂ C0Fn p0 :=
    fun p0 n0 d0 hp0 hN0 hD0 hdN hdD hnd hd0 => by
      have hdD_ne : dslope C0Den p0 p0 ≠ 0 := by rwa [dslope_same, hdD]
      refine (((hNum_an p0).dslope p0).div ((hDen_an p0).dslope p0) hdD_ne).congr ?_
      filter_upwards [Metric.ball_mem_nhds p0 (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
      have hw_other : (p0 = 1 / 4 → w ≠ 3 / 4) ∧ (p0 = 3 / 4 → w ≠ 1 / 4) := by
        constructor <;> intro hp' heq <;> rw [hp', heq, Metric.mem_ball, dist_eq_norm] at hw <;> norm_num at hw
      by_cases hwp : w = p0
      · subst hwp; dsimp [C0Fn]
        simp only [hp0, ↓reduceIte, dslope_same, hdN, hdD, hnd]
      · have hwne : ¬(w = 1 / 4 ∨ w = 3 / 4) := fun h => h.elim
          (fun h1 => by rcases hp0 with rfl | rfl; exact hwp h1; exact hw_other.2 rfl h1)
          (fun h3 => by rcases hp0 with rfl | rfl; exact hw_other.1 rfl h3; exact hwp h3)
        dsimp [C0Fn]
        rw [dslope_of_ne _ hwp, dslope_of_ne _ hwp, slope_def_field, slope_def_field,
          hN0, hD0, sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hwp)]
        simp only [hwne, ↓reduceIte]; rfl
  by_cases hq1 : p = 1 / 4
  · subst hq1
    exact h_pole (1 / 4) (-(π : ℂ)) (-(2 * (π : ℂ))) (Or.inl rfl)
      (by dsimp [C0Num]; rw [show (2 : ℂ) * (π : ℂ) * ((1 / 4 : ℂ) ^ 2 - 1 / 4 - 1 / 16) = -((π : ℂ) / 2) by ring]; simp)
      (by dsimp [C0Den]; rw [show (2 : ℂ) * (π : ℂ) * (1 / 4 : ℂ) = (π : ℂ) / 2 by ring]; simp)
      (by rw [(C0Num_hasDerivAt (1 / 4)).deriv, show (2 : ℂ) * (π : ℂ) * ((1 / 4 : ℂ) ^ 2 - 1 / 4 - 1 / 16) = -((π : ℂ) / 2) by ring]; simp; ring)
      (by rw [(C0Den_hasDerivAt (1 / 4)).deriv, show (2 : ℂ) * (π : ℂ) * (1 / 4 : ℂ) = (π : ℂ) / 2 by ring]; simp)
      (by field_simp [hpi]) (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hpi))
  · by_cases hq3 : p = 3 / 4
    · subst hq3
      exact h_pole (3 / 4) (π : ℂ) (2 * (π : ℂ)) (Or.inr rfl)
        (by dsimp [C0Num]; rw [show (2 : ℂ) * (π : ℂ) * ((3 / 4 : ℂ) ^ 2 - 3 / 4 - 1 / 16) = -((π : ℂ) / 2) by ring]; simp)
        (by dsimp [C0Den]; rw [show (2 : ℂ) * (π : ℂ) * (3 / 4 : ℂ) = (π : ℂ) / 2 + (π : ℂ) by ring]; simp [Complex.cos_add_pi])
        (by rw [(C0Num_hasDerivAt (3 / 4)).deriv, show (2 : ℂ) * (π : ℂ) * ((3 / 4 : ℂ) ^ 2 - 3 / 4 - 1 / 16) = -((π : ℂ) / 2) by ring]; simp; ring)
        (by rw [(C0Den_hasDerivAt (3 / 4)).deriv, show (2 : ℂ) * (π : ℂ) * (3 / 4 : ℂ) = (π : ℂ) / 2 + (π : ℂ) by ring]; simp [Complex.sin_add_pi])
        (by field_simp [hpi]) (mul_ne_zero (by norm_num) hpi)
    · have hD_ne : C0Den p ≠ 0 := fun hz => by
        rcases (C0Den_eq_zero_iff p).mp hz with ⟨k, hk⟩
        have hre : p.re = (2 * (k : ℝ) + 1) / 4 := by simpa using congrArg Complex.re hk
        have hk0 : (-1 : ℝ) < (k : ℝ) := by linarith
        have hk1 : (k : ℝ) < 2 := by linarith
        rcases le_or_gt k (-1) with hle | hgt
        · exact absurd (by exact_mod_cast hle : (k : ℝ) ≤ -1) (not_le.mpr hk0)
        · have hk1' : k ≤ 1 := Int.lt_add_one_iff.mp (by exact_mod_cast hk1 : k < 1 + 1)
          have hk0' : 0 ≤ k := Int.le_of_sub_one_lt (by omega)
          interval_cases k
          · exact hq1 (by norm_num at hk; exact hk)
          · exact hq3 (by norm_num at hk; exact hk)
      refine ((hNum_an p).div (hDen_an p) hD_ne).congr ?_
      filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hq1, hq3⟩] with w hw
      have hwne : ¬(w = 1 / 4 ∨ w = 3 / 4) := fun h => h.elim hw.1 hw.2
      dsimp [C0Fn]; simp only [hwne, ↓reduceIte]; rfl

def QRect : Set ℂ := Set.Icc (-1 / 16 : ℝ) (17 / 16) ×ℂ Set.Icc (-1 / 16 : ℝ) (1 / 16)

lemma C0Fn_bounded_on_QRect : ∃ M : ℝ, 1 ≤ M ∧ ∀ p ∈ QRect, ‖C0Fn p‖ ≤ M := by
  have hcomp : IsCompact QRect := isCompact_Icc.reProdIm isCompact_Icc
  have hne : QRect.Nonempty := ⟨0, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hcont : ContinuousOn C0Fn QRect := fun p hp => by
    have hre := hp.1
    exact (C0Fn_analyticAt (by linarith [hre.1]) (by linarith [hre.2])).continuousAt.continuousWithinAt
  obtain ⟨p0, _, hp0⟩ := hcomp.exists_isMaxOn hne hcont.norm
  exact ⟨max 1 ‖C0Fn p0‖, le_max_left _ _, fun p hp => (hp0 hp).trans (le_max_right _ _)⟩

def RFn (K : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (K - 1) * (z / (2 * (π : ℂ))) ^ (-1 / 4 : ℂ) *
    C0Fn ((z / (2 * (π : ℂ))) ^ (1 / 2 : ℂ) - (K : ℂ))

def BBig (t b : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (t - 10) (b + 10) ∧ |z.im| ≤ 10}

private lemma BBig_convex (t b : ℝ) : Convex ℝ (BBig t b) := by
  rw [convex_iff_segment_subset]
  rintro z1 hz1 z2 hz2 _ ⟨a1, b1, ha1, hb1, hab, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc t - 10 = a1 * (t - 10) + b1 * (t - 10) := by rw [← add_mul, hab, one_mul]
      _ ≤ a1 * z1.re + b1 * z2.re := add_le_add (mul_le_mul_of_nonneg_left hz1.1.1 ha1) (mul_le_mul_of_nonneg_left hz2.1.1 hb1)
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc a1 * z1.re + b1 * z2.re ≤ a1 * (b + 10) + b1 * (b + 10) := add_le_add
          (mul_le_mul_of_nonneg_left hz1.1.2 ha1) (mul_le_mul_of_nonneg_left hz2.1.2 hb1)
      _ = b + 10 := by rw [← add_mul, hab, one_mul]
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, abs_le]
    have h1 := abs_le.mp hz1.2; have h2 := abs_le.mp hz2.2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

private lemma b_le_two_mul {t b : ℝ} (ht : 10 ^ 8 ≤ t) (hb : b = t + 2 * Real.sqrt t) : b ≤ 2 * t := by
  rw [hb]; have : Real.sqrt t ≤ t / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩; linarith

private lemma eighteen_le_log {t : ℝ} (ht : 10 ^ 8 ≤ t) : 18 ≤ Real.log t := by
  have h18 : Real.exp 18 = (Real.exp 1) ^ (18 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 18 ≤ t := calc
    Real.exp 18 ≤ (2.72 : ℝ) ^ (18 : ℕ) := by rw [h18]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 18
    _ ≤ 10 ^ 8 := by norm_num
    _ ≤ t := ht
  exact (Real.log_exp 18).symm.le.trans (Real.log_le_log (Real.exp_pos _) he)

private lemma log_pi_le_two : Real.log π ≤ 2 := by
  have h27 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : π ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.pi_lt_four]
  exact (Real.log_le_log Real.pi_pos h1).trans_eq (Real.log_exp 2)

lemma RFn_analytic_and_bound {t b : ℝ} {K : ℕ} (ht : 10 ^ 8 ≤ t)
    (hb : b = t + 2 * Real.sqrt t) (_hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K) :
    (∀ z ∈ BBig t b, AnalyticAt ℂ (RFn K) z) ∧
    (∀ M : ℝ, 1 ≤ M → (∀ p ∈ QRect, ‖C0Fn p‖ ≤ M) →
      100 * M ^ 4 ≤ t → ∀ z ∈ BBig t b, ‖RFn K z‖ ≤ 1) := by
  have hpi_gt := Real.pi_gt_three; have hpi_lt := Real.pi_lt_four
  have ht_pos : 0 < t := by linarith
  have htb : t ≤ b := by rw [hb]; linarith [Real.sqrt_nonneg t]
  have hz_mem : ∀ z ∈ BBig t b, z / (2 * (π : ℂ)) ∈ slitPlane ∧
      t / (4 * π) ≤ ‖z / (2 * (π : ℂ))‖ ∧ (z / (2 * (π : ℂ))) ^ (1 / 2 : ℂ) - (K : ℂ) ∈ QRect := fun z hz => by
    let y : ℂ := z / (2 * (π : ℂ))
    have hy_re_pos : t / (4 * π) ≤ y.re := by
      rw [show y.re = z.re / (2 * π) by dsimp [y]; rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re],
        show t / (4 * π) = (t / 2) / (2 * π) by ring]
      exact div_le_div_of_nonneg_right (by linarith [hz.1.1]) (by positivity)
    have hy_slit : y ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [show 0 < t / (4 * π) by positivity]))
    have hy_norm : t / (4 * π) ≤ ‖y‖ := hy_re_pos.trans (Complex.re_le_norm _)
    let x0 : ℝ := min b (max t z.re)
    have hx0_tb : x0 ∈ Set.Icc t b := ⟨le_min htb (le_max_left t z.re), min_le_left b _⟩
    have hx0_close : |z.re - x0| ≤ 10 := by
      rw [abs_le]
      rcases le_total t z.re with h1 | h1
      · rcases le_total z.re b with h2 | h2
        · have : x0 = z.re := by dsimp [x0]; rw [max_eq_right h1, min_eq_right h2]
          rw [this, sub_self]; constructor <;> norm_num
        · have : x0 = b := by dsimp [x0]; rw [max_eq_right h1, min_eq_left h2]
          rw [this]; constructor <;> linarith [hz.1.2]
      · have : x0 = t := by dsimp [x0]; rw [max_eq_left h1, min_eq_right htb]
        rw [this]; constructor <;> linarith [hz.1.1]
    let y0 : ℝ := x0 / (2 * π); let w : ℂ := y ^ (1 / 2 : ℂ); let w0 : ℝ := Real.sqrt y0
    have hy0_pos : 0 < y0 := div_pos (by linarith [hx0_tb.1]) (by positivity)
    have hw_re_pos : 0 < w.re := by
      dsimp [w]; rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hy_slit), Complex.exp_re,
        show (Complex.log y * (1 / 2 : ℂ)).im = y.arg / 2 by rw [Complex.mul_im]; simp [Complex.log_im]; ring]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [show 0 < t / (4 * π) by positivity] : 0 < y.re)))
      constructor <;> linarith
    have hw_sq : w ^ 2 = y := by
      dsimp [w]; rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hy_slit), sq, ← Complex.exp_add,
        show Complex.log y * (1 / 2 : ℂ) + Complex.log y * (1 / 2 : ℂ) = Complex.log y by ring,
        Complex.exp_log (Complex.slitPlane_ne_zero hy_slit)]
    have hw_diff_eq : (w - (w0 : ℂ)) * (w + (w0 : ℂ)) = y - (y0 : ℂ) := by
      have hw0_sq : (w0 : ℂ) ^ 2 = (y0 : ℂ) := by exact_mod_cast Real.sq_sqrt hy0_pos.le
      linear_combination hw_sq - hw0_sq
    have hw0_lb : 3000 ≤ w0 := Real.le_sqrt_of_sq_le (by
      have : 10 ^ 8 / 8 ≤ y0 := (div_le_div_of_nonneg_right ht (by norm_num)).trans
        (div_le_div₀ (by linarith [hx0_tb.1]) hx0_tb.1 (by positivity) (by linarith))
      linarith)
    have hsum_norm : w0 ≤ ‖w + (w0 : ℂ)‖ := (by simp; linarith : w0 ≤ (w + (w0 : ℂ)).re).trans (Complex.re_le_norm _)
    have hy_diff_norm : ‖y - (y0 : ℂ)‖ ≤ 4 := by
      rw [show y - (y0 : ℂ) = (z - (x0 : ℂ)) / (2 * (π : ℂ)) by dsimp [y, y0]; push_cast; ring,
        norm_div, show (2 : ℂ) * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hzx : ‖z - (x0 : ℂ)‖ ≤ 20 := by
        calc ‖z - (x0 : ℂ)‖ ≤ |(z - (x0 : ℂ)).re| + |(z - (x0 : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ 10 + 10 := add_le_add (by simpa using hx0_close) (by simpa using hz.2)
          _ = 20 := by norm_num
      exact (div_le_div₀ (by norm_num) hzx (by norm_num : (0 : ℝ) < 6) (by linarith)).trans (by norm_num)
    have hw_close : ‖w - (w0 : ℂ)‖ ≤ 1 / 64 := by
      have hdiv := eq_div_of_mul_eq (by linarith : ‖w + (w0 : ℂ)‖ ≠ 0) (by simpa [norm_mul] using congrArg norm hw_diff_eq)
      exact hdiv ▸ (div_le_div₀ (by norm_num) hy_diff_norm (by norm_num) (by linarith : (3000 : ℝ) ≤ _)).trans (by norm_num)
    have hK_x0 : ⌊w0⌋₊ = K := hK x0 hx0_tb
    have hw0_ge_K : (K : ℝ) ≤ w0 := hK_x0 ▸ Nat.floor_le (Real.sqrt_pos.mpr hy0_pos).le
    have hw0_lt_K : w0 < (K : ℝ) + 1 := hK_x0 ▸ Nat.lt_floor_add_one w0
    have hw_re_close := abs_le.mp ((show (w - (w0 : ℂ)).re = (w - (K : ℂ)).re - (w0 - (K : ℝ)) by simp) ▸
      (Complex.abs_re_le_norm _).trans hw_close)
    have hw_im_close := abs_le.mp ((show (w - (w0 : ℂ)).im = (w - (K : ℂ)).im by simp) ▸
      (Complex.abs_im_le_norm _).trans hw_close)
    refine ⟨hy_slit, hy_norm, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  refine ⟨fun z hz => ?_, fun M hM hM_bd hMt z hz => ?_⟩
  · rcases hz_mem z hz with ⟨hy_slit, _, hpQ⟩
    have hy_an : AnalyticAt ℂ (fun w : ℂ => w / (2 * (π : ℂ))) z := Differentiable.analyticAt (fun _ => by fun_prop) z
    have hcp1 : AnalyticAt ℂ (fun w : ℂ => (w / (2 * (π : ℂ))) ^ (-1 / 4 : ℂ)) z :=
      AnalyticAt.cpow (f := fun w : ℂ => w / (2 * (π : ℂ))) (g := fun _ => (-1 / 4 : ℂ)) hy_an analyticAt_const hy_slit
    have hcp2 : AnalyticAt ℂ (fun w : ℂ => (w / (2 * (π : ℂ))) ^ (1 / 2 : ℂ) - (K : ℂ)) z :=
      (AnalyticAt.cpow (f := fun w : ℂ => w / (2 * (π : ℂ))) (g := fun _ => (1 / 2 : ℂ)) hy_an analyticAt_const hy_slit).sub analyticAt_const
    exact (analyticAt_const.mul hcp1).mul (AnalyticAt.comp (g := C0Fn) (f := fun w : ℂ => (w / (2 * (π : ℂ))) ^ (1 / 2 : ℂ) - (K : ℂ))
      (C0Fn_analyticAt (by linarith [hpQ.1.1]) (by linarith [hpQ.1.2])) hcp2)
  · rcases hz_mem z hz with ⟨hy_slit, hy_norm, hpQ⟩
    dsimp [RFn]; rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hy_norm_pos : 0 < ‖z / (2 * (π : ℂ))‖ := lt_of_lt_of_le (by positivity) hy_norm
    have hcp_norm : ‖(z / (2 * (π : ℂ))) ^ (-1 / 4 : ℂ)‖ = ‖z / (2 * (π : ℂ))‖ ^ (-1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by norm_num, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hy_slit),
        Complex.norm_exp, Complex.mul_re, Complex.log_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, mul_zero, sub_zero, Real.rpow_def_of_pos hy_norm_pos]
    rw [hcp_norm]
    have hrpow_bd : ‖z / (2 * (π : ℂ))‖ ^ (-1 / 4 : ℝ) ≤ 1 / M := by
      have hm4 : M ^ 4 ≤ ‖z / (2 * (π : ℂ))‖ :=
        (by linarith : M ^ 4 ≤ t / 100).trans ((div_le_div_of_nonneg_left ht_pos.le (by positivity) (by linarith)).trans hy_norm)
      calc ‖z / (2 * (π : ℂ))‖ ^ (-1 / 4 : ℝ) ≤ (M ^ 4) ^ (-1 / 4 : ℝ) := by
            rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hy_norm_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hm4 (by norm_num))
        _ = M⁻¹ := by rw [← Real.rpow_natCast M 4, ← Real.rpow_mul (by linarith)]; norm_num; exact Real.rpow_neg_one M
        _ = 1 / M := (one_div M).symm
    exact (mul_le_mul hrpow_bd (hM_bd _ hpQ) (norm_nonneg _) (by positivity)).trans (by rw [div_mul_cancel₀ _ (by linarith : M ≠ 0)])

def logGamma0 (w : ℂ) : ℂ :=
  (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * Complex.log (2 * (π : ℂ)) + stirlingRemainder w

def w1Fn (z : ℂ) : ℂ := 1 / 4 - I * z / 2
def w2Fn (z : ℂ) : ℂ := 1 / 4 + I * z / 2

def g0Fn (z : ℂ) : ℂ :=
  (I * z / 2) * Complex.log (π : ℂ) + (logGamma0 (w1Fn z) - logGamma0 (w2Fn z)) / 2

def u0Fn (z : ℂ) : ℂ := Complex.exp (g0Fn z)

def chiFn (z : ℂ) : ℂ :=
  let s := 1 / 2 + I * z
  (π : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)

lemma logGamma0_analyticAt {w : ℂ} (hw : w ∈ slitPlane) : AnalyticAt ℂ logGamma0 w := by
  have hlog_an : AnalyticAt ℂ Complex.log w :=
    (DifferentiableOn.analyticOnNhd (s := slitPlane)
      (fun _ h => (Complex.differentiableAt_log h).differentiableWithinAt) Complex.isOpen_slitPlane) w hw
  have h1 : AnalyticAt ℂ (fun x => (x - 1 / 2) * Complex.log x - x) w :=
    ((analyticAt_id.sub analyticAt_const).mul hlog_an).sub analyticAt_id
  have h2 : AnalyticAt ℂ stirlingRemainder w := analyticOnNhd_stirlingRemainder w hw
  exact (h1.add analyticAt_const).add h2

lemma exp_logGamma0 {w : ℂ} (hw : w ∈ slitPlane) :
    Complex.exp (logGamma0 w) = Complex.Gamma w := by
  have hsqrt : (Real.sqrt (2 * π) : ℂ) = Complex.exp ((1 / 2 : ℂ) * Complex.log (2 * (π : ℂ))) := by
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2pi, Complex.ofReal_exp]
    congr 1
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h2pi.le]
    push_cast; ring
  have hpow : w ^ (w - 1 / 2) = Complex.exp ((w - 1 / 2) * Complex.log w) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw), mul_comm]
  rw [complex_gamma_eq_stirling hw, hsqrt, hpow]
  dsimp [logGamma0]
  rw [show (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * Complex.log (2 * (π : ℂ)) + stirlingRemainder w =
      ((1 / 2 : ℂ) * Complex.log (2 * (π : ℂ)) + (w - 1 / 2) * Complex.log w) + (-w + stirlingRemainder w) by ring]
  rw [Complex.exp_add, Complex.exp_add]

lemma abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hd : ∀ u ∈ Set.univ, HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := fun u _ =>
    Real.hasDerivAt_arctan u
  have hbd : ∀ u ∈ Set.univ, ‖(1 / (1 + u ^ 2) : ℝ)‖ ≤ 1 := fun u _ => by
    rw [norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg u]) (by positivity)
  have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hbd (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
  simpa [Real.arctan_zero, norm_eq_abs] using hm

lemma log_norm_sub_log_abs_bounds {σ τ : ℝ} (hτ : τ ≠ 0) :
    0 ≤ Real.log ‖(σ : ℂ) + (τ : ℂ) * I‖ - Real.log |τ| ∧
    Real.log ‖(σ : ℂ) + (τ : ℂ) * I‖ - Real.log |τ| ≤ |σ| / |τ| := by
  let w : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  have hw_im : w.im = τ := by simp [w]
  have hw_re : w.re = σ := by simp [w]
  have hw_ge : |τ| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
  have hw_le : ‖w‖ ≤ |σ| + |τ| := by
    calc
      ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = |σ| + |τ| := by rw [hw_re, hw_im]
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hτ_pos hw_ge
  have h0 : 0 ≤ Real.log ‖w‖ - Real.log |τ| :=
    sub_nonneg.mpr (Real.log_le_log hτ_pos hw_ge)
  have hdiv_pos : 0 < ‖w‖ / |τ| := div_pos hw_pos hτ_pos
  have h1 : Real.log ‖w‖ - Real.log |τ| ≤ |σ| / |τ| := by
    rw [← Real.log_div hw_pos.ne' hτ_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    have hq : ‖w‖ / |τ| - 1 ≤ |σ| / |τ| := by
      have : ‖w‖ / |τ| ≤ (|σ| + |τ|) / |τ| := div_le_div_of_nonneg_right hw_le hτ_pos.le
      have h2 : (|σ| + |τ|) / |τ| - 1 = |σ| / |τ| := by field_simp [hτ_pos.ne']; ring
      linarith
    exact hlog.trans hq
  exact ⟨h0, h1⟩

lemma logGamma0_re_im {σ τ : ℝ} (_hτ : τ ≠ 0) :
    let w : ℂ := (σ : ℂ) + (τ : ℂ) * I
    (logGamma0 w).re = (σ - 1 / 2) * Real.log ‖w‖ - τ * w.arg - σ + (1 / 2) * Real.log (2 * π) + (stirlingRemainder w).re ∧
    (logGamma0 w).im = τ * Real.log ‖w‖ + (σ - 1 / 2) * w.arg - τ + (stirlingRemainder w).im := by
  intro w
  have hw_re : w.re = σ := by simp [w]
  have hw_im : w.im = τ := by simp [w]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hc_re : ((1 / 2 : ℂ) * Complex.log (2 * (π : ℂ))).re = (1 / 2) * Real.log (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h2pi.le]
    simp
  have hc_im : ((1 / 2 : ℂ) * Complex.log (2 * (π : ℂ))).im = 0 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h2pi.le]
    simp
  rw [logGamma0]
  constructor
  · rw [Complex.add_re, Complex.add_re, Complex.sub_re, hc_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.log_re, Complex.log_im, hw_re, hw_im]
    norm_num
  · rw [Complex.add_im, Complex.add_im, Complex.sub_im, hc_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.log_re, Complex.log_im, hw_re, hw_im]
    norm_num
    ring

private lemma stirling_strip_le_one {σ τ : ℝ} (hσ : σ ∈ Set.Icc (-6 : ℝ) 6) (hτ : 10 ^ 7 ≤ |τ|) :
    ‖stirlingRemainder ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 1 := by
  have hbd := norm_stirlingRemainder_strip_le hσ (by linarith : 1 ≤ |τ|)
  refine hbd.trans ?_
  rw [show max |(-6 : ℝ)| |(6 : ℝ)| = 6 by norm_num, div_le_one (by positivity)]
  linarith

private lemma arg_sum_bd {σ1 σ2 τ2 M : ℝ} (hτ : 0 < τ2) (hM : |σ1| + |σ2| ≤ M) :
    |τ2 * ((σ1 : ℂ) + (-τ2 : ℂ) * I).arg + τ2 * ((σ2 : ℂ) + (τ2 : ℂ) * I).arg| ≤ M := by
  have hτ1 : -τ2 < 0 := neg_lt_zero.mpr hτ
  rw [show (-τ2 : ℂ) = ((-τ2 : ℝ) : ℂ) by push_cast; rfl,
    arg_add_mul_I_of_neg hτ1, arg_add_mul_I_of_pos hτ,
    show τ2 * (-(π / 2) - Real.arctan (σ1 / -τ2)) + τ2 * (π / 2 - Real.arctan (σ2 / τ2)) =
      -(τ2 * Real.arctan (σ1 / -τ2) + τ2 * Real.arctan (σ2 / τ2)) by ring, abs_neg]
  have hb : ∀ σ τ : ℝ, |τ| = τ2 → |τ2 * Real.arctan (σ / τ)| ≤ |σ| := fun σ τ h => by
    rw [abs_mul, abs_of_pos hτ]
    have ha : |Real.arctan (σ / τ)| ≤ |σ| / τ2 := (abs_arctan_le_abs _).trans_eq (by rw [abs_div, h])
    calc τ2 * |Real.arctan (σ / τ)| ≤ τ2 * (|σ| / τ2) := mul_le_mul_of_nonneg_left ha hτ.le
      _ = |σ| := mul_div_cancel₀ _ hτ.ne'
  calc _ ≤ |τ2 * Real.arctan (σ1 / -τ2)| + |τ2 * Real.arctan (σ2 / τ2)| := abs_add_le _ _
    _ ≤ |σ1| + |σ2| := add_le_add (hb σ1 (-τ2) (abs_neg τ2 |>.trans (abs_of_pos hτ))) (hb σ2 τ2 (abs_of_pos hτ))
    _ ≤ M := hM

lemma u0_props_on_BBig {t b : ℝ} (ht : 10 ^ 8 ≤ t) (hb : b = t + 2 * Real.sqrt t) :
    ∀ z ∈ BBig t b, w1Fn z ∈ slitPlane ∧ w2Fn z ∈ slitPlane ∧
      AnalyticAt ℂ g0Fn z ∧ AnalyticAt ℂ u0Fn z ∧ u0Fn z ≠ 0 ∧ u0Fn z ^ 2 = chiFn z ∧
      ‖u0Fn z‖ ≤ t ^ 9 ∧ ‖u0Fn z‖⁻¹ ≤ t ^ 9 := by
  have ht_pos : 0 < t := by linarith
  have hb_le_2t := b_le_two_mul ht hb
  intro z hz
  have hz_re_ge : t / 2 ≤ z.re := by linarith [hz.1.1]
  have hz_re_le : z.re ≤ 3 * t := by linarith [hz.1.2]
  let σ1 : ℝ := 1 / 4 + z.im / 2
  let τ2 : ℝ := z.re / 2
  let σ2 : ℝ := 1 / 4 - z.im / 2
  let τ1 : ℝ := -τ2
  let c1 : ℂ := (σ1 : ℂ) + (τ1 : ℂ) * I
  let c2 : ℂ := (σ2 : ℂ) + (τ2 : ℂ) * I
  have hw1_eq : w1Fn z = c1 := by dsimp [w1Fn, c1, σ1, τ1, τ2]; apply Complex.ext; simp; ring; simp
  have hw2_eq : w2Fn z = c2 := by dsimp [w2Fn, c2, σ2, τ2]; apply Complex.ext; simp; ring; simp
  have hτ1_neg : τ1 < 0 := by dsimp [τ1, τ2]; linarith
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; linarith
  have hw1_slit : w1Fn z ∈ slitPlane := hw1_eq ▸ add_mul_I_mem_slitPlane σ1 hτ1_neg.ne
  have hw2_slit : w2Fn z ∈ slitPlane := hw2_eq ▸ add_mul_I_mem_slitPlane σ2 hτ2_pos.ne'
  have hw1_an : AnalyticAt ℂ w1Fn z := Differentiable.analyticAt (by fun_prop : Differentiable ℂ fun x : ℂ => 1 / 4 - I * x / 2) z
  have hw2_an : AnalyticAt ℂ w2Fn z := Differentiable.analyticAt (by fun_prop : Differentiable ℂ fun x : ℂ => 1 / 4 + I * x / 2) z
  have hg_an : AnalyticAt ℂ g0Fn z :=
    (Differentiable.analyticAt (fun _ => by fun_prop) z).add
      (((logGamma0_analyticAt hw1_slit).comp hw1_an).sub ((logGamma0_analyticAt hw2_slit).comp hw2_an) |>.div analyticAt_const (by norm_num))
  have hu_an : AnalyticAt ℂ u0Fn z := hg_an.cexp
  have hu_ne : u0Fn z ≠ 0 := Complex.exp_ne_zero _
  have hu_sq : u0Fn z ^ 2 = chiFn z := by
    dsimp [u0Fn, g0Fn, chiFn]
    rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((I * z / 2) * Complex.log (π : ℂ) + (logGamma0 (w1Fn z) - logGamma0 (w2Fn z)) / 2) =
        (I * z) * Complex.log (π : ℂ) + (logGamma0 (w1Fn z) + (-logGamma0 (w2Fn z))) by norm_num; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, exp_logGamma0 hw1_slit, exp_logGamma0 hw2_slit]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (1 / 2 + I * z - 1 / 2 : ℂ) = I * z by ring, Complex.cpow_def_of_ne_zero hpi_ne, mul_comm (Complex.log (π : ℂ)),
      show (1 - (1 / 2 + I * z)) / 2 = w1Fn z by dsimp [w1Fn]; ring,
      show (1 / 2 + I * z) / 2 = w2Fn z by dsimp [w2Fn]; ring, div_eq_mul_inv]; ring
  have hσ1_Icc : σ1 ∈ Set.Icc (-6 : ℝ) 6 := by dsimp [σ1]; have h := abs_le.mp hz.2; constructor <;> linarith [h.1, h.2]
  have hσ2_Icc : σ2 ∈ Set.Icc (-6 : ℝ) 6 := by dsimp [σ2]; have h := abs_le.mp hz.2; constructor <;> linarith [h.1, h.2]
  have hrem1 : ‖stirlingRemainder (w1Fn z)‖ ≤ 1 := hw1_eq ▸ stirling_strip_le_one hσ1_Icc (by rw [abs_of_neg hτ1_neg]; dsimp [τ1, τ2]; linarith)
  have hrem2 : ‖stirlingRemainder (w2Fn z)‖ ≤ 1 := hw2_eq ▸ stirling_strip_le_one hσ2_Icc (by rw [abs_of_pos hτ2_pos]; dsimp [τ2]; linarith)
  have hlog_3t : Real.log (3 * t) ≤ Real.log t + 2 := by
    rw [Real.log_mul (by norm_num) ht_pos.ne']
    have hlog3 : Real.log 3 ≤ 2 := by
      have h27 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      exact (Real.log_le_log (by norm_num) (by nlinarith)).trans_eq (Real.log_exp 2)
    linarith
  have hlog_w_bd : ∀ σ τ : ℝ, τ ≠ 0 → |τ| = z.re / 2 → σ ∈ Set.Icc (-6 : ℝ) 6 →
      0 ≤ Real.log ‖(σ : ℂ) + (τ : ℂ) * I‖ ∧ Real.log ‖(σ : ℂ) + (τ : ℂ) * I‖ ≤ Real.log t + 3 := fun σ τ hτ hτeq hσ => by
    have hbd := log_norm_sub_log_abs_bounds (σ := σ) hτ
    have h1 : |σ| / |τ| ≤ 1 := by rw [hτeq, div_le_one (by linarith)]; linarith [abs_le.mpr ⟨hσ.1, hσ.2⟩, hσ.1, hσ.2]
    have hlog_nn : 0 ≤ Real.log |τ| := Real.log_nonneg (by linarith)
    have hlog_ub : Real.log |τ| ≤ Real.log (3 * t) := by rw [hτeq]; exact Real.log_le_log (by linarith) (by linarith)
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hlw1 := hlog_w_bd σ1 τ1 hτ1_neg.ne (by rw [abs_of_neg hτ1_neg]; dsimp [τ1, τ2]; ring) hσ1_Icc
  have hlw2 := hlog_w_bd σ2 τ2 hτ2_pos.ne' (abs_of_pos hτ2_pos) hσ2_Icc
  have harg_sum : |τ2 * c1.arg + τ2 * c2.arg| ≤ 12 :=
    arg_sum_bd hτ2_pos (by linarith [abs_le.mpr hσ1_Icc, abs_le.mpr hσ2_Icc])
  have hg_re_bd : |(g0Fn z).re| ≤ 6 * Real.log t + 40 := by
    have hpi_part : ((I * z / 2) * Complex.log (π : ℂ)).re = -(z.im / 2) * Real.log π := by
      rw [← Complex.ofReal_log Real.pi_pos.le]; simp [Complex.mul_re]; ring
    have hg_eq : (g0Fn z).re = -(z.im / 2) * Real.log π +
        (((σ1 - 1 / 2) * Real.log ‖c1‖ - (σ2 - 1 / 2) * Real.log ‖c2‖) +
         (τ2 * c1.arg + τ2 * c2.arg) + (σ2 - σ1) + ((stirlingRemainder c1).re - (stirlingRemainder c2).re)) / 2 := by
      rw [show (g0Fn z).re = ((I * z / 2) * Complex.log (π : ℂ)).re + ((logGamma0 (w1Fn z)).re - (logGamma0 (w2Fn z)).re) / 2 by
        dsimp [g0Fn]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.sub_re]]
      rw [hw1_eq, hw2_eq, (logGamma0_re_im (σ := σ1) hτ1_neg.ne).1, (logGamma0_re_im (σ := σ2) hτ2_pos.ne').1, hpi_part]
      have : τ1 = -τ2 := rfl; rw [this]; ring
    rw [hg_eq]
    have h_pi_bd : |-(z.im / 2) * Real.log π| ≤ 10 := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      calc |z.im| / 2 * Real.log π ≤ (10 / 2) * 2 :=
            mul_le_mul (div_le_div_of_nonneg_right hz.2 (by norm_num)) log_pi_le_two (Real.log_nonneg (by linarith [Real.pi_gt_three])) (by norm_num)
        _ = 10 := by norm_num
    have h_term : ∀ σ c : ℝ, |σ - 1 / 2| ≤ 6 → 0 ≤ c → c ≤ Real.log t + 3 → |(σ - 1 / 2) * c| ≤ 6 * (Real.log t + 3) :=
      fun σ c hs hc0 hc1 => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul hs hc1 hc0 (by norm_num)
    have h12 : |(σ1 - 1 / 2) * Real.log ‖c1‖ - (σ2 - 1 / 2) * Real.log ‖c2‖| ≤ 12 * (Real.log t + 3) :=
      (abs_sub _ _).trans ((add_le_add
        (h_term σ1 _ (by dsimp [σ1]; have h := abs_le.mp hz.2; rw [abs_le]; constructor <;> linarith [h.1, h.2]) hlw1.1 hlw1.2)
        (h_term σ2 _ (by dsimp [σ2]; have h := abs_le.mp hz.2; rw [abs_le]; constructor <;> linarith [h.1, h.2]) hlw2.1 hlw2.2)).trans_eq (by ring))
    have h_diff_σ : |σ2 - σ1| ≤ 10 := by dsimp [σ1, σ2]; rw [show (1 / 4 - z.im / 2) - (1 / 4 + z.im / 2) = -z.im by ring, abs_neg]; exact hz.2
    have hr12 : |(stirlingRemainder c1).re - (stirlingRemainder c2).re| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add ((Complex.abs_re_le_norm _).trans (hw1_eq ▸ hrem1))
        ((Complex.abs_re_le_norm _).trans (hw2_eq ▸ hrem2))).trans_eq (by norm_num))
    have h_num : |((σ1 - 1 / 2) * Real.log ‖c1‖ - (σ2 - 1 / 2) * Real.log ‖c2‖) +
          (τ2 * c1.arg + τ2 * c2.arg) + (σ2 - σ1) + ((stirlingRemainder c1).re - (stirlingRemainder c2).re)| ≤ 12 * Real.log t + 60 := by
      have h_tri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h12 harg_sum)) h_diff_σ)) hr12)
      linarith
    have hsplit : |-(z.im / 2) * Real.log π + (((σ1 - 1 / 2) * Real.log ‖c1‖ - (σ2 - 1 / 2) * Real.log ‖c2‖) +
          (τ2 * c1.arg + τ2 * c2.arg) + (σ2 - σ1) + ((stirlingRemainder c1).re - (stirlingRemainder c2).re)) / 2| ≤
        |-(z.im / 2) * Real.log π| + |((σ1 - 1 / 2) * Real.log ‖c1‖ - (σ2 - 1 / 2) * Real.log ‖c2‖) +
          (τ2 * c1.arg + τ2 * c2.arg) + (σ2 - σ1) + ((stirlingRemainder c1).re - (stirlingRemainder c2).re)| / 2 :=
      (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    linarith
  have hlogt_ge := eighteen_le_log ht
  have hu_le : ‖u0Fn z‖ ≤ t ^ 9 := by
    dsimp [u0Fn]; rw [Complex.norm_exp, ← Real.rpow_natCast t 9, Real.rpow_def_of_pos ht_pos]
    exact Real.exp_le_exp.mpr (by have := (abs_le.mp hg_re_bd).2; norm_num; linarith)
  have hu_inv_le : ‖u0Fn z‖⁻¹ ≤ t ^ 9 := by
    dsimp [u0Fn]; rw [Complex.norm_exp, ← Real.exp_neg, ← Real.rpow_natCast t 9, Real.rpow_def_of_pos ht_pos]
    exact Real.exp_le_exp.mpr (by have := (abs_le.mp hg_re_bd).1; norm_num; linarith)
  exact ⟨hw1_slit, hw2_slit, hg_an, hu_an, hu_ne, hu_sq, hu_le, hu_inv_le⟩

lemma u0_norm_ge_one_top {t b s : ℝ} (ht : 10 ^ 8 ≤ t) (_hb : b = t + 2 * Real.sqrt t)
    (hs : s ∈ Set.Icc t b) : 1 ≤ ‖u0Fn ((s : ℂ) + (3 / 2 : ℝ) * I)‖ := by
  have hs_ge : 10 ^ 8 ≤ s := le_trans ht hs.1
  let z : ℂ := (s : ℂ) + (3 / 2 : ℝ) * I
  let σ1 : ℝ := 1; let σ2 : ℝ := -1 / 2; let τ2 : ℝ := s / 2; let τ1 : ℝ := -τ2
  let c1 : ℂ := (σ1 : ℂ) + (τ1 : ℂ) * I; let c2 : ℂ := (σ2 : ℂ) + (τ2 : ℂ) * I
  have hw1_eq : w1Fn z = c1 := by dsimp [w1Fn, z, c1, σ1, τ1, τ2]; apply Complex.ext; simp; ring; simp
  have hw2_eq : w2Fn z = c2 := by dsimp [w2Fn, z, c2, σ2, τ2]; apply Complex.ext; simp; ring; simp
  have hτ1_neg : τ1 < 0 := by dsimp [τ1, τ2]; linarith
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; linarith
  have hrem1 := stirling_strip_le_one (σ := σ1) ⟨by norm_num, by norm_num⟩ (by rw [abs_of_neg hτ1_neg]; dsimp [τ1, τ2]; linarith)
  have hrem2 := stirling_strip_le_one (σ := σ2) ⟨by norm_num, by norm_num⟩ (by rw [abs_of_pos hτ2_pos]; dsimp [τ2]; linarith)
  have hlog1_ge : Real.log (s / 2) ≤ Real.log ‖c1‖ := by
    have h := (log_norm_sub_log_abs_bounds (σ := σ1) hτ1_neg.ne).1
    rw [show |τ1| = s / 2 by rw [abs_of_neg hτ1_neg]; dsimp [τ1, τ2]; ring] at h; linarith
  have hlog2_ge : Real.log (s / 2) ≤ Real.log ‖c2‖ := by
    have h := (log_norm_sub_log_abs_bounds (σ := σ2) hτ2_pos.ne').1
    rw [abs_of_pos hτ2_pos] at h; linarith
  have harg_bd : |τ2 * c1.arg + τ2 * c2.arg| ≤ 2 := arg_sum_bd hτ2_pos (by dsimp [σ1, σ2]; norm_num)
  have hg_re_nn : 0 ≤ (g0Fn z).re := by
    have hpi_part : ((I * z / 2) * Complex.log (π : ℂ)).re = -(3 / 4) * Real.log π := by
      rw [← Complex.ofReal_log Real.pi_pos.le]; dsimp [z]; simp [Complex.mul_re]; ring
    have hg_eq : (g0Fn z).re = -(3 / 4) * Real.log π +
        (((1 / 2 : ℝ) * Real.log ‖c1‖ + Real.log ‖c2‖) + (τ2 * c1.arg + τ2 * c2.arg) - 3 / 2 +
         ((stirlingRemainder c1).re - (stirlingRemainder c2).re)) / 2 := by
      rw [show (g0Fn z).re = ((I * z / 2) * Complex.log (π : ℂ)).re + ((logGamma0 (w1Fn z)).re - (logGamma0 (w2Fn z)).re) / 2 by
        dsimp [g0Fn]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.sub_re]]
      rw [hw1_eq, hw2_eq, (logGamma0_re_im (σ := σ1) hτ1_neg.ne).1, (logGamma0_re_im (σ := σ2) hτ2_pos.ne').1, hpi_part]
      have : τ1 = -τ2 := rfl; rw [this]; dsimp [c1, c2, σ1, σ2]; ring
    have hlog_s2 : 16 ≤ Real.log (s / 2) := by
      have h16 : Real.exp 16 = (Real.exp 1) ^ (16 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 16 ≤ s / 2 := calc
        Real.exp 16 ≤ (3 : ℝ) ^ (16 : ℕ) := by rw [h16]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 16
        _ ≤ 10 ^ 8 / 2 := by norm_num
        _ ≤ s / 2 := by linarith
      exact (Real.log_exp 16).symm.le.trans (Real.log_le_log (Real.exp_pos _) he)
    rw [hg_eq]
    have ha := (abs_le.mp harg_bd).1
    have hr1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem1)).1
    have hr2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem2)).2
    have hsum_ge : 24 ≤ (1 / 2 : ℝ) * Real.log ‖c1‖ + Real.log ‖c2‖ := by linarith
    have hpi_le : (3 / 4 : ℝ) * Real.log π ≤ 3 / 2 := by nlinarith [log_pi_le_two]
    linarith
  dsimp [u0Fn]; rw [Complex.norm_exp]; exact Real.one_le_exp hg_re_nn

lemma g0_im_asymptotic {t b s y : ℝ} (ht : 10 ^ 8 ≤ t) (_hb : b = t + 2 * Real.sqrt t)
    (hs : s ∈ Set.Icc t b) (hy : |y| ≤ 2) :
    |(g0Fn ((s : ℂ) + (y : ℂ) * I)).im - (-(s / 2) * Real.log (s / (2 * π)) + s / 2)| ≤ 100 := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hs_ge : 10 ^ 8 ≤ s := le_trans ht hs.1
  let z : ℂ := (s : ℂ) + (y : ℂ) * I
  let σ1 : ℝ := 1 / 4 + y / 2; let σ2 : ℝ := 1 / 4 - y / 2; let τ2 : ℝ := s / 2; let τ1 : ℝ := -τ2
  let c1 : ℂ := (σ1 : ℂ) + (τ1 : ℂ) * I; let c2 : ℂ := (σ2 : ℂ) + (τ2 : ℂ) * I
  have hw1_eq : w1Fn z = c1 := by dsimp [w1Fn, z, c1, σ1, τ1, τ2]; apply Complex.ext; simp; ring; simp
  have hw2_eq : w2Fn z = c2 := by dsimp [w2Fn, z, c2, σ2, τ2]; apply Complex.ext; simp; ring; simp
  have hτ1_neg : τ1 < 0 := by dsimp [τ1, τ2]; linarith
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; linarith
  have hσ1_Icc : σ1 ∈ Set.Icc (-6 : ℝ) 6 := by dsimp [σ1]; rw [abs_le] at hy; constructor <;> linarith
  have hσ2_Icc : σ2 ∈ Set.Icc (-6 : ℝ) 6 := by dsimp [σ2]; rw [abs_le] at hy; constructor <;> linarith
  have hrem1 := stirling_strip_le_one hσ1_Icc (by rw [abs_of_neg hτ1_neg]; dsimp [τ1, τ2]; linarith)
  have hrem2 := stirling_strip_le_one hσ2_Icc (by rw [abs_of_pos hτ2_pos]; dsimp [τ2]; linarith)
  have hlog_bd1 := log_norm_sub_log_abs_bounds (σ := σ1) hτ1_neg.ne
  have hlog_bd2 := log_norm_sub_log_abs_bounds (σ := σ2) hτ2_pos.ne'
  have hs1 : |σ1| ≤ 2 := abs_le.mpr (by rw [abs_le] at hy; dsimp [σ1]; constructor <;> linarith)
  have hs2 : |σ2| ≤ 2 := abs_le.mpr (by rw [abs_le] at hy; dsimp [σ2]; constructor <;> linarith)
  have hd1 : |Real.log ‖c1‖ - Real.log (s / 2)| ≤ 4 / s := by
    rw [show |τ1| = s / 2 by rw [abs_of_neg hτ1_neg]; dsimp [τ1, τ2]; ring] at hlog_bd1
    have h4 : |σ1| / (s / 2) ≤ 4 / s := by
      rw [show |σ1| / (s / 2) = 2 * |σ1| / s by ring]
      exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
    rw [abs_le]; constructor <;> linarith [hlog_bd1.1, hlog_bd1.2]
  have hd2 : |Real.log ‖c2‖ - Real.log (s / 2)| ≤ 4 / s := by
    rw [abs_of_pos hτ2_pos, show τ2 = s / 2 by rfl] at hlog_bd2
    have h4 : |σ2| / (s / 2) ≤ 4 / s := by
      rw [show |σ2| / (s / 2) = 2 * |σ2| / s by ring]
      exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
    rw [abs_le]; constructor <;> linarith [hlog_bd2.1, hlog_bd2.2]
  have hpi_part : ((I * z / 2) * Complex.log (π : ℂ)).im = (s / 2) * Real.log π := by
    rw [← Complex.ofReal_log Real.pi_pos.le]; dsimp [z]; simp [Complex.mul_im]
  have hmain_log : -(s / 2) * Real.log (s / (2 * π)) + s / 2 = (s / 2) * Real.log π - (s / 2) * Real.log (s / 2) + s / 2 := by
    rw [show s / (2 * π) = (s / 2) / π by ring, Real.log_div (by positivity) Real.pi_pos.ne']; ring
  have hdiff_eq : (g0Fn z).im - (-(s / 2) * Real.log (s / (2 * π)) + s / 2) =
      (-(s / 4) * (Real.log ‖c1‖ - Real.log (s / 2)) - (s / 4) * (Real.log ‖c2‖ - Real.log (s / 2))) +
      ((σ1 - 1 / 2) * c1.arg - (σ2 - 1 / 2) * c2.arg + (stirlingRemainder c1).im - (stirlingRemainder c2).im) / 2 := by
    rw [show (g0Fn z).im = ((I * z / 2) * Complex.log (π : ℂ)).im + ((logGamma0 (w1Fn z)).im - (logGamma0 (w2Fn z)).im) / 2 by
      dsimp [g0Fn]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.sub_im]]
    rw [hw1_eq, hw2_eq, (logGamma0_re_im (σ := σ1) hτ1_neg.ne).2, (logGamma0_re_im (σ := σ2) hτ2_pos.ne').2, hpi_part, hmain_log]
    have ht1 : τ1 = -(s / 2) := rfl; have ht2 : τ2 = s / 2 := rfl; rw [ht1, ht2]; ring
  rw [hdiff_eq]
  have hbl : ∀ c : ℝ, |Real.log c - Real.log (s / 2)| ≤ 4 / s → |(s / 4) * (Real.log c - Real.log (s / 2))| ≤ 1 := fun c hc => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / 4)]
    calc (s / 4) * |Real.log c - Real.log (s / 2)| ≤ (s / 4) * (4 / s) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 1 := by field_simp [hs_pos.ne']
  have hb_log1 := hbl ‖c1‖ hd1; have hb_log2 := hbl ‖c2‖ hd2
  have ha1 : |(σ1 - 1 / 2) * c1.arg| ≤ 12 := by
    rw [abs_mul]
    have hs1' : |σ1 - 1 / 2| ≤ 3 := abs_le.mpr (by rw [abs_le] at hy; dsimp [σ1]; constructor <;> linarith)
    exact (mul_le_mul hs1' ((Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ha2 : |(σ2 - 1 / 2) * c2.arg| ≤ 12 := by
    rw [abs_mul]
    have hs2' : |σ2 - 1 / 2| ≤ 3 := abs_le.mpr (by rw [abs_le] at hy; dsimp [σ2]; constructor <;> linarith)
    exact (mul_le_mul hs2' ((Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hr1 := (Complex.abs_im_le_norm _).trans hrem1
  have hr2 := (Complex.abs_im_le_norm _).trans hrem2
  rw [abs_le] at hb_log1 hb_log2 ha1 ha2 hr1 hr2 ⊢
  constructor <;> linarith

def F0Fn (K : ℕ) (σ : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  (σ * u0Fn z) * (∑ n ∈ Finset.Icc 1 K, star (a n) * (n : ℂ) ^ (-1 / 2 + I * z)) +
    (∑ n ∈ Finset.Icc 1 K, a n * (n : ℂ) ^ (-1 / 2 - I * z)) / (σ * u0Fn z) + RFn K z

lemma sign_match_and_F0_eq {t b : ℝ} {K : ℕ} (ht : 10 ^ 8 ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊) (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    {u : ℂ → ℂ} (hu : ∀ z ∈ ({z : ℂ | z.re ∈ Set.Icc t b ∧ |z.im| ≤ 3 / 2}),
      AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ u z ^ 2 = chiFn z)
    (a : ℕ → ℂ) :
    let B : Set ℂ := {z : ℂ | z.re ∈ Set.Icc t b ∧ |z.im| ≤ 3 / 2}
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z) ∧
      (∀ z ∈ B, u z = σ * u0Fn z ∧ u =ᶠ[𝓝 z] (fun w => σ * u0Fn w)) := by
  intro B
  have htb_lt : t < b := by rw [hb]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < t)]
  have hB_sub : B ⊆ BBig t b := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  have hu0 := u0_props_on_BBig ht hb
  let q : ℂ → ℂ := fun z => u z / u0Fn z
  have hq_sq : ∀ z ∈ B, q z = 1 ∨ q z = -1 := fun z hz => sq_eq_one_iff.mp (by
    dsimp [q]; rw [div_pow, (hu z hz).2.2, (hu0 z (hB_sub hz)).2.2.2.2.2.1,
      div_self (by rw [← (hu0 z (hB_sub hz)).2.2.2.2.2.1]; exact pow_ne_zero 2 (hu0 z (hB_sub hz)).2.2.2.2.1)])
  have hz_base : ((t : ℂ)) ∈ B := ⟨⟨le_rfl, htb_lt.le⟩, by simp; norm_num⟩
  have hB_conv : Convex ℝ B := by
    rw [convex_iff_segment_subset]
    rintro z1 hz1 z2 hz2 _ ⟨a1, b1, ha1, hb1, hab, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc t = a1 * t + b1 * t := by rw [← add_mul, hab, one_mul]
        _ ≤ a1 * z1.re + b1 * z2.re := add_le_add (mul_le_mul_of_nonneg_left hz1.1.1 ha1) (mul_le_mul_of_nonneg_left hz2.1.1 hb1)
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc a1 * z1.re + b1 * z2.re ≤ a1 * b + b1 * b := add_le_add (mul_le_mul_of_nonneg_left hz1.1.2 ha1) (mul_le_mul_of_nonneg_left hz2.1.2 hb1)
        _ = b := by rw [← add_mul, hab, one_mul]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_le]
      have h1 := abs_le.mp hz1.2; have h2 := abs_le.mp hz2.2
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hB_pre : IsPreconnected B := hB_conv.isPreconnected
  have hq_conn : IsPreconnected (q '' B) := hB_pre.image q fun z hz =>
    ((hu z hz).1.continuousAt.div (hu0 z (hB_sub hz)).2.2.2.1.continuousAt (hu0 z (hB_sub hz)).2.2.2.2.1).continuousWithinAt
  let σ : ℂ := q (t : ℂ)
  have hσ_sign : σ = 1 ∨ σ = -1 := hq_sq (t : ℂ) hz_base
  have hq_const : ∀ z ∈ B, q z = σ := fun z hz => by
    by_contra hne
    have hqz : q z = -σ := by rcases hq_sq z hz with h1 | h1 <;> rcases hσ_sign with hs | hs <;> simp_all
    obtain ⟨y, _, hy1, hy2⟩ := hq_conn (Metric.ball σ (1 / 2)) (Metric.ball (-σ) (1 / 2))
      Metric.isOpen_ball Metric.isOpen_ball
      (fun w ⟨u, huB, hwu⟩ => by rcases hq_sq u huB with h1 | h1 <;> rcases hσ_sign with hs | hs <;> simp [← hwu, h1, hs])
      ⟨σ, ⟨(t : ℂ), hz_base, rfl⟩, Metric.mem_ball_self (by norm_num)⟩
      ⟨-σ, ⟨z, hz, hqz⟩, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy1 hy2
    have h2 : ‖σ - (-σ)‖ = 2 := by rcases hσ_sign with hs | hs <;> rw [hs] <;> norm_num
    have htri : ‖σ - (-σ)‖ ≤ ‖y - σ‖ + ‖y - (-σ)‖ := calc
      ‖σ - (-σ)‖ = ‖(y - (-σ)) - (y - σ)‖ := by congr 1; ring
      _ ≤ ‖y - (-σ)‖ + ‖y - σ‖ := norm_sub_le _ _
      _ = ‖y - σ‖ + ‖y - (-σ)‖ := add_comm _ _
    linarith
  have hu_eq : ∀ z ∈ B, u z = σ * u0Fn z := fun z hz => (div_eq_iff (hu0 z (hB_sub hz)).2.2.2.2.1).mp (hq_const z hz)
  have hu_ev : ∀ z ∈ B, u =ᶠ[𝓝 z] (fun w => σ * u0Fn w) := fun z hz => by
    rcases (hu z hz).1.eventually_eq_or_eventually_ne (analyticAt_const.mul (hu0 z (hB_sub hz)).2.2.2.1) with hev | hne
    · exact hev
    · exfalso
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      rcases hne with ⟨r, hr_pos, hr_sub⟩
      let d : ℝ := min (r / 2) ((b - t) / 2)
      have hd_pos : 0 < d := lt_min (by positivity) (by linarith)
      let w : ℂ := if z.re < (t + b) / 2 then z + (d : ℂ) else z - (d : ℂ)
      have hw_ne : w ≠ z := fun heq => by
        dsimp [w] at heq; split_ifs at heq <;>
          exact absurd (congrArg Complex.re heq) (by simp; linarith)
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, show ‖w - z‖ = d by dsimp [w]; split_ifs <;> simp [hd_pos.le]]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hw_B : w ∈ B := ⟨by
        dsimp [w]; split_ifs
        · simp only [Complex.add_re, Complex.ofReal_re, Set.mem_Icc]
          constructor <;> linarith [hz.1.1, hz.1.2, min_le_right (r / 2) ((b - t) / 2)]
        · simp only [Complex.sub_re, Complex.ofReal_re, Set.mem_Icc]
          constructor <;> linarith [hz.1.1, hz.1.2, min_le_right (r / 2) ((b - t) / 2)],
        by dsimp [w]; split_ifs <;> simpa using hz.2⟩
      exact hr_sub (by simpa [Metric.mem_ball] using hw_ball) hw_ne (hu_eq w hw_B)
  have hRFn := (RFn_analytic_and_bound ht hb hKdef hK).1
  have hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z := fun z hz => by
    have hu_an : AnalyticAt ℂ (fun w => σ * u0Fn w) z := analyticAt_const.mul (hu0 z hz).2.2.2.1
    have hu_ne : σ * u0Fn z ≠ 0 := mul_ne_zero (by rcases hσ_sign with hs | hs <;> rw [hs] <;> norm_num) (hu0 z hz).2.2.2.2.1
    have hsum_an : ∀ (c : ℕ → ℂ) (sg : ℂ),
        AnalyticAt ℂ (fun w => ∑ n ∈ Finset.Icc 1 K, c n * (n : ℂ) ^ (-1 / 2 + sg * w)) z := fun c sg =>
      Finset.analyticAt_fun_sum _ fun n hn => by
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
        rw [show (fun w : ℂ => c n * (n : ℂ) ^ (-1 / 2 + sg * w)) =
          fun w => c n * Complex.exp (Complex.log (n : ℂ) * (-1 / 2 + sg * w)) by ext w; rw [Complex.cpow_def_of_ne_zero hnc]]
        exact analyticAt_const.mul (Differentiable.analyticAt (fun _ => by fun_prop) z)
    have hsum2 : AnalyticAt ℂ (fun w => ∑ n ∈ Finset.Icc 1 K, a n * (n : ℂ) ^ (-1 / 2 - I * w)) z := by
      simpa only [sub_eq_add_neg, neg_mul] using hsum_an a (-I)
    exact ((hu_an.mul (hsum_an (fun n => star (a n)) I)).add (hsum2.div hu_an hu_ne)).add (hRFn z hz)
  exact ⟨σ, hσ_sign, hF0_an, fun z hz => ⟨hu_eq z hz, hu_ev z hz⟩⟩

/-! ### Section C: Horizontal domination, polynomial bound, Jensen, Landau, vertical good lines, finiteness of zeros -/

def MFn (σ : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then (σ * u0Fn z) * star (a 1) else a 1 / (σ * u0Fn z)

noncomputable def M0_r03c : ℝ :=
  max (Classical.choose C0Fn_bounded_on_QRect) 1

lemma one_le_M0_r03c : 1 ≤ M0_r03c := le_max_right _ _

noncomputable def T0_r03c : ℝ :=
  max (max (Classical.choose Conjectures.TriangleLogSaving.R03aV2) (10 ^ 8)) (100 * M0_r03c ^ 4)

lemma ten_pow_eight_le_T0 : 10 ^ 8 ≤ T0_r03c :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma RFn_norm_le_one {t b : ℝ} {K : ℕ} {w : ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hw : w ∈ BBig t b) : ‖RFn K w‖ ≤ 1 := by
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have hM : ∀ p ∈ QRect, ‖C0Fn p‖ ≤ M0_r03c := fun p hp =>
    ((Classical.choose_spec C0Fn_bounded_on_QRect).2 p hp).trans (le_max_left _ _)
  have htM : 100 * M0_r03c ^ 4 ≤ t := le_trans (le_max_right _ _) ht
  exact (RFn_analytic_and_bound ht_ge hb hKdef hK).2 M0_r03c one_le_M0_r03c hM htM w hw

lemma slitPlane_of_norm_sub_one_le {w : ℂ} (hw : ‖w - 1‖ ≤ 4 / 5) : w ∈ slitPlane := by
  have hre : 1 - w.re ≤ 4 / 5 := by
    calc 1 - w.re = (1 - w).re := by simp
      _ ≤ |((1 - w : ℂ)).re| := le_abs_self _
      _ ≤ ‖1 - w‖ := Complex.abs_re_le_norm _
      _ = ‖w - 1‖ := norm_sub_rev 1 w
      _ ≤ 4 / 5 := hw
  left; linarith

lemma horizontal_domination {t b : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ} {z : ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    (hzre : z.re ∈ Set.Icc t b) (hzim : |z.im| = 3 / 2) :
    ‖F0Fn K σ a z / MFn σ a z - 1‖ ≤ 4 / 5 ∧
      ‖MFn σ a z‖ / 5 ≤ ‖F0Fn K σ a z‖ ∧
      F0Fn K σ a z ≠ 0 ∧ MFn σ a z ≠ 0 ∧
      (F0Fn K σ a z / MFn σ a z) ∈ slitPlane ∧
      (z.im = 3 / 2 → 1 / 5 ≤ ‖F0Fn K σ a z‖) := by
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have hzB : z ∈ BBig t b := ⟨⟨by linarith [hzre.1], by linarith [hzre.2]⟩,
    by rw [hzim]; norm_num⟩
  have hu0 := u0_props_on_BBig ht_ge hb z hzB
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hsu_ne : σ * u0Fn z ≠ 0 := mul_ne_zero hσ_ne hu0.2.2.2.2.1
  have hsu_sq : (σ * u0Fn z) ^ 2 = chiFn z := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [mul_pow, hσ2, one_mul, hu0.2.2.2.2.2.1]
  have hc_bd : ‖RFn K z‖ ≤ 1 := RFn_norm_le_one ht hb hKdef hK hzB
  have ht_a : Classical.choose Conjectures.TriangleLogSaving.R03aV2 ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ha' : ∀ n ∈ Finset.Icc 1 ⌊Real.sqrt ((t + 2 * Real.sqrt t) / (2 * π))⌋₊, ‖a n‖ ≤ 1 := by
    intro n hn; exact ha n (by simpa [hb, hKdef] using hn)
  have hzb : z.re ≤ t + 2 * Real.sqrt t := by rw [← hb]; exact hzre.2
  have hr03a := (Classical.choose_spec Conjectures.TriangleLogSaving.R03aV2).2 t ht_a
    a z (RFn K z) ha1 ha' hzre.1 hzb hzim hc_bd
  have hmain := hr03a.2 (σ * u0Fn z) hsu_ne hsu_sq
  have hK_eq : ⌊Real.sqrt ((t + 2 * Real.sqrt t) / (2 * π))⌋₊ = K := by rw [← hb, ← hKdef]
  dsimp only at hmain
  rw [hK_eq] at hmain
  have hF_eq : (σ * u0Fn z) * (∑ n ∈ Finset.Icc 1 K, star (a n) * (n : ℂ) ^ (-1 / 2 + I * z)) +
      (∑ n ∈ Finset.Icc 1 K, a n * (n : ℂ) ^ (-1 / 2 - I * z)) / (σ * u0Fn z) + RFn K z =
      F0Fn K σ a z := rfl
  have hM_eq : (if 0 < z.im then (σ * u0Fn z) * star (a 1) else a 1 / (σ * u0Fn z)) =
      MFn σ a z := rfl
  rw [hF_eq, hM_eq] at hmain
  have ha1_ne : a 1 ≠ 0 := fun h => by rw [h, norm_zero] at ha1; norm_num at ha1
  have hM_ne : MFn σ a z ≠ 0 := by
    dsimp [MFn]; split_ifs
    · exact mul_ne_zero hsu_ne (star_ne_zero.mpr ha1_ne)
    · exact div_ne_zero ha1_ne hsu_ne
  have hF0_ne : F0Fn K σ a z ≠ 0 := fun h => by
    rw [h, norm_zero] at hmain
    have hMp : 0 < ‖MFn σ a z‖ := norm_pos_iff.mpr hM_ne
    linarith [hmain.2]
  have htop : z.im = 3 / 2 → 1 / 5 ≤ ‖F0Fn K σ a z‖ := fun h => by
    have hMn : 1 ≤ ‖MFn σ a z‖ := by
      dsimp [MFn]
      have hpos_im : 0 < z.im := by linarith
      simp only [hpos_im, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_conj, ha1, mul_one,
        show ‖σ‖ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
      have hz_eq : z = (z.re : ℂ) + (3 / 2 : ℝ) * I := by
        apply Complex.ext <;> simp [h]
      rw [hz_eq]
      exact u0_norm_ge_one_top ht_ge hb hzre
    linarith [hmain.2]
  exact ⟨hmain.1, hmain.2, hF0_ne, hM_ne, slitPlane_of_norm_sub_one_le hmain.1, htop⟩

lemma closedBall8_subset_BBig {t b x : ℝ} (_ht : 10 ^ 8 ≤ t) (_hb : b = t + 2 * Real.sqrt t)
    (hx : x ∈ Set.Icc t b) :
    Metric.closedBall ((x : ℂ) + (3 / 2 : ℝ) * I) 8 ⊆ BBig t b := fun w hw => by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre := abs_le.mp ((show w.re - x = (w - ((x : ℂ) + (3 / 2 : ℝ) * I)).re by simp) ▸ (Complex.abs_re_le_norm _).trans hw)
  have him := abs_le.mp ((show w.im - 3 / 2 = (w - ((x : ℂ) + (3 / 2 : ℝ) * I)).im by simp) ▸ (Complex.abs_im_le_norm _).trans hw)
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma cpow_norm_le_pow_ten {t : ℝ} {w : ℂ} {n : ℕ} (ht : 10 ^ 8 ≤ t)
    (hn1 : 1 ≤ n) (hn_le : (n : ℝ) ≤ t) (hw : |w.im| ≤ 10) :
    ‖(n : ℂ) ^ (-1 / 2 + I * w)‖ ≤ t ^ 10 ∧ ‖(n : ℂ) ^ (-1 / 2 - I * w)‖ ≤ t ^ 10 := by
  have ht_pos : 0 < t := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog_le : Real.log n ≤ Real.log t := Real.log_le_log hn_pos hn_le
  have him := abs_le.mp hw
  have hlog_eq : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hn_pos.le]
  have hhalf : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  have hbd : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
      (Complex.log (n : ℂ) * (-1 / 2 + (sg : ℂ) * (I * w))).re = Real.log n * (-1 / 2 - sg * w.im) := fun sg _ => by
    rw [hlog_eq, hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have hexp_le : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      Real.exp (Real.log n * (-1 / 2 - sg * w.im)) ≤ t ^ 10 := fun sg hsg => by
    rw [← Real.rpow_natCast t 10, Real.rpow_def_of_pos ht_pos]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log n * (-1 / 2 - sg * w.im) ≤ Real.log n * 10 :=
          mul_le_mul_of_nonneg_left (by rcases hsg with rfl | rfl <;> linarith) hlog_nn
      _ ≤ Real.log t * 10 := mul_le_mul_of_nonneg_right hlog_le (by norm_num)
      _ = Real.log t * ((10 : ℕ) : ℝ) := by norm_num
  constructor
  · rw [Complex.cpow_def_of_ne_zero hnc, Complex.norm_exp, show -1 / 2 + I * w = -1 / 2 + (1 : ℝ) * (I * w) by simp, hbd 1 (Or.inl rfl)]
    exact hexp_le 1 (Or.inl rfl)
  · rw [Complex.cpow_def_of_ne_zero hnc, Complex.norm_exp, show -1 / 2 - I * w = -1 / 2 + (-1 : ℝ) * (I * w) by simp; ring, hbd (-1) (Or.inr rfl)]
    exact hexp_le (-1) (Or.inr rfl)

lemma F0Fn_poly_bound {t b : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ} {w : ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    (hw : w ∈ BBig t b) : ‖F0Fn K σ a w‖ ≤ t ^ 21 := by
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have hb_le := b_le_two_mul ht_ge hb
  have hK_le : (K : ℝ) ≤ t := by
    rw [hKdef]
    have hsq : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc (⌊Real.sqrt (b / (2 * π))⌋₊ : ℝ) ≤ Real.sqrt (b / (2 * π)) := Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (div_le_of_le_mul₀ (by positivity) (by linarith) (by nlinarith [Real.pi_gt_three]))
      _ ≤ t := hsq
  have hcp_le : ∀ n ∈ Finset.Icc 1 K, ‖(n : ℂ) ^ (-1 / 2 + I * w)‖ ≤ t ^ 10 ∧ ‖(n : ℂ) ^ (-1 / 2 - I * w)‖ ≤ t ^ 10 :=
    fun n hn => cpow_norm_le_pow_ten ht_ge (Finset.mem_Icc.mp hn).1 (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hK_le) hw.2
  have hsum_bd : ∀ (c : ℕ → ℂ) (sg : ℂ), (∀ n ∈ Finset.Icc 1 K, ‖c n‖ ≤ 1) →
      (∀ n ∈ Finset.Icc 1 K, ‖(n : ℂ) ^ (-1 / 2 + sg * w)‖ ≤ t ^ 10) →
      ‖∑ n ∈ Finset.Icc 1 K, c n * (n : ℂ) ^ (-1 / 2 + sg * w)‖ ≤ t ^ 11 := fun c sg hc hpow =>
    calc _ ≤ ∑ n ∈ Finset.Icc 1 K, ‖c n * (n : ℂ) ^ (-1 / 2 + sg * w)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 K, t ^ 10 := Finset.sum_le_sum fun n hn => by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hc n hn)).trans (hpow n hn)
      _ = ((Finset.Icc 1 K).card : ℝ) * t ^ 10 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * t ^ 10 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 K).card ≤ K)) (by positivity)
      _ ≤ t * t ^ 10 := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = t ^ 11 := by ring
  have hsum1 := hsum_bd (fun n => star (a n)) I (fun n hn => by rw [norm_star]; exact ha n hn) (fun n hn => (hcp_le n hn).1)
  have hsum2 : ‖∑ n ∈ Finset.Icc 1 K, a n * (n : ℂ) ^ (-1 / 2 - I * w)‖ ≤ t ^ 11 := by
    simpa only [sub_eq_add_neg, neg_mul] using hsum_bd a (-I) ha (fun n hn => by simpa [sub_eq_add_neg, neg_mul] using (hcp_le n hn).2)
  have hu0 := u0_props_on_BBig ht_ge hb w hw
  have hσ_norm : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsu : ‖σ * u0Fn w‖ ≤ t ^ 9 := by rw [norm_mul, hσ_norm, one_mul]; exact hu0.2.2.2.2.2.2.1
  have hsu_inv : ‖σ * u0Fn w‖⁻¹ ≤ t ^ 9 := by rw [norm_mul, hσ_norm, one_mul]; exact hu0.2.2.2.2.2.2.2
  have hc_bd : ‖RFn K w‖ ≤ 1 := RFn_norm_le_one ht hb hKdef hK hw
  unfold F0Fn
  calc _ ≤ ‖(σ * u0Fn w) * (∑ n ∈ Finset.Icc 1 K, star (a n) * (n : ℂ) ^ (-1 / 2 + I * w))‖ +
        ‖(∑ n ∈ Finset.Icc 1 K, a n * (n : ℂ) ^ (-1 / 2 - I * w)) / (σ * u0Fn w)‖ + ‖RFn K w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ t ^ 9 * t ^ 11 + t ^ 11 * t ^ 9 + 1 := by
      refine add_le_add (add_le_add ?_ ?_) hc_bd
      · rw [norm_mul]; exact mul_le_mul hsu hsum1 (norm_nonneg _) (by positivity)
      · rw [norm_div, div_eq_mul_inv]; exact mul_le_mul hsum2 hsu_inv (by positivity) (by positivity)
    _ ≤ t ^ 20 + t ^ 20 + t ^ 20 := add_le_add (add_le_add (le_of_eq (by ring)) (le_of_eq (by ring))) (one_le_pow₀ (by linarith))
    _ = 3 * t ^ 20 := by ring
    _ ≤ t * t ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ 21 := by ring

lemma F0Fn_ball8_props {t b x : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    (hx : x ∈ Set.Icc t b) :
    AnalyticOnNhd ℂ (F0Fn K σ a) (Metric.closedBall ((x : ℂ) + (3 / 2 : ℝ) * I) 8) ∧
      F0Fn K σ a ((x : ℂ) + (3 / 2 : ℝ) * I) ≠ 0 ∧
      1 / 5 ≤ ‖F0Fn K σ a ((x : ℂ) + (3 / 2 : ℝ) * I)‖ ∧
      (∀ w ∈ Metric.closedBall ((x : ℂ) + (3 / 2 : ℝ) * I) 8,
        ‖F0Fn K σ a w / F0Fn K σ a ((x : ℂ) + (3 / 2 : ℝ) * I)‖ ≤ t ^ 22) ∧
      (zeroCount (F0Fn K σ a) ((x : ℂ) + (3 / 2 : ℝ) * I) 4 : ℝ) ≤ 44 * Real.log t := by
  let z₀ : ℂ := (x : ℂ) + (3 / 2 : ℝ) * I
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have hsub : Metric.closedBall z₀ 8 ⊆ BBig t b := closedBall8_subset_BBig ht_ge hb hx
  have hf_an : AnalyticOnNhd ℂ (F0Fn K σ a) (Metric.closedBall z₀ 8) := fun w hw => hF0_an w (hsub hw)
  have hz₀_re : z₀.re ∈ Set.Icc t b := by simpa [z₀] using hx
  have hz₀_im : z₀.im = 3 / 2 := by simp [z₀]
  have hz₀_abs : |z₀.im| = 3 / 2 := by rw [hz₀_im, abs_of_pos (by norm_num)]
  have hdom := horizontal_domination ht hb hKdef hK hσ ha1 ha hz₀_re hz₀_abs
  have hf_ne : F0Fn K σ a z₀ ≠ 0 := hdom.2.2.1
  have hlow : 1 / 5 ≤ ‖F0Fn K σ a z₀‖ := hdom.2.2.2.2.2 hz₀_im
  have hball_bd : ∀ w ∈ Metric.closedBall z₀ 8, ‖F0Fn K σ a w / F0Fn K σ a z₀‖ ≤ t ^ 22 := fun w hw => by
    have hw_bd := F0Fn_poly_bound ht hb hKdef hK hσ ha (hsub hw)
    rw [norm_div]
    calc ‖F0Fn K σ a w‖ / ‖F0Fn K σ a z₀‖ ≤ t ^ 21 / (1 / 5) :=
          div_le_div₀ (by positivity) hw_bd (by norm_num) hlow
      _ = 5 * t ^ 21 := by ring
      _ ≤ t * t ^ 21 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t ^ 22 := by ring
  have hzc : (zeroCount (F0Fn K σ a) z₀ 4 : ℝ) ≤ 44 * Real.log t := by
    have hpow_pos : (0 : ℝ) < t ^ 21 := by positivity
    have hjs := zeroCount_le_log_div_log (f := F0Fn K σ a) (z₀ := z₀) (r := 4) (R := 8) (M := t ^ 21)
      (by norm_num) (by norm_num) hpow_pos hf_an hf_ne
      (fun w hw => F0Fn_poly_bound ht hb hKdef hK hσ ha (hsub (Metric.sphere_subset_closedBall hw)))
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      exact (Real.log_exp (1 / 2)).symm.le.trans (Real.log_le_log (Real.exp_pos _) h1)
    have ht_pos : 0 < t := by linarith
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hnum : Real.log (t ^ 21 / ‖F0Fn K σ a z₀‖) ≤ 22 * Real.log t := by
      have hdiv : t ^ 21 / ‖F0Fn K σ a z₀‖ ≤ t ^ 22 := by
        calc t ^ 21 / ‖F0Fn K σ a z₀‖ ≤ t ^ 21 / (1 / 5) :=
              div_le_div_of_nonneg_left hpow_pos.le (by norm_num) hlow
          _ = 5 * t ^ 21 := by ring
          _ ≤ t * t ^ 21 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = t ^ 22 := by ring
      calc Real.log (t ^ 21 / ‖F0Fn K σ a z₀‖) ≤ Real.log (t ^ 22) :=
            Real.log_le_log (div_pos hpow_pos (norm_pos_iff.mpr hf_ne)) hdiv
        _ = 22 * Real.log t := by rw [Real.log_pow]; norm_num
    rw [show (8 : ℝ) / 4 = 2 by norm_num] at hjs
    calc (zeroCount (F0Fn K σ a) z₀ 4 : ℝ) ≤ Real.log (t ^ 21 / ‖F0Fn K σ a z₀‖) / Real.log 2 := hjs
      _ ≤ (22 * Real.log t) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hlog2
      _ = 44 * Real.log t := by ring
  exact ⟨hf_an, hf_ne, hlow, hball_bd, hzc⟩

lemma vertical_cauchy_term_integral_bound (x : ℝ) (ρ : ℂ) :
    |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re| ≤ π := by
  by_cases hρx : ρ.re = x
  · have hzero : ∀ v : ℝ, (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re = 0 := fun v => by
      rw [show (x : ℂ) + I * (v : ℂ) - ρ = I * ((v - ρ.im : ℝ) : ℂ) by apply Complex.ext <;> simp [hρx],
        one_div, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]; simp
    simp_rw [hzero]; simp [Real.pi_pos.le]
  · let dx : ℝ := x - ρ.re
    have hdx : dx ≠ 0 := sub_ne_zero.mpr (Ne.symm hρx)
    have hderiv : ∀ v ∈ Set.uIcc (-3 / 2 : ℝ) (3 / 2 : ℝ),
        HasDerivAt (fun u : ℝ => Real.arctan ((u - ρ.im) / dx)) (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re v := fun v _ => by
      have hinner : HasDerivAt (fun u : ℝ => (u - ρ.im) / dx) (1 / dx) v := by
        simpa using ((hasDerivAt_id v).sub_const ρ.im).div_const dx
      have hcomp := (Real.hasDerivAt_arctan ((v - ρ.im) / dx)).comp v hinner
      have heq_re : (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re = 1 / (1 + ((v - ρ.im) / dx) ^ 2) * (1 / dx) := by
        have hden : dx ^ 2 + (v - ρ.im) ^ 2 ≠ 0 := by positivity
        have h1 : (x : ℂ) + I * (v : ℂ) - ρ = (dx : ℂ) + ((v : ℂ) - (ρ.im : ℂ)) * I := by apply Complex.ext <;> simp [dx]
        have hinv : ((dx : ℂ) + ((v : ℂ) - (ρ.im : ℂ)) * I)⁻¹ =
            ((dx : ℂ) - ((v : ℂ) - (ρ.im : ℂ)) * I) / ((dx ^ 2 + (v - ρ.im) ^ 2 : ℝ) : ℂ) := by
          rw [inv_eq_one_div, div_eq_div_iff (fun h => hdx (by simpa using congrArg Complex.re h)) (Complex.ofReal_ne_zero.mpr hden)]
          calc (1 : ℂ) * ((dx ^ 2 + (v - ρ.im) ^ 2 : ℝ) : ℂ) = (dx : ℂ) ^ 2 - (((v : ℂ) - (ρ.im : ℂ)) * I) ^ 2 := by
                push_cast; rw [mul_pow, Complex.I_sq]; ring
            _ = ((dx : ℂ) - ((v : ℂ) - (ρ.im : ℂ)) * I) * ((dx : ℂ) + ((v : ℂ) - (ρ.im : ℂ)) * I) := by ring
        have hre_div : (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re = dx / (dx ^ 2 + (v - ρ.im) ^ 2) := by
          rw [one_div, h1, hinv, Complex.div_ofReal_re]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.sub_im, Complex.ofReal_im, Complex.I_im, sub_self]; norm_num
        rw [hre_div]; field_simp [hdx, hden]
      exact hcomp.congr_deriv heq_re.symm
    have hcont : Continuous fun v : ℝ => (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re := by
      simpa only [one_div, Function.comp_def, Pi.inv_apply] using Complex.continuous_re.comp
        ((by fun_prop : Continuous fun v : ℝ => (x : ℂ) + I * (v : ℂ) - ρ).inv₀
          fun v h => hρx (by simpa [sub_eq_zero, eq_comm] using congrArg Complex.re h))
    change |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (1 / ((x : ℂ) + I * (v : ℂ) - ρ)).re| ≤ π
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-3 / 2) (3 / 2))]
    have h1 := Real.arctan_lt_pi_div_two ((3 / 2 - ρ.im) / dx)
    have h2 := Real.neg_pi_div_two_lt_arctan ((3 / 2 - ρ.im) / dx)
    have h3 := Real.arctan_lt_pi_div_two ((-3 / 2 - ρ.im) / dx)
    have h4 := Real.neg_pi_div_two_lt_arctan ((-3 / 2 - ρ.im) / dx)
    rw [abs_le]; constructor <;> linarith

lemma vertical_logDeriv_integral_bound {t b x : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    (hx : x ∈ Set.Icc t b)
    (hno : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F0Fn K σ a ((x : ℂ) + I * (v : ℂ)) ≠ 0) :
    |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (logDeriv (F0Fn K σ a) ((x : ℂ) + I * (v : ℂ))).re| ≤
      1150 * Real.log t := by
  let F := F0Fn K σ a; let p : ℝ → ℂ := fun v => (x : ℂ) + I * (v : ℂ)
  let z₀ : ℂ := (x : ℂ) + (3 / 2 : ℝ) * I
  have hball := F0Fn_ball8_props ht hb hKdef hK hσ hF0_an ha1 ha hx
  let D := MeromorphicOn.divisor F (Metric.closedBall z₀ 4)
  have hf_an4 : AnalyticOnNhd ℂ F (Metric.closedBall z₀ 4) := hball.1.mono (Metric.closedBall_subset_closedBall (by norm_num))
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall z₀ 4)
  let S : Finset ℂ := hD_fin.toFinset
  let Ssum : ℝ → ℝ := fun v => (∑ ρ ∈ S, (D ρ : ℂ) / (p v - ρ)).re
  have hland : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ),
      ‖(logDeriv F (p v) - ∑ ρ ∈ S, (D ρ : ℂ) / (p v - ρ)).re‖ ≤ 308 * Real.log t := fun v hv => by
    have hv_ball : p v ∈ Metric.closedBall z₀ 3 := by
      rw [Metric.mem_closedBall, dist_eq_norm, show p v - z₀ = (((v - 3 / 2 : ℝ) : ℂ)) * I by apply Complex.ext <;> simp [p, z₀],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hv.1, hv.2]
    have hL := landau_logDeriv_le_of_lt (r := 3) (R := 8) (M := t ^ 22) (by norm_num) (by norm_num)
      hball.1 hball.2.1 (fun w hw => hball.2.2.2.1 w (Metric.sphere_subset_closedBall hw)) hv_ball (hno v hv)
    have hD_eq : (∑ᶠ ρ, (MeromorphicOn.divisor F (Metric.closedBall z₀ (8 / 2)) ρ : ℂ) / (p v - ρ)) =
        ∑ ρ ∈ S, (D ρ : ℂ) / (p v - ρ) := by
      rw [show (8 : ℝ) / 2 = 4 by norm_num]
      exact finsum_eq_sum_of_support_subset _ fun ρ hρ => by
        simp only [Function.mem_support, ne_eq] at hρ
        exact Finset.mem_coe.mpr (hD_fin.mem_toFinset.mpr fun h0 => hρ (by simp [D, h0]))
    rw [hD_eq, show 2 * ((8 : ℝ) / 2 + 3) / ((8 : ℝ) / 2 - 3) ^ 2 * Real.log (t ^ 22) = 308 * Real.log t by
      rw [Real.log_pow]; norm_num; ring] at hL
    exact (Complex.abs_re_le_norm _).trans hL
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have hpath : Continuous p := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hld_cont : ContinuousOn (fun v : ℝ => (logDeriv F (p v)).re) (Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) := by
    refine Complex.continuous_re.comp_continuousOn fun v hv => ?_
    have han := hF0_an (p v) ⟨by simp [p]; constructor <;> linarith [hx.1, hx.2],
      by simp [p]; rw [abs_le]; constructor <;> linarith [hv.1, hv.2]⟩
    exact ((ContinuousAt.comp (g := deriv F) (f := p) han.deriv.continuousAt (hpath.continuousAt (x := v))).div
      (ContinuousAt.comp (g := F) (f := p) han.continuousAt (hpath.continuousAt (x := v))) (hno v hv)).continuousWithinAt
  have hterm_cont : ∀ ρ ∈ S, ContinuousOn (fun v : ℝ => ((D ρ : ℂ) / (p v - ρ)).re) (Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) :=
    fun ρ hρ v hv => Complex.continuous_re.continuousAt.comp_continuousWithinAt ((continuousAt_const.div
      ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub continuousAt_const)
      fun heq => by
        have hsupp := hD_fin.mem_toFinset.mp hρ
        rw [divisor_support_eq_zeroSet (by norm_num) hf_an4 hball.2.1] at hsupp
        exact hno v hv (by dsimp [p] at heq; rw [sub_eq_zero.mp heq]; exact hsupp.2)).continuousWithinAt)
  have hint_ld : IntervalIntegrable (fun v : ℝ => (logDeriv F (p v)).re) volume (-3 / 2) (3 / 2) :=
    hld_cont.intervalIntegrable_of_Icc (by norm_num)
  have hint_sum : IntervalIntegrable Ssum volume (-3 / 2) (3 / 2) := by
    rw [show Ssum = ∑ ρ ∈ S, fun v : ℝ => ((D ρ : ℂ) / (p v - ρ)).re by ext v; simp [Ssum, Finset.sum_apply]]
    exact IntervalIntegrable.sum S fun ρ hρ => (hterm_cont ρ hρ).intervalIntegrable_of_Icc (by norm_num)
  have hrem_int : |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), ((logDeriv F (p v)).re - Ssum v)| ≤ 924 * Real.log t := by
    calc _ ≤ ∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), 308 * Real.log t :=
          (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
            (intervalIntegral.integral_mono_on (by norm_num) (hint_ld.sub hint_sum).abs intervalIntegrable_const fun v hv => by
              simpa [Ssum] using hland v hv)
      _ = 924 * Real.log t := by rw [intervalIntegral.integral_const]; norm_num; ring
  have hpoles_int : |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), Ssum v| ≤ 176 * Real.log t := by
    have hrw : ∀ v : ℝ, Ssum v = ∑ ρ ∈ S, (D ρ : ℝ) * (1 / (p v - ρ)).re := fun v => by
      simp [Ssum, Complex.re_sum, div_eq_mul_inv]
    simp_rw [hrw]
    rw [intervalIntegral.integral_finsetSum fun ρ hρ => by
      rw [show (fun v : ℝ => (D ρ : ℝ) * (1 / (p v - ρ)).re) = fun v : ℝ => ((D ρ : ℂ) / (p v - ρ)).re by
        ext v; simp [div_eq_mul_inv]]
      exact (hterm_cont ρ hρ).intervalIntegrable_of_Icc (by norm_num)]
    have hD_nn : ∀ ρ, 0 ≤ (D ρ : ℝ) := fun ρ => by exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an4 ρ)
    have hsumD : ∑ ρ ∈ S, (D ρ : ℝ) = (zeroCount F z₀ 4 : ℝ) := by
      rw [zeroCount_coe_real hf_an4]
      exact (finsum_eq_sum_of_support_subset _ fun ρ hρ => by
        simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hρ
        exact Finset.mem_coe.mpr (hD_fin.mem_toFinset.mpr (Function.mem_support.mpr hρ))).symm
    calc _ ≤ ∑ ρ ∈ S, |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (D ρ : ℝ) * (1 / (p v - ρ)).re| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ρ ∈ S, (D ρ : ℝ) * |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (1 / (p v - ρ)).re| :=
          Finset.sum_congr rfl fun ρ _ => by rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (hD_nn ρ)]
      _ ≤ ∑ ρ ∈ S, (D ρ : ℝ) * 4 := Finset.sum_le_sum fun ρ _ =>
          mul_le_mul_of_nonneg_left ((vertical_cauchy_term_integral_bound x ρ).trans Real.pi_lt_four.le) (hD_nn ρ)
      _ = (zeroCount F z₀ 4 : ℝ) * 4 := by rw [← Finset.sum_mul, hsumD]
      _ ≤ (44 * Real.log t) * 4 := mul_le_mul_of_nonneg_right hball.2.2.2.2 (by norm_num)
      _ = 176 * Real.log t := by ring
  rw [show (∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (logDeriv F (p v)).re) =
      (∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), ((logDeriv F (p v)).re - Ssum v)) + ∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), Ssum v by
    rw [← intervalIntegral.integral_add (hint_ld.sub hint_sum) hint_sum]; congr 1; ext v; ring]
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  calc _ ≤ |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), ((logDeriv F (p v)).re - Ssum v)| + |∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), Ssum v| :=
        abs_add_le _ _
    _ ≤ 924 * Real.log t + 176 * Real.log t := add_le_add hrem_int hpoles_int
    _ ≤ 1150 * Real.log t := by linarith

private lemma hasDerivAt_comp_vert {F : ℂ → ℂ} {x v : ℝ}
    (hF : AnalyticAt ℂ F ((x : ℂ) + I * (v : ℂ))) :
    HasDerivAt (fun u : ℝ => F ((x : ℂ) + I * (u : ℂ)))
      (I * deriv F ((x : ℂ) + I * (v : ℂ))) v := by
  have hp : HasDerivAt (fun u : ℝ => (x : ℂ) + I * (u : ℂ)) I v := by
    simpa using ((hasDerivAt_id v).ofReal_comp.const_mul I).const_add (x : ℂ)
  have hf := (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v hp
  simpa [Function.comp_def, mul_comm] using hf

private lemma hasDerivAt_comp_horiz {F : ℂ → ℂ} {s y : ℝ}
    (hF : AnalyticAt ℂ F ((s : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun u : ℝ => F ((u : ℂ) + (y : ℂ) * I))
      (deriv F ((s : ℂ) + (y : ℂ) * I)) s := by
  have hp : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) 1 s := by
    simpa using (hasDerivAt_id s).ofReal_comp.add_const ((y : ℂ) * I)
  have hf := (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hp
  simpa [Function.comp_def] using hf

lemma vertical_good_of_no_zeros {t b x : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    (hx : x ∈ Set.Icc t b)
    (hno : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F0Fn K σ a ((x : ℂ) + I * (v : ℂ)) ≠ 0) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) ∧
      |β (3 / 2) - β (-3 / 2)| ≤ 1150 * Real.log t ∧
      ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ),
        let w := F0Fn K σ a ((x : ℂ) + I * (v : ℂ))
        w ≠ 0 ∧ Complex.exp (I * (β v : ℂ)) * (‖w‖ : ℂ) = w := by
  let F := F0Fn K σ a; let p : ℝ → ℂ := fun v => (x : ℂ) + I * (v : ℂ)
  let f : ℝ → ℂ := fun v => F (p v); let g : ℝ → ℂ := fun v => I * logDeriv F (p v)
  have hpath : Continuous p := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hf_an : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), AnalyticAt ℂ F (p v) := fun v hv => hF0_an (p v)
    ⟨by simp [p]; constructor <;> linarith [hx.1, hx.2], by simp [p]; rw [abs_le]; constructor <;> linarith [hv.1, hv.2]⟩
  have hg_cont : ContinuousOn g (Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) := fun v hv =>
    (continuousAt_const.mul ((ContinuousAt.comp (g := deriv F) (f := p) (hf_an v hv).deriv.continuousAt (hpath.continuousAt (x := v))).div
      (ContinuousAt.comp (g := F) (f := p) (hf_an v hv).continuousAt (hpath.continuousAt (x := v))) (hno v hv))).continuousWithinAt
  let L : ℝ → ℂ := fun v => Complex.log (f (-3 / 2)) + ∫ u in (-3 / 2 : ℝ)..v, g u
  have hL_deriv : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), HasDerivWithinAt L (g v) (Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) v := fun v hv => by
    have := Fact.mk hv
    exact HasDerivWithinAt.const_add _ (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg_cont.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv.1)
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v) (hg_cont.continuousWithinAt hv))
  let φ : ℝ → ℂ := fun v => f v * Complex.exp (-L v)
  have hφ_deriv : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), HasDerivWithinAt φ 0 (Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) v := fun v hv => by
    have hprod := (hasDerivAt_comp_vert (hf_an v hv)).hasDerivWithinAt (s := Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ)) |>.mul ((hL_deriv v hv).neg.cexp)
    refine hprod.congr_deriv ?_
    have hfv : F (p v) ≠ 0 := hno v hv
    dsimp only [g, f]; rw [logDeriv_apply]; field_simp [hfv]; ring
  have hφ_const : ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), φ v = φ (-3 / 2) :=
    constant_of_derivWithin_zero (fun v hv => (hφ_deriv v hv).differentiableWithinAt)
      (fun v hv => (hφ_deriv v (Set.Ico_subset_Icc_self hv)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) v (Set.Ico_subset_Icc_self hv)))
  have hφ_base : φ (-3 / 2) = 1 := by
    dsimp [φ, L]; rw [intervalIntegral.integral_same, add_zero, Complex.exp_neg,
      Complex.exp_log (hno (-3 / 2) ⟨le_rfl, by norm_num⟩)]
    exact mul_inv_cancel₀ (hno (-3 / 2) ⟨le_rfl, by norm_num⟩)
  refine ⟨fun v => (L v).im, Complex.continuous_im.comp_continuousOn fun v hv => (hL_deriv v hv).continuousWithinAt, ?_, ?_⟩
  · have hdiff : (L (3 / 2)).im - (L (-3 / 2)).im = ∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (logDeriv F (p v)).re := by
      rw [show (L (3 / 2)).im - (L (-3 / 2)).im = (L (3 / 2) - L (-3 / 2)).im by rfl,
        show L (3 / 2) - L (-3 / 2) = ∫ u in (-3 / 2 : ℝ)..(3 / 2 : ℝ), g u by dsimp [L]; rw [intervalIntegral.integral_same]; ring]
      simpa [g] using (Complex.imCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable_of_Icc (by norm_num))).symm
    rw [hdiff]; exact vertical_logDeriv_integral_bound ht hb hKdef hK hσ hF0_an ha1 ha hx hno
  · intro v hv
    have hfv : f v = Complex.exp (L v) := by
      have h1 := (hφ_const v hv).trans hφ_base; dsimp [φ] at h1
      calc f v = f v * Complex.exp (-L v) * Complex.exp (L v) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = Complex.exp (L v) := by rw [h1, one_mul]
    refine ⟨hno v hv, ?_⟩
    change Complex.exp (I * ((L v).im : ℂ)) * (‖f v‖ : ℂ) = f v
    rw [hfv, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp

lemma F0Fn_zeros_finite_and_good_exists {t b : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1) :
    let B : Set ℂ := {z | z.re ∈ Set.Icc t b ∧ |z.im| ≤ 3 / 2}
    ∃ A : Finset ℂ,
      (∀ z : ℂ, z ∈ A ↔ z ∈ B ∧ F0Fn K σ a z = 0) ∧
      (∀ z ∈ A, 0 < analyticOrderNatAt (F0Fn K σ a) z) ∧
      (∀ δ : ℝ, 0 < δ → ∃ x y : ℝ, t < x ∧ x < y ∧ y < b ∧ x - t < δ ∧ b - y < δ ∧
        x ∉ A.image Complex.re ∧ y ∉ A.image Complex.re ∧
        x ∈ Set.Icc t b ∧ y ∈ Set.Icc t b ∧
        (∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F0Fn K σ a ((x : ℂ) + I * (v : ℂ)) ≠ 0) ∧
        (∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F0Fn K σ a ((y : ℂ) + I * (v : ℂ)) ≠ 0)) := by
  intro B
  let F := F0Fn K σ a
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have htb_lt : t < b := by rw [hb]; linarith [Real.sqrt_pos.mpr (by linarith : 0 < t)]
  have hB_sub : B ⊆ BBig t b := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  have hzbase_mem : (t : ℂ) + (3 / 2 : ℝ) * I ∈ BBig t b := ⟨by simp; linarith, by simp; norm_num⟩
  have hzbase_ne : F ((t : ℂ) + (3 / 2 : ℝ) * I) ≠ 0 :=
    (horizontal_domination ht hb hKdef hK hσ ha1 ha (z := (t : ℂ) + (3 / 2 : ℝ) * I)
      (by simp [htb_lt.le]) (by simp; norm_num)).2.2.1
  have hord_nt : ∀ z ∈ BBig t b, analyticOrderAt F z ≠ ⊤ := fun z hz =>
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (f := F) (U := BBig t b)
      hF0_an (BBig_convex t b).isPreconnected hzbase_mem hz
      (((hF0_an _ hzbase_mem).analyticOrderAt_eq_zero.mpr hzbase_ne).symm ▸ by simp)
  have hB_comp : IsCompact B := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (b + 2))
      ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Iic.preimage (continuous_abs.comp Complex.continuous_im))) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ b + 3 / 2 := add_le_add (abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩) hz.2
      _ ≤ b + 2 := by norm_num
  have hU_nhds : ∀ z ∈ B, {w : ℂ | w = z ∨ F w ≠ 0} ∈ 𝓝 z := fun z hz => by
    rcases (hF0_an z (hB_sub hz)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact False.elim (hord_nt z (hB_sub hz) (analyticOrderAt_eq_top.mpr h0))
    · rw [eventually_nhdsWithin_iff] at hne; filter_upwards [hne] with w hw; exact or_iff_not_imp_left.mpr hw
  obtain ⟨t₀, _, ht₀_cov⟩ := hB_comp.elim_nhds_subcover (fun z => {w : ℂ | w = z ∨ F w ≠ 0}) hU_nhds
  let A : Finset ℂ := t₀.filter (fun z => z ∈ B ∧ F z = 0)
  have hA_iff : ∀ z : ℂ, z ∈ A ↔ z ∈ B ∧ F z = 0 := fun z =>
    ⟨fun hz => (Finset.mem_filter.mp hz).2, fun ⟨hzB, hz0⟩ => Finset.mem_filter.mpr ⟨by
      have hcov := ht₀_cov hzB; simp only [Set.mem_iUnion] at hcov
      rcases hcov with ⟨c, hc, hwc | hne⟩; exact hwc ▸ hc; exact absurd hz0 hne, hzB, hz0⟩⟩
  refine ⟨A, hA_iff, fun z hz => by
    obtain ⟨hzB, hz0⟩ := (hA_iff z).mp hz
    have hne_zero : analyticOrderAt F z ≠ 0 := fun h0 => ((hF0_an z (hB_sub hzB)).analyticOrderAt_eq_zero.mp h0) hz0
    exact Nat.pos_of_ne_zero fun h => hne_zero (by rw [← Nat.cast_analyticOrderNatAt (hord_nt z (hB_sub hzB)), h]; rfl), ?_⟩
  intro δ hδ
  let d : ℝ := min δ ((b - t) / 3)
  have hd_pos : 0 < d := lt_min hδ (by linarith)
  obtain ⟨x, hxIoo, hx_not⟩ := ((Set.Ioo_infinite (by linarith : t < t + d)).sdiff (Finset.finite_toSet (A.image Complex.re))).nonempty
  obtain ⟨y, hyIoo, hy_not⟩ := ((Set.Ioo_infinite (by linarith : b - d < b)).sdiff (Finset.finite_toSet (A.image Complex.re))).nonempty
  have hd_le1 : d ≤ δ := min_le_left _ _
  have hd_le2 : d ≤ (b - t) / 3 := min_le_right _ _
  have hxB : x ∈ Set.Icc t b := ⟨hxIoo.1.le, by linarith [hxIoo.2, htb_lt]⟩
  have hyB : y ∈ Set.Icc t b := ⟨by linarith [hyIoo.1, htb_lt], hyIoo.2.le⟩
  have hno_line : ∀ r ∈ Set.Icc t b, r ∉ (A.image Complex.re : Set ℝ) →
      ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F ((r : ℂ) + I * (v : ℂ)) ≠ 0 := fun r hrB hr_not v hv h0 =>
    hr_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, (hA_iff _).mpr ⟨⟨by simpa using hrB, by
      simp; exact abs_le.mpr ⟨by linarith [hv.1], hv.2⟩⟩, h0⟩, by simp⟩))
  exact ⟨x, y, hxIoo.1, by linarith [hxIoo.2, hyIoo.1], hyIoo.2,
    by linarith [hxIoo.2], by linarith [hyIoo.1],
    by simpa using hx_not, by simpa using hy_not, hxB, hyB, hno_line x hxB hx_not, hno_line y hyB hy_not⟩

/-! ### Section D: Argument principle, horizontal FTC + MVT, boundary zeros, and main theorem -/

private lemma rectangleBoundary_add {f₁ f₂ : ℂ → ℂ} {z w : ℂ}
    (hf1h1 : IntervalIntegrable (fun s : ℝ => f₁ ((s : ℂ) + (z.im : ℂ) * I)) volume z.re w.re)
    (hf2h1 : IntervalIntegrable (fun s : ℝ => f₂ ((s : ℂ) + (z.im : ℂ) * I)) volume z.re w.re)
    (hf1h2 : IntervalIntegrable (fun s : ℝ => f₁ ((s : ℂ) + (w.im : ℂ) * I)) volume z.re w.re)
    (hf2h2 : IntervalIntegrable (fun s : ℝ => f₂ ((s : ℂ) + (w.im : ℂ) * I)) volume z.re w.re)
    (hf1v1 : IntervalIntegrable (fun v : ℝ => f₁ ((w.re : ℂ) + (v : ℂ) * I)) volume z.im w.im)
    (hf2v1 : IntervalIntegrable (fun v : ℝ => f₂ ((w.re : ℂ) + (v : ℂ) * I)) volume z.im w.im)
    (hf1v2 : IntervalIntegrable (fun v : ℝ => f₁ ((z.re : ℂ) + (v : ℂ) * I)) volume z.im w.im)
    (hf2v2 : IntervalIntegrable (fun v : ℝ => f₂ ((z.re : ℂ) + (v : ℂ) * I)) volume z.im w.im) :
    rectangleBoundary (fun u => f₁ u + f₂ u) z w =
      rectangleBoundary f₁ z w + rectangleBoundary f₂ z w := by
  unfold rectangleBoundary
  rw [intervalIntegral.integral_add hf1h1 hf2h1, intervalIntegral.integral_add hf1h2 hf2h2,
    intervalIntegral.integral_add hf1v1 hf2v1, intervalIntegral.integral_add hf1v2 hf2v2]
  ring

private lemma logDeriv_mul_linear_add {g : ℂ → ℂ} {p u : ℂ} (hup : u ≠ p)
    (hg : AnalyticAt ℂ g u) (hgu : g u ≠ 0) :
    logDeriv (fun v => (v - p) * g v) u = (u - p)⁻¹ + logDeriv g u := by
  have hd : HasDerivAt (fun v : ℂ => (v - p) * g v) (1 * g u + (u - p) * deriv g u) u :=
    ((hasDerivAt_id u).sub_const p).mul hg.differentiableAt.hasDerivAt
  rw [logDeriv_apply, logDeriv_apply, hd.deriv]
  have h1 : u - p ≠ 0 := sub_ne_zero.mpr hup
  field_simp [h1, hgu]

private lemma analyticOrderAt_sub_const (p ρ : ℂ) :
    analyticOrderAt (fun u : ℂ => u - p) ρ = if ρ = p then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ => 1, analyticAt_const, by simp, Filter.Eventually.of_forall fun _ => by simp⟩
  · exact ((analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero).mpr
      (sub_ne_zero.mpr h)

set_option maxHeartbeats 400000 in
lemma rectangleBoundary_logDeriv_eq {x y : ℝ} (hxy : x < y) :
    let z : ℂ := (x : ℂ) + (-3 / 2 : ℝ) * I
    let w : ℂ := (y : ℂ) + (3 / 2 : ℝ) * I
    let R : Set ℂ := {u | u.re ∈ Set.Icc x y ∧ |u.im| ≤ 3 / 2}
    ∀ (N : ℕ) (f : ℂ → ℂ) (S : Finset ℂ),
      (∀ ρ ∈ S, x < ρ.re ∧ ρ.re < y ∧ |ρ.im| < 3 / 2) →
      (∀ u ∈ R, AnalyticAt ℂ f u) →
      (∀ u ∈ R, u ∉ S → f u ≠ 0) →
      (∀ ρ ∈ S, analyticOrderAt f ρ ≠ ⊤) →
      (∑ ρ ∈ S, analyticOrderNatAt f ρ = N) →
      rectangleBoundary (logDeriv f) z w =
        2 * (π : ℂ) * I * (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ)) := by
  intro z w R N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f S hS_in hf_an hf_ne hord_nt hsum
    have hR_eq : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im = R := by
      have hzre : z.re = x := by simp [z]
      have hwre : w.re = y := by simp [w]
      have hzim : z.im = -3 / 2 := by simp [z]
      have hwim : w.im = 3 / 2 := by simp [w]
      rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le hxy.le, Set.uIcc_of_le (by norm_num)]
      ext u
      simp only [Complex.mem_reProdIm, Set.mem_Icc, R, Set.mem_ofPred_eq, abs_le]
      exact ⟨fun h => ⟨h.1, by linarith [h.2.1], h.2.2⟩, fun h => ⟨h.1, by linarith [h.2.1], h.2.2⟩⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hS0 : ∀ ρ ∈ S, analyticOrderNatAt f ρ = 0 := fun ρ hρ => by
        have hle : analyticOrderNatAt f ρ ≤ ∑ r ∈ S, analyticOrderNatAt f r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hρ
        omega
      have hf_all_ne : ∀ u ∈ R, f u ≠ 0 := fun u huR => by
        by_cases huS : u ∈ S
        · have h0 : analyticOrderAt f u = 0 := by
            rw [← Nat.cast_analyticOrderNatAt (hord_nt u huS), hS0 u huS]; rfl
          exact (hf_an u huR).analyticOrderAt_eq_zero.mp h0
        · exact hf_ne u huR huS
      have hdiff : DifferentiableOn ℂ (logDeriv f) (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
        rw [hR_eq]
        intro u huR
        have han := hf_an u huR
        exact ((han.deriv.differentiableAt).div han.differentiableAt (hf_all_ne u huR)).differentiableWithinAt
      have hint0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (logDeriv f) z w hdiff
      change rectangleBoundary (logDeriv f) z w = 0 at hint0
      rw [hint0]
      have hC0 : (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ)) = 0 := by
        rw [Finset.sum_eq_zero]
        intro ρ hρ; simp [hS0 ρ hρ]
      rw [hC0, mul_zero]
    · have hex : ∃ p ∈ S, 0 < analyticOrderNatAt f p := by
        by_contra hno
        push Not at hno
        have h0 : ∑ ρ ∈ S, analyticOrderNatAt f ρ = 0 := Finset.sum_eq_zero fun ρ hρ => Nat.le_zero.mp (hno ρ hρ)
        linarith
      obtain ⟨p, hpS, hp_pos⟩ := hex
      have hp_in := hS_in p hpS
      have hp_re : z.re < p.re ∧ p.re < w.re := by simpa [z, w] using ⟨hp_in.1, hp_in.2.1⟩
      have hp_im : z.im < p.im ∧ p.im < w.im := by
        have him := abs_lt.mp hp_in.2.2
        simpa [z, w] using ⟨by linarith [him.1], him.2⟩
      have hp0 : f p = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hp_pos.ne'
      let g : ℂ → ℂ := dslope f p
      have hprod_eq : (fun u => (u - p) * g u) = f := by
        ext u
        rw [← smul_eq_mul, sub_smul_dslope, hp0, sub_zero]
      have hg_an : ∀ u ∈ R, AnalyticAt ℂ g u := fun u huR => (hf_an u huR).dslope p
      have hg_ne : ∀ u ∈ R, u ∉ S → g u ≠ 0 := fun u huR huS h0 => by
        have h1 := congrFun hprod_eq u
        simp only [h0, mul_zero] at h1
        exact hf_ne u huR huS h1.symm
      have hg_ord : ∀ ρ ∈ S,
          analyticOrderAt f ρ = (if ρ = p then 1 else 0) + analyticOrderAt g ρ ∧
          analyticOrderAt g ρ ≠ ⊤ := fun ρ hρ => by
        have hρR : ρ ∈ R := by
          have hr := hS_in ρ hρ
          exact ⟨⟨hr.1.le, hr.2.1.le⟩, hr.2.2.le⟩
        have h1 : analyticOrderAt f ρ = analyticOrderAt (fun u => u - p) ρ + analyticOrderAt g ρ := by
          rw [← hprod_eq]
          exact analyticOrderAt_mul (f := fun u : ℂ => u - p) (g := g)
            (analyticAt_id.sub analyticAt_const) (hg_an ρ hρR)
        rw [analyticOrderAt_sub_const] at h1
        refine ⟨h1, ?_⟩
        intro htop
        apply hord_nt ρ hρ
        rw [h1, htop]
        split_ifs <;> simp
      have hg_nat : ∀ ρ ∈ S,
          analyticOrderNatAt f ρ = (if ρ = p then 1 else 0) + analyticOrderNatAt g ρ := fun ρ hρ => by
        have ho := (hg_ord ρ hρ).1
        have hf_nt := hord_nt ρ hρ
        have hg_nt := (hg_ord ρ hρ).2
        apply Nat.cast_injective (R := ℕ∞)
        rw [Nat.cast_analyticOrderNatAt hf_nt, Nat.cast_add, Nat.cast_analyticOrderNatAt hg_nt, ho]
        split_ifs <;> simp
      have hsum_g : ∑ ρ ∈ S, analyticOrderNatAt g ρ = N - 1 := by
        have hsum_eq : ∑ ρ ∈ S, analyticOrderNatAt f ρ =
            ∑ ρ ∈ S, ((if ρ = p then 1 else 0) + analyticOrderNatAt g ρ) := Finset.sum_congr rfl hg_nat
        rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_eq
        simp only [hpS, ↓reduceIte] at hsum_eq
        omega
      have hIH := ih (N - 1) (Nat.sub_lt hN_pos Nat.one_pos) g S hS_in hg_an hg_ne
        (fun ρ hρ => (hg_ord ρ hρ).2) hsum_g
      have hbdy_notS : ∀ u ∈ R, u.re = x ∨ u.re = y ∨ |u.im| = 3 / 2 → u ∉ S := by
        intro u _ hu huS
        have hi := hS_in u huS
        rcases hu with h | h | h <;> linarith [hi.1, hi.2.1, hi.2.2]
      have hbdy_log : ∀ u ∈ R, u.re = x ∨ u.re = y ∨ |u.im| = 3 / 2 →
          logDeriv f u = (u - p)⁻¹ + logDeriv g u := fun u huR hu => by
        have huS := hbdy_notS u huR hu
        have hup : u ≠ p := fun h => huS (h ▸ hpS)
        calc logDeriv f u = logDeriv (fun v => (v - p) * g v) u := by rw [hprod_eq]
          _ = (u - p)⁻¹ + logDeriv g u := logDeriv_mul_linear_add hup (hg_an u huR) (hg_ne u huR huS)
      have hzre : z.re = x := by simp [z]
      have hwre : w.re = y := by simp [w]
      have hzim : z.im = -3 / 2 := by simp [z]
      have hwim : w.im = 3 / 2 := by simp [w]
      have h_int_inv_h : ∀ (α : ℝ), α = -3 / 2 ∨ α = 3 / 2 →
          IntervalIntegrable (fun s : ℝ => (((s : ℂ) + (α : ℂ) * I) - p)⁻¹) volume z.re w.re := fun α hα =>
        (Continuous.inv₀ (by fun_prop) fun s h => by
          have him : α - p.im = 0 := by simpa using congrArg Complex.im h
          rcases hα with rfl | rfl <;> linarith [hp_im.1, hp_im.2, hzim, hwim]).intervalIntegrable _ _
      have h_int_inv_v : ∀ (β : ℝ), β = x ∨ β = y →
          IntervalIntegrable (fun v : ℝ => (((β : ℂ) + (v : ℂ) * I) - p)⁻¹) volume z.im w.im := fun β hβ =>
        (Continuous.inv₀ (by fun_prop) fun v h => by
          have hre : β - p.re = 0 := by simpa using congrArg Complex.re h
          rcases hβ with rfl | rfl <;> linarith [hp_re.1, hp_re.2, hzre, hwre]).intervalIntegrable _ _
      have h_int_g_h : ∀ (α : ℝ), α = -3 / 2 ∨ α = 3 / 2 →
          IntervalIntegrable (fun s : ℝ => logDeriv g ((s : ℂ) + (α : ℂ) * I)) volume z.re w.re := fun α hα => by
        refine ContinuousOn.intervalIntegrable_of_Icc (by simp [z, w, hxy.le]) fun s hs => ?_
        have hsR : (s : ℂ) + (α : ℂ) * I ∈ R := ⟨by simpa [z, w] using hs, by simp; rcases hα with rfl | rfl <;> norm_num⟩
        have hne : g ((s : ℂ) + (α : ℂ) * I) ≠ 0 :=
          hg_ne _ hsR (hbdy_notS _ hsR (Or.inr (Or.inr (by simp; rcases hα with rfl | rfl <;> norm_num))))
        have han := hg_an _ hsR
        have hp_c : Continuous (fun u : ℝ => (u : ℂ) + (α : ℂ) * I) := by fun_prop
        exact ((ContinuousAt.comp (g := deriv g) (f := fun u : ℝ => (u : ℂ) + (α : ℂ) * I) han.deriv.continuousAt (hp_c.continuousAt (x := s))).div
          (ContinuousAt.comp (g := g) (f := fun u : ℝ => (u : ℂ) + (α : ℂ) * I) han.continuousAt (hp_c.continuousAt (x := s))) hne).continuousWithinAt
      have h_int_g_v : ∀ (β : ℝ), β = x ∨ β = y →
          IntervalIntegrable (fun v : ℝ => logDeriv g ((β : ℂ) + (v : ℂ) * I)) volume z.im w.im := fun β hβ => by
        refine ContinuousOn.intervalIntegrable_of_Icc (by simp [z, w]; norm_num) fun v hv => ?_
        have hv' : v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ) := by simpa [z, w, Set.uIcc_of_le (by norm_num : (-3 / 2 : ℝ) ≤ 3 / 2)] using hv
        have hvR : (β : ℂ) + (v : ℂ) * I ∈ R :=
          ⟨by simp; rcases hβ with rfl | rfl <;> constructor <;> linarith, by simp; exact abs_le.mpr ⟨by linarith [hv'.1], hv'.2⟩⟩
        have hne : g ((β : ℂ) + (v : ℂ) * I) ≠ 0 :=
          hg_ne _ hvR (hbdy_notS _ hvR (by simp; rcases hβ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)))
        have han := hg_an _ hvR
        have hp_c : Continuous (fun u : ℝ => (β : ℂ) + (u : ℂ) * I) := by fun_prop
        exact ((ContinuousAt.comp (g := deriv g) (f := fun u : ℝ => (β : ℂ) + (u : ℂ) * I) han.deriv.continuousAt (hp_c.continuousAt (x := v))).div
          (ContinuousAt.comp (g := g) (f := fun u : ℝ => (β : ℂ) + (u : ℂ) * I) han.continuousAt (hp_c.continuousAt (x := v))) hne).continuousWithinAt
      have he_h : ∀ (α : ℝ), α = z.im ∨ α = w.im →
          (∫ s in z.re..w.re, logDeriv f ((s : ℂ) + (α : ℂ) * I)) =
            ∫ s in z.re..w.re, (((s : ℂ) + (α : ℂ) * I - p)⁻¹ + logDeriv g ((s : ℂ) + (α : ℂ) * I)) := fun α hα =>
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le (by rw [hzre, hwre]; exact hxy.le)] at hs
          rcases hα with rfl | rfl
          · exact hbdy_log _ ⟨by simpa [z, w] using hs, by simp [z]; norm_num⟩ (Or.inr (Or.inr (by simp [z]; norm_num)))
          · exact hbdy_log _ ⟨by simpa [z, w] using hs, by simp [w]; norm_num⟩ (Or.inr (Or.inr (by simp [w]; norm_num)))
      have he_v : ∀ (β : ℝ), β = z.re ∨ β = w.re →
          (∫ v in z.im..w.im, logDeriv f ((β : ℂ) + (v : ℂ) * I)) =
            ∫ v in z.im..w.im, (((β : ℂ) + (v : ℂ) * I - p)⁻¹ + logDeriv g ((β : ℂ) + (v : ℂ) * I)) := fun β hβ =>
        intervalIntegral.integral_congr fun v hv => by
          rw [hzim, hwim, Set.uIcc_of_le (by norm_num)] at hv
          have hv' : |v| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
          rcases hβ with rfl | rfl
          · exact hbdy_log _ ⟨by simp [z, hxy.le], by simpa [Complex.add_im] using hv'⟩ (Or.inl (by simp [z]))
          · exact hbdy_log _ ⟨by simp [w, hxy.le], by simpa [Complex.add_im] using hv'⟩ (Or.inr (Or.inl (by simp [w])))
      have hsplit : rectangleBoundary (logDeriv f) z w =
          rectangleBoundary (fun u => (u - p)⁻¹) z w + rectangleBoundary (logDeriv g) z w := by
        have hadd := rectangleBoundary_add (f₁ := fun u => (u - p)⁻¹) (f₂ := logDeriv g)
          (h_int_inv_h z.im (Or.inl hzim)) (h_int_g_h z.im (Or.inl hzim))
          (h_int_inv_h w.im (Or.inr hwim)) (h_int_g_h w.im (Or.inr hwim))
          (h_int_inv_v w.re (Or.inr hwre)) (h_int_g_v w.re (Or.inr hwre))
          (h_int_inv_v z.re (Or.inl hzre)) (h_int_g_v z.re (Or.inl hzre))
        rw [← hadd]; unfold rectangleBoundary
        rw [he_h z.im (Or.inl rfl), he_h w.im (Or.inr rfl), he_v w.re (Or.inr rfl), he_v z.re (Or.inl rfl)]
      have hi := rectangle_cauchyKernel_eq_one hp_re.1 hp_re.2 hp_im.1 hp_im.2
      change 1 / (2 * (π : ℂ) * I) * rectangleBoundary (fun u => (u - p)⁻¹) z w = 1 at hi
      have hπ : (2 * (π : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hi' : rectangleBoundary (fun u => (u - p)⁻¹) z w = 2 * (π : ℂ) * I := by
        rw [one_div, ← div_eq_inv_mul] at hi
        simpa only [one_mul] using (div_eq_iff hπ).mp hi
      rw [hsplit, hi', hIH]
      have hsumC : (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ)) =
          1 + ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) := by
        have h1 : (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ)) =
            ∑ ρ ∈ S, ((if ρ = p then (1 : ℂ) else 0) + (analyticOrderNatAt g ρ : ℂ)) :=
          Finset.sum_congr rfl fun ρ hρ => by
            have := congrArg (Nat.cast (R := ℂ)) (hg_nat ρ hρ)
            simpa [apply_ite] using this
        rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [hpS, ↓reduceIte]
      rw [hsumC]
      ring

lemma horizontal_edges_im_bound {t b x y : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ s ∈ Set.Icc t b, ⌊Real.sqrt (s / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    (hx : t ≤ x) (hxy : x < y) (hy : y ≤ b) :
    |(∫ s in x..y, logDeriv (F0Fn K σ a) ((s : ℂ) + (-3 / 2 : ℝ) * I)).im -
        (∫ s in x..y, logDeriv (F0Fn K σ a) ((s : ℂ) + (3 / 2 : ℝ) * I)).im -
        (y - x) * Real.log (t / (2 * π))| ≤ 500 := by
  let F := F0Fn K σ a; let M := MFn σ a
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have ht_pos : 0 < t := by linarith
  have hu0 := u0_props_on_BBig ht_ge hb
  have hF0_mem : ∀ (s r : ℝ), s ∈ Set.Icc t b → |r| = 3 / 2 → ((s : ℂ) + (r : ℂ) * I) ∈ BBig t b :=
    fun s r hs hr => ⟨by simp; constructor <;> linarith [hs.1, hs.2], by simp [hr]; norm_num⟩
  have hdom_edge : ∀ (s r : ℝ), s ∈ Set.Icc x y → |r| = 3 / 2 →
      F ((s : ℂ) + (r : ℂ) * I) ≠ 0 ∧ M ((s : ℂ) + (r : ℂ) * I) ≠ 0 ∧
      (F ((s : ℂ) + (r : ℂ) * I) / M ((s : ℂ) + (r : ℂ) * I)) ∈ slitPlane := fun s r hs hr => by
    have hdom := horizontal_domination ht hb hKdef hK hσ ha1 ha (z := (s : ℂ) + (r : ℂ) * I)
      (by simpa using ⟨le_trans hx hs.1, le_trans hs.2 hy⟩) (by simpa using hr)
    exact ⟨hdom.2.2.1, hdom.2.2.2.1, hdom.2.2.2.2.1⟩
  let q_edge : ℝ → ℝ → ℂ := fun r s => F ((s : ℂ) + (r : ℂ) * I) / M ((s : ℂ) + (r : ℂ) * I)
  let L_top : ℝ → ℂ := fun s => Complex.log (q_edge (3 / 2) s) + g0Fn ((s : ℂ) + (3 / 2 : ℝ) * I)
  let L_bot : ℝ → ℂ := fun s => Complex.log (q_edge (-3 / 2) s) - g0Fn ((s : ℂ) + (-3 / 2 : ℝ) * I)
  have hM_top_eq : ∀ s : ℝ, M ((s : ℂ) + (3 / 2 : ℝ) * I) = (σ * star (a 1)) * Complex.exp (g0Fn ((s : ℂ) + (3 / 2 : ℝ) * I)) := fun s => by
    dsimp [M, MFn, u0Fn]; simp [show (0 : ℝ) < 3 / 2 by norm_num]; ring
  have hM_bot_eq : ∀ s : ℝ, M ((s : ℂ) + (-3 / 2 : ℝ) * I) = (a 1 / σ) * Complex.exp (-g0Fn ((s : ℂ) + (-3 / 2 : ℝ) * I)) := fun s => by
    dsimp [M, MFn, u0Fn]; simp [show ¬((0 : ℝ) < -3 / 2) by norm_num, Complex.exp_neg]; ring
  have hL_deriv : ∀ (r : ℝ) (hr : |r| = 3 / 2) (L : ℝ → ℂ) (sg : ℂ) (c : ℂ)
      (hsg : sg = 1 ∨ sg = -1)
      (hMeq : ∀ s : ℝ, M ((s : ℂ) + (r : ℂ) * I) = c * Complex.exp (sg * g0Fn ((s : ℂ) + (r : ℂ) * I)))
      (hLdef : ∀ s : ℝ, L s = Complex.log (q_edge r s) + sg * g0Fn ((s : ℂ) + (r : ℂ) * I)),
      ∀ s ∈ Set.Icc x y, HasDerivAt L (logDeriv F ((s : ℂ) + (r : ℂ) * I)) s :=
    fun r hr L sg c hsg hMeq hLdef s hs => by
      have hzB := hF0_mem s r ⟨le_trans hx hs.1, le_trans hs.2 hy⟩ hr
      have hF0_d := hasDerivAt_comp_horiz (hF0_an _ hzB)
      have hg0_d := hasDerivAt_comp_horiz (hu0 _ hzB).2.2.1
      have hd_edge := hdom_edge s r hs hr
      have hM_d : HasDerivAt (fun u : ℝ => M ((u : ℂ) + (r : ℂ) * I))
          (M ((s : ℂ) + (r : ℂ) * I) * (sg * deriv g0Fn ((s : ℂ) + (r : ℂ) * I))) s := by
        have hc := (((hg0_d.const_mul sg).cexp).const_mul c)
        rw [funext hMeq]
        exact hc.congr_deriv (by rw [hMeq]; ring)
      have hlog_d := (Complex.hasDerivAt_log hd_edge.2.2).comp s (hF0_d.div hM_d hd_edge.2.1)
      have hL_eq : L = fun u : ℝ => Complex.log (q_edge r u) + sg * g0Fn ((u : ℂ) + (r : ℂ) * I) := funext hLdef
      rw [hL_eq]
      refine (hlog_d.add (hg0_d.const_mul sg)).congr_deriv ?_
      rw [logDeriv_apply]
      have hM_ne : M ((s : ℂ) + (r : ℂ) * I) ≠ 0 := hd_edge.2.1
      have hF_ne : F ((s : ℂ) + (r : ℂ) * I) ≠ 0 := hd_edge.1
      rcases hsg with rfl | rfl <;> · field_simp [hM_ne, hF_ne]; ring
  have hcont_ld : ∀ (r : ℝ), |r| = 3 / 2 → ContinuousOn (fun s : ℝ => logDeriv F ((s : ℂ) + (r : ℂ) * I)) (Set.Icc x y) :=
    fun r hr s hs => by
      have han := hF0_an _ (hF0_mem s r ⟨le_trans hx hs.1, le_trans hs.2 hy⟩ hr)
      have hp : Continuous (fun u : ℝ => (u : ℂ) + (r : ℂ) * I) := by fun_prop
      exact ((ContinuousAt.comp (g := deriv F) (f := fun u : ℝ => (u : ℂ) + (r : ℂ) * I)
          han.deriv.continuousAt (hp.continuousAt (x := s))).div
        (ContinuousAt.comp (g := F) (f := fun u : ℝ => (u : ℂ) + (r : ℂ) * I)
          han.continuousAt (hp.continuousAt (x := s))) (hdom_edge s r hs hr).1).continuousWithinAt
  have htop_int : ∫ s in x..y, logDeriv F ((s : ℂ) + (3 / 2 : ℝ) * I) = L_top y - L_top x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hL_deriv (3 / 2) (abs_of_pos (by norm_num)) L_top 1 (σ * star (a 1)) (Or.inl rfl)
        (fun u => by simpa using hM_top_eq u) (fun u => by simp [L_top]) s (by rwa [Set.uIcc_of_le hxy.le] at hs))
      ((hcont_ld (3 / 2) (abs_of_pos (by norm_num))).intervalIntegrable_of_Icc hxy.le)
  have hbot_int : ∫ s in x..y, logDeriv F ((s : ℂ) + (-3 / 2 : ℝ) * I) = L_bot y - L_bot x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hL_deriv (-3 / 2) (by norm_num) L_bot (-1) (a 1 / σ) (Or.inr rfl)
        (fun u => by simpa [neg_mul] using hM_bot_eq u) (fun u => by simp [L_bot, sub_eq_add_neg]) s (by rwa [Set.uIcc_of_le hxy.le] at hs))
      ((hcont_ld (-3 / 2) (by norm_num)).intervalIntegrable_of_Icc hxy.le)
  rw [htop_int, hbot_int]
  have hx_tb : x ∈ Set.Icc t b := ⟨hx, hxy.le.trans hy⟩
  have hy_tb : y ∈ Set.Icc t b := ⟨hx.trans hxy.le, hy⟩
  have hg1 := g0_im_asymptotic ht_ge hb hx_tb (by norm_num : |(3 / 2 : ℝ)| ≤ 2)
  have hg2 := g0_im_asymptotic ht_ge hb hy_tb (by norm_num : |(3 / 2 : ℝ)| ≤ 2)
  have hg3 := g0_im_asymptotic ht_ge hb hx_tb (by norm_num : |(-3 / 2 : ℝ)| ≤ 2)
  have hg4 := g0_im_asymptotic ht_ge hb hy_tb (by norm_num : |(-3 / 2 : ℝ)| ≤ 2)
  let φ : ℝ → ℝ := fun s => (s / 2) * Real.log (s / (2 * π)) - s / 2
  have hφ_deriv : ∀ s ∈ Set.Icc x y, HasDerivAt φ ((1 / 2) * Real.log (s / (2 * π))) s := fun s hs => by
    have hs_pos : 0 < s := by linarith [hs.1]
    have hlin_d : HasDerivAt (fun u : ℝ => u / (2 * π)) (1 / (2 * π)) s := by simpa using (hasDerivAt_id s).div_const (2 * π)
    have hlog_d : HasDerivAt (fun u : ℝ => Real.log (u / (2 * π))) ((s / (2 * π))⁻¹ * (1 / (2 * π))) s := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_log (div_pos hs_pos (by positivity : (0 : ℝ) < 2 * π)).ne').comp s hlin_d
    have hhalf_d : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) s := by simpa using (hasDerivAt_id s).div_const 2
    refine ((hhalf_d.mul hlog_d).sub hhalf_d).congr_deriv ?_; field_simp [hs_pos.ne', Real.pi_ne_zero]; ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun s => (1 / 2) * Real.log (s / (2 * π)))
    hxy (fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt) (fun s hs => hφ_deriv s (Set.Ioo_subset_Icc_self hs))
  have hφ_diff : 2 * (φ y - φ x) = (y - x) * Real.log (ξ / (2 * π)) := by
    rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope; linarith
  have hmvt_bd : |2 * (φ y - φ x) - (y - x) * Real.log (t / (2 * π))| ≤ 4 := by
    rw [hφ_diff]
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hlog_sub : Real.log (ξ / (2 * π)) - Real.log (t / (2 * π)) = Real.log (ξ / t) := by
      rw [← Real.log_div (div_pos hξ_pos (by positivity)).ne' (div_pos ht_pos (by positivity)).ne']
      congr 1; field_simp [Real.pi_ne_zero]
    rw [← mul_sub, hlog_sub, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
    have hlog_nn : 0 ≤ Real.log (ξ / t) := Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith [hξ.1]))
    have hlog_ub : Real.log (ξ / t) ≤ (b - t) / t := by
      calc Real.log (ξ / t) ≤ ξ / t - 1 := Real.log_le_sub_one_of_pos (div_pos hξ_pos ht_pos)
        _ = (ξ - t) / t := by field_simp [ht_pos.ne']
        _ ≤ (b - t) / t := div_le_div_of_nonneg_right (by linarith [hξ.2]) ht_pos.le
    rw [abs_of_nonneg hlog_nn]
    calc (y - x) * Real.log (ξ / t) ≤ (b - t) * ((b - t) / t) := mul_le_mul (by linarith) hlog_ub hlog_nn (by linarith)
      _ = 4 * (Real.sqrt t ^ 2 / t) := by rw [hb]; ring
      _ = 4 := by rw [Real.sq_sqrt ht_pos.le, div_self ht_pos.ne', mul_one]
  rw [show (L_bot y - L_bot x).im - (L_top y - L_top x).im =
      (q_edge (-3 / 2) y).arg - (q_edge (-3 / 2) x).arg - (q_edge (3 / 2) y).arg + (q_edge (3 / 2) x).arg +
        (-(g0Fn ((y : ℂ) + (-3 / 2 : ℝ) * I)).im + (g0Fn ((x : ℂ) + (-3 / 2 : ℝ) * I)).im -
          (g0Fn ((y : ℂ) + (3 / 2 : ℝ) * I)).im + (g0Fn ((x : ℂ) + (3 / 2 : ℝ) * I)).im) by
      dsimp only [L_bot, L_top]; simp only [Complex.sub_im, Complex.add_im, Complex.log_im]; ring]
  have harg : ∀ w : ℂ, |w.arg| ≤ 4 := fun w => (Complex.abs_arg_le_pi w).trans Real.pi_lt_four.le
  have harg_bd : |(q_edge (-3 / 2) y).arg - (q_edge (-3 / 2) x).arg - (q_edge (3 / 2) y).arg + (q_edge (3 / 2) x).arg| ≤ 16 := by
    have a1 := abs_le.mp (harg (q_edge (-3 / 2) y)); have a2 := abs_le.mp (harg (q_edge (-3 / 2) x))
    have a3 := abs_le.mp (harg (q_edge (3 / 2) y)); have a4 := abs_le.mp (harg (q_edge (3 / 2) x))
    rw [abs_le]; constructor <;> linarith
  have hdiff_g : |(-(g0Fn ((y : ℂ) + (-3 / 2 : ℝ) * I)).im + (g0Fn ((x : ℂ) + (-3 / 2 : ℝ) * I)).im -
      (g0Fn ((y : ℂ) + (3 / 2 : ℝ) * I)).im + (g0Fn ((x : ℂ) + (3 / 2 : ℝ) * I)).im) - 2 * (φ y - φ x)| ≤ 400 := by
    have h1 := abs_le.mp hg1; have h2 := abs_le.mp hg2; have h3 := abs_le.mp hg3; have h4 := abs_le.mp hg4
    rw [show 2 * (φ y - φ x) = (-(x / 2) * Real.log (x / (2 * π)) + x / 2) - (-(y / 2) * Real.log (y / (2 * π)) + y / 2) +
        (-(x / 2) * Real.log (x / (2 * π)) + x / 2) - (-(y / 2) * Real.log (y / (2 * π)) + y / 2) by dsimp only [φ]; ring, abs_le]
    constructor <;> linarith
  have h1 := abs_le.mp harg_bd; have h2 := abs_le.mp hdiff_g; have h3 := abs_le.mp hmvt_bd
  rw [abs_le]; constructor <;> linarith

lemma F0Fn_zero_count_bound {t b : ℝ} {K : ℕ} {σ : ℂ} {a : ℕ → ℂ}
    (ht : T0_r03c ≤ t) (hb : b = t + 2 * Real.sqrt t)
    (hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊)
    (hK : ∀ s ∈ Set.Icc t b, ⌊Real.sqrt (s / (2 * π))⌋₊ = K)
    (hσ : σ = 1 ∨ σ = -1)
    (hF0_an : ∀ z ∈ BBig t b, AnalyticAt ℂ (F0Fn K σ a) z)
    (ha1 : ‖a 1‖ = 1) (ha : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ ≤ 1)
    {A : Finset ℂ} (hA_iff : ∀ z : ℂ, z ∈ A ↔ (z.re ∈ Set.Icc t b ∧ |z.im| ≤ 3 / 2) ∧ F0Fn K σ a z = 0) :
    |(∑ z ∈ A, (analyticOrderNatAt (F0Fn K σ a) z : ℝ)) -
        (b - t) * Real.log (t / (2 * π)) / (2 * π)| ≤ 1200 * Real.log t := by
  let F := F0Fn K σ a
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have ht_pos : 0 < t := by linarith
  have hlogt_ge := eighteen_le_log ht_ge
  have hlogt_nn : 0 ≤ Real.log t := by linarith
  obtain ⟨A₀, hA₀_iff, _, hgood_ex⟩ := F0Fn_zeros_finite_and_good_exists ht hb hKdef hK hσ hF0_an ha1 ha
  have hA_eq : A = A₀ := by ext z; rw [hA_iff, hA₀_iff]; rfl
  rw [← hA_eq] at hA₀_iff
  obtain ⟨x, y, htx, hxy, hyb, hxt1, hby1, hx_not, hy_not, hx_tb, hy_tb, hx_no, hy_no⟩ := hgood_ex 1 zero_lt_one
  rw [← hA_eq] at hx_not hy_not
  let A_int := A.filter (fun z => x < z.re ∧ z.re < y)
  let A_side := A.filter (fun z => ¬(x < z.re ∧ z.re < y))
  have hsum_split : ∑ z ∈ A, (analyticOrderNatAt F z : ℝ) =
      (∑ z ∈ A_int, (analyticOrderNatAt F z : ℝ)) + (∑ z ∈ A_side, (analyticOrderNatAt F z : ℝ)) := by
    simpa [A_int, A_side] using (Finset.sum_filter_add_sum_filter_not A (fun z => x < z.re ∧ z.re < y)
      (fun z => (analyticOrderNatAt F z : ℝ))).symm
  have hside_bd : ∑ z ∈ A_side, (analyticOrderNatAt F z : ℝ) ≤ 88 * Real.log t := by
    let A_L := A_side.filter (fun z => z.re < x)
    let A_R := A_side.filter (fun z => y < z.re)
    have hdisj : Disjoint A_L A_R := Finset.disjoint_filter.mpr fun z _ h1 h2 => by linarith
    have hside_eq : A_side = A_L ∪ A_R := by
      ext z; simp only [A_L, A_R, Finset.mem_union, Finset.mem_filter, A_side]
      constructor
      · rintro ⟨hz, hnot⟩
        have hre_ne_x : z.re ≠ x := fun h => hx_not (Finset.mem_image.mpr ⟨z, hz, h⟩)
        have hre_ne_y : z.re ≠ y := fun h => hy_not (Finset.mem_image.mpr ⟨z, hz, h⟩)
        rcases lt_or_gt_of_ne hre_ne_x with hlt | hgt
        · exact Or.inl ⟨⟨hz, hnot⟩, hlt⟩
        · exact Or.inr ⟨⟨hz, hnot⟩, lt_of_le_of_ne (not_lt.mp fun hy => hnot ⟨hgt, hy⟩) hre_ne_y.symm⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have h_part : ∀ (S₀ : Finset ℂ) (c : ℝ), c ∈ Set.Icc t b →
        (∀ z ∈ S₀, z ∈ A ∧ |z.re - c| ≤ 1) → ∑ z ∈ S₀, (analyticOrderNatAt F z : ℝ) ≤ 44 * Real.log t := by
      intro S₀ c hc hS₀
      let zc : ℂ := (c : ℂ) + (3 / 2 : ℝ) * I
      have hbc := F0Fn_ball8_props ht hb hKdef hK hσ hF0_an ha1 ha hc
      have hsub : (S₀ : Set ℂ) ⊆ zeroSet F zc 4 := fun z hz => by
        obtain ⟨hzA, hre⟩ := hS₀ z hz
        have h0 := (hA₀_iff z).mp hzA
        refine ⟨?_, h0.2⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have him : |z.im - 3 / 2| ≤ 3 := abs_le.mpr ⟨by linarith [(abs_le.mp h0.1.2).1], by linarith [(abs_le.mp h0.1.2).2]⟩
        calc ‖z - zc‖ ≤ |(z - zc).re| + |(z - zc).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |z.re - c| + |z.im - 3 / 2| := by simp [zc]
          _ ≤ 1 + 3 := add_le_add hre him
          _ = 4 := by norm_num
      have hfin := zeroSet_finite (by norm_num : (0 : ℝ) ≤ 4) (hbc.1.mono (Metric.closedBall_subset_closedBall (by norm_num))) hbc.2.1
      have hzc := zeroCount_eq_sum_analyticOrderNatAt (by norm_num : (0 : ℝ) ≤ 4)
        (hbc.1.mono (Metric.closedBall_subset_closedBall (by norm_num))) hbc.2.1 (Set.Finite.coe_toFinset hfin)
      have hle : ∑ z ∈ S₀, analyticOrderNatAt F z ≤ zeroCount F zc 4 := by
        rw [hzc]; exact Finset.sum_le_sum_of_subset fun z hz => hfin.mem_toFinset.mpr (hsub hz)
      exact le_trans (by exact_mod_cast hle) hbc.2.2.2.2
    have hL_bd := h_part A_L t ⟨le_rfl, (htx.trans hxy |>.trans hyb).le⟩ fun z hz => by
      simp only [Finset.mem_filter, A_L, A_side] at hz
      exact ⟨hz.1.1, abs_le.mpr ⟨by linarith [((hA₀_iff z).mp hz.1.1).1.1.1], by linarith [hz.2, hxt1]⟩⟩
    have hR_bd := h_part A_R b ⟨(htx.trans hxy |>.trans hyb).le, le_rfl⟩ fun z hz => by
      simp only [Finset.mem_filter, A_R, A_side] at hz
      exact ⟨hz.1.1, abs_le.mpr ⟨by linarith [hz.2, hby1], by linarith [((hA₀_iff z).mp hz.1.1).1.1.2]⟩⟩
    rw [hside_eq, Finset.sum_union hdisj]; linarith
  have hint_bd : |∑ z ∈ A_int, (analyticOrderNatAt F z : ℝ) -
      (y - x) * Real.log (t / (2 * π)) / (2 * π)| ≤ 500 * Real.log t := by
    let zc : ℂ := (x : ℂ) + (-3 / 2 : ℝ) * I
    let wc : ℂ := (y : ℂ) + (3 / 2 : ℝ) * I
    let R_xy : Set ℂ := {u | u.re ∈ Set.Icc x y ∧ |u.im| ≤ 3 / 2}
    have hR_sub : R_xy ⊆ BBig t b := fun u hu => ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, by linarith [hu.2]⟩
    have h_in : ∀ ρ ∈ A_int, x < ρ.re ∧ ρ.re < y ∧ |ρ.im| < 3 / 2 := fun ρ hρ => by
      simp only [A_int, Finset.mem_filter] at hρ
      have hmemB := (hA₀_iff ρ).mp hρ.1
      have hnot_rim : |ρ.im| ≠ 3 / 2 := fun him =>
        (horizontal_domination ht hb hKdef hK hσ ha1 ha hmemB.1.1 him).2.2.1 hmemB.2
      exact ⟨hρ.2.1, hρ.2.2, lt_of_le_of_ne hmemB.1.2 hnot_rim⟩
    have hf_ne_R : ∀ u ∈ R_xy, u ∉ A_int → F u ≠ 0 := fun u huR hu_not h0 => by
      have huA : u ∈ A := (hA₀_iff u).mpr ⟨⟨⟨htx.le.trans huR.1.1, huR.1.2.trans hyb.le⟩, huR.2⟩, h0⟩
      exact hu_not (Finset.mem_filter.mpr ⟨huA,
        lt_of_le_of_ne huR.1.1 (Ne.symm fun h => hx_not (Finset.mem_image.mpr ⟨u, huA, h⟩)),
        lt_of_le_of_ne huR.1.2 (fun h => hy_not (Finset.mem_image.mpr ⟨u, huA, h⟩))⟩)
    have hzbase_mem : (t : ℂ) + (3 / 2 : ℝ) * I ∈ BBig t b := ⟨by simp; linarith, by simp; norm_num⟩
    have hzbase_ne : F ((t : ℂ) + (3 / 2 : ℝ) * I) ≠ 0 :=
      (horizontal_domination ht hb hKdef hK hσ ha1 ha (z := (t : ℂ) + (3 / 2 : ℝ) * I)
        ⟨by simp, by simp; exact (htx.trans hxy |>.trans hyb).le⟩ (by simp; norm_num)).2.2.1
    have hord_nt : ∀ ρ ∈ A_int, analyticOrderAt F ρ ≠ ⊤ := fun ρ hρ =>
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (f := F) (U := BBig t b)
        hF0_an (BBig_convex t b).isPreconnected hzbase_mem
        (hR_sub ⟨⟨(h_in ρ hρ).1.le, (h_in ρ hρ).2.1.le⟩, (h_in ρ hρ).2.2.le⟩)
        (((hF0_an _ hzbase_mem).analyticOrderAt_eq_zero.mpr hzbase_ne).symm ▸ by simp)
    have hrec := rectangleBoundary_logDeriv_eq hxy (∑ ρ ∈ A_int, analyticOrderNatAt F ρ)
      F A_int h_in (fun u hu => hF0_an u (hR_sub hu)) hf_ne_R hord_nt rfl
    have him := congrArg Complex.im hrec
    have hrhs_im : (2 * (π : ℂ) * I * (∑ ρ ∈ A_int, (analyticOrderNatAt F ρ : ℂ))).im =
        2 * π * ∑ ρ ∈ A_int, (analyticOrderNatAt F ρ : ℝ) := by
      rw [show (∑ ρ ∈ A_int, (analyticOrderNatAt F ρ : ℂ)) = ((∑ ρ ∈ A_int, (analyticOrderNatAt F ρ : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    have hlhs_im : (rectangleBoundary (logDeriv F) zc wc).im =
        ((∫ s in x..y, logDeriv F ((s : ℂ) + (-3 / 2 : ℝ) * I)).im -
          (∫ s in x..y, logDeriv F ((s : ℂ) + (3 / 2 : ℝ) * I)).im) +
        ((∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), logDeriv F ((y : ℂ) + (v : ℂ) * I)).re -
          (∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), logDeriv F ((x : ℂ) + (v : ℂ) * I)).re) := by
      unfold rectangleBoundary
      rw [show zc.re = x by simp [zc], show wc.re = y by simp [wc],
        show zc.im = -3 / 2 by simp [zc], show wc.im = 3 / 2 by simp [wc],
        Complex.sub_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul, add_sub_assoc]
    have hv_eq : ∀ (r : ℝ), r ∈ Set.Icc t b →
        (∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F ((r : ℂ) + I * (v : ℂ)) ≠ 0) →
        (∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), logDeriv F ((r : ℂ) + (v : ℂ) * I)).re =
        ∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (logDeriv F ((r : ℂ) + I * (v : ℂ))).re := fun r hr hr_no => by
      have hint_r : IntervalIntegrable (fun v : ℝ => logDeriv F ((r : ℂ) + (v : ℂ) * I)) volume (-3 / 2) (3 / 2) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun v hv => ?_
        have han := hF0_an ((r : ℂ) + (v : ℂ) * I) ⟨⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩,
          by simp; exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
        have hp : Continuous (fun u : ℝ => (r : ℂ) + (u : ℂ) * I) := by fun_prop
        exact ((ContinuousAt.comp (g := deriv F) (f := fun u : ℝ => (r : ℂ) + (u : ℂ) * I)
            han.deriv.continuousAt (hp.continuousAt (x := v))).div
          (ContinuousAt.comp (g := F) (f := fun u : ℝ => (r : ℂ) + (u : ℂ) * I)
            han.continuousAt (hp.continuousAt (x := v)))
          (by change F ((r : ℂ) + (v : ℂ) * I) ≠ 0; rw [mul_comm (v : ℂ) I]; exact hr_no v hv)).continuousWithinAt
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint_r).symm.trans
        (intervalIntegral.integral_congr fun v _ => by simp [mul_comm I])
    have hhor := horizontal_edges_im_bound ht hb hKdef hK hσ hF0_an ha1 ha htx.le hxy hyb.le
    have hvx := vertical_logDeriv_integral_bound ht hb hKdef hK hσ hF0_an ha1 ha hx_tb hx_no
    have hvy := vertical_logDeriv_integral_bound ht hb hKdef hK hσ hF0_an ha1 ha hy_tb hy_no
    rw [hv_eq x hx_tb hx_no, hv_eq y hy_tb hy_no] at hlhs_im
    have hpi3 : (6 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
    have hprod_bd : |2 * π * ∑ z ∈ A_int, (analyticOrderNatAt F z : ℝ) -
        (y - x) * Real.log (t / (2 * π))| ≤ 500 + 2300 * Real.log t := by
      rw [show 2 * π * ∑ z ∈ A_int, (analyticOrderNatAt F z : ℝ) =
        ((∫ s in x..y, logDeriv F ((s : ℂ) + (-3 / 2 : ℝ) * I)).im -
          (∫ s in x..y, logDeriv F ((s : ℂ) + (3 / 2 : ℝ) * I)).im) +
        ((∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (logDeriv F ((y : ℂ) + I * (v : ℂ))).re) -
          (∫ v in (-3 / 2 : ℝ)..(3 / 2 : ℝ), (logDeriv F ((x : ℂ) + I * (v : ℂ))).re)) by rw [← hlhs_im, him, hrhs_im]]
      have h1 := abs_le.mp hhor; have h2 := abs_le.mp hvx; have h3 := abs_le.mp hvy
      rw [abs_le]; constructor <;> linarith
    have hdiv_eq : ∑ z ∈ A_int, (analyticOrderNatAt F z : ℝ) - (y - x) * Real.log (t / (2 * π)) / (2 * π) =
        (2 * π * ∑ z ∈ A_int, (analyticOrderNatAt F z : ℝ) - (y - x) * Real.log (t / (2 * π))) / (2 * π) := by
      field_simp [Real.pi_ne_zero]
    rw [hdiv_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
    calc _ ≤ (500 + 2300 * Real.log t) / (2 * π) := div_le_div_of_nonneg_right hprod_bd (by positivity)
      _ ≤ (500 + 2300 * Real.log t) / 6 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hpi3.le
      _ ≤ 500 * Real.log t := by linarith
  have hlog_sub_bd : |(y - x) * Real.log (t / (2 * π)) / (2 * π) - (b - t) * Real.log (t / (2 * π)) / (2 * π)| ≤ Real.log t := by
    have hlog_nn : 0 ≤ Real.log (t / (2 * π)) := Real.log_nonneg (by
      have : 2 * π ≤ 8 := by linarith [Real.pi_lt_four]
      rw [le_div_iff₀ (by positivity)]; linarith)
    have hlog_le : Real.log (t / (2 * π)) ≤ Real.log t :=
      Real.log_le_log (by positivity) (div_le_self ht_pos.le (by linarith [Real.pi_gt_three]))
    rw [show (y - x) * Real.log (t / (2 * π)) / (2 * π) - (b - t) * Real.log (t / (2 * π)) / (2 * π) =
        -((x - t) + (b - y)) * (Real.log (t / (2 * π)) / (2 * π)) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (div_nonneg hlog_nn (by positivity))]
    calc ((x - t) + (b - y)) * (Real.log (t / (2 * π)) / (2 * π))
        ≤ 2 * (Real.log t / 6) := mul_le_mul (by linarith)
          (div_le_div₀ hlogt_nn hlog_le (by norm_num) (by linarith [Real.pi_gt_three]))
          (div_nonneg hlog_nn (by positivity)) (by norm_num)
      _ ≤ Real.log t := by linarith
  have hside_nn : 0 ≤ ∑ z ∈ A_side, (analyticOrderNatAt F z : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [hsum_split]
  have h1 := abs_le.mp hint_bd; have h2 := abs_le.mp hlog_sub_bd
  rw [abs_le]; constructor <;> linarith

end R03cV2Proof

open R03cV2Proof

theorem Conjectures.TriangleLogSaving.R03cV2 : (∃ C T : ℝ, 0 < C ∧ 10000 ≤ T ∧ ∀ t : ℝ, T ≤ t →
let b := t+2*Real.sqrt t
let K := ⌊Real.sqrt (b/(2*Real.pi))⌋₊
let J := Finset.Icc 1 K
(∀ x ∈ Set.Icc t b, ⌊Real.sqrt (x/(2*Real.pi))⌋₊ = K) →
let B : Set ℂ := {z | z.re ∈ Set.Icc t b ∧ |z.im| ≤ 3/2}
let χ : ℂ → ℂ := fun z =>
  let s := 1/2+Complex.I*z
  (Real.pi:ℂ)^(s-1/2)*Complex.Gamma ((1-s)/2)/Complex.Gamma (s/2)
let ok := fun u : ℂ → ℂ => ∀ z ∈ B, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ (u z)^2 = χ z
(∃ u, ok u) ∧ ∀ u, ok u →
∀ a : ℕ → ℂ, ‖a 1‖ = 1 → (∀ n ∈ J, ‖a n‖ ≤ 1) →
let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let F : ℂ → ℂ := fun z => u z*(∑ n ∈ J, star (a n)*(n:ℂ)^(-1/2+Complex.I*z)) +
  (∑ n ∈ J, a n*(n:ℂ)^(-1/2-Complex.I*z))/u z + R z
let I := Set.Icc (-3/2:ℝ) (3/2)
let good : ℝ → Prop := fun x => ∃ β : ℝ → ℝ, ContinuousOn β I ∧
  |β (3/2) - β (-3/2)| ≤ C * Real.log t ∧
  ∀ v ∈ I, let w := F ((x:ℂ)+Complex.I*(v:ℂ))
           w ≠ 0 ∧ Complex.exp (Complex.I*(β v:ℂ))*(‖w‖:ℂ) = w
(∀ z ∈ B, AnalyticAt ℂ F z) ∧
(∀ δ : ℝ, 0 < δ → ∃ x y : ℝ, t < x ∧ x < y ∧ y < b ∧
  x-t < δ ∧ b-y < δ ∧ good x ∧ good y) ∧
∃ A : Finset ℂ, (∀ z : ℂ, z ∈ A ↔ z ∈ B ∧ F z = 0) ∧
  (∀ z ∈ A, 0 < analyticOrderNatAt F z) ∧
  |(∑ z ∈ A, (analyticOrderNatAt F z:ℝ)) - (b-t)*Real.log (t/(2*Real.pi))/(2*Real.pi)| ≤ C*Real.log t) := by
  refine ⟨1200, T0_r03c, by norm_num, le_trans (by norm_num) ten_pow_eight_le_T0, ?_⟩
  intro t ht b K J hK B χ ok
  have ht_ge : 10 ^ 8 ≤ t := le_trans ten_pow_eight_le_T0 ht
  have hb : b = t + 2 * Real.sqrt t := rfl
  have hKdef : K = ⌊Real.sqrt (b / (2 * π))⌋₊ := rfl
  have hB_sub : B ⊆ BBig t b := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  have hu0_ok : ok u0Fn := fun z hz => by
    have h := u0_props_on_BBig ht_ge hb z (hB_sub hz)
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  refine ⟨⟨u0Fn, hu0_ok⟩, ?_⟩
  intro u hu a ha1 ha R F Iset good
  obtain ⟨σ, hσ, hF0_an, hu_match⟩ := sign_match_and_F0_eq ht_ge hb hKdef hK hu a
  have hFeq_nhds : ∀ z ∈ B, F =ᶠ[𝓝 z] F0Fn K σ a := fun z hz => by
    filter_upwards [(hu_match z hz).2] with w hw
    dsimp [F, F0Fn, R, RFn, C0Fn]
    rw [hw]
  have hF_an : ∀ z ∈ B, AnalyticAt ℂ F z := fun z hz =>
    (hF0_an z (hB_sub hz)).congr (hFeq_nhds z hz).symm
  have hF_eq : ∀ z ∈ B, F z = F0Fn K σ a z := fun z hz => (hFeq_nhds z hz).eq_of_nhds
  have hord_eq : ∀ z ∈ B, analyticOrderNatAt F z = analyticOrderNatAt (F0Fn K σ a) z := fun z hz =>
    congrArg ENat.toNat (analyticOrderAt_congr (hFeq_nhds z hz))
  obtain ⟨A, hA_iff, hA_pos, hgood_ex⟩ := F0Fn_zeros_finite_and_good_exists ht hb hKdef hK hσ hF0_an ha1 ha
  have hA_iff_F : ∀ z : ℂ, z ∈ A ↔ z ∈ B ∧ F z = 0 := fun z => by
    rw [hA_iff]
    constructor
    · rintro ⟨hzB, hz0⟩; exact ⟨hzB, (hF_eq z hzB).trans hz0⟩
    · rintro ⟨hzB, hz0⟩; exact ⟨hzB, (hF_eq z hzB).symm.trans hz0⟩
  have hA_pos_F : ∀ z ∈ A, 0 < analyticOrderNatAt F z := fun z hz => by
    rw [hord_eq z ((hA_iff z).mp hz).1]; exact hA_pos z hz
  have ht_pos : 0 < t := by linarith
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hgood_of : ∀ x ∈ Set.Icc t b,
      (∀ v ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2 : ℝ), F0Fn K σ a ((x : ℂ) + Complex.I * (v : ℂ)) ≠ 0) →
      good x := fun x hx hno => by
    obtain ⟨β, hβ_cont, hβ_bd, hβ_val⟩ := vertical_good_of_no_zeros ht hb hKdef hK hσ hF0_an ha1 ha hx hno
    refine ⟨β, hβ_cont, hβ_bd.trans (by linarith), fun v hv => ?_⟩
    have hvB : (x : ℂ) + Complex.I * (v : ℂ) ∈ B := ⟨by simpa using hx, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_re, one_mul, zero_add]
      exact abs_le.mpr ⟨by linarith [hv.1], hv.2⟩⟩
    have heq : F ((x : ℂ) + Complex.I * (v : ℂ)) = F0Fn K σ a ((x : ℂ) + Complex.I * (v : ℂ)) :=
      hF_eq _ hvB
    simpa [heq] using hβ_val v hv
  have hzc_bd := F0Fn_zero_count_bound ht hb hKdef hK hσ hF0_an ha1 ha hA_iff
  have hsum_F : ∑ z ∈ A, (analyticOrderNatAt F z : ℝ) =
      ∑ z ∈ A, (analyticOrderNatAt (F0Fn K σ a) z : ℝ) :=
    Finset.sum_congr rfl fun z hz => by rw [hord_eq z ((hA_iff z).mp hz).1]
  refine ⟨hF_an, fun δ hδ => ?_, A, hA_iff_F, hA_pos_F, ?_⟩
  · obtain ⟨x, y, htx, hxy, hyb, hxt, hby, _, _, hx_tb, hy_tb, hx_no, hy_no⟩ := hgood_ex δ hδ
    exact ⟨x, y, htx, hxy, hyb, hxt, hby, hgood_of x hx_tb hx_no, hgood_of y hy_tb hy_no⟩
  · rw [hsum_F]; exact hzc_bd
