import Conjectures.Goldbach.Ogp12SieveShift.SsABridge
import Conjectures.Goldbach.Ogp12SieveShift.SsALog

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical Topology
open GaussianChen Finset Filter
noncomputable section

lemma ss_anchor :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ χ : GaussianChar d,
      IsEvenChar χ → ∀ t : ℝ, c ≤ ‖gLFunction χ (2 + (t:ℂ)*Complex.I)‖ := by
  let v := fun n : ℕ => ‖LSeries.term (fun k => (gRepCount k : ℂ)) 2 n‖
  have hv : Summable v := (LSeriesSummable_gRepCount (s:=2) (by norm_num)).norm
  let C := (∑' n, v n) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => norm_nonneg _) zero_lt_one
  refine ⟨1 / C, by positivity, fun d hd χ he t => ?_⟩
  let s : ℂ := 2 + (t:ℂ)*Complex.I
  have hs : s.re = 2 := by simp [s]
  have hs' : 1 < s.re := by linarith
  have hm := LSeriesSummable_gMuCoeff hd χ hs'
  have hsum : ‖LSeries (gMuCoeff χ) s‖ ≤ C := by
    refine (norm_tsum_le_tsum_norm hm.norm).trans (le_trans (hm.norm.tsum_le_tsum ?_ hv)
      (le_add_of_nonneg_right zero_le_one))
    intro n
    by_cases hn : n = 0
    · simp [v,hn]
    have hpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [v,LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, hs, show (2:ℂ).re = 2 by norm_num]
    exact div_le_div_of_nonneg_right (norm_gMuCoeff_le hd χ n) (by positivity)
  have hmul : LSeries (gMuCoeff χ) s * LSeries (gDirCoeff χ) s = 1 := by
    rw [← LSeries_convolution' hm (LSeriesSummable_gDirCoeff hd χ hs'),
      gMuCoeff_conv_gDirCoeff he, LSeries_delta]
    rfl
  rw [gLFunction_eq_LSeries hd hs', div_le_iff₀ hC, mul_comm]
  have hnorm := congrArg norm hmul
  rw [norm_mul, norm_one] at hnorm
  exact hnorm.ge.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))

lemma ss_upper {X δ : ℝ} (hX : 2 ≤ X) (hδ : 0 < δ) (h20 : 20 / δ ≤ X)
    {d : GaussianInt} (hd : d ≠ 0) (hdX : (gnorm d:ℝ) ≤ X^2)
    (χ : GaussianChar d) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    (s : ℂ) (hlo : 1/2 + δ ≤ s.re) (hhi : s.re ≤ 4) :
    ‖gLFunction χ s‖ ≤ X^2 * (|s.im| + 2)^2 := by
  have hx : 0 < X := by linarith
  have hdir := gTail_norm_le hd he hχ zero_lt_one (s:=s) (by linarith)
  rw [Real.one_rpow, mul_one] at hdir
  have hsq : Real.sqrt (gnorm d) ≤ X := (Real.sqrt_le_iff.mpr ⟨hx.le,hdX⟩)
  have hs : ‖s‖ ≤ (|s.im| + 2)^2 := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (show 0 < s.re by linarith)]
    nlinarith [abs_nonneg s.im]
  rw [gLFunction, norm_mul, mul_comm _ ((|s.im|+2)^2)]
  refine mul_le_mul hs (hdir.trans ?_) (norm_nonneg _) (by positivity)
  calc
    _ ≤ 20 * X / δ := div_le_div₀ (by positivity) (by gcongr) hδ (by linarith)
    _ = (20 / δ) * X := by ring
    _ ≤ X^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h20 hx.le

def ssLogD {d : GaussianInt} (χ : GaussianChar d) (s : ℂ) :=
  -(deriv (gLFunction χ) s / gLFunction χ s)

lemma ssLogD_diff (hz : SsZeroFree) {d : GaussianInt} (hd : d ≠ 0)
    (χ : GaussianChar d) (he : IsEvenChar χ) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1/2 < s.re) : DifferentiableAt ℂ (ssLogD χ) s := by
  have han := gLFunction_analyticAt hd he hχ hs
  exact ((han.deriv.differentiableAt.div han.differentiableAt (hz hd χ he hχ s hs)).neg)

lemma ssLogD_series {d : GaussianInt} (hd : d ≠ 0)
    (χ : GaussianChar d) (he : IsEvenChar χ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (gPrimeCoeff χ) s ∧ ssLogD χ s = LSeries (gPrimeCoeff χ) s := by
  have heq : gLFunction χ =ᶠ[𝓝 s] LSeries (gDirCoeff χ) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact gLFunction_eq_LSeries hd hz
  refine ⟨LSeriesSummable_gPrimeCoeff hd χ hs, ?_⟩
  rw [ssLogD, heq.deriv_eq, heq.eq_of_nhds, LSeries_gPrimeCoeff_eq_neg_logDeriv hd he hs,
    neg_div]

lemma ss_strip (hz : SsZeroFree) {δ : ℝ} (hp : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X → 20 / δ ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ X^2 →
      ∀ (χ : GaussianChar d), IsEvenChar χ → χ ≠ 1 →
      ∀ s : ℂ, 1/2 + 3*δ ≤ s.re → s.re ≤ 2 →
      ‖ssLogD χ s‖ ≤ C * Real.log (X^2 * (|s.im| + 2)) := by
  obtain ⟨c,hc,ha⟩ := ss_anchor
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨δ⁻¹ * ((3/δ) * 4 + (3/δ) * (4 + (|Real.log c| + Real.pi) / Real.log 4)),
    by positivity, fun X hX hδ d hd hdX χ he hχ s hs hs' => ?_⟩
  rw [ssLogD, norm_neg]
  exact norm_logDeriv_bound_on_strip hp hu (B:=X^2) (by nlinarith) hc
    (fun z hz' => (gLFunction_differentiableAt hd he hχ hz').differentiableWithinAt)
    (hz hd χ he hχ) (ss_upper hX hp hδ hd hdX χ he hχ) (ha d hd χ he) hs hs'

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
