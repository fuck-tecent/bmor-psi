import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Ray
import Conjectures.Goldbach.Ogp12SieveShift.SsALog

/-! Uniform control of the logarithmic derivative. The anchor and strip argument
adapt Ogp12SieveShift.SsAStrip to ideal characters of arbitrary polynomial modulus. -/
open scoped Classical Topology
open CMGold MaynardFiniteRay Finset Filter Conjectures.Goldbach.Ogp12SieveShift_aux
noncomputable section
namespace Disc35

variable {d : Idl} {χ : MulChar (O ⧸ d) ℂ} {ξ : Idl →*₀ ℂ}

lemma ss_anchor :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : Idl →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
      ∀ t : ℝ, c ≤ ‖qLFunction ξ (2 + (t:ℂ)*Complex.I)‖ := by
  let v := fun n : ℕ => ‖LSeries.term (fun k => (qRepCount K k : ℂ)) 2 n‖
  have hv : Summable v := (LSeriesSummable_qRepCount K (s:=2) (by norm_num)).norm
  let C := (∑' n, v n) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => norm_nonneg _) zero_lt_one
  refine ⟨1 / C, by positivity, fun ξ hξ t => ?_⟩
  let s : ℂ := 2 + (t:ℂ)*Complex.I
  have hs : s.re = 2 := by simp [s]
  have hs' : 1 < s.re := by linarith
  have hm := LSeriesSummable_qMuCoeff hξ hs'
  have hsum : ‖LSeries (qMuCoeff ξ) s‖ ≤ C := by
    refine (norm_tsum_le_tsum_norm hm.norm).trans (le_trans (hm.norm.tsum_le_tsum ?_ hv)
      (le_add_of_nonneg_right zero_le_one))
    intro n
    by_cases hn : n = 0
    · simp [v,hn]
    have hpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [v,LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, hs, show (2:ℂ).re = 2 by norm_num]
    exact div_le_div_of_nonneg_right (norm_qMuCoeff_le hξ n) (by positivity)
  have hmul : LSeries (qMuCoeff ξ) s * LSeries (qDirCoeff ξ) s = 1 := by
    rw [← LSeries_convolution' hm (LSeriesSummable_qDirCoeff hξ hs'),
      qMuCoeff_conv_qDirCoeff ξ, LSeries_delta]
    rfl
  rw [qLFunction_eq_LSeries hξ hs', div_le_iff₀ hC, mul_comm]
  have hnorm := congrArg norm hmul
  rw [norm_mul, norm_one] at hnorm
  exact hnorm.ge.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))

def logD (ξ : Idl →*₀ ℂ) (s : ℂ) :=
  -(deriv (qLFunction ξ) s / qLFunction ξ s)

lemma ray_analytic (hd : d ≠ 0) (hχ : χ ≠ 1) (h : Realizes χ ξ)
    (s : ℂ) (hs : 1/2 < s.re) : AnalyticAt ℂ (qLFunction ξ) s := by
  obtain ⟨C,L,hC,hb⟩ := sharp_uniform
  have hp : (1:ℝ) ≤ d.absNorm := by exact_mod_cast norm_pos hd
  exact qLFunction_analyticAt (by norm_num) le_rfl (one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ hp)) (hb d hd χ hχ ξ h) (by linarith)

lemma logD_diff (hd : d ≠ 0) (hχ : χ ≠ 1) (h : Realizes χ ξ)
    (s : ℂ) (hs : 1/2 < s.re) : DifferentiableAt ℂ (logD ξ) s := by
  have han := ray_analytic hd hχ h s hs
  exact (han.deriv.differentiableAt.div han.differentiableAt (sharp_nonzero hd hχ h s hs)).neg

lemma logD_series (hξ : ∀ I, ‖ξ I‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (qPrimeCoeff ξ) s ∧ logD ξ s = LSeries (qPrimeCoeff ξ) s := by
  have heq : qLFunction ξ =ᶠ[𝓝 s] LSeries (qDirCoeff ξ) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact qLFunction_eq_LSeries hξ hz
  refine ⟨LSeriesSummable_qPrimeCoeff hξ hs, ?_⟩
  rw [logD, heq.deriv_eq, heq.eq_of_nhds, LSeries_qPrimeCoeff_eq_neg_logDeriv hξ hs,neg_div]

lemma polynomial_upper {δ C X : ℝ} {A L : ℕ} (hp : 0 < δ) (hc : 1 ≤ C)
    (hx : 2 ≤ X) (hx' : C/δ ≤ X) (hd : d ≠ 0) (hdX : (d.absNorm:ℝ) ≤ X^A)
    (hb : DirBound ξ (1/2) (C * (d.absNorm:ℝ)^L))
    (s : ℂ) (hlo : 1/2 + δ ≤ s.re) (hhi : s.re ≤ 4) :
    ‖qLFunction ξ s‖ ≤ X^(A*L+1) * (|s.im| + 2)^2 := by
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast norm_pos hd
  have hD := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (n:=L) hy)
  have hdir := qTail_norm_le (by norm_num) le_rfl hD hb zero_lt_one (s:=s) (by linarith)
  rw [Real.one_rpow, mul_one] at hdir
  have hs : ‖s‖ ≤ (|s.im| + 2)^2 := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (show 0 < s.re by linarith)]
    nlinarith [abs_nonneg s.im]
  rw [qLFunction,norm_mul,mul_comm _ ((|s.im|+2)^2)]
  refine mul_le_mul hs (hdir.trans ?_) (norm_nonneg _) (by positivity)
  calc
    _ ≤ C * (X^A)^L / δ := div_le_div₀ (by positivity) (by gcongr) hp (by linarith)
    _ = (X^A)^L * (C/δ) := by ring
    _ ≤ X^(A*L+1) := by
      rw [pow_succ,pow_mul]
      exact mul_le_mul_of_nonneg_left hx' (by positivity)

lemma log_power_bound {X : ℝ} (hx : 2 ≤ X) (t : ℝ) (k : ℕ) :
    Real.log (X^(k+1) * (|t|+2)) ≤ (k+1:ℕ) * Real.log (X^2 * (|t|+2)) := by
  have h1 : 1 ≤ X := by linarith
  have h2 : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by nlinarith : X ≤ X^2) _)
    (le_self_pow₀ h2 (by omega)) (by positivity) (by positivity)

lemma ray_strip (A : ℕ) {δ : ℝ} (hp : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d : Idl, d ≠ 0 → (d.absNorm : ℝ) ≤ (X:ℝ)^A →
      ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
      ∀ s : ℂ, 1/2 + 3*δ ≤ s.re → s.re ≤ 2 →
      ‖logD ξ s‖ ≤ C * Real.log ((X:ℝ)^2 * (|s.im| + 2)) := by
  obtain ⟨B,L,hB,hb⟩ := sharp_uniform
  obtain ⟨c,hc,ha⟩ := ss_anchor
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C := δ⁻¹ * ((3/δ) * 4 + (3/δ) * (4 + (|Real.log c| + Real.pi) / Real.log 4))
  have hC : 0 < C := by unfold C;positivity
  refine ⟨C * (A*L+1:ℕ),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B/δ))] with X hx hx'
  intro d hd hdX χ hχ ξ h s hs hs'
  have h2 : (2:ℝ) ≤ (X:ℝ)^(A*L+1) := hx.trans (le_self_pow₀ (by linarith) (by omega))
  rw [logD,norm_neg,mul_assoc C]
  refine (norm_logDeriv_bound_on_strip hp hu h2 hc
    (fun z hz => (ray_analytic hd hχ h z hz).differentiableAt.differentiableWithinAt)
    (sharp_nonzero hd hχ h) (polynomial_upper hp hB hx hx' hd hdX (hb d hd χ hχ ξ h))
    (ha ξ (h.norm_le hd)) hs hs').trans ?_
  exact mul_le_mul_of_nonneg_left (log_power_bound hx _ _) hC.le

end Disc35
end
