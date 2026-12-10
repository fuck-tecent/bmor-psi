import Mathlib
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsGammaStirling
open scoped Topology
open Complex
namespace GouLaplaceDecay
noncomputable section

def rate (v:ℝ) : ℂ := 20-(v:ℂ)*Complex.I

theorem rate_re (v:ℝ) : (rate v).re=20 := by simp [rate]
theorem rate_im (v:ℝ) : (rate v).im= -v := by simp [rate]
theorem rate_norm (v:ℝ) : 20≤‖rate v‖ := by
  have hh := Complex.re_le_norm (rate v)
  rwa [rate_re] at hh

theorem rate_arg {v:ℝ} (hv:|v|≤2*Real.pi) : |(rate v).arg|≤Real.pi/6 := by
  have hn := rate_norm v
  have hn0 : 0<‖rate v‖ := by linarith
  have he : Real.arcsin (1/2)=Real.pi/6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hratio : |(rate v).im/‖rate v‖|≤1/2 := by
    rw [abs_div, rate_im, abs_neg, abs_of_pos hn0]
    apply (div_le_iff₀ hn0).mpr
    nlinarith [Real.pi_lt_four]
  rw [Complex.arg_of_re_nonneg (by rw [rate_re]; norm_num), abs_le]
  constructor
  · have hh := Real.arcsin_le_arcsin (abs_le.mp hratio).1
    simpa only [Real.arcsin_neg, he] using hh
  · exact (Real.arcsin_le_arcsin (abs_le.mp hratio).2).trans_eq he

theorem rate_power_bound {v:ℝ} (hv:|v|≤2*Real.pi) (s:ℂ) (hs:0 ≤ s.re) :
    ‖(rate v)^(-s)‖ ≤ Real.exp (Real.pi/6*|s.im|) := by
  have hn := rate_norm v
  have hn0 : 0<‖rate v‖ := by linarith
  have hnz : rate v≠0 := norm_pos_iff.mp hn0
  rw [Complex.norm_cpow_of_ne_zero hnz, Complex.neg_re, Complex.neg_im,
    mul_neg, Real.exp_neg, div_inv_eq_mul]
  have hp : ‖rate v‖^(-s.re)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hs)
  calc
    _ ≤ 1*Real.exp (Real.pi/6*|s.im|) := by
      apply mul_le_mul hp ?_ (Real.exp_pos _).le (by norm_num)
      apply Real.exp_le_exp.mpr
      calc
        (rate v).arg*s.im ≤ |(rate v).arg*s.im| := le_abs_self _
        _ = |(rate v).arg| * |s.im| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (rate_arg hv) (abs_nonneg _)
    _ = _ := one_mul _

theorem gamma_rate_bound (a b:ℝ) (ha:0 ≤ a) :
    ∃ C:ℝ, 0<C ∧ ∀ σ y v:ℝ, σ∈Set.Icc a b → 1≤|y| → |v|≤2*Real.pi →
      ‖(rate v)^(-((σ:ℂ)+(y:ℂ)*Complex.I))*Complex.Gamma ((σ:ℂ)+(y:ℂ)*Complex.I)‖ ≤
        C*|y|^(σ-1/2)*Real.exp (-(Real.pi/3)*|y|) := by
  obtain ⟨c,C,hc,hcC,hG⟩ := AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds a b
  have hC : 0<C := hc.trans_le hcC
  refine ⟨C,hC,?_⟩
  intro σ y v hσ hy hv
  have hP := rate_power_bound hv ((σ:ℂ)+(y:ℂ)*Complex.I) (by simpa using ha.trans hσ.1)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hP
  rw [norm_mul]
  calc
    _ ≤ Real.exp (Real.pi/6*|y|)*(C*Real.exp (-(Real.pi/2)*|y|)*|y|^(σ-1/2)) :=
      mul_le_mul hP (hG hσ hy).2 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      calc
        _ = C*|y|^(σ-1/2)*(Real.exp (Real.pi/6*|y|)*Real.exp (-(Real.pi/2)*|y|)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2 <;> ring

end
end GouLaplaceDecay
