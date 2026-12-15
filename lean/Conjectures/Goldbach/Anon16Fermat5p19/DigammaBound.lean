import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Convex.Deriv

namespace Fermat519.Analytic
open Real
open Set
noncomputable def psi (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re
private theorem diff_logGamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (psi x) x := by
  have hC := (Complex.differentiableAt_Gamma (x : ℂ) (by
    intro n e
    have he := congrArg Complex.re e
    simp at he
    linarith)).hasDerivAt
  have hR : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
    simpa only [Complex.Gamma_ofReal, Complex.ofReal_re] using hC.real_of_complex
  have h := hR.log (Real.Gamma_pos_of_pos hx).ne'
  simpa [psi, Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal,
    Complex.div_ofReal_re, Function.comp_def] using h

private theorem logGamma_step {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) = Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

private theorem psi_u {x : ℝ} (hx : 0 < x) : psi x ≤ Real.log x := by
  have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt
    (show x ∈ Ioi 0 from hx) (show x+1 ∈ Ioi 0 from add_pos hx zero_lt_one) (by linarith) (diff_logGamma hx)
  simpa [slope, Function.comp_def, logGamma_step hx] using h

private theorem psi_l {x : ℝ} (hx : 0 < x) : Real.log x ≤ psi (x+1) := by
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt
    (show x ∈ Ioi 0 from hx) (show x+1 ∈ Ioi 0 from add_pos hx zero_lt_one) (by linarith)
    (diff_logGamma (by positivity : 0 < x+1))
  simpa [slope, Function.comp_def, logGamma_step hx] using h

private theorem psi_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ Finset.range n, (x+k)⁻¹ := by
  have h := Complex.digamma_apply_add_nat (s := (x:ℂ)) (by
    intro m e
    have he := congrArg Complex.re e
    simp at he
    linarith) n
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add] at h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_sum] at hh
  unfold psi
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.ofReal_re]

private theorem gap_step {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (k : ℕ) :
    (x+(k:ℝ)+1)⁻¹ - (y+(k:ℝ)+1)⁻¹ ≤
      (y-x) * ((x+(k:ℝ))⁻¹ - (x+(k:ℝ)+1)⁻¹) := by
  have a : 0 < x+(k:ℝ) := by positivity
  have b : 0 < x+(k:ℝ)+1 := by positivity
  have c : 0 < y+(k:ℝ)+1 := by have := hx.trans_le hxy; positivity
  have e : (x+(k:ℝ)+1)⁻¹ - (y+(k:ℝ)+1)⁻¹ =
      (y-x) * ((x+(k:ℝ)+1) * (y+(k:ℝ)+1))⁻¹ := by field_simp; ring
  have f : (x+(k:ℝ))⁻¹ - (x+(k:ℝ)+1)⁻¹ =
      ((x+(k:ℝ))*(x+(k:ℝ)+1))⁻¹ := by field_simp; ring
  rw [e, f]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
  apply inv_anti₀ (by positivity)
  rw [mul_comm (x+(k:ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith) b.le

private theorem gap_sum {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((x+(k:ℝ))⁻¹ - (y+(k:ℝ))⁻¹)) ≤
       (y-x) * (x⁻¹*x⁻¹+x⁻¹-(x+(n:ℝ))⁻¹) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
    have hy := hx.trans_le hxy
    have h : x⁻¹-y⁻¹ = (y-x)*(x*y)⁻¹ := by field_simp
    rw [h]
    have hh : (x*y)⁻¹ ≤ x⁻¹*x⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos hx hx) (mul_le_mul_of_nonneg_left hxy hx.le)
    rw [show x⁻¹*x⁻¹+x⁻¹-x⁻¹ = x⁻¹*x⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hxy)
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc x, ← add_assoc y]
    have hh := add_le_add ih (gap_step hx hxy n)
    exact hh.trans_eq (by ring)

theorem psi_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    psi y - psi x ≤ (y-x+1) / (x+(n:ℝ)) +
      (y-x)*(x⁻¹*x⁻¹+x⁻¹) := by
  have hy := hx.trans_le hxy
  have ux := psi_l (show 0 < x + (n:ℝ) by positivity)
  have uy := psi_u (show 0 < y + (n:ℝ) + 1 by positivity)
  rw [add_assoc y, ← Nat.cast_succ, psi_add_nat hy] at uy
  rw [add_assoc x, ← Nat.cast_succ, psi_add_nat hx] at ux
  have hh : psi y - psi x ≤
      Real.log (y+(n:ℝ)+1)-Real.log (x+(n:ℝ)) +
        ∑ k ∈ Finset.range (n+1), ((x+(k:ℝ))⁻¹-(y+(k:ℝ))⁻¹) := by
    rw [Finset.sum_sub_distrib]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, ← add_assoc] at ux uy
    linarith
  apply hh.trans
  apply add_le_add
  · rw [← Real.log_div (by positivity : (y+(n:ℝ)+1) ≠ 0)
                      (by positivity : (x+(n:ℝ)) ≠ 0)]
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (y+(n:ℝ)+1)/(x+(n:ℝ)) by positivity)
    exact h.trans_eq (by field_simp; ring)
  · apply (gap_sum hx hxy n).trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
    exact sub_le_self _ (by positivity)

noncomputable def archReal (D x : ℝ) : ℝ :=
  x/2*Real.log D-x/2*Real.log Real.pi-9*x*Real.log (2*Real.pi) +
    Real.log (Real.Gamma (x/2)) + 9*Real.log (Real.Gamma x)
noncomputable def archSlope (D x : ℝ) : ℝ :=
  Real.log D/2 - Real.log Real.pi/2 - 9*Real.log (2*Real.pi) +
    psi (x/2)/2 + 9*psi x

theorem archReal_hasDerivAt (D : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (archReal D) (archSlope D x) x := by
  have h := (((((hasDerivAt_id x).div_const 2).mul_const (Real.log D)).sub
    (((hasDerivAt_id x).div_const 2).mul_const (Real.log Real.pi))).sub
    (((hasDerivAt_id x).const_mul 9).mul_const (Real.log (2*Real.pi)))).add
    ((diff_logGamma (show 0 < x/2 by positivity)).comp x ((hasDerivAt_id x).div_const 2))
  have hh := h.add ((diff_logGamma hx).const_mul 9)
  convert hh using 1
  · ext t; simp [archReal, Function.comp_def]
  · unfold archSlope; ring

theorem archSlope_1001 (D : ℝ) :
    archSlope D (1001/1000) ≤
      (Real.log D - 19*Real.eulerMascheroniConstant - 19*Real.log (4*Real.pi) +
        18*Real.log 2)/2 + 1/40 := by
  have h1 := psi_gap (x:=1) (y:=1001/1000) (by norm_num) (by norm_num) 10000
  have h2 := psi_gap (x:=1/2) (y:=1001/2000) (by norm_num) (by norm_num) 10000
  have e1 : psi 1 = -Real.eulerMascheroniConstant := by simp [psi, Complex.digamma_one]
  have e2 : psi (1/2) = -2*Real.log 2-Real.eulerMascheroniConstant := by
    have h := congrArg Complex.re Complex.digamma_one_half
    norm_num [psi, Complex.log_re] at h ⊢
    exact h
  rw [e1] at h1
  rw [e2] at h2
  norm_num at h1 h2
  have hlog2 : Real.log (2*Real.pi) = Real.log 2+Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have hlog4 : Real.log (4*Real.pi) = 2*Real.log 2+Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  unfold archSlope
  rw [hlog2, hlog4, show (1001/1000:ℝ)/2=1001/2000 by norm_num]
  linarith

end Fermat519.Analytic
