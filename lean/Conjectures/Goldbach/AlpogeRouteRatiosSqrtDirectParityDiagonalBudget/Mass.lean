import Mathlib

namespace DirectDiagonalBound
noncomputable section
private def sinc (u : ℝ) : ℝ := if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
private def w (u : ℝ) := Real.exp (20*(1-u))*(sinc u)^2
def f (N n : ℕ) := ((n:ℝ)/N)*w (2*(n:ℝ)/N)*(ArithmeticFunction.vonMangoldt n)^2

private theorem sinc_sq (u : ℝ) : (sinc u)^2 ≤ 1 := by
  have he : sinc u = Real.sinc (Real.pi*(u-1)) := by
    by_cases h : u = 1
    · simp [sinc,h]
    · simp [sinc,Real.sinc,h,Real.pi_ne_zero,sub_ne_zero.mpr h]
  simpa only [he,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*(u-1))) 2

theorem mass (N : ℕ) (hN : 2 ≤ N) :
    Summable (f N) ∧ (∑' n, f N n) ≤ Real.exp 20*(1+Real.log N)^2*N := by
  let q := Real.exp (-(2/(N:ℝ)))
  let C := Real.exp 20*(1+Real.log N)^2
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (by norm_num) hN0))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnon (n : ℕ) : 0 ≤ f N n := by unfold f w; positivity
  have hpoint (n : ℕ) : f N n ≤ C*q^n := by
    let u := (n:ℝ)/N
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have hu1 := Real.add_one_le_exp u
    have hlog : Real.log n ≤ Real.log N+u := by
      by_cases hn : n=0
      · subst n; simpa [u] using hL
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hu0 : 0 < u := div_pos hn0 hN0
      have h := Real.log_le_sub_one_of_pos hu0
      rw [show Real.log u = Real.log n-Real.log N from Real.log_div hn0.ne' hN0.ne'] at h
      linarith
    have hlam : ArithmeticFunction.vonMangoldt n ≤ (1+Real.log N)*Real.exp u := by
      calc
        _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log N+u := hlog
        _ ≤ (1+Real.log N)*(u+1) := by nlinarith only [mul_nonneg hL hu]
        _ ≤ _ := mul_le_mul_of_nonneg_left hu1 (by linarith)
    have hweight : w (2*u) ≤ Real.exp (20*(1-2*u)) := by
      simpa only [w,mul_one] using mul_le_mul_of_nonneg_left (sinc_sq (2*u)) (Real.exp_nonneg (20*(1-2*u)))
    change u*w (2*(n:ℝ)/N)*(ArithmeticFunction.vonMangoldt n)^2 ≤ _
    rw [show 2*(n:ℝ)/N=2*u by dsimp [u]; ring]
    calc
      _ ≤ Real.exp u*Real.exp (20*(1-2*u))*((1+Real.log N)*Real.exp u)^2 := by
        have hw : 0 ≤ w (2*u) := by unfold w; positivity
        have hlam0 := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
        gcongr
        linarith only [hu1]
      _ = Real.exp (20-37*u)*(1+Real.log N)^2 := by
        rw [show 20-37*u = u+20*(1-2*u)+(u+u) by ring,Real.exp_add,Real.exp_add,Real.exp_add]
        ring
      _ ≤ Real.exp (20-2*u)*(1+Real.log N)^2 := by gcongr; linarith
      _ = C*q^n := by
        dsimp only [C,q]
        rw [← Real.exp_nat_mul,show 20-2*u=20+(n:ℝ)*(-(2/N)) by dsimp only [u]; ring,Real.exp_add]
        ring
  have hs := (hasSum_geometric_of_lt_one hq hq1).mul_left C
  have hf := Summable.of_nonneg_of_le hnon hpoint hs.summable
  have hprod : q*Real.exp (2/N) = 1 := by dsimp only [q]; rw [←Real.exp_add]; simp
  have hsmall : (2*q)/(N:ℝ) ≤ 1-q := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2/(N:ℝ))) hq
    rw [mul_add,mul_one,hprod] at h
    rw [show 2*q/(N:ℝ) = q*(2/N) by ring]
    linarith only [h]
  have htw := (div_le_iff₀ hN0).mp hsmall
  have hsum : (1-q)⁻¹ ≤ (N:ℝ) := by
    rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr hq1)]
    by_cases h : 1 ≤ 2*q
    · nlinarith only [h,htw]
    · nlinarith only [h,mul_nonneg (sub_nonneg.mpr hq1.le) (sub_nonneg.mpr hN2)]
  refine ⟨hf,(hf.tsum_le_tsum hpoint hs.summable).trans ?_⟩
  rw [hs.tsum_eq]
  exact mul_le_mul_of_nonneg_left hsum hC
end
end DirectDiagonalBound
