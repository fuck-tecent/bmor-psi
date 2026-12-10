import Mathlib
import Main
import Conjectures.NegMoments.MertensLiouvilleRhClosure

/- Uses the verified Mertens and Liouville estimate at goldbach-proofs revision
41d8dd8c and the Alpöge–Claude theorem riemannHypothesis from Main. -/
theorem Conjectures.Goldbach.KorobovVinogradov1958MobiusSumThreeFifths : (letI := Classical.propDecidable;
∃ (c_mu C_mu X₀ : ℝ),
  0 < c_mu ∧ 0 < C_mu ∧ 16 ≤ X₀ ∧
  ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
      C_mu * x *
        Real.exp (-c_mu * ((Real.log x) ^ ((3 : ℝ) / 5)) *
          ((Real.log (Real.log x)) ^ (-((1 : ℝ) / 5))))) := by
  have hM := Conjectures.NegMoments.MertensLiouvilleRhClosure riemannHypothesis
  obtain ⟨C,K,X,hC,hK,_,h⟩ := hM
  refine ⟨1/4,K*Real.exp (C^2),max X (max 16 (Real.exp (Real.exp 1))),by norm_num,by positivity,?_,?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  intro x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hxsmall := (le_max_right _ _).trans hx
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hxsmall
  have hx₀ : 0 < x := by linarith
  let t := Real.log x
  have hte : Real.exp 1 ≤ t := by
    simpa only [t,Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hxsmall)
  have ht : 1 ≤ t := (by linarith [Real.add_one_le_exp (1:ℝ)] : 1 ≤ Real.exp 1).trans hte
  have hlt : 1 ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hte
  have hfirst : t^((3:ℝ)/5) ≤ t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (3:ℝ)/5 ≤ 1)
  have hsecond := Real.rpow_le_one_of_one_le_of_nonpos hlt (by norm_num : -((1:ℝ)/5) ≤ 0)
  have harg : t^((3:ℝ)/5)*(Real.log t)^(-((1:ℝ)/5)) ≤ t :=
    (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith : 0 ≤ t) _) hsecond).trans hfirst
  have hnum : C*Real.sqrt t / Real.log t ≤ C^2 + t/4 := by
    have hdiv := div_le_self (mul_nonneg hC.le (Real.sqrt_nonneg t)) hlt
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ t),sq_nonneg (C-Real.sqrt t/2)]
  have hsqrt : Real.sqrt x = Real.exp (t/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx₀]; congr 1; dsimp [t]; ring
  have hex := (h x hxX).1
  refine hex.trans ?_
  rw [hsqrt]
  change K*Real.exp (t/2)*Real.exp (C*Real.sqrt t/Real.log t) ≤
    K*Real.exp (C^2)*x*Real.exp (-(1/4:ℝ)*t^((3:ℝ)/5)*(Real.log t)^(-((1:ℝ)/5)))
  have hxt : x = Real.exp t := (Real.exp_log hx₀).symm
  conv_rhs => rw [hxt]
  simp only [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply Real.exp_le_exp.mpr
  linarith only [harg,hnum]
