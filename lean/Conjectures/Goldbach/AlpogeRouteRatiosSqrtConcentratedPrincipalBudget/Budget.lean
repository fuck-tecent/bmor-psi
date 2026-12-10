import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Budget

open SqrtPrincipalEndpoint
namespace ConcentratedBudget

/-- 两个新系数分别缩小至少 128 倍，因此可直接复用旧端点的统一界。 -/
theorem budget {x : ℝ} (hx : 4000000000000000000 ≤ x) :
    8*x^(1/160:ℝ)*(1700*K x/Real.sqrt x + 4200*(K x)^2/x) ≤ 1/1024 := by
  have hx' : 0 < x := by linarith
  have hK : 0 ≤ K x := by unfold K; positivity
  have h₁ : 0 ≤ K x / Real.sqrt x := by positivity
  have h₂ : 0 ≤ (K x)^2 / x := by positivity
  have h := SqrtPrincipalEndpoint.budget hx
  have hcmp : 128 * (1700*K x/Real.sqrt x + 4200*(K x)^2/x) ≤
      256000*K x/Real.sqrt x + 1160000*(K x)^2/x := by
    simp only [mul_div_assoc]
    linarith only [h₁,h₂]
  have hh := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 8*x^(1/160:ℝ) by positivity)
  linarith only [show 128*(8*x^(1/160:ℝ)*(1700*K x/Real.sqrt x+4200*(K x)^2/x)) ≤ 1/8 from
    (by convert hh.trans h using 1 <;> ring)]
end ConcentratedBudget
