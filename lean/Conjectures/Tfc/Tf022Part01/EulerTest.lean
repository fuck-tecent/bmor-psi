import Conjectures.Tfc.Tf022Part01.MomentBalance
open MeasureTheory
namespace HardCap
theorem mul_pred_pow {x r : ℝ} (hx : 0 ≤ x) (hr : 1 < r) : x * x ^ (r-1) = x ^ r := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add h]
    congr 1
    ring
theorem integral_euler {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u V : X → ℝ}
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (h2 : Integrable (fun x => |u x|^2) μ) (hb : Integrable (fun x => |u x|^q) μ)
    (he : ∀ᵐ x ∂μ, u x+(u x)^(q-1)=V x*(u x)^(p-1)) :
    (∫ x, V x*|u x|^p ∂μ)=(∫ x, |u x|^2 ∂μ)+(∫ x, |u x|^q ∂μ) := by
  rw [← integral_add h2 hb]
  apply integral_congr_ae
  filter_upwards [hn,he] with x hx heq
  simp only [abs_of_nonneg hx]
  have hz := congrArg (fun z : ℝ => u x*z) heq
  rw [mul_add,mul_left_comm (u x) (V x),mul_pred_pow hx hp,mul_pred_pow hx hq] at hz
  simpa only [pow_two] using hz.symm
end HardCap
