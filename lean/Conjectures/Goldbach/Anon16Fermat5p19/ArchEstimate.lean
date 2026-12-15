import Conjectures.Goldbach.Anon16Fermat5p19.StripAverage

namespace Fermat519.Analytic
open Fermat519.Strip Real
noncomputable def logistic (x : ℝ) := exp (-x) / (1+exp (-x))
noncomputable def logisticSq (x : ℝ) := exp (-x) / (1+exp (-x))^2
noncomputable def oddExp (x : ℝ) := exp (-x) / (1-exp (-x)^2)

private theorem tanh_ratio (z : ℝ) :
    tanh z = (1-exp (-(2*z)))/(1+exp (-(2*z))) := by
  have ha : exp z * exp (-(2*z)) = exp (-z) := by rw [← exp_add]; congr 1; ring
  rw [Real.tanh_eq, ← ha]
  field_simp

private theorem tanh_mono {a b : ℝ} (h : a ≤ b) : tanh a ≤ tanh b := by
  rw [tanh_ratio, tanh_ratio, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : exp (-(2*b)) ≤ exp (-(2*a)) := Real.exp_le_exp.mpr (by linarith)
  nlinarith

private theorem tanh_le_one' (z : ℝ) : tanh z ≤ 1 := by
  rw [tanh_ratio, div_le_iff₀ (by positivity), one_mul]
  linarith [exp_pos (-(2*z))]

private theorem first_identity {x : ℝ} (hx : 0 < x) :
    bulk 1 x * tanh (x/2) = logisticSq x+9*logistic x := by
  have he : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h2 : exp (-(2*x)) = exp (-x)^2 := by rw [sq, ← exp_add]; congr 1; ring
  have h3 : 0 < exp (-x) := exp_pos _
  have hn : 1-exp (-x)^2 ≠ 0 := by nlinarith
  have hp : 1+exp (-x) ≠ 0 := by positivity
  have hu : 1-exp (-x) ≠ 0 := by linarith
  rw [tanh_ratio, show -(2*(x/2)) = -x by ring]
  simp only [bulk, one_mul, archKernel, logisticSq, logistic, h2]
  field_simp [hn,hp,hu]
  ring

private theorem second_identity {x : ℝ} (hx : 0 < x) :
    bulk 1 x * (1+tanh (x/2)) = 19*oddExp x+logisticSq x := by
  have he : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h2 : exp (-(2*x)) = exp (-x)^2 := by rw [sq, ← exp_add]; congr 1; ring
  have h3 : 0 < exp (-x) := exp_pos _
  have hn : 1-exp (-x)^2 ≠ 0 := by nlinarith
  have hp : 1+exp (-x) ≠ 0 := by positivity
  have hu : 1-exp (-x) ≠ 0 := by linarith
  rw [tanh_ratio, show -(2*(x/2)) = -x by ring]
  simp only [bulk, one_mul, archKernel, logisticSq, oddExp, h2]
  field_simp [hn,hp,hu]
  ring

theorem arch_pointwise {b L x : ℝ} (hb : 1 ≤ b) (hL : 0 < L) (hx : 0 < x) :
    bulk b x * (1-(1+tanh ((b-1/2)*x))*tent L x) ≤
      -(logisticSq x+9*logistic x) +
        (x/L)*(19*oddExp x+logisticSq x) +
        (b-1)*(10*(1+x)*exp (-x)) := by
  have hb1 : bulk b x ≤ bulk 1 x := by
    unfold bulk
    gcongr
    · exact (archKernel_pos hx).le
  have hbl : bulk 1 x * (1-(b-1)*x) ≤ bulk b x := by
    have he : bulk b x = bulk 1 x * exp (-((b-1)*x)) := by
      unfold bulk
      rw [mul_right_comm, ←exp_add]
      congr 2 <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (bulk_pos 1 hx).le
    linarith [Real.add_one_le_exp (-((b-1)*x))]
  have htan : tanh (x/2) ≤ tanh ((b-1/2)*x) :=
    tanh_mono (by linarith [mul_le_mul_of_nonneg_right hb hx.le])
  have h0 := (tanh_pos_bound (show 0 ≤ x/2 by positivity)).1
  have hwt : 0 ≤ tent L x := le_max_right _ _
  have hwt1 : tent L x ≤ 1 := sub_nonneg.mp (tent_bounds hL hx.le).1
  have haux : bulk 1 x * (1-(b-1)*x) * tanh (x/2)*tent L x ≤
      bulk b x * tanh ((b-1/2)*x)*tent L x := by
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hbl h0).trans
        (mul_le_mul_of_nonneg_left htan (bulk_pos b hx).le)) hwt
  have hmain := sub_le_sub (mul_le_mul_of_nonneg_right hb1 (tent_bounds hL hx.le).1) haux
  have hrewrite :
      bulk 1 x * (1-tent L x) - bulk 1 x * (1-(b-1)*x) * tanh (x/2)*tent L x =
      -(bulk 1 x*tanh (x/2)) + (1-tent L x)*(bulk 1 x*(1+tanh (x/2))) +
      (b-1)*(x*bulk 1 x*(tanh (x/2)*tent L x)) := by ring
  rw [hrewrite] at hmain
  have hm : (1-tent L x)*(bulk 1 x*(1+tanh (x/2))) ≤
      (x/L)*(bulk 1 x*(1+tanh (x/2))) :=
    mul_le_mul_of_nonneg_right (tent_bounds hL hx.le).2
      (mul_nonneg (bulk_pos 1 hx).le (by linarith))
  have hn : (b-1)*(x*bulk 1 x*(tanh (x/2)*tent L x)) ≤
      (b-1)*(10*(1+x)*exp (-x)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc
      _ ≤ x*bulk 1 x*1 :=
        mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ 1 * tent L x := mul_le_mul_of_nonneg_right (tanh_le_one' _) hwt
            _ ≤ _ := by simpa using hwt1)
          (mul_nonneg hx.le (bulk_pos 1 hx).le)
      _ = (x*archKernel x)*exp (-x) := by unfold bulk; rw [one_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (archKernel_bound hx) (exp_pos _).le
  rw [first_identity hx, second_identity hx] at hmain
  rw [second_identity hx] at hm
  linarith only [hmain, hm, hn, show bulk b x * (1-(1+tanh ((b-1/2)*x))*tent L x) =
    bulk b x * (1-tent L x) - bulk b x * tanh ((b-1/2)*x) * tent L x by ring]

end Fermat519.Analytic
