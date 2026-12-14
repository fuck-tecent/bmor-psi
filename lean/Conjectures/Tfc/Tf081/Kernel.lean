import Conjectures.Tfc.Tf082SmoothTests.Estimates
import Conjectures.Tfc.Tf086SmoothTests

open MeasureTheory Real TfcTf000
noncomputable section
namespace TF081

def K (α d : ℝ) : ℝ := if d=0 then 0 else
  2*Real.pi*rieszConstant 3 α/(1-α) *
    (|Real.exp (d/2)-Real.exp (-d/2)|^(α-1)-(Real.exp (d/2)+Real.exp (-d/2))^(α-1))

theorem K_even (α d : ℝ) : K α (-d) = K α d := by
  simp only [K, neg_eq_zero, neg_neg, abs_sub_comm (exp (-d/2)), add_comm (exp (-d/2))]

theorem K_meas (α : ℝ) : Measurable (K α) := by
  unfold K
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem K_nonneg {α : ℝ} (ha : 0<α) (ha' : α < 1) (d : ℝ) : 0 ≤ K α d := by
  unfold K
  split
  · exact le_rfl
  next hd =>
    have hc := rieszConstant_pos (N:=3) ha (by norm_num; linarith)
    apply mul_nonneg (div_nonneg (by positivity) (by linarith))
    apply sub_nonneg.mpr
    have h : 0 < |exp (d / 2) - exp (-d / 2)| :=
      abs_pos.mpr (sub_ne_zero.mpr (mt Real.exp_injective.eq_iff.mp (by intro h; apply hd; linarith)))
    exact Real.rpow_le_rpow_of_nonpos h (abs_le.mpr ⟨by linarith [exp_pos (d/2)],
       by linarith [exp_pos (-d/2)]⟩) (by linarith)

end TF081
end
