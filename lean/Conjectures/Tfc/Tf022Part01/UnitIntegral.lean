import Conjectures.Tfc.Tf022Part01.UnitMajorant
open MeasureTheory TfcTf000
namespace HardCap
noncomputable def powerRow {N : ℕ} (k d : ℝ) (e y : Space N) := ‖e-y‖^(-k)*‖y‖^(-d)
noncomputable def massMajorant (N : ℕ) (k d : ℝ) :=
  (1/2:ℝ)^(-k)*(∫ y : Space N, innerWeight d (1/2) y) +
  (1/2:ℝ)^(-d)*(∫ y : Space N, innerWeight k 3 y) +
  (1/2:ℝ)^(-k)*(∫ y : Space N, outerWeight (k+d) y)
theorem unit_row_integral {N : ℕ} (hn : 1 ≤ N) {k d : ℝ} (hk : 0 < k) (hd : 0 < d)
    (hkN : k < N) (hdN : d < N) (ht : (N:ℝ) < k+d) {e : Space N} (he : ‖e‖=1) :
    Integrable (powerRow k d e) volume ∧ (∫ y, powerRow k d e y) ≤ massMajorant N k d := by
  have h₁ := inner_weight_integrable hn hdN (1/2)
  have h₂ := inner_weight_integrable hn hkN 3
  have h₃ := outer_weight_integrable hn ht
  have h₂' : Integrable (fun y => innerWeight k 3 (e-y)) volume :=
    (Measure.measurePreserving_sub_left volume e).integrable_comp_of_integrable (g := innerWeight k 3) h₂
  let A := (1/2:ℝ)^(-k)
  let B := (1/2:ℝ)^(-d)
  have all := ((h₁.const_mul A).add (h₂'.const_mul B)).add (h₃.const_mul A)
  have hi : Integrable (powerRow k d e) volume := by
    apply all.mono' (((measurable_const.sub measurable_id).norm.pow_const (-k)).mul
      (measurable_norm.pow_const (-d))).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖powerRow k d e y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ powerRow k d e y from
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact unit_power_majorant he hk hd y
  refine ⟨hi,(integral_mono hi all (unit_power_majorant he hk hd)).trans_eq ?_⟩
  change (∫ y : Space N, (A*innerWeight d (1/2) y+B*innerWeight k 3 (e-y))+A*outerWeight (k+d) y) = _
  have ha : Integrable (fun y : Space N => A*innerWeight d (1/2) y) volume := h₁.const_mul A
  have hb : Integrable (fun y : Space N => B*innerWeight k 3 (e-y)) volume := h₂'.const_mul B
  have hc : Integrable (fun y : Space N => A*outerWeight (k+d) y) volume := h₃.const_mul A
  have hab : Integrable (fun y : Space N => A*innerWeight d (1/2) y + B*innerWeight k 3 (e-y)) volume := ha.add hb
  rw [integral_add hab hc,
    integral_add ha hb,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub_left_eq_self (innerWeight k 3) volume e]
  rfl
end HardCap
