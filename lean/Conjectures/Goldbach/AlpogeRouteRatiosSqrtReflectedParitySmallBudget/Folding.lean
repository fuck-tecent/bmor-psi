import Mathlib

open MeasureTheory
namespace SmallParityBudget

theorem folded_bound (F g : ℝ × ℝ → ℂ) (K : ℝ → ℂ) (C : ℝ)
    (hF : Integrable F) (hC : 0 ≤ C) (hK : ∀ y, ‖K y‖ ≤ C)
    (hfactor : ∀ y x, F (x,y-x) = K y * g (x,y-x))
    (hA : Integrable (fun y : ℝ => (∫ x : ℝ, g (x,y-x))/((2*Real.pi:ℝ):ℂ)))
    (hbound : (∫ y : ℝ, ‖(∫ x : ℝ, g (x,y-x))/((2*Real.pi:ℝ):ℂ)‖)/(2*Real.pi) ≤ 53000000) :
    ‖∫ p, F p‖ ≤ C * ((2*Real.pi)^2 * 53000000) := by
  let T (p : ℝ × ℝ) := (p.2,p.1-p.2)
  have hp : MeasurePreserving T volume volume := measurePreserving_prod_sub_swap (volume : Measure ℝ) volume
  have hmap := integral_map hp.measurable.aemeasurable (f := F) (hp.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  have hi := hp.integrable_comp_of_integrable hF
  have he : (∫ p, F p) = ∫ y : ℝ, K y * ∫ x : ℝ, g (x,y-x) := by
    rw [hmap, MeasureTheory.Measure.volume_eq_prod, integral_prod (fun p => F (T p)) hi]
    simp only [T,hfactor,integral_const_mul]
  let A (y : ℝ) := (∫ x : ℝ, g (x,y-x))/((2*Real.pi:ℝ):ℂ)
  have hp2 : 0 < 2*Real.pi := by positivity
  have hnorm (y : ℝ) : ‖∫ x : ℝ, g (x,y-x)‖ = (2*Real.pi)*‖A y‖ := by
    simp only [A,norm_div,Complex.norm_real,Real.norm_of_nonneg hp2.le]
    field_simp
  change Integrable A at hA
  change (∫ y, ‖A y‖)/_ ≤ _ at hbound
  rw [he]
  calc
    _ ≤ ∫ y : ℝ, ‖K y * ∫ x : ℝ, g (x,y-x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (C*(2*Real.pi))*‖A y‖ := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hA.norm.const_mul _)
      apply Filter.Eventually.of_forall; intro y
      change ‖K y * ∫ x : ℝ, g (x,y-x)‖ ≤ (C*(2*Real.pi))*‖A y‖
      rw [norm_mul,hnorm, mul_assoc C]
      exact mul_le_mul_of_nonneg_right (hK y) (by positivity)
    _ = (C*(2*Real.pi))*(∫ y, ‖A y‖) := integral_const_mul _ _
    _ ≤ (C*(2*Real.pi))*(53000000*(2*Real.pi)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hp2).mp hbound) (by positivity)
    _ = _ := by ring

end SmallParityBudget
