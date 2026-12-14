import Mathlib

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace StepWindowSumPushforward

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

def shiftProd (f : ℝ → ℂ) (g : α → ℂ) (S : α → ℝ) (p : ℝ × α) : ℂ :=
  f (p.1-S p.2)*g p.2

theorem shiftProd_integrable (f : ℝ → ℂ) (g : α → ℂ) (S : α → ℝ)
    (mf : Measurable f) (mg : Measurable g) (mS : Measurable S)
    (if_ : Integrable f) (ig : Integrable g μ) :
    Integrable (shiftProd f g S) (volume.prod μ) := by
  have mm : Measurable (shiftProd f g S) := by
    exact (mf.comp (measurable_fst.sub (mS.comp measurable_snd))).mul (mg.comp measurable_snd)
  refine (integrable_prod_iff' mm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Filter.Eventually.of_forall fun z => (if_.comp_sub_right (S z)).mul_const (g z)
  · have eq (z : α) :
        (∫ x : ℝ, ‖shiftProd f g S (x,z)‖) = (∫ x : ℝ, ‖f x‖)*‖g z‖ := by
      simp only [shiftProd, norm_mul, integral_mul_const]
      rw [integral_sub_right_eq_self (fun x => ‖f x‖) (S z)]
    simp_rw [eq]
    exact ig.norm.const_mul _

def push (f : ℝ → ℂ) (g : α → ℂ) (S : α → ℝ) (s : ℝ) : ℂ :=
  ∫ z, shiftProd f g S (s,z) ∂μ

theorem push_identity (f : ℝ → ℂ) (g : α → ℂ) (S : α → ℝ)
    (mf : Measurable f) (mg : Measurable g) (mS : Measurable S)
    (if_ : Integrable f) (ig : Integrable g μ) :
    Integrable (push (μ := μ) f g S) ∧
      ∀ (w : ℝ → ℂ) (W : ℝ), Measurable w → (∀ s, ‖w s‖ ≤ W) →
        (∫ s : ℝ, push (μ := μ) f g S s * w s) =
          ∫ z, (∫ x : ℝ, f x*g z*w (x+S z)) ∂μ := by
  have i := shiftProd_integrable f g S mf mg mS if_ ig
  refine ⟨i.integral_prod_left,?_⟩
  intro w W mw hW
  let F (p : ℝ × α) := shiftProd f g S p*w p.1
  have mQ : Measurable (shiftProd f g S) :=
    (mf.comp (measurable_fst.sub (mS.comp measurable_snd))).mul (mg.comp measurable_snd)
  have iF : Integrable F (volume.prod μ) := by
    apply (i.norm.mul_const W).mono' (mQ.mul (mw.comp measurable_fst)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    change ‖shiftProd f g S p*w p.1‖ ≤ ‖shiftProd f g S p‖*W
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _)
  calc
    _ = ∫ s : ℝ, ∫ z, F (s,z) ∂μ := by simp only [push, F, integral_mul_const]
    _ = ∫ z, (∫ s : ℝ, F (s,z)) ∂μ :=
      integral_integral_swap (f := fun s z => F (s,z)) iF
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      let Q (x : ℝ) := f x*g z*w (x+S z)
      convert integral_sub_right_eq_self (μ := volume) Q (S z) using 1
      · apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        simp [F, shiftProd, Q]

def productDensity (k : ℕ) (f : Fin (k+1) → ℝ → ℂ) : ℝ → ℂ :=
  push (μ := volume) (f (Fin.last k))
    (fun z : Fin k → ℝ => ∏ i : Fin k, f i.castSucc (z i)) (fun z => ∑ i : Fin k, z i)

theorem productDensity_identity (k : ℕ) (f : Fin (k+1) → ℝ → ℂ)
    (mf : ∀ i, Measurable (f i)) (if_ : ∀ i, Integrable (f i)) :
    Integrable (productDensity k f) ∧
      ∀ (w : ℝ → ℂ) (W : ℝ), Measurable w → (∀ s, ‖w s‖ ≤ W) →
        (∫ s : ℝ, productDensity k f s * w s) =
          ∫ p : Fin (k+1) → ℝ, (∏ i, f i (p i))*w (∑ i, p i) := by
  let last := Fin.last k
  let g (z : Fin k → ℝ) := ∏ i : Fin k, f i.castSucc (z i)
  let S (z : Fin k → ℝ) := ∑ i : Fin k, z i
  have mg : Measurable g := Finset.measurable_prod _ (fun i _ => (mf _).comp (measurable_pi_apply i))
  have mS : Measurable S := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have ig : Integrable g := Integrable.fintype_prod (fun i : Fin k => if_ i.castSucc)
  obtain ⟨hi, he⟩ := push_identity (f last) g S (mf last) mg mS (if_ last) ig
  refine ⟨hi,?_⟩
  intro w W mw hW
  let F (p : ℝ × (Fin k → ℝ)) : ℂ := f last p.1*g p.2*w (p.1+S p.2)
  have mF : Measurable F := by
    dsimp only [F]
    exact ((mf last).comp measurable_fst |>.mul (mg.comp measurable_snd)).mul
      (mw.comp (measurable_fst.add (mS.comp measurable_snd)))
  have iF : Integrable F (volume.prod volume) := by
    apply (((if_ last).mul_prod ig).norm.mul_const W).mono' mF.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) last
  have ep : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  calc
    _ = ∫ z : Fin k → ℝ, ∫ x : ℝ, F (x,z) := he w W mw hW
    _ = ∫ p, F p ∂(volume.prod volume) := (integral_prod_symm F iF).symm
    _ = ∫ p : Fin (k+1) → ℝ, F (e p) := (ep.integral_comp' F).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun p => ?_
      change f last (p last)*(∏ i : Fin k, f i.castSucc (p (last.succAbove i)))*
        w (p last + ∑ i : Fin k, p (last.succAbove i)) =
          (∏ i, f i (p i))*w (∑ i, p i)
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [last, Fin.succAbove_last]
      rw [mul_comm (f (Fin.last k) _), add_comm (p (Fin.last k))]

end StepWindowSumPushforward
end
