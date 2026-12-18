import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PWeights
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PJoint

open MeasureTheory Filter
noncomputable section
namespace Shift18.Circle

private lemma frozen_eq {L C r : ℝ} {f : ℝ → ℂ → ℂ} (hL : 100 ≤ L)
    (hf : Integrable (alog f) (law L)) (hj : ∀ z : ℂ, ‖J L 0 r z‖ ≤ C*L^2) :
    (∫ p, e (4*p.1)*(alog f p:ℂ)*J L 0 r p.2 ∂law L) =
      ∫ z in D L, proj f z * J L 0 r z := by
  have hc := continuous hL (h:=fun _ => 0) continuous_const r
  have he : Continuous (fun p : ℝ × ℂ => e (4*p.1)) := by unfold e; fun_prop
  have hi : Integrable (fun p => e (4*p.1)*(alog f p:ℂ)) (law L) :=
    hf.ofReal.bdd_mul he.aestronglyMeasurable (ae_of_all _ fun _ => (e_norm _).le)
  have hI := hi.mul_bdd hc.aestronglyMeasurable (ae_of_all _ fun p => hj p.2)
  change Integrable _ ((volume.restrict seg).prod (volume.restrict (D L))) at hI
  rw [law,integral_prod_symm _ hI]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_mul_const]
  rfl

theorem frozen {L C r : ℝ} {f g : ℝ → ℂ → ℂ} (hL : 100 ≤ L)
    (hf : Integrable (alog f) (law L)) (hg : Integrable (alog g) (law L))
    (_hC : 0 < C) (hj : ∀ z : ℂ, ‖J L 0 r z‖ ≤ C*L^2) :
    ‖(∫ p, e (4*p.1)*(alog f p:ℂ)*J L 0 r p.2 ∂law L) -
      (∫ p, e (4*p.1)*(alog g p:ℂ)*J L 0 r p.2 ∂law L)‖ ≤
      (∫ z in D L, ‖proj f z-proj g z‖)*(C*L^2) := by
  have hc₁ := (continuous hL (h:=fun _ => 0) continuous_const r).comp
    (show Continuous (fun z : ℂ => ((0 : ℝ),z)) by fun_prop)
  simp only [Function.comp_def] at hc₁
  have hc : Continuous (J L 0 r) := hc₁
  have hi (a : ℝ → ℂ → ℂ) (ha : Integrable (alog a) (law L)) :
      Integrable (fun z => proj a z * J L 0 r z) (volume.restrict (D L)) :=
    (proj_int ha).integrable.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hj)
  have hb : Integrable (fun z => ‖proj f z-proj g z‖*(C*L^2)) (volume.restrict (D L)) :=
    ((proj_int hf).integrable.sub (proj_int hg).integrable).norm.mul_const _
  rw [frozen_eq hL hf hj, frozen_eq hL hg hj, ← integral_sub (hi f hf) (hi g hg),
    ←integral_mul_const]
  refine norm_integral_le_of_norm_le hb ?_
  filter_upwards with z
  rw [←sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hj z) (norm_nonneg _)

end Shift18.Circle
