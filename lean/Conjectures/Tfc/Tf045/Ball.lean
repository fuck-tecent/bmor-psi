import Conjectures.Tfc.Tf045.Prior041Midpoint
import Conjectures.Tfc.Tf000.ReflectionDirection

noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.HalfspacePolarization TfcTf000.ReflectionDirection
open scoped RealInnerProductSpace
namespace TF45
variable {N : ℕ}

def patch (x : Space N) (r : ℝ) : Profile N := (Metric.ball x r).indicator (fun _ => 1)

theorem patch_eq (x : Space N) (r : ℝ) :
    patch x r = TfcTf000.translate x (ballIndicator N r) := by
  funext y
  simp [patch,ballIndicator,TfcTf000.translate,Set.indicator,Metric.mem_ball,dist_eq_norm]

theorem patch_near (hn : 1≤N) (x : Space N) {r : ℝ} (hr : 0<r) :
    FiniteNearForm (patch x r) := by
  have ht : 0<r/unitRadius N := div_pos hr (unitRadius_pos N)
  have he : ballIndicator N r = P2Mass.amplitude 1
      (dilate (r/unitRadius N) (ballTrial N)) := by
    funext y
    have hy : ‖(r/unitRadius N)⁻¹ • y‖ < unitRadius N ↔ ‖y‖ < r := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_lt_iff₀ ht,
        div_mul_cancel₀ _ (unitRadius_pos N).ne']
    simp only [P2Mass.amplitude,one_mul,dilate,ballTrial,ballIndicator,Set.indicator,
      Metric.mem_ball,dist_zero_right,hy]
  have hf : FiniteNearForm (ballIndicator N r) := by
    rw [he]
    exact Tf45Prior041.Height041.near_scale_general ht (ballTrial_zero_near_integrable hn)
      (ballIndicator_memLp N 2 _)
  have ht' : translationError (patch x r) = translationError (ballIndicator N r) := by
    funext z
    have h : patch x r - TfcTf000.translate z (patch x r) =
        TfcTf000.translate x (ballIndicator N r - TfcTf000.translate z (ballIndicator N r)) := by
      funext y
      simp only [patch_eq,TfcTf000.translate,Pi.sub_apply,sub_right_comm y z x]
    unfold translationError
    rw [h,massL2_translate]
  unfold FiniteNearForm nearIntegrand
  rw [ht']
  exact hf

theorem asym {f : Profile N} (h : ∃ F : ℝ → ℝ, ∀ᵐ y ∂volume, f y=F ‖y‖)
    (hm : (∫ y, |f y|^2) = 1) (e : Space N) (he : ‖e‖=1) (t : ℝ) (ht : 0<t) :
    ¬(∀ᵐ y ∂volume, f y=f (reflection e t y)) := by
  intro hs
  obtain ⟨F,hF⟩ := h
  have hi : Integrable (fun y => |f y|^2) volume := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  have hr : MeasurePreserving (reflection e 0) volume volume := reflection_measurePreserving e 0
  have pp : 0 < inner ℝ e ((2*(t-0)) • e) := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,sub_zero]
    positivity
  have hh := integral_zero_of_translation_invariance hi pp (by
    filter_upwards [hF,hr.quasiMeasurePreserving.ae hF,hr.quasiMeasurePreserving.ae hs]
      with y hy hy' hy''
    change f (reflection e 0 y) = F ‖reflection e 0 y‖ at hy'
    change f (reflection e 0 y) = f (reflection e t (reflection e 0 y)) at hy''
    change |f y|^2 = |f (y+(2*(t-0)) • e)|^2
    rw [← reflection_parallel_comp he,←hy'',hy,hy']
    simp [reflection])
  exact zero_ne_one (hh.symm.trans hm)
end TF45
