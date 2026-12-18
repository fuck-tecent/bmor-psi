import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PLimit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PShift
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PInner

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace Shift18.Circle

theorem compare : ∃ C : ℝ, 0 < C ∧ ∀ {A L δ : ℝ}, 100 ≤ A → A ≤ L → L ≤ 3*A → 0 < δ →
    ∀ {f g : ℝ → ℂ → ℂ}, Integrable (alog f) (law L) → Integrable (alog g) (law L) →
    (∀ᵐ σ ∂volume.restrict seg, ∀ z∈D L, AnalyticAt ℂ (f σ) z ∧
      analyticOrderAt (f σ) z ≠ ⊤) →
    (∀ σ ∈ seg, ∀ z∈D L, AnalyticAt ℂ (g σ) z ∧ analyticOrderAt (g σ) z ≠ ⊤) →
    (∫ p, |alog f p| ∂law L) ≤ δ →
    (∫ z in D L, ‖proj f z-proj g z‖) ≤ δ/L →
    IntegrableOn (fun σ => T L (σ/A) (f σ)) seg ∧
    ‖trCoeff f L (fun σ => σ/A)-trCoeff g L (fun _ => 0)‖ ≤ C*δ*A := by
  obtain ⟨C,hC,H⟩ := kernels
  refine ⟨6*C,by positivity,?_⟩
  intro A L δ hA hl hu hd f g hf hg af ag hi hj
  have hl' := hA.trans hl
  have hlp : 0 < L := by linarith
  obtain ⟨hc,hw⟩ := H L A hA hl hu
  have h0 : (0:ℝ) ∈ seg := ⟨le_rfl,by positivity⟩
  have ag' : ∀ᵐ σ ∂volume.restrict seg, ∀ z∈D L, AnalyticAt ℂ (g σ) z ∧
      analyticOrderAt (g σ) z ≠ ⊤ :=
    (ae_restrict_mem (show MeasurableSet seg from measurableSet_Icc)).mono ag
  obtain ⟨hf',tf⟩ := limit_joint (C:=C) (h:=fun σ=>σ/A) hl' hc
    (by fun_prop) hf af (fun σ hs => (hw σ hs).2.1)
    (fun r hr hr1 σ hs z => ((hw σ hs).2.2 r hr hr1 z).2.1)
  obtain ⟨_,tg⟩ := limit_joint (C:=C) (h:=fun _ => 0) hl' hc continuous_const hg ag'
    (fun σ hs => (hw σ hs).1)
    (fun r hr hr1 σ hs z => ((hw σ hs).2.2 r hr hr1 z).1)
  refine ⟨hf',le_of_tendsto (tf.sub tg).norm ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  have h₁ := slide (A:=A) (r:=r) hl' hf hC
    (fun σ hs => (hw σ hs).2.2 r hr.1 hr.2.le)
  have h₂ := frozen (r:=r) hl' hf hg hC
    (fun z => ((hw 0 h0).2.2 r hr.1 hr.2.le z).1)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∫ p, jointVal f (fun _ => 0) L r p ∂law L) _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ ≤ δ*(C*L)+(δ/L)*(C*L^2) := by gcongr
    _ = (2*C*δ)*L := by field_simp; ring
    _ ≤ (2*C*δ)*(3*A) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

end Shift18.Circle
