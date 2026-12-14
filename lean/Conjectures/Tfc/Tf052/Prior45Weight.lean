import Conjectures.Tfc.Tf052.Prior45WeightGrowth
import Conjectures.Tfc.Tf052.Prior45WeightApprox
import Conjectures.Tfc.Tf052.Prior45WeightLp
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

theorem weights {f : Profile N} (hN : 1≤N) (hm : 1 < m) (hm' : m<2)
    (hf : ∃ F : ℝ→ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, f x=F ‖x‖)
    (hi : (∫ x, |f x|^m)=1) (hp : ∀ᵐ x ∂volume, 0<f x) (μ L : ℝ) (hL : 0<L) :
    ∃ (V : ℕ→ℝ→ℝ) (c C : ℝ), 0<c ∧ 0<C ∧
      (∀ j, Continuous (V j) ∧ StrictMono (V j) ∧ ∀ r : ℝ, 0≤r →
        c*(1+r)^((N:ℝ)*(2-m)/m)-C ≤ V j r) ∧
      (∀ᵐ x ∂volume, (∀ j, V j ‖x‖ ≤ μ+L*(f x)^(m-2)+1/((j:ℝ)+1)) ∧
        Tendsto (fun j => V j ‖x‖) atTop (𝓝 (μ+L*(f x)^(m-2)))) ∧
      (∀ α:ℕ→ℝ,(∀ j,0<α j)→ Tendsto α atTop (𝓝 0) →
        ∀ᶠ j in atTop,N11.Wt N (α j) (fun r=>1/(1+α j*V j r))) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨F,hf,he⟩ := hf
  have hF := radialPos hf he hp
  obtain ⟨c,C,hc,hC,hl'⟩ := uniformGrowth (N:=N) hm hm' μ L hL
  have hl := hl' hf he hi hF
  let A := fun t : ℝ => μ+L*(F (max t 0))^(m-2)
  have ha : Monotone A := by
    intro x y hxy
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (hF _ (le_max_right y 0)) (hf (le_max_right x 0) (le_max_right y 0)
        (max_le_max hxy le_rfl)) (by linarith)) hL.le) _
  have h0 (r : ℝ) : A 0 ≤ A r := by
    simpa only [A,max_eq_left (le_max_right r 0),max_self] using ha (le_max_right r 0)
  have hg : 0<(N:ℝ)*(2-m)/m :=
    div_pos (mul_pos (by exact_mod_cast hN) (sub_pos.mpr hm')) (by linarith)
  obtain ⟨V,hv,ht⟩ := approxWeight ha h0 hg hc (C:=C) (fun r hr => by simpa [A,hr] using hl r hr)
  refine ⟨V,c,C,hc,hC,hv,?_,wtEventually hN hg hc hv⟩
  have hj : ∀ᵐ x : Space N ∂volume, ∀ a ∈ {t | ¬ ContinuousAt A t}, ‖x‖ ≠ a := by
    apply (ae_ball_iff ha.countable_not_continuousAt).mpr
    intro a _
    have e : ∀ᵐ x : Space N ∂volume, x ∉ Metric.sphere 0 a :=
      ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure (Space N)) 0 a)
    simpa only [Metric.mem_sphere,dist_zero_right] using e
  filter_upwards [hj,he] with x hx ex
  have hz : ContinuousAt A ‖x‖ := by
    by_contra h
    exact hx _ h rfl
  simpa only [A,max_eq_left (norm_nonneg x),ex] using ht _ (norm_nonneg x) hz
end TF45
