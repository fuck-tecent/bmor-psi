import Conjectures.Tfc.Tf052.Prior45Bound
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

variable {γ c a L : ℝ} {V : Profile N}

structure Test (a L : ℝ) (V f : Profile N) : Prop where
  ha : 0≤a
  hn : a<N
  hf : MemLp f 2 volume
  hu : massL2 f=1
  hi : Integrable (fun x => V x*f x^2) volume
  hz : a=0 → FiniteNearForm f ∧ (∫ x,V x*f x^2) ≤ L+criticalForm f
  ht : 0<a → Integrable (pairIntegrand (rieszKernel N a) f f) (volume.prod volume) ∧
    (∫ x,V x*f x^2) ≤ L+(pairEnergy (rieszKernel N a) f f-massL2 f)/a

lemma weightedMoment (hc : 0<c) (hw : ∀ᵐ x ∂volume, c*(1+‖x‖)^γ ≤ V x)
    (hf : MemLp f 2 volume) (hi : Integrable (fun x => V x*f x^2) volume) :
    Integrable (fun x => (1+‖x‖)^γ*f x^2) volume ∧
      c*(∫ x,(1+‖x‖)^γ*f x^2) ≤ ∫ x,V x*f x^2 := by
  have hm : AEStronglyMeasurable (fun x => (1+‖x‖)^γ*f x^2) volume :=
    ((measurable_const.add measurable_norm).pow_const γ).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.pow 2)
  have he : ∀ᵐ x ∂volume, c*((1+‖x‖)^γ*f x^2) ≤ V x*f x^2 := by
    filter_upwards [hw] with x hx
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hh := (hi.div_const c).mono' hm (by
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (by positivity),le_div_iff₀ hc,mul_comm]
    exact hx)
  refine ⟨hh,?_⟩
  rw [←integral_const_mul]
  exact integral_mono_ae (hh.const_mul _) hi he

variable {α l : ℕ → ℝ} {W h : ℕ → Profile N}
lemma testBounds (hn : 1≤N) (hg : 0<γ) (hc : 0<c)
    (ha : Tendsto α atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 L))
    (hw : ∀ i, ∀ᵐ x ∂volume,c*(1+‖x‖)^γ ≤ W i x) (ht : ∀ i, Test (α i) (l i) (W i) (h i)) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ i in atTop, (∫ x,(1+‖x‖)^γ*h i x^2) ≤ B ∧
      extendedNearTranslationIntegral (α i) (h i) ≤ ENNReal.ofReal B := by
  obtain ⟨B,ε,hB,hε,h⟩ := slopeBound hn hg hc (L+1)
  refine ⟨B,hB,?_⟩
  filter_upwards [ha.eventually (gt_mem_nhds hε),
    hl.eventually (gt_mem_nhds (lt_add_one L))] with i hi hi'
  have t := ht i
  obtain ⟨hm,hb⟩ := weightedMoment hc (hw i) t.hf t.hi
  apply h _ t.ha hi _ t.hf t.hu hm
  · intro hz
    obtain ⟨hz',hu⟩ := t.hz hz
    exact ⟨hz',by linarith⟩
  · intro hp
    obtain ⟨hp',hu⟩ := t.ht hp
    refine ⟨hp',?_⟩
    have hx := (le_div_iff₀ hp).mp (sub_le_iff_le_add'.mpr hu)
    rw [t.hu] at hx
    nlinarith [mul_le_mul_of_nonneg_left hb hp.le,mul_le_mul_of_nonneg_left hi'.le hp.le]
end TF45
