import Conjectures.Tfc.Tf000.RadialBoundary
open TfcTf000 TfcTf000.RadialBoundary MeasureTheory Set Filter
open scoped Topology
namespace HardCap
theorem center_profile {N : ℕ} (hN : 1≤N) {v : Profile N} (hv : Continuous v)
    (w : WeakRadialWitness v) :
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v =ᵐ[lebesgue N] fun x => f ‖x‖) ∧
      ∀ᵐ x ∂lebesgue N, v x≤v 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn : ∀ᵐ x ∂(volume : Measure (Space N)), x ≠ 0 := volume.ae_ne _
  have hrad : ∀ r : ℝ, 0<r → w.radial r ≤ v 0 := by
    intro r hr
    by_contra! gap
    let S := {x : Space N | v x < w.radial r ∧ ‖x‖<r}
    have hS : S ∈ 𝓝 (0:Space N) := (hv.continuousAt.eventually_lt_const gap).and
      (continuous_norm.continuousAt.eventually_lt_const (by simpa using hr : ‖(0:Space N)‖<r))
    have hae : ∀ᵐ x ∂(volume : Measure (Space N)), v x=w.radial ‖x‖ ∧ x≠0 := w.ae_eq.and hn
    obtain ⟨x,hx,he,hne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (Measure.measure_pos_of_mem_nhds volume hS).ne' (ae_restrict_of_ae hae)
    exact (not_lt_of_ge ((w.antitone (norm_pos_iff.mpr hne) hr hx.2.le).trans he.ge)) hx.1
  let f := fun r : ℝ => if r=0 then v 0 else w.radial r
  have hr : ∀ᵐ x ∂lebesgue N, v x=f ‖x‖ := by
    filter_upwards [w.ae_eq,hn] with x hx hn
    simpa [f,norm_ne_zero_iff.mpr hn] using hx
  refine ⟨⟨f,?_,hr⟩,?_⟩
  · intro r hr s hs hrs
    by_cases h : r=0
    · subst r; by_cases h : s=0
      · simp [h]
      · simpa [f,h] using hrad s (lt_of_le_of_ne hs (Ne.symm h))
    · have hpos := lt_of_le_of_ne hr (Ne.symm h)
      have hspos := lt_of_lt_of_le hpos hrs
      simpa [f,h,hspos.ne'] using w.antitone hpos hspos hrs
  · filter_upwards [w.ae_eq,hn] with x hx hn
    rw [hx]; exact hrad _ (norm_pos_iff.mpr hn)
end HardCap
