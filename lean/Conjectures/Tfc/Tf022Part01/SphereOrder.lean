import Conjectures.Tfc.Tf022Part01.SphereQuartetGain
import Conjectures.Tfc.Tf022Part01.SphereEnergyIntegrable
import Conjectures.Tfc.Tf022Part01.IteratedOrder
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale

theorem sphere_order_of_energy {N : ℕ} (hn : 1≤N) {α R : ℝ} (ha : 0<α) (han : α<N)
    (hR : 0<R) (c : Space N) (f : Profile N) :
    let s := (N:ℝ)+α
    let P := spherePolar s c R f
    let E := {x : Space N | R < dist x c}
    let F := fun (g : Profile N) x y => rieszKernel N α (x-y)*g x*g y
    (∀ x, Integrable (F f x) volume) →
    Integrable (fun x => ∫ y, F f x y) volume →
    (∀ x, Integrable (F P x) volume) →
    Integrable (fun x => ∫ y, F P x y) volume →
    (∫ x, ∫ y, F P x y) ≤ (∫ x, ∫ y, F f x y) →
    (∀ᵐ x ∂volume.restrict E, kelvin s c R f x ≤ f x) ∨
    (∀ᵐ x ∂volume.restrict E, f x ≤ kelvin s c R f x) := by
  intro s P E F hf ho hp hu he
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hm := ae_restrict_mem (μ:=(volume : Measure (Space N))) hE
  obtain ⟨hA,hao⟩ := sphere_quartet_integrable hn han hR c f hf ho
  obtain ⟨hB,hbo⟩ := sphere_quartet_integrable hn han hR c P hp hu
  have he' : (∫ x in E, ∫ y in E, sphereQuartet α c R P x y) ≤ ∫ x in E, ∫ y in E, sphereQuartet α c R f x y := by
    rw [←sphere_energy_formula hn han hR c P hp hu,←sphere_energy_formula hn han hR c f hf ho]
    exact he
  let g := fun x => f x - kelvin s c R f x
  have H := iterated_order (volume.restrict E) (sphereQuartet α c R f) (sphereQuartet α c R P) g hA hB hao hbo
  have hpair : ∀ᵐ x ∂volume.restrict E, ∀ᵐ y ∂volume.restrict E, sphereQuartet α c R f x y ≤ sphereQuartet α c R P x y ∧
      (sphereQuartet α c R P x y = sphereQuartet α c R f x y → 0≤g x*g y) := by
    filter_upwards [hm] with x hx
    filter_upwards [hm,ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
    have h := sphere_quartet_gain ha han hR c f hx hy (Ne.symm hyx)
    exact ⟨h.1,h.2.mp⟩
  rcases H hpair he' with h|h
  · exact Or.inl (h.mono fun _ hh => sub_nonneg.mp hh)
  · exact Or.inr (h.mono fun _ hh => sub_nonpos.mp hh)
end CriticalScale
