import Conjectures.Tfc.Tf022Part01.SpherePolarMass
import Conjectures.Tfc.Tf022Part01.InversionMassTransfer
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
theorem spherePolar_mass {N : ℕ} (hn : 1≤N) {s t R : ℝ} (hs : 0 ≤ s)
    (hR : 0<R) (c : Space N) (f : Profile N) (hf : ∀ x, 0≤f x ∧ f x≤1)
    (hm : Measurable f) (hint : Integrable (fun x => (f x)^t) volume)
    (hst : s*t=2*(N:ℝ)) :
    (∫ x, (spherePolar s c R f x)^t) = ∫ x, (f x)^t := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let P := spherePolar s c R f
  have hp (x) : 0≤P x := (spherePolar_bounds hs hR c hf x).1
  apply inversion_mass_transfer hn c hR (fun x => (f x)^t) (fun x => (P x)^t) hint
    ((measurable_spherePolar s c R hm).pow_const t) (fun x => Real.rpow_nonneg (hp x) _)
  filter_upwards [volume.ae_ne c] with x hx
  change (P x)^t + _ = (f x)^t + _
  rw [←kelvin_power hR c P hp hst x,←kelvin_power hR c f (fun y => (hf y).1) hst x]
  exact spherePolar_pair_mass hR c f hx
end CriticalScale
