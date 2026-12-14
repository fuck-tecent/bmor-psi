import Conjectures.Tfc.Tf022Part01.KelvinCovariance
open TfcTf000 EuclideanGeometry SmallSetInteraction
namespace CriticalScale

theorem critical_kelvin_equation {N : ℕ} (hn : 1≤N) {α R θ : ℝ} (han : α<N)
    (hR : 0<R) (ht : ((N:ℝ)+α)*θ=(N:ℝ)-α) (c : Space N) (f : Profile N) (hf : ∀ x, 0<f x)
    (he : ∀ x, densityPotential N α f x=(f x)^θ) {x : Space N} (hx : x≠c) :
    let k := kelvin ((N:ℝ)+α) c R f
    densityPotential N α k x=(k x)^θ ∧ 0<k x := by
  intro k
  have h := div_pos hR (dist_pos.mpr hx)
  refine ⟨?_,mul_pos (Real.rpow_pos_of_pos h _) (hf _)⟩
  rw [←kelvin_potential hn han hR c f hx]
  change (R/dist x c)^((N:ℝ)-α)*densityPotential N α f (inversion c R x) =
    ((R/dist x c)^((N:ℝ)+α)*f (inversion c R x))^θ
  rw [he,Real.mul_rpow (Real.rpow_nonneg h.le _) (hf _).le,←Real.rpow_mul h.le,ht]
end CriticalScale
