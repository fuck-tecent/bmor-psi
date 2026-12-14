import Conjectures.Tfc.Tf022Part01.SphereEnergyFormula
import Conjectures.Tfc.Tf022Part01.SpherePolarOrbit
open TfcTf000 EuclideanGeometry PolarizationAlgebra
namespace CriticalScale
theorem sphere_quartet_gain {N : ℕ} {α R : ℝ} (ha : 0<α) (han : α<N) (hR : 0<R)
    (c : Space N) (f : Profile N) {x y : Space N} (hx : R < dist x c) (hy : R < dist y c)
    (hxy : x≠y) :
    let s := (N:ℝ)+α
    let P := spherePolar s c R f
    sphereQuartet α c R f x y ≤ sphereQuartet α c R P x y ∧
    (sphereQuartet α c R P x y = sphereQuartet α c R f x y ↔
      0 ≤ (f x-kelvin s c R f x)*(f y-kelvin s c R f y)) := by
  intro s P
  have hk := strict_sphere_kernel ha han hR c x y hx hy hxy
  have hx' := dist_pos.mp (hR.trans hx)
  have hy' := dist_pos.mp (hR.trans hy)
  dsimp only [sphereQuartet,P]
  rw [kelvin_spherePolar s c hR f hx',kelvin_spherePolar s c hR f hy']
  simp only [spherePolar,ite_eq_left hx.le,ite_eq_left hy.le]
  exact ⟨sortedQuartet_ge hk.le,sortedQuartet_eq_iff_orientation hk⟩
end CriticalScale
