import Conjectures.Tfc.Tf022Part01.SphereExteriorIntegral
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
theorem exterior_pair_integral {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R)
    (F : Space N → Profile N) (hrows : ∀ x, Integrable (F x) volume)
    (hout : Integrable (fun x => ∫ y, F x y) volume) :
    let E := {x : Space N | R < dist x c}
    let I := inversion c R
    let J := fun x => ((R/dist x c)^2)^N
    (∫ x, ∫ y, F x y) = ∫ x in E, ∫ y in E,
      F x y + J x * F (I x) y + J y * (F x (I y) + J x * F (I x) (I y)) := by
  intro E I J
  rw [exterior_integral hn c hR _ hout]
  apply setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_id.dist measurable_const))
  intro x _
  let H := fun y => F x y + J x * F (I x) y
  have hH : Integrable H volume := (hrows x).add ((hrows (I x)).const_mul _)
  calc
    _ = ∫ y, H y := by
      change (∫ y, F x y) + J x * (∫ y, F (I x) y) = ∫ y, F x y + J x * F (I x) y
      rw [integral_add (hrows x) ((hrows (I x)).const_mul _),integral_const_mul]
    _ = _ := exterior_integral hn c hR H hH
end CriticalScale
