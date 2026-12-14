import Conjectures.Tfc.Tf022Part01.SphereQuartet
open TfcTf000 EuclideanGeometry MeasureTheory PolarizationAlgebra
namespace CriticalScale

noncomputable def sphereQuartet {N : ℕ} (α : ℝ) (c : Space N) (R : ℝ) (f : Profile N)
    (x y : Space N) : ℝ :=
  quartet (rieszKernel N α (x-y))
    ((R/dist y c)^((N:ℝ)-α)*rieszKernel N α (x-inversion c R y))
    (f x) (kelvin ((N:ℝ)+α) c R f x) (f y) (kelvin ((N:ℝ)+α) c R f y)

theorem sphere_energy_formula {N : ℕ} (hn : 1≤N) {α R : ℝ} (han : α<N)
    (hR : 0<R) (c : Space N) (f : Profile N)
    (hr : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*f x*f y) volume)
    (ho : Integrable (fun x => ∫ y, rieszKernel N α (x-y)*f x*f y) volume) :
    let E := {x : Space N | R < dist x c}
    (∫ x, ∫ y, rieszKernel N α (x-y)*f x*f y) =
      ∫ x in E, ∫ y in E, sphereQuartet α c R f x y := by
  intro E
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hne (z : Space N) (hz : z∈E) : z≠c := dist_pos.mp (hR.trans hz)
  rw [exterior_pair_integral hn c hR _ hr ho]
  apply setIntegral_congr_fun hE
  intro x hx
  apply setIntegral_congr_fun hE
  intro y hy
  exact sphere_quartet han hR c f x y (hne x hx) (hne y hy)
end CriticalScale
