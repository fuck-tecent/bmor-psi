import Conjectures.Tfc.Tf022Part01.SphereEnergyFormula
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem sphere_quartet_integrable {N : ℕ} (hn : 1≤N) {α R : ℝ} (han : α<N)
    (hR : 0<R) (c : Space N) (f : Profile N)
    (hr : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*f x*f y) volume)
    (ho : Integrable (fun x => ∫ y, rieszKernel N α (x-y)*f x*f y) volume) :
    let E := {x : Space N | R < dist x c}
    (∀ᵐ x ∂volume.restrict E, IntegrableOn (sphereQuartet α c R f x) E volume) ∧
      IntegrableOn (fun x => ∫ y in E, sphereQuartet α c R f x y) E volume := by
  intro E
  let J := fun z => ((R/dist z c)^2)^N
  let I := inversion c R
  let F := fun x y => rieszKernel N α (x-y)*f x*f y
  let U := fun x => ∫ y, F x y
  let H := fun x y => F x y + J x * F (I x) y
  let Q := sphereQuartet α c R f
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hm := ae_restrict_mem (μ:=(volume : Measure (Space N))) hE
  have hH (x) : Integrable (H x) volume := (hr x).add ((hr (I x)).const_mul _)
  have hi (g : Profile N) : Integrable g volume → Integrable (fun y => J y*g (I y)) volume :=
    (inversion_integrable hn c hR.ne' g).mp
  have heq (x : Space N) (hx : x∈E) : (fun y => H x y + J y*H x (I y)) =ᵐ[volume.restrict E] Q x :=
    hm.mono fun y hy => sphere_quartet han hR c f x y (dist_pos.mp (hR.trans hx)) (dist_pos.mp (hR.trans hy))
  refine ⟨hm.mono fun x hx => (((hH x).add (hi _ (hH x))).integrableOn.congr_fun_ae (heq x hx)), ?_⟩
  have hu : Integrable (fun x => U x + J x * U (I x)) volume := ho.add (hi _ ho)
  apply hu.integrableOn.congr_fun_ae
  filter_upwards [hm] with x hx
  calc
    _ = ∫ y, H x y := by
      change U x + J x * U (I x) = ∫ y, F x y + J x * F (I x) y
      rw [integral_add (hr x) ((hr (I x)).const_mul _),integral_const_mul]
    _ = _ := (exterior_integral hn c hR (H x) (hH x)).trans (integral_congr_ae (heq x hx))
end CriticalScale
