import Conjectures.Tfc.Tf022Part01.SphereTestFlip
import Conjectures.Tfc.Tf022Part01.SphereExteriorIntegral
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem balanced_exterior {N : ℕ} (hn : 1≤N) (c : Space N) {R : ℝ} (hR : 0<R) (g : Profile N)
    (hi : Integrable (fun y => sphereTest R c y * g y) volume)
    (hz : (∫ y, sphereTest R c y*g y)=0) :
    let S := orthogonalRadius R c
    let E := {y : Space N | S < dist y c}
    let D := fun y => g y-((S/dist y c)^2)^N*g (inversion c S y)
    (∀ᵐ y ∂volume.restrict E, 0≤D y) ∨ (∀ᵐ y ∂volume.restrict E, D y≤0) →
    ∀ᵐ y ∂volume.restrict E, D y=0 := by
  intro S E D h
  have hs : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hs2 : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hm := ae_restrict_mem (μ:=(volume : Measure (Space N))) hE
  let F := fun y => sphereTest R c y*g y
  let G := fun y => sphereTest R c y*D y
  have hG (y) (hy : y∈E) : F y+((S/dist y c)^2)^N*F (inversion c S y)=G y := by
    dsimp only [F,G,D]
    rw [sphere_test_flip hR c y (dist_pos.mp (hs.trans hy))]
    ring
  have hGi : IntegrableOn G E volume :=
    (hi.add ((inversion_integrable hn c hs.ne' F).mp hi)).integrableOn.congr_fun_ae (hm.mono hG)
  have hzero : (∫ y in E, G y)=0 := by
    rw [←integral_congr_ae (hm.mono hG)]
    exact (exterior_integral hn c hs F hi).symm.trans hz
  have hpos (y) (hy : y∈E) : 0<sphereTest R c y := by
    change 0<(‖y-c‖^2-(R^2+‖c‖^2))/(‖y‖^2+R^2)
    rw [←hs2,←dist_eq_norm]
    exact div_pos (sub_pos.mpr ((sq_lt_sq₀ hs.le dist_nonneg).2 hy))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hR))
  have hGG : G =ᵐ[volume.restrict E] 0 := by
    rcases h with h|h
    · exact (integral_eq_zero_iff_of_nonneg_ae (hm.and h |>.mono fun y hh => mul_nonneg (hpos y hh.1).le hh.2) hGi).mp hzero
    · have hh : (fun y => -G y) =ᵐ[volume.restrict E] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hm.and h |>.mono fun y hh => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos y hh.1).le hh.2)) hGi.neg).mp (by rw [integral_neg,hzero,neg_zero])
      exact hh.mono fun y hy => neg_eq_zero.mp hy
  filter_upwards [hGG,hm] with y hy hyE
  exact (mul_eq_zero.mp hy).resolve_left (hpos y hyE).ne'
end CriticalScale
