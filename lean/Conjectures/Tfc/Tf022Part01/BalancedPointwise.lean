import Conjectures.Tfc.Tf022Part01.BalancedExterior
import Conjectures.Tfc.Tf022Part01.SpherePolarMass
open TfcTf000 EuclideanGeometry MeasureTheory Set
namespace CriticalScale
theorem balanced_pointwise {N : ℕ} (hn : 1≤N) {R s t : ℝ} (hR : 0<R) (ht : 0<t)
    (hst : s*t=2*(N:ℝ)) (c : Space N) (hc : c≠0) (f : Profile N) (hf : Continuous f)
    (hnn : ∀ x, 0≤f x) :
    let S := orthogonalRadius R c
    let E := {y : Space N | S < dist y c}
    let k := kelvin s c S f
    let g := fun y => (f y)^t
    Integrable (fun y => sphereTest R c y*g y) volume →
    (∫ y, sphereTest R c y*g y)=0 →
    (∀ᵐ y ∂volume.restrict E, k y ≤ f y) ∨ (∀ᵐ y ∂volume.restrict E, f y ≤ k y) →
    f 0=k 0 := by
  intro S E k g hi hz horder
  have hs : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hkn y : 0≤k y := mul_nonneg (Real.rpow_nonneg (div_nonneg hs.le dist_nonneg) _) (hnn _)
  have hp := kelvin_power hs c f hnn hst
  have hzero := balanced_exterior hn c hR g hi hz
  have he : f =ᵐ[volume.restrict E] k := by
    apply Filter.Eventually.mono (hzero ?_)
    · intro y hy
      apply (Real.rpow_left_inj (hnn y) (hkn y) ht.ne').mp
      exact (sub_eq_zero.mp hy).trans (hp y).symm
    · rcases horder with h|h
      · left
        exact h.mono fun y hy => sub_nonneg.mpr ((hp y).symm.le.trans (Real.rpow_le_rpow (hkn y) hy ht.le))
      · right
        exact h.mono fun y hy => sub_nonpos.mpr ((Real.rpow_le_rpow (hnn y) hy ht.le).trans (hp y).le)
  have hE : IsOpen E := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hkc : ContinuousOn k E := by
    intro x hx
    have hd : 0<dist x c := hs.trans hx
    have hinv : ContinuousAt (inversion c S) x := continuousAt_const.inversion continuousAt_const continuousAt_id (dist_pos.mp hd)
    have hdiv : ContinuousAt (fun y : Space N => S/dist y c) x :=
      continuousAt_const.div (continuousAt_id.dist continuousAt_const) hd.ne'
    exact ((hdiv.rpow_const (Or.inl (div_pos hs hd).ne')).mul (hf.continuousAt.comp hinv)).continuousWithinAt
  have hpoint := Measure.eqOn_open_of_ae_eq he hE hf.continuousOn hkc
  have hn0 := norm_pos_iff.mpr hc
  have hsq : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hsmall : ‖c‖<S := (sq_lt_sq₀ hn0.le hs.le).mp (by nlinarith [sq_pos_of_pos hR])
  have hmem : inversion c S 0∈E := by
    change S<dist (inversion c S 0) c
    rw [dist_inversion_center,dist_zero_left,lt_div_iff₀ hn0]
    nlinarith [mul_pos hs (sub_pos.mpr hsmall)]
  have hback := kelvin_twice s c hs f (Ne.symm hc)
  change (S/dist 0 c)^s*k (inversion c S 0)=f 0 at hback
  change f 0=(S/dist 0 c)^s*f (inversion c S 0)
  rw [hpoint hmem]
  exact hback.symm
end CriticalScale
