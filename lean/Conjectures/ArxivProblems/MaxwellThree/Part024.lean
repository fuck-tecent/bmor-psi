import Conjectures.ArxivProblems.MaxwellThree.Part023

section

noncomputable section
open Set Real

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem annihilates (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    let z := oval s h hh c t
    ∀ w : Plane, -sin t*(fderiv ℝ (chargeMap s h) z w).1+cos t*(fderiv ℝ (chargeMap s h) z w).2=0 := by
  have hmem : oval s h hh c t ∈ normalFiber s h c t := by rw [normalFiber_eq s h hh c]; rfl
  have hl i := right_ne_zero_of_mul (hmem.1 i).ne'
  have mass : ∑ i, angleCovector t i=0 := by simp [angleCovector,Fin.sum_univ_three]; ring
  exact (normalEquations_zero_iff s h (angleCovector t) _ mass hl
    (fun i => (radii_pos_of_chamber s h _ hh.ne' hl i).ne')).mp hmem.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oval_injective_period (s h : ℝ) (hh : 0<h) (c : Fin 4) (q : ℝ) :
    InjOn (oval s h hh c) (Ico q (q+π)) := by
  let γ := oval s h hh c
  have apart (a b : ℝ) (hab : a<b) (bound : b<a+π) (eq : γ a=γ b) : False := by
    let L := fderiv ℝ (chargeMap s h) (γ b)
    have A := annihilates s h hh c a
    change ∀ w, -sin a*(fderiv ℝ (chargeMap s h) (γ a) w).1+cos a*(fderiv ℝ (chargeMap s h) (γ a) w).2=0 at A
    rw [eq] at A
    have B := annihilates s h hh c b
    have nz : sin b*cos a-cos b*sin a ≠ 0 := by
      rw [← sin_sub]
      exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have side : γ b ∈ normalFiber s h c b := by rw [normalFiber_eq s h hh c]; rfl
    apply chargeMap_fderiv_ne s h (γ b) hh.ne' (fun i => right_ne_zero_of_mul (side.1 i).ne')
    apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext
    · change (L w).1=0
      apply (mul_eq_zero_iff_left nz).mp
      linear_combination cos b*A w-cos a*B w
    · change (L w).2=0
      apply (mul_eq_zero_iff_left nz).mp
      linear_combination sin b*A w-sin a*B w
  intro a ha b hb eq
  rcases lt_trichotomy a b with e|e|e
  · exact (apart a b e (by linarith [hb.2,ha.1]) eq).elim
  · exact e
  · exact (apart b a e (by linarith [ha.2,hb.1]) eq.symm).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oval_velocity_ne (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    deriv (oval s h hh c) t ≠ 0 := by
  let γ := oval s h hh c
  let F := chargeMap s h
  let D := fderiv ℝ F (γ t)
  have root : γ t ∈ normalFiber s h c t := by rw [normalFiber_eq s h hh c]; rfl
  have hl i := right_ne_zero_of_mul (root.1 i).ne'
  have hr i := (radii_pos_of_chamber s h _ hh.ne' hl i).ne'
  have sm := chargeMap_smooth s h (γ t) hl hr
  intro zero
  have dg : HasDerivAt γ 0 t := zero ▸ ((oval_C1 s h hh c).differentiable (by simp) t).hasDerivAt
  apply chargeMap_fderiv_ne s h (γ t) hh.ne' hl
  apply ContinuousLinearMap.ext
  intro w
  let K (u : ℝ) := fderiv ℝ F (γ u) w
  have derivativeMap : DifferentiableAt ℝ (fun z => fderiv ℝ F z w) (γ t) := by
    have a : ContDiffAt ℝ 1 (fderiv ℝ F) (γ t) := sm.fderiv_right (by simp)
    exact (a.clm_apply contDiffAt_const).differentiableAt (by simp)
  have dk : HasDerivAt K 0 t := by
    exact (derivativeMap.hasFDerivAt.comp_hasDerivAt t dg).congr_deriv (map_zero _)
  have dk1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dk
  have dk2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dk
  have ann (u : ℝ) : -sin u*(K u).1+cos u*(K u).2=0 := annihilates s h hh c u w
  have rv := (((hasDerivAt_sin t).neg.mul dk1).add ((hasDerivAt_cos t).mul dk2)).unique
    (show HasDerivAt (fun u => -sin u*(K u).1+cos u*(K u).2) 0 t by simp_rw [ann]; exact hasDerivAt_const _ _)
  simp only [map_zero,mul_zero,add_zero] at rv
  change -cos t*(K t).1+(-sin t)*(K t).2=0 at rv
  have e : -cos t*(K t).1-sin t*(K t).2=0 := by linarith only [rv]
  apply Prod.ext
  · change (K t).1=0
    linear_combination -sin t*ann t-cos t*e-(K t).1*sin_sq_add_cos_sq t
  · change (K t).2=0
    linear_combination cos t*ann t-sin t*e-(K t).2*sin_sq_add_cos_sq t

end MaxwellCausticExtremum.Chart

end
end
