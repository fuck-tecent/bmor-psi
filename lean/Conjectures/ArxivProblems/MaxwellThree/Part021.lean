import Conjectures.ArxivProblems.MaxwellThree.Part020

section

noncomputable section
open Set Filter Topology Real

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def angleCovector (t : ℝ) : Triple := ![sin t-cos t,-sin t,cos t]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def normalFiber (s h : ℝ) (c : Fin 4) (t : ℝ) : Set Plane :=
  {z | (∀ i, 0 < chamberSigns c i*coordinates s h z.1 z.2 i) ∧
    normalEquations s h (angleCovector t) z=0}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem covector_ne (t : ℝ) : angleCovector t ≠ 0 := by
  intro h
  have X := congrFun h 1
  have Y := congrFun h 2
  change -sin t=0 at X
  change cos t=0 at Y
  nlinarith only [sin_sq_add_cos_sq t,X,Y]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem covector_mass (t : ℝ) : ∑ i, angleCovector t i=0 := by
  simp [angleCovector,Fin.sum_univ_three]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equations_scale (s h : ℝ) (p : Plane) (c : Triple) (k : ℝ) :
    normalEquations s h (k • c) p=k • normalEquations s h c p := by
  apply Prod.ext <;> dsimp [normalEquations] <;> simp [Fin.sum_univ_three] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalFiber_one (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    (normalFiber s h c t).encard=1 := by
  let S (a : ℝ) := (1-a)/2+a*s
  let H (a : ℝ) := (1-a)*(sqrt 3/2)+a*h
  let T (a : ℝ) := (1-a)*(π/4)+a*t
  have ph (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : H a ≠ 0 := by
    dsimp [H]
    by_cases e : a=0
    · subst a; norm_num
    · have := mul_pos (lt_of_le_of_ne ha.1 (Ne.symm e)) hh
      linarith only [this,mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ sqrt 3/2 by positivity)]
  have sign (i : Fin 3) : chamberSigns c i ≠ 0 := by
    fin_cases c <;> fin_cases i <;> norm_num [chamberSigns]
  have path := normal_path_count S H (fun a => angleCovector (T a)) (chamberSigns c)
    (by dsimp [S]; fun_prop) (by dsimp [H]; fun_prop) (by intro i; fin_cases i <;> dsimp [angleCovector,T] <;> fun_prop)
    ph sign (fun a _ => covector_ne _) (fun _ => covector_mass _)
  have k : angleCovector (π/4) = (sqrt 2/2) • baseCovector := by
    ext i
    fin_cases i <;> simp [angleCovector,baseCovector,sin_pi_div_four,cos_pi_div_four]
  dsimp only at path
  simp only [S,H,T,sub_zero,sub_self,zero_mul,one_mul,zero_div,zero_add,add_zero] at path
  unfold normalFiber
  rw [← path]
  simp only [k,equations_scale,smul_eq_zero,
    show sqrt 2/2 ≠ 0 by positivity,false_or]
  exact (congrArg Set.encard (base_normal_fiber c)).trans (encard_singleton _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem uniqueNormal (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    ∃ p, normalFiber s h c t={p} := Set.encard_eq_one.mp (normalFiber_one s h hh c t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def oval (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) : Plane :=
  (uniqueNormal s h hh c t).choose

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normalFiber_eq (s h : ℝ) (hh : 0<h) (c : Fin 4) (t : ℝ) :
    normalFiber s h c t={oval s h hh c t} := (uniqueNormal s h hh c t).choose_spec

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oval_periodic (s h : ℝ) (hh : 0<h) (c : Fin 4) :
    Function.Periodic (oval s h hh c) π := by
  intro t
  have k : angleCovector (t+π)=(-1:ℝ) • angleCovector t := by
    ext i; fin_cases i <;> simp [angleCovector]
    ring
  have eq : normalFiber s h c (t+π)=normalFiber s h c t := by
    ext p
    simp only [normalFiber,mem_ofPred_eq,k,equations_scale]
    simp
  simpa only [normalFiber_eq s h hh c,singleton_eq_singleton_iff] using eq

end MaxwellCausticExtremum.Chart

namespace MaxwellCausticExtremum.Chart

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oval_C1 (s h : ℝ) (hh : 0<h) (c : Fin 4) : ContDiff ℝ 1 (oval s h hh c) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let γ := oval s h hh c
  let G (p : ℝ × Plane) := normalEquations s h (angleCovector p.1) p.2
  let p := (t,γ t)
  have root (u : ℝ) : γ u ∈ normalFiber s h c u := by rw [normalFiber_eq s h hh c]; rfl
  have side := (root t).1
  have zero : G p=0 := (root t).2
  have hl i := right_ne_zero_of_mul (side i).ne'
  have sm : ContDiffAt ℝ 1 G p :=
    family_smooth (fun _ => s) (fun _ => h) angleCovector p contDiffAt_const contDiffAt_const
      (by intro i; fin_cases i <;> dsimp [angleCovector] <;> fun_prop) hh.ne' hl
  let B := (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have slice : HasFDerivAt (fun x => G (t,x)) B (γ t) :=
    (sm.differentiableAt (by simp)).hasFDerivAt.comp (γ t)
      ((hasFDerivAt_const t (γ t)).prodMk (hasFDerivAt_id (γ t)))
  have inj : Function.Injective B := slice.fderiv ▸
    normalEquations_regular s h (γ t) (angleCovector t) hh.ne' hl (covector_ne _) (covector_mass _) zero
  let e := (LinearEquiv.ofBijective B.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have inv : B.IsInvertible := ⟨e,rfl⟩
  let f := sm.implicitFunction (by simp) inv
  have cf : ContDiffAt ℝ 1 f t := sm.contDiffAt_implicitFunction (by simp) inv
  have atp : f t=γ t := sm.implicitFunction_apply_self (by simp) inv
  have near (i : Fin 3) : ∀ᶠ u in 𝓝 t, 0 < chamberSigns c i*coordinates s h (f u).1 (f u).2 i := by
    have pos := side i
    rw [← atp] at pos
    have H : ContinuousAt (fun u => chamberSigns c i*coordinates s h (f u).1 (f u).2 i) t := by
      have := cf.continuousAt
      fin_cases i <;> dsimp [coordinates] <;> fun_prop
    exact continuousAt_const.eventually_lt H pos
  apply cf.congr_of_eventuallyEq
  filter_upwards [Filter.eventually_all.mpr near,sm.eventually_apply_implicitFunction (by simp) inv] with u hu hG
  have inc : f u ∈ normalFiber s h c u := ⟨hu,hG.trans zero⟩
  rw [normalFiber_eq s h hh c] at inc
  exact Eq.symm inc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem has_annihilator (L : Plane →L[ℝ] Plane)
    (d : (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2=0) :
    ∃ t, ∀ w, -sin t*(L w).1+cos t*(L w).2=0 := by
  let u := L (1,0)
  let v := L (0,1)
  have extend (t : ℝ) (e : -sin t*u.1+cos t*u.2=0) (f : -sin t*v.1+cos t*v.2=0) :
      ∀ w, -sin t*(L w).1+cos t*(L w).2=0 := by
    rintro ⟨a,b⟩
    have h : L (a,b)=a • u+b • v := by
      rw [← L.map_smul a (1,0),← L.map_smul b (0,1),← map_add]
      simp
    rw [h]
    change -sin t*(a*u.1+b*v.1)+cos t*(a*u.2+b*v.2)=0
    linear_combination a*e+b*f
  have angle (u : Plane) (nz : u ≠ 0) :
      ∃ t k, k ≠ 0 ∧ k*cos t=u.1 ∧ k*sin t=u.2 := by
    let z : ℂ := ⟨u.1,u.2⟩
    have ne : z ≠ 0 := fun h => nz (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    exact ⟨z.arg,‖z‖,norm_ne_zero_iff.mpr ne,Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩
  change u.1*v.2-v.1*u.2=0 at d
  by_cases hu : u=0
  · by_cases hv : v=0
    · exact ⟨0,extend _ (by simp [hu]) (by simp [hv])⟩
    obtain ⟨t,k,nk,e,f⟩ := angle v hv
    exact ⟨t,extend t (by simp [hu]) (by rw [← e,← f]; ring)⟩
  obtain ⟨t,k,nk,e,f⟩ := angle u hu
  refine ⟨t,extend t (by rw [← e,← f]; ring) ?_⟩
  apply (mul_eq_zero_iff_left nk).mp
  linear_combination d+v.2*e-v.1*f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oval_range (s h : ℝ) (hh : 0<h) (c : Fin 4) :
    range (oval s h hh c) =
      {z | (∀ i, 0 < chamberSigns c i*coordinates s h z.1 z.2 i) ∧ detH s h z.1 z.2=0} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    have mem : oval s h hh c t ∈ normalFiber s h c t := by rw [normalFiber_eq s h hh c]; rfl
    exact ⟨mem.1,normalEquations_det_zero _ _ _ _ hh.ne' (fun i => right_ne_zero_of_mul (mem.1 i).ne')
      (covector_ne t) (covector_mass t) mem.2⟩
  · rintro ⟨side,crit⟩
    have hl i := right_ne_zero_of_mul (side i).ne'
    have hr i := (radii_pos_of_chamber s h z hh.ne' hl i).ne'
    have d := (critical_iff s h z.1 z.2 hh.ne' hl hr).mpr crit
    obtain ⟨t,ann⟩ := has_annihilator _ d
    have mem : z ∈ normalFiber s h c t := ⟨side,
      (normalEquations_zero_iff s h (angleCovector t) z (covector_mass t) hl hr).mpr ann⟩
    rw [normalFiber_eq s h hh c] at mem
    exact ⟨t,Eq.symm mem⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem boundary_preconnected (s h : ℝ) (hh : 0<h) (c : Fin 4) :
    IsPreconnected {z : Plane | (∀ i, 0 < chamberSigns c i*coordinates s h z.1 z.2 i) ∧
      detH s h z.1 z.2=0} := by
  rw [← oval_range s h hh c]
  exact isPreconnected_range (oval_C1 s h hh c).continuous

end MaxwellCausticExtremum.Chart

end
end
