import Conjectures.ArxivProblems.MaxwellThree.Part028

section

noncomputable section
open Set Real
namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def H := sqrt 3/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem hH : 0 < H := by dsimp [H]; positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem hSq : H^2=3/4 := by dsimp [H]; rw [div_pow,sq_sqrt (by norm_num)]; norm_num

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radius_base (z : Plane) (i : Fin 3) :
    let l := coordinates (1/2) H z.1 z.2
    radii (1/2) H z.1 z.2 i=1-Cusps.pairSum l-l i := by
  let l := coordinates (1/2) H z.1 z.2
  have m : l 0+l 1+l 2=1 := by simpa only [Fin.sum_univ_three] using (bary_moments (1/2) H z hH.ne').1
  have ex : l 1+l 2/2=z.1 := by dsimp [l,coordinates]; ring
  have ey : H*l 2=z.2 := by dsimp [l,coordinates]; field_simp [hH.ne']
  have e := Cusps.equilateral_radii H hSq l m i
  dsimp only at e ⊢
  rw [ex,ey] at e
  simpa [radii_eq,dx,dy,l] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem base_fold (z : Plane) (hl : ∀ i, coordinates (1/2) H z.1 z.2 i ≠ 0)
    (crit : detH (1/2) H z.1 z.2=0) :
    let l := coordinates (1/2) H z.1 z.2
    Cusps.fold (Cusps.pairSum l) (Cusps.prod l)=0 := by
  let l := coordinates (1/2) H z.1 z.2
  let r := radii (1/2) H z.1 z.2
  have hr i := (radii_pos_of_chamber (1/2) H z hH.ne' hl i).ne'
  have eq := detH_eq (1/2) H z.1 z.2 hH.ne' hr
  dsimp only at eq
  rw [crit,hSq] at eq
  change 0=9*(3/4)*l 0*l 1*l 2*(∑ i,l i*r i)/(r 0*r 1*r 2)-2 at eq
  have den : r 0*r 1*r 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hr _) (hr _)) (hr _)
  have val := (div_eq_iff den).mp (show 9*(3/4)*l 0*l 1*l 2*(∑ i,l i*r i)/(r 0*r 1*r 2)=2 by linarith only [eq])
  have m : l 0+l 1+l 2=1 := by simpa only [Fin.sum_univ_three] using (bary_moments (1/2) H z hH.ne').1
  have num := Cusps.determinant_numerator l m
  dsimp only
  change Cusps.fold (Cusps.pairSum l) (Cusps.prod l)=0
  rw [← num]
  have r' (i : Fin 3) : 1-Cusps.pairSum l-l i=r i := (radius_base z i).symm
  simp only [r',Cusps.prod]
  linear_combination 4*val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem base_candidate (c : Fin 4) (z : Plane)
    (hz : z ∈ Cusp.source (1/2) H (chamberSigns c)) :
    Cusps.candidates (coordinates (1/2) H z.1 z.2) := by
  obtain ⟨⟨p,n⟩,hp,e⟩ := hz
  change p=z at e; subst p
  have hl i := right_ne_zero_of_mul (hp.1 i).ne'
  have J : detH (1/2) H z.1 z.2=0 := Cusp.det_zero _ _ (z,n) hH.ne' hl hp.2
  let γ := oval (1/2) H hH c
  obtain ⟨t,et⟩ : z ∈ range γ := (Set.ext_iff.mp (oval_range (1/2) H hH c) z).mpr ⟨hp.1,J⟩
  let f (u : ℝ) := coordinates (1/2) H (γ u).1 (γ u).2
  let v := deriv γ t
  let b := coordVelocity (1/2) H v.1 v.2
  have dg : HasDerivAt γ v t := ((oval_C1 _ _ hH c).differentiable (by simp) t).hasDerivAt
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dg
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dg
  have dL (i : Fin 3) : HasDerivAt (fun u => f u i) (b i) t := by
    fin_cases i
    · convert! ((dx.const_sub 1).add ((dy.const_mul (1/2-1:ℝ)).div_const H)) using 1
    · convert! dx.sub ((dy.const_mul (1/2:ℝ)).div_const H) using 1
    · exact dy.div_const H
  have reg : ∃ i, b i ≠ 0 := by
    by_contra! zero
    have bv := (bary_moments (1/2) H (γ t) hH.ne').2.2.2 v.1 v.2
    obtain ⟨_,u,w⟩ := bv
    change (∑ i,b i*_)=v.1 at u
    change (∑ i,b i*_)=v.2 at w
    simp only [zero,zero_mul,Finset.sum_const_zero] at u w
    exact oval_velocity_ne _ _ hH c t (Prod.ext u.symm w.symm)
  have boundary (u : ℝ) : (∀ i, 0 < chamberSigns c i*f u i) ∧ detH (1/2) H (γ u).1 (γ u).2=0 :=
    (Set.ext_iff.mp (oval_range _ _ hH c) (γ u)).mp ⟨u,rfl⟩
  have src : γ t ∈ Cusp.source (1/2) H (chamberSigns c) := et ▸ ⟨(z,n),hp,rfl⟩
  have stationary := (image_deriv _ _ hH c t).congr_deriv ((velocity_zero_iff _ _ hH c t).mpr src)
  have ch (u : ℝ) (i : Fin 3) : Cusps.logCharge (f u) i=logCharge (1/2) H (γ u).1 (γ u).2 i := by
    simp only [Cusps.logCharge,logCharge,radius_base,f]
  rw [← et]
  apply Cusps.candidate_of_stationary dL reg (fun u => by simpa only [Fin.sum_univ_three] using
    (bary_moments (1/2) H (γ u) hH.ne').1)
    (fun i => right_ne_zero_of_mul ((boundary t).1 i).ne')
    (fun i => (radius_base (γ t) i).symm.trans_ne ((radii_pos_of_chamber _ _ _ hH.ne'
      (fun i => right_ne_zero_of_mul ((boundary t).1 i).ne') i).ne'))
    (fun u => base_fold _ (fun i => right_ne_zero_of_mul ((boundary u).1 i).ne') (boundary u).2)
  intro i; simp only [ch]
  fin_cases i
  · change HasDerivAt (fun u => logCharge (1/2) H (γ u).1 (γ u).2 0-logCharge (1/2) H (γ u).1 (γ u).2 0) 0 t
    simpa only [sub_self] using hasDerivAt_const t (0:ℝ)
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t stationary
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t stationary

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem base_source_bound (c : Fin 4) : (Cusp.source (1/2) H (chamberSigns c)).encard ≤ 3 := by
  let S := Cusp.source (1/2) H (chamberSigns c)
  let L (z : Plane) := coordinates (1/2) H z.1 z.2
  have inj : Function.Injective L := by
    intro z w e
    have a := congrFun e 1
    have b := congrFun e 2
    dsimp [L,coordinates] at a b
    field_simp [hH.ne'] at a b
    apply Prod.ext
    · apply mul_right_cancel₀ (b := H) hH.ne'
      linarith only [a,b]
    · linarith only [b]
  change S.encard ≤ 3
  rw [← inj.encard_image S]
  have cond (z : Plane) (hz : z ∈ S) : Cusps.candidates (L z) ∧ ∀ i, 0 < chamberSigns c i*L z i := by
    refine ⟨base_candidate c z hz,?_⟩
    obtain ⟨w,hw,rfl⟩ := hz
    exact hw.1
  fin_cases c
  · apply le_trans (Set.encard_le_encard ?_) Cusps.interior_cusp_bound
    rintro _ ⟨z,hz,rfl⟩
    have h := cond z hz
    refine ⟨h.1,?_⟩; intro i; have := h.2 i
    fin_cases i <;> simpa [chamberSigns] using this
  · apply le_trans (Set.encard_le_encard ?_) (Cusps.edge_cusp_bound 0)
    rintro _ ⟨z,hz,rfl⟩
    have h := cond z hz
    obtain ⟨hc,hs⟩ := h
    have p := hs 0; have q := hs 1; have r := hs 2
    norm_num [chamberSigns] at p q r
    exact ⟨hc,by assumption,by assumption,by assumption⟩
  · apply le_trans (Set.encard_le_encard ?_) (Cusps.edge_cusp_bound 1)
    rintro _ ⟨z,hz,rfl⟩
    have h := cond z hz
    obtain ⟨hc,hs⟩ := h
    have p := hs 0; have q := hs 1; have r := hs 2
    norm_num [chamberSigns] at p q r
    exact ⟨hc,by assumption,by assumption,by assumption⟩
  · apply le_trans (Set.encard_le_encard ?_) (Cusps.edge_cusp_bound 2)
    rintro _ ⟨z,hz,rfl⟩
    have h := cond z hz
    obtain ⟨hc,hs⟩ := h
    have p := hs 0; have q := hs 1; have r := hs 2
    norm_num [chamberSigns] at p q r
    exact ⟨hc,by assumption,by assumption,by assumption⟩

end MaxwellCausticExtremum.Chart

namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cusp_bound (s h : ℝ) (hh : 0<h) (c : Fin 4) :
    (Cusp.source s h (chamberSigns c)).encard ≤ 3 := by
  let S (a : ℝ) := (1-a)/2+a*s
  let T (a : ℝ) := (1-a)*H+a*h
  have hn (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : T a ≠ 0 := by
    by_cases e : a=0
    · subst a; simpa [T] using hH.ne'
    · have p := mul_pos (lt_of_le_of_ne ha.1 (Ne.symm e)) hh
      have q := mul_nonneg (sub_nonneg.mpr ha.2) hH.le
      dsimp [T]; linarith only [p,q]
  have sign (i : Fin 3) : chamberSigns c i ≠ 0 := by fin_cases c <;> fin_cases i <;> norm_num [chamberSigns]
  have tr := Cusp.cusp_path_count S T (chamberSigns c) (by dsimp [S]; fun_prop)
    (by dsimp [T]; fun_prop) hn sign
  simp only [S,T,sub_zero,sub_self,one_mul,zero_mul,zero_div,zero_add,add_zero] at tr
  rw [Cusp.fiber_pair_count _ _ hH.ne',Cusp.fiber_pair_count _ _ hh.ne'] at tr
  have hb := base_source_bound c
  by_contra! bad
  have ge : (4:ℕ∞) ≤ (Cusp.source s h (chamberSigns c)).encard := (ENat.natCast_add_one_le_iff (m := 3)).mpr bad
  have b1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ (2:ℕ∞) by norm_num)
  have b2 := mul_le_mul_of_nonneg_right ge (show 0 ≤ (2:ℕ∞) by norm_num)
  rw [tr] at b1
  norm_num at b1 b2
  exact (show ¬(8:ℕ∞)≤6 by decide) (b2.trans b1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem boundary_injective (s h : ℝ) (hh : 0<h) (c : Fin 4) :
    InjOn (chargeMap s h) {z : Plane | (∀ i, 0 < chamberSigns c i*coordinates s h z.1 z.2 i) ∧
      detH s h z.1 z.2=0} := by
  let γ := oval s h hh c
  let F := chargeMap s h ∘ γ
  let V := imageVelocity s h hh c
  have period := oval_periodic s h hh c
  have count (a : ℝ) : {t ∈ Ioo a (a+π) | V t=0}.encard ≤ 3 := by
    let S := {t ∈ Ioo a (a+π) | V t=0}
    have sub : S ⊆ Ico a (a+π) := fun t ht => ⟨ht.1.1.le,ht.1.2⟩
    have inj : InjOn γ S := (oval_injective_period s h hh c a).mono sub
    change S.encard ≤ 3
    rw [← inj.encard_image]
    apply le_trans (Set.encard_le_encard ?_) (cusp_bound s h hh c)
    rintro _ ⟨t,ht,rfl⟩
    exact (velocity_zero_iff s h hh c t).mp ht.2
  have direction (t : ℝ) : ∃ k : ℝ, V t=(k*cos t,k*sin t) := by
    have root : γ t ∈ normalFiber s h c t := by rw [normalFiber_eq s h hh c]; rfl
    have hl i := right_ne_zero_of_mul (root.1 i).ne'
    have mass : ∑ i, angleCovector t i=0 := by simp [angleCovector,Fin.sum_univ_three]; ring
    have e := (normalEquations_zero_iff s h (angleCovector t) (γ t) mass hl
      (fun i => (radii_pos_of_chamber s h _ hh.ne' hl i).ne')).mp root.2 (deriv γ t)
    change -sin t*(V t).1+cos t*(V t).2=0 at e
    refine ⟨(V t).1*cos t+(V t).2*sin t,Prod.ext ?_ ?_⟩ <;> dsimp only
    · linear_combination -(V t).1*sin_sq_add_cos_sq t-sin t*e
    · linear_combination -(V t).2*sin_sq_add_cos_sq t+cos t*e
  have inj := Arc.injective_in_angle_parameter F V (fun t => congrArg (chargeMap s h) (period t))
    (image_deriv s h hh c) count direction 0
  rw [← oval_range s h hh c]
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ he
  obtain ⟨a,ha,ea⟩ := period.exists_mem_Ico pi_pos t 0
  obtain ⟨b,hb,eb⟩ := period.exists_mem_Ico pi_pos u 0
  rw [ea,eb] at he ⊢
  exact congrArg γ (inj ha hb he)

end MaxwellCausticExtremum.Chart

end
end
