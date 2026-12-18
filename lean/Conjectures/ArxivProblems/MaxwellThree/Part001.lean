import Conjectures.ArxivProblems.MaxwellThree.Part000

section

namespace MaxwellIndexCount

open MaxwellThreeData InnerProductSpace Filter Set
open scoped BigOperators Gradient RealInnerProductSpace Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev E := EuclideanSpace ℝ (Fin 3)

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem neutral_dipole_ne_zero (a : Fin 3 → E) (q : Fin 3 → ℝ)
    (ha : AffineIndependent ℝ a) (hq : q 0 ≠ 0) (hQ : ∑ i, q i = 0) :
    ∑ i, q i • a i ≠ 0 := by
  intro h
  apply hq
  apply (affineIndependent_iff_of_fintype ℝ a).1 ha q hQ
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hQ (0 : E)]
  simpa [Finset.weightedVSubOfPoint_apply] using h

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dipole_norm_sq (p e : E) (he : ‖e‖ = 1) :
    ‖p - (3 * ⟪e, p⟫_ℝ) • e‖ ^ 2 = ‖p‖ ^ 2 + 3 * ⟪e, p⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, real_inner_comm p e]
  ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilibria_discrete (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    IsDiscrete (equilibria q a) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let V := potential q a
  let H := fderiv ℝ (fderiv ℝ V) x
  have hker : H.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    obtain ⟨w, hw⟩ := hnd x hx v h
    apply hw
    simpa [iteratedFDeriv_two_apply, H, V] using congrArg (fun l : E →L[ℝ] ℝ => l w) hv
  have hdim := (toDual ℝ E).toLinearEquiv.finrank_eq
  let L := ContinuousLinearEquiv.ofBijective H hker
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker)
  have hs : ContDiffAt ℝ 2 V x := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const
      (fun h => hx.1 ⟨i, h.symm⟩)) (dist_ne_zero.mpr fun h => hx.1 ⟨i, h.symm⟩)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ V) x := hs.fderiv_right (by norm_num)
  have hl : HasStrictFDerivAt (fderiv ℝ V) (L : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    by simpa only [L, ContinuousLinearEquiv.coe_ofBijective, H] using
      hd.hasStrictFDerivAt_fderiv (by norm_num)
  let U := hl.toOpenPartialHomeomorph (fderiv ℝ V)
  have hxU : x ∈ U.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨U.source, U.open_source, Set.ext fun y => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyU, hy⟩ => U.injOn hyU hxU ?_, fun h => h ▸ ⟨hxU, hx⟩⟩
  change fderiv ℝ V y = fderiv ℝ V x
  exact (toDual ℝ E).symm.injective (hy.2.trans hx.2.symm)

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem norm_sub_derivative {a x : V} (hne : x ≠ a) :
    HasFDerivAt (fun y : V => ‖y - a‖) (‖x - a‖⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs : HasFDerivAt (fun y : V => ‖y - a‖ ^ 2)
      (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq

  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [hn]
    norm_num

end

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem coulomb_hasGradient (q : ℝ) {a x : E} (hne : x ≠ a) :
    HasGradientAt (fun y : E => q / dist y a)
      ((-q / ‖x - a‖ ^ 3) • (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := norm_sub_derivative hne
  have hderiv := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hderiv using 1
  ext v
  simp [toDual_apply_apply, div_eq_mul_inv, smul_smul]
  field_simp [hn]
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem potential_gradient (q : Fin 3 → ℝ) (a : Fin 3 → E) (x : E)
    (hx : x ∉ Set.range a) :
    HasGradientAt (potential q a) (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  unfold potential
  rw [map_sum]
  exact HasFDerivAt.fun_sum fun i _ =>
    (coulomb_hasGradient (q i) (fun h => hx ⟨i, h.symm⟩)).hasFDerivAt

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mem_equilibria_iff (q : Fin 3 → ℝ) (a : Fin 3 → E) (x : E) :
    x ∈ equilibria q a ↔ x ∉ Set.range a ∧
      (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) = 0 := by
  change (_ ∧ _) ↔ _
  exact and_congr_right fun hx => by rw [(potential_gradient q a x hx).gradient]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem continuous_sum_at {W : Type*} [NormedAddCommGroup W] {X : Type*} [TopologicalSpace X] {x : X}
    {s : Finset (Fin 3)} {f : Fin 3 → X → W} (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := tendsto_finsetSum _ h

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem eventually_not_equilibrium_at_site (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : Function.Injective a) (i : Fin 3) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (a i), x ∉ equilibria q a := by
  let f (j : Fin 3) (x : E) := (-q j / ‖x - a j‖ ^ 3) • (x - a j)
  let rest (x : E) := ∑ j ∈ Finset.univ.erase i, f j x
  have hc : ContinuousAt rest (a i) := by
    apply continuous_sum_at
    intro j hj
    have hr : ‖a i - a j‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm))
    dsimp [f]
    fun_prop (disch := exact pow_ne_zero _ hr)
  have hc' : ContinuousAt (fun x => ‖rest x‖ * ‖x - a i‖ ^ 2) (a i) :=
    hc.norm.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hne : ‖rest (a i)‖ * ‖a i - a i‖ ^ 2 ≠ |q i| := by simpa using (abs_pos.mpr hq).ne
  filter_upwards [hc'.eventually_ne hne] with x hx
  intro he
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp he
  have hn : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hsrc ⟨i,h.symm⟩)
  have heq : rest x = -f i x := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => f j x) (Finset.mem_univ i)).trans hzero)
  apply hx
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  field_simp

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilibria_closed (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : Function.Injective a)
    (hq : ∀ i, q i ≠ 0) : IsClosed (equilibria q a) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hx' : x ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hx'
    exact eventually_not_equilibrium_at_site q a ha i (hq i)
  have hc : ContinuousAt (fun x => ∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) x := by
    apply continuous_sum_at
    intro i _
    have hn : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun h => hx' ⟨i, h.symm⟩)
    fun_prop (disch := exact pow_ne_zero _ hn)
  have hne : (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) ≠ 0 :=
    fun h => hx ((mem_equilibria_iff q a x).mpr ⟨hx', h⟩)
  exact (hc.eventually_ne hne).mono fun y hy he => hy ((mem_equilibria_iff q a y).mp he).2

section FarFieldExpansion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def correction (b e : V) (t : ℝ) : ℝ :=
  let r := ‖e - t • b‖
  (2 * ⟪e, b⟫_ℝ - t * ‖b‖ ^ 2) * (r^2 + r + 1) / ((r+1) * r^3)

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem radial_identity (b e : V) (t : ℝ) (he : ‖e‖ = 1) (hn : e - t • b ≠ 0) :
    1 / ‖e - t • b‖ ^ 3 = 1 + t * correction b e t := by
  let r := ‖e - t • b‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  have hsq : r^2 = 1 - 2*t*⟪e,b⟫_ℝ + t^2*‖b‖^2 := by
    dsimp [r]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, real_inner_comm b e]
    ring
  change 1 / r^3 = 1 + t * ((2 * ⟪e,b⟫_ℝ - t * ‖b‖^2) * (r^2+r+1) / ((r+1)*r^3))
  field_simp [hr.ne', show r+1 ≠ 0 by positivity]
  linear_combination -(r^2+r+1) * hsq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def farField (q : Fin 3 → ℝ) (a : Fin 3 → V) (t : ℝ) (e : V) :=
  ∑ i, (-q i / ‖e - t • a i‖ ^ 3) • (e - t • a i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def dipoleField (q : Fin 3 → ℝ) (a : Fin 3 → V) (t : ℝ) (e : V) :=
  ∑ i, ((q i / ‖e - t • a i‖^3) • a i - (q i * correction (a i) e t) • e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem neutral_farField (q : Fin 3 → ℝ) (a : Fin 3 → V) (hQ : ∑ i, q i = 0)
    (t : ℝ) (e : V) (he : ‖e‖ = 1) (hn : ∀ i, e - t • a i ≠ 0) :
    farField q a t e = t • dipoleField q a t e := by
  have h (i : Fin 3) : (-q i / ‖e-t • a i‖^3) • (e-t • a i) =
      t • ((q i / ‖e-t • a i‖^3) • a i - (q i * correction (a i) e t) • e) -
      q i • e := by
    have hi := radial_identity (a i) e t he (hn i)
    simp only [one_div] at hi
    simp only [smul_sub, smul_smul, div_eq_mul_inv, hi]
    module
  simp only [farField, h, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, hQ, zero_smul, sub_zero, dipoleField]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem dipoleField_zero (q : Fin 3 → ℝ) (a : Fin 3 → V) (e : V) (he : ‖e‖ = 1) :
    dipoleField q a 0 e =
    (∑ i, q i • a i) - (3 * ⟪e, ∑ i, q i • a i⟫_ℝ) • e := by
  simp only [dipoleField, correction, zero_smul, sub_zero, he, one_pow, div_one,
    zero_mul, inner_sum, real_inner_smul_right, Finset.sum_sub_distrib,
    ← Finset.sum_smul, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end FarFieldExpansion

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem farField_nonzero (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    (hq : q 0 ≠ 0) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e : E, ‖e‖ = 1 → t ≠ 0 →
      farField q a t e ≠ 0 := by
  have hc := isCompact_sphere (0 : E) (1 : ℝ)
  suffices h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e ∈ Metric.sphere (0 : E) 1,
      ‖e‖ = 1 → t ≠ 0 → farField q a t e ≠ 0 by
    filter_upwards [h] with t ht e he
    exact ht e (by simpa using he) he
  apply hc.eventually_forall_of_forall_eventually
  intro e he
  have hu : ‖e‖ = 1 := by simpa using he
  have he0 : e ≠ 0 := by intro h; simp [h] at hu
  by_cases hQ : ∑ i, q i = 0
  · have hc' : ContinuousAt (fun z : ℝ × E => dipoleField q a z.1 z.2) (0, e) := by
      apply continuous_sum_at
      intro i _
      dsimp [correction]
      fun_prop (disch := simp [hu])
    have hne : dipoleField q a 0 e ≠ 0 := by
      rw [dipoleField_zero q a e hu]
      intro hz
      have hh := dipole_norm_sq (∑ i, q i • a i) e hu
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hh
      have hp := norm_pos_iff.mpr (neutral_dipole_ne_zero a q ha hq hQ)
      nlinarith [sq_pos_of_pos hp, sq_nonneg ⟪e, ∑ i, q i • a i⟫_ℝ]
    have hdir (i : Fin 3) : ∀ᶠ z : ℝ × E in 𝓝 (0,e), z.2 - z.1 • a i ≠ 0 := by
      apply ContinuousAt.eventually_ne (g := fun z : ℝ × E => z.2 - z.1 • a i) (by fun_prop)
      simpa using he0
    
    filter_upwards [hc'.eventually_ne hne, Filter.eventually_all.mpr hdir] with z hz hs hunit ht
    rw [neutral_farField q a hQ z.1 z.2 hunit hs]
    exact smul_ne_zero ht hz
  · have hc' : ContinuousAt (fun z : ℝ × E => farField q a z.1 z.2) (0, e) := by
      apply continuous_sum_at
      intro i _
      fun_prop (disch := simp [hu])
    have hne : farField q a 0 e ≠ 0 := by
      simpa [farField, hu, ← Finset.sum_smul] using smul_ne_zero (neg_ne_zero.mpr hQ) he0
    exact (hc'.eventually_ne hne).mono fun _ h _ _ => h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem rescale_force {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (q : Fin 3 → ℝ) (a : Fin 3 → V) (x : V)
    (t : ℝ) (ht : 0 < t) :
    farField q a t (t • x) =
      (1 / t^2) • ∑ i, (-q i / ‖x - a i‖^3) • (x - a i) := by
  rw [farField, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, smul_smul, mul_pow]
  congr 1
  by_cases hn : ‖x-a i‖ = 0
  · simp [hn]
  · field_simp

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equilibria_finite (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    (equilibria q a).Finite := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (farField_nonzero q a ha (hq 0))
  have hb : Bornology.IsBounded (equilibria q a) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨δ⁻¹, fun x hx => ?_⟩
    by_contra! hr
    have hr' : 0 < ‖x‖ := lt_trans (inv_pos.mpr hδ) hr
    let t := ‖x‖⁻¹
    have ht : 0 < t := inv_pos.mpr hr'
    have hsmall : t < δ := (inv_lt_comm₀ hr' hδ).mpr hr
    have htb : t ∈ Metric.ball (0:ℝ) δ := by simpa [Real.dist_eq, abs_of_pos ht] using hsmall
    have hunit : ‖t • x‖ = 1 := by simp [norm_smul, t, hr'.ne']
    have hne := hball htb (t • x) hunit ht.ne'
    apply hne
    rw [rescale_force q a x t ht, ((mem_equilibria_iff q a x).mp hx).2, smul_zero]
  exact ((Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨equilibria_closed q a ha.injective hq, hb⟩)).finite (equilibria_discrete q a hnd)

open scoped unitInterval

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def angleLift (γ : C(unitInterval, Circle)) : C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ (γ 0).val.arg (Circle.exp_arg _).symm

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def angleChange (γ : C(unitInterval, Circle)) : ℝ :=
  angleLift γ 1 - angleLift γ 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lift_lifts (γ : C(unitInterval, Circle)) :
    Circle.exp ∘ angleLift γ = γ :=
  Circle.isCoveringMap_exp.liftPath_lifts ..

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_of_lift (γ : C(unitInterval, Circle)) (θ : C(unitInterval, ℝ))
    (h : ∀ t, Circle.exp (θ t) = γ t) : angleChange γ = θ 1 - θ 0 := by
  let a := (γ 0).val.arg
  let F : C(unitInterval, ℝ) := ⟨fun t => θ t - θ 0 + a, by fun_prop⟩
  have hF : F = angleLift γ := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => ?_, by simp [F, a]⟩
    change Circle.exp (θ t - θ 0 + a) = γ t
    rw [Circle.exp_add, Circle.exp_sub, h, h, Circle.exp_arg]
    simp
  change angleLift γ 1 - angleLift γ 0 = _
  rw [← hF]
  dsimp [F]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def along (F : C(unitInterval × unitInterval, Circle))
    (p : unitInterval → unitInterval × unitInterval) (hp : Continuous p) :=
  F.comp (⟨p,hp⟩ : C(unitInterval, unitInterval × unitInterval))

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem square_angleChange (F : C(unitInterval × unitInterval, Circle)) :
    angleChange (along F (fun t => (t,0)) (by fun_prop)) -
    angleChange (along F (fun t => (t,1)) (by fun_prop)) +
    (angleChange (along F (fun t => (1,t)) (by fun_prop)) -
     angleChange (along F (fun t => (0,t)) (by fun_prop))) = 0 := by
  let γ := along F (fun t => (0,t)) (by fun_prop)
  have h₀ : ∀ t, F (0,t) = Circle.exp (angleLift γ t) := fun t =>
    (congrFun (lift_lifts γ) t).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F (angleLift γ) h₀
  have hΘ : ∀ z, Circle.exp (Θ z) = F z := fun z =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F (angleLift γ) h₀) z
  have hedge (p : unitInterval → unitInterval × unitInterval) (hp : Continuous p) :
      angleChange (along F p hp) = Θ (p 1) - Θ (p 0) :=
    angleChange_of_lift _ (Θ.comp ⟨p,hp⟩) fun t => hΘ (p t)
  simp only [hedge]
  ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_homotopy (F : C(unitInterval × unitInterval, Circle))
    (h : ∀ t, F (t,0) = F (t,1)) :
    angleChange (along F (fun t => (1,t)) (by fun_prop)) =
    angleChange (along F (fun t => (0,t)) (by fun_prop)) := by
  have he : along F (fun t => (t,0)) (by fun_prop) =
      along F (fun t => (t,1)) (by fun_prop) := ContinuousMap.ext h
  have hh := square_angleChange F
  rw [he, sub_self, zero_add, sub_eq_zero] at hh
  exact hh

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_mul (γ η : C(unitInterval, Circle)) :
    angleChange (γ * η) = angleChange γ + angleChange η := by
  rw [angleChange_of_lift _ (angleLift γ + angleLift η)]
  · simp [angleChange]
    ring
  · intro t
    change Circle.exp (angleLift γ t + angleLift η t) = γ t * η t
    rw [Circle.exp_add]
    exact congrArg₂ (· * ·) (congrFun (lift_lifts γ) t) (congrFun (lift_lifts η) t)

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_model (k : ℤ) (a : ℝ) :
    angleChange (⟨fun t => Circle.exp (a + k * (2 * Real.pi) * (t : ℝ)), by fun_prop⟩ :
      C(unitInterval, Circle)) = k * (2 * Real.pi) := by
  rw [angleChange_of_lift _ (⟨fun t => a + k * (2 * Real.pi) * (t : ℝ), by fun_prop⟩ :
    C(unitInterval, ℝ)) (fun _ => rfl)]
  simp

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem encard_bound_of_signed_sum {X : Type*} (Z : Finset X) (extr : Set X)
    (pos : X → Prop) [DecidablePred pos] (hpos : ∀ x ∈ Z, pos x → x ∈ extr)
    (hindex : (-2 : ℤ) ≤ ∑ x ∈ Z, (if pos x then (1 : ℤ) else -1)) :
    (Z.card : ℕ∞) ≤ 2 * extr.encard + 2 := by
  classical
  let A := Z.filter pos
  let B := Z.filter (fun x => ¬ pos x)
  have hsplit : A.card + B.card = Z.card := Finset.card_filter_add_card_filter_not ..
  have hsum : (∑ x ∈ Z, (if pos x then (1 : ℤ) else -1)) = A.card - (B.card : ℤ) := by
    rw [Finset.sum_ite]
    simp [A, B, sub_eq_add_neg]
  have hb : Z.card ≤ 2 * A.card + 2 := by omega
  have hA : (A.card : ℕ∞) ≤ extr.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    apply Set.encard_le_encard
    intro x hx
    obtain ⟨hx',hp⟩ := Finset.mem_filter.mp hx
    exact hpos x hx' hp
  calc
    (Z.card : ℕ∞) ≤ ((2 * A.card + 2 : ℕ) : ℕ∞) := by exact_mod_cast hb
    _ = 2 * (A.card : ℕ∞) + 2 := by norm_cast
    _ ≤ 2 * extr.encard + 2 := by gcongr

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def hessTerm (q : ℝ) (d : V) : V →L[ℝ] V :=
  (-q / ‖d‖^3) • ContinuousLinearMap.id ℝ V +
  ((3*q / ‖d‖^5) • innerSL ℝ d).smulRight d

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem force_derivative (q : ℝ) {a x : V} (hne : x ≠ a) :
    HasFDerivAt (fun y : V => (-q / ‖y-a‖^3) • (y-a)) (hessTerm q (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := (norm_sub_derivative hne).pow 3
  have hs := ((hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt x hd).const_mul (-q)
  have hcoef : HasFDerivAt (fun y : V => -q / ‖y-a‖^3)
      ((3*q / ‖x-a‖^5) • innerSL ℝ (x-a)) x := by
    convert! hs using 1
    ext v
    simp [smul_smul, smul_eq_mul]
    field_simp [hn]
    ring_nf
    simp
  exact hcoef.smul ((hasFDerivAt_id x).sub_const a)

end

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem potential_hessian (q : Fin 3 → ℝ) (a : Fin 3 → E) {x : E} (hx : x ∉ Set.range a)
    (v w : E) : iteratedFDeriv ℝ 2 (potential q a) x ![v,w] =
      ∑ i, ((-q i / ‖x-a i‖^3) * ⟪v,w⟫_ℝ +
        (3*q i / ‖x-a i‖^5) * ⟪x-a i,v⟫_ℝ * ⟪x-a i,w⟫_ℝ) := by
  let F (y : E) := ∑ i, (-q i / ‖y-a i‖^3) • (y-a i)
  have hd : HasFDerivAt F (∑ i, hessTerm (q i) (x-a i)) x :=
    HasFDerivAt.fun_sum fun i _ => force_derivative (q i) (fun h => hx ⟨i,h.symm⟩)
  let D := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hloc : fderiv ℝ (potential q a) =ᶠ[𝓝 x] D ∘ F := by
    filter_upwards [(Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (potential_gradient q a y hy).hasFDerivAt.fderiv
  have hb := (D.hasFDerivAt.comp x hd).congr_of_eventuallyEq hloc
  rw [iteratedFDeriv_two_apply, hb.fderiv]
  simp [D, hessTerm, toDual_apply_apply, inner_sub_left, mul_assoc]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planar_hessian_nondegenerate (q : Fin 3 → ℝ) (a : Fin 3 → E) {x : E}
    (hx : x ∉ Set.range a) (hP : x ∈ affineSpan ℝ (Set.range a))
    (hnd : HasNondegenerateHessianAt (potential q a) x)
    (v : E) (hv : v ∈ (affineSpan ℝ (Set.range a)).direction) (hne : v ≠ 0) :
    ∃ w ∈ (affineSpan ℝ (Set.range a)).direction,
      iteratedFDeriv ℝ 2 (potential q a) x ![v,w] ≠ 0 := by
  let P := affineSpan ℝ (Set.range a)
  obtain ⟨u, hu⟩ := hnd v hne
  obtain ⟨w, hw, n, hn, rfl⟩ := P.direction.exists_add_mem_mem_orthogonal u
  refine ⟨w, hw, fun h => hu ?_⟩
  have hn1 : ⟪v,n⟫_ℝ = 0 := hn v hv
  have hn2 (i : Fin 3) : ⟪x-a i,n⟫_ℝ = 0 := hn _ (P.vsub_mem_direction hP
    (subset_affineSpan ℝ _ (Set.mem_range_self i)))
  simpa only [potential_hessian q a hx, inner_add_right, hn1, hn2, add_zero] using h

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem localMinOn_of_hessian_lower_bound {f : E → ℝ} {x : E} {P : AffineSubspace ℝ E}
    (hx : x ∈ P) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hz : fderiv ℝ f x = 0)
    {H : E →L[ℝ] (E →L[ℝ] ℝ)} (hh : HasFDerivAt (fderiv ℝ f) H x)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ v ∈ P.direction, c * ‖v‖^2 ≤ H v v) :
    IsLocalMinOn f P x := by
  have hr : ∀ᶠ y in 𝓝 x, y ∈ P → 0 ≤ fderiv ℝ f y (y-x) := by
    filter_upwards [hh.isLittleO.bound hc] with y h hy
    simp only [hz, sub_zero] at h
    let d := y-x
    have hq := hpos d (P.vsub_mem_direction hy hx)
    have hle := (fderiv ℝ f y - H d).le_opNorm d
    have habs := (abs_le.mp (show |(fderiv ℝ f y - H d) d| ≤ _ from hle)).1
    change -_ ≤ fderiv ℝ f y d - H d d at habs
    have hmul := mul_le_mul_of_nonneg_right h (norm_nonneg d)
    change 0 ≤ fderiv ℝ f y d
    change ‖fderiv ℝ f y - H d‖ * ‖d‖ ≤ c * ‖d‖ * ‖d‖ at hmul
    nlinarith
  obtain ⟨r,hr0,hball⟩ := Metric.mem_nhds_iff.mp (hd.and hr)
  apply Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr0))
  rintro y ⟨hyP,hy⟩
  let L := AffineMap.lineMap (k := ℝ) x y
  have hL (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ Metric.ball x r :=
    (convex_ball x r).lineMap_mem (Metric.mem_ball_self hr0) hy ht
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f ∘ L) (fderiv ℝ f (L t) (y-x)) t :=
    (hball (hL t ht)).1.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (f ∘ L)
    (fun t => fderiv ℝ f (L t) (y-x)) zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hp := (hball (hL t (Ioo_subset_Icc_self ht))).2 (AffineMap.lineMap_mem t hx hyP)
  have hdiff : L t - x = t • (y-x) := by simp [L, AffineMap.lineMap_apply_module']
  rw [hdiff, map_smul, smul_eq_mul] at hp
  have hs := nonneg_of_mul_nonneg_right hp ht.1
  rw [h] at hs
  simpa [L, Function.comp_def, sub_nonneg] using hs

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem positive_coercive (K : Submodule ℝ E) (H : E →L[ℝ] (E →L[ℝ] ℝ))
    (hp : ∀ v ∈ K, v ≠ 0 → 0 < H v v) :
    ∃ c > (0 : ℝ), ∀ v ∈ K, c * ‖v‖^2 ≤ H v v := by
  let S := Metric.sphere (0:E) 1 ∩ (K : Set E)
  have hK : IsCompact S := (isCompact_sphere (0:E) 1).inter_right K.closed_of_finiteDimensional
  have hcont : Continuous (fun v : E => H v v) := by fun_prop
  obtain ⟨c,hc,hlow⟩ := hK.exists_forall_le' hcont.continuousOn
    (a := 0) (fun v hv => hp v hv.2 (fun h => by
      have hn : ‖v‖ = 1 := by simpa using hv.1
      simp [h] at hn))
  refine ⟨c,hc,fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ S := ⟨by simpa [u] using norm_smul_inv_norm (𝕜 := ℝ) hv0, K.smul_mem _ hv⟩
  have heq : ‖v‖ • u = v := by simp [u, smul_smul, norm_ne_zero_iff.mpr hv0]
  calc
    c * ‖v‖^2 ≤ H u u * ‖v‖^2 := by gcongr; exact hlow u hu
    _ = H (‖v‖ • u) (‖v‖ • u) := by simp [smul_eq_mul]; ring
    _ = H v v := by rw [heq]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planar_min_of_positive_hessian (q : Fin 3 → ℝ) (a : Fin 3 → E) {x : E}
    (hx : x ∈ equilibria q a) (hP : x ∈ affineSpan ℝ (Set.range a))
    (hp : ∀ v ∈ (affineSpan ℝ (Set.range a)).direction, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (potential q a) x ![v,v]) :
    IsLocalMinOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x := by
  let H := fderiv ℝ (fderiv ℝ (potential q a)) x
  obtain ⟨c,hc,hpos⟩ := positive_coercive (affineSpan ℝ (Set.range a)).direction H
    (by simpa [H, iteratedFDeriv_two_apply] using hp)
  have hs : ContDiffAt ℝ 2 (potential q a) x := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const
      (fun h => hx.1 ⟨i, h.symm⟩)) (dist_ne_zero.mpr fun h => hx.1 ⟨i,h.symm⟩)
  apply localMinOn_of_hessian_lower_bound hP _ _ _ hc hpos
  · filter_upwards [(Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx.1] with y hy
    exact (potential_gradient q a y hy).differentiableAt
  · exact (toDual ℝ E).symm.injective (by simpa [gradient] using hx.2)
  · exact (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def direction {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    C(X, Circle) where
  toFun x := ⟨f x / (‖f x‖ : ℂ), mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr (h x)])⟩
  continuous_toFun := Continuous.subtype_mk (f.continuous.div (by fun_prop)
    (fun x => by simpa using norm_ne_zero_iff.mpr (h x))) _

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_perturbation (f g : C(unitInterval, ℂ)) (hf : f 0 = f 1) (hg : g 0 = g 1)
    (h : ∀ t, ‖g t - f t‖ < ‖f t‖) (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    angleChange (direction g hg0) = angleChange (direction f hf0) := by
  let L : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun z => f z.2 + (z.1 : ℝ) • (g z.2 - f z.2), by fun_prop⟩
  have hL (z : unitInterval × unitInterval) : L z ≠ 0 := by
    have hmul : ‖(z.1 : ℝ) • (g z.2 - f z.2)‖ < ‖f z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) z.1.2.2).trans_lt (h z.2)
    intro hz
    have heq : f z.2 = -((z.1 : ℝ) • (g z.2 - f z.2)) := eq_neg_of_add_eq_zero_left hz
    exact (ne_of_lt hmul) (by simpa using (congrArg norm heq).symm)
  let F := direction L hL
  have hclosed (t : unitInterval) : F (t,0) = F (t,1) := by
    apply Circle.ext
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f 0 + _ • (g 0 - f 0) = f 1 + _ • (g 1 - f 1)
    rw [hf, hg]
  have h₁ : along F (fun t => (1,t)) (by fun_prop) = direction g hg0 := by
    ext t : 2
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f t + (1 : ℝ) • (g t - f t) = g t
    simp
  have h₀ : along F (fun t => (0,t)) (by fun_prop) = direction f hf0 := by
    ext t : 2
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f t + (0 : ℝ) • (g t - f t) = f t
    simp
  simpa only [h₀,h₁] using angleChange_homotopy F hclosed

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def modelLoop (c : ℂ) (k : ℤ) : C(unitInterval, ℂ) :=
  ⟨fun t => c * ((Circle.exp (k * (2 * Real.pi) * (t : ℝ))) : ℂ), by fun_prop⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem modelLoop_ne_zero {c : ℂ} (hc : c ≠ 0) (k : ℤ) : ∀ t, modelLoop c k t ≠ 0 :=
  fun _ => mul_ne_zero hc (Circle.coe_ne_zero _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem modelLoop_closed (c : ℂ) (k : ℤ) : modelLoop c k 0 = modelLoop c k 1 := by
  change c * ↑(Circle.exp (_ * (0:ℝ))) = c * ↑(Circle.exp (_ * (1:ℝ)))
  rw [mul_zero, mul_one, Circle.exp_int_mul_two_pi, Circle.exp_zero]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem modelLoop_angleChange {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    angleChange (direction (modelLoop c k) (modelLoop_ne_zero hc k)) = k * (2 * Real.pi) := by
  let c₀ : Circle := ⟨c / (‖c‖ : ℂ), mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr hc])⟩
  let a := (c₀ : ℂ).arg
  convert angleChange_model k a using 2
  apply ContinuousMap.ext
  intro t
  apply Circle.ext
  change (c * ↑(Circle.exp _) / ↑‖c * ↑(Circle.exp _)‖ : ℂ) =
    ↑(Circle.exp (a + _))
  rw [norm_mul, Circle.norm_coe, mul_one, Circle.exp_add, Circle.coe_mul,
    show Circle.exp a = c₀ from Circle.exp_arg c₀]
  change _ = (c / (‖c‖ : ℂ)) * _
  ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_of_dominant_mode (g : C(unitInterval, ℂ)) (hg : g 0 = g 1)
    {c : ℂ} (hc : c ≠ 0) (k : ℤ) (hg0 : ∀ t, g t ≠ 0)
    (h : ∀ t, ‖g t - modelLoop c k t‖ < ‖modelLoop c k t‖) :
    angleChange (direction g hg0) = k * (2 * Real.pi) :=
  (angleChange_perturbation _ _ (modelLoop_closed c k) hg h _ hg0).trans
    (modelLoop_angleChange hc k)

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def planeAxes (a : Fin 3 → E) (ha : AffineIndependent ℝ a) :
    ℂ ≃ₗᵢ[ℝ] (affineSpan ℝ (Set.range a)).direction := by
  let K := (affineSpan ℝ (Set.range a)).direction
  have hr : Module.finrank ℝ K = 2 := by
    exact (congrArg (fun L : Submodule ℝ E => Module.finrank ℝ L)
      (direction_affineSpan ℝ (Set.range a))).trans (ha.finrank_vectorSpan (Fintype.card_fin 3))
  exact Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ K).reindex (finCongr hr))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def planePoint (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (z : ℂ) : E :=
  (planeAxes a ha z : E) + a 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem range_planePoint (a : Fin 3 → E) (ha : AffineIndependent ℝ a) :
    Set.range (planePoint a ha) = (affineSpan ℝ (Set.range a) : Set E) := by
  let P := affineSpan ℝ (Set.range a)
  have h₀ : a 0 ∈ P := subset_affineSpan ℝ _ (Set.mem_range_self _)
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (planeAxes a ha z).2 h₀
  · intro hx
    let d : P.direction := ⟨x-a 0,P.vsub_mem_direction hx h₀⟩
    refine ⟨(planeAxes a ha).symm d, ?_⟩
    simp [planePoint, d]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planePoint_isometry (a : Fin 3 → E) (ha : AffineIndependent ℝ a) :
    Isometry (planePoint a ha) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [planePoint, planePoint, dist_add_right]
  exact (planeAxes a ha).dist_map z w

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planar_quadratic_definite {A B C : ℝ} (hd : 0 < A*C-B^2) :
    (∀ x y : ℝ, (x,y) ≠ (0,0) → 0 < A*x^2 + 2*B*x*y + C*y^2) ∨
    (∀ x y : ℝ, (x,y) ≠ (0,0) → A*x^2 + 2*B*x*y + C*y^2 < 0) := by
  have hA : A ≠ 0 := by intro h; rw [h] at hd; nlinarith [sq_nonneg B]
  have hmul (x y : ℝ) (hne : (x,y) ≠ (0,0)) :
      0 < A * (A*x^2 + 2*B*x*y + C*y^2) := by
    have he : A*(A*x^2 + 2*B*x*y+C*y^2) = (A*x+B*y)^2 + (A*C-B^2)*y^2 := by ring
    rw [he]
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := fun h => hne (by simp [h])
      simpa using sq_pos_of_ne_zero (mul_ne_zero hA hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  rcases lt_or_gt_of_ne hA with hn | hp
  · exact Or.inr fun x y h => neg_of_mul_pos_right (hmul x y h) hn.le
  · exact Or.inl fun x y h => pos_of_mul_pos_right (hmul x y h) hp.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planar_extr_of_definite_hessian (q : Fin 3 → ℝ) (a : Fin 3 → E) {x : E}
    (hx : x ∈ equilibria q a) (hP : x ∈ affineSpan ℝ (Set.range a))
    (hp : (∀ v ∈ (affineSpan ℝ (Set.range a)).direction, v ≠ 0 →
          0 < iteratedFDeriv ℝ 2 (potential q a) x ![v,v]) ∨
      (∀ v ∈ (affineSpan ℝ (Set.range a)).direction, v ≠ 0 →
          iteratedFDeriv ℝ 2 (potential q a) x ![v,v] < 0)) :
    IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x := by
  rcases hp with h | h
  · exact Or.inl (planar_min_of_positive_hessian q a hx hP h)
  have heq : potential (-q) a = -(potential q a) := by
    funext y
    simp only [potential, Pi.neg_apply, neg_div, Finset.sum_neg_distrib]
  have hx' : x ∈ equilibria (-q) a := by
    refine ⟨hx.1, ?_⟩
    have hz := hx.2
    change gradient (potential q a) x = 0 at hz
    change gradient (potential (-q) a) x = 0
    simpa [heq, gradient, fderiv_neg] using congrArg Neg.neg hz
  apply Or.inr
  have hm := planar_min_of_positive_hessian (-q) a hx' hP (by
    intro v hv hv0
    simpa [heq, iteratedFDeriv_neg_apply] using h v hv hv0)
  change IsLocalMaxOn (potential q a) _ x
  simpa [heq] using hm.neg

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem translated_model_angleChange (b c : ℂ) (k : ℤ) (h : ‖b‖ < ‖c‖) :
    let g := ContinuousMap.const unitInterval b + modelLoop c k
    ∃ hg : ∀ t, g t ≠ 0, angleChange (direction g hg) = k * (2 * Real.pi) := by
  intro g
  have hr (t : unitInterval) : ‖modelLoop c k t‖ = ‖c‖ := by
    change ‖c * ((Circle.exp _) : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hg (t : unitInterval) : g t ≠ 0 := by
    intro hz
    have he : b = -modelLoop c k t := eq_neg_of_add_eq_zero_left hz
    have hh := congrArg norm he
    rw [norm_neg,hr] at hh
    exact h.ne hh
  refine ⟨hg, angleChange_of_dominant_mode g ?_ (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
    k hg ?_⟩
  · change b + modelLoop c k 0 = b + modelLoop c k 1
    rw [modelLoop_closed]
  · intro t
    change ‖b + modelLoop c k t - modelLoop c k t‖ < _
    simpa only [add_sub_cancel_right, hr] using h

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem complex_dipole (p : ℂ) (u : Circle) :
    p - (3 * ⟪(u:ℂ),p⟫_ℝ) • (u:ℂ) =
      -p/2 + (-3 * starRingEnd ℂ p / 2) * (u:ℂ)^2 := by
  have hn : (u:ℂ).re^2 + (u:ℂ).im^2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe u
  apply Complex.ext
  · simp [Complex.inner, Complex.mul_re, Complex.mul_im, pow_two]
    linear_combination -(3/2 * p.re) * hn
  · simp [Complex.inner, Complex.mul_re, Complex.mul_im, pow_two]
    linear_combination -(3/2 * p.im) * hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def siteCoordinate (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (i : Fin 3) : ℂ :=
  (planeAxes a ha).symm ⟨a i-a 0,
    (affineSpan ℝ (Set.range a)).vsub_mem_direction (subset_affineSpan ℝ _ (Set.mem_range_self i))
      (subset_affineSpan ℝ _ (Set.mem_range_self 0))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planePoint_site (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (i : Fin 3) :
    planePoint a ha (siteCoordinate a ha i) = a i := by
  simp [planePoint, siteCoordinate]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plane_force (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (z : ℂ) :
    (planeAxes a ha (∑ i, (-q i / ‖z-siteCoordinate a ha i‖^3) • (z-siteCoordinate a ha i)) : E) =
    ∑ i, (-q i / ‖planePoint a ha z-a i‖^3) • (planePoint a ha z-a i) := by
  rw [map_sum]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdiff : (planeAxes a ha (z-siteCoordinate a ha i) : E) = planePoint a ha z-a i := by
    simp [planePoint, siteCoordinate, map_sub]
    abel
  have hd : ‖z-siteCoordinate a ha i‖ = ‖planePoint a ha z-a i‖ := by
    rw [← hdiff]
    exact ((planeAxes a ha).norm_map _).symm
  rw [map_smul, Submodule.coe_smul, hd, hdiff]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plane_equilibrium_iff (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    (z : ℂ) : planePoint a ha z ∈ equilibria q a ↔ z ∉ Set.range (siteCoordinate a ha) ∧
    (∑ i, (-q i / ‖z-siteCoordinate a ha i‖^3) • (z-siteCoordinate a ha i)) = 0 := by
  rw [mem_equilibria_iff, ← plane_force]
  have hs : planePoint a ha z ∈ Set.range a ↔ z ∈ Set.range (siteCoordinate a ha) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(planePoint_isometry a ha).injective ((planePoint_site a ha i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(planePoint_site a ha i).symm⟩
  rw [hs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply (planeAxes a ha).injective
    apply Subtype.ext
    simpa only [map_zero, Submodule.coe_zero] using h
  · intro h
    rw [h, map_zero, Submodule.coe_zero]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bound_of_signed_equilibria (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    let P := (affineSpan ℝ (Set.range a) : Set E)
    let Z : Finset E := by
      classical exact (equilibria_finite q a ha hq hnd).toFinset.filter (· ∈ P)
    let X := {x | x ∈ P ∧ x ∈ equilibria q a ∧ IsLocalExtrOn (potential q a) P x}
    (by classical exact (-2 : ℤ) ≤ ∑ x ∈ Z, (if x ∈ X then (1:ℤ) else -1)) →
    {x | x ∈ P ∧ x ∉ Set.range a ∧
      (∑ i, (-q i / ‖x-a i‖^3) • (x-a i)) = 0}.encard ≤ 2*X.encard + 2 := by
  classical
  intro P Z X h
  have heq : {x | x ∈ P ∧ x ∉ Set.range a ∧
      (∑ i, (-q i / ‖x-a i‖^3) • (x-a i)) = 0} = (Z : Set E) := by
    ext x
    simp [Z, mem_equilibria_iff, and_comm, and_assoc, and_left_comm]
  rw [heq, Set.encard_coe_eq_coe_finsetCard]
  exact encard_bound_of_signed_sum Z X (fun x => x ∈ X) (fun _ _ h => h) h

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem planar_extr_of_positive_det (q : Fin 3 → ℝ) (a : Fin 3 → E) {x : E}
    (hx : x ∈ equilibria q a) (hP : x ∈ affineSpan ℝ (Set.range a)) (u v : E)
    (hspan : ∀ w ∈ (affineSpan ℝ (Set.range a)).direction, ∃ s t : ℝ, w = s • u + t • v)
    (hdet : 0 <
      iteratedFDeriv ℝ 2 (potential q a) x ![u,u] * iteratedFDeriv ℝ 2 (potential q a) x ![v,v] -
        (iteratedFDeriv ℝ 2 (potential q a) x ![u,v])^2) :
    IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E) x := by
  let H := fderiv ℝ (fderiv ℝ (potential q a)) x
  have symm' : iteratedFDeriv ℝ 2 (potential q a) x ![v,u] =
      iteratedFDeriv ℝ 2 (potential q a) x ![u,v] := by
    rw [potential_hessian q a hx.1, potential_hessian q a hx.1]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm v u]
    ring
  have symm : H v u = H u v := by simpa [H, iteratedFDeriv_two_apply] using symm'
  have hp : 0 < H u u * H v v - (H u v)^2 := by
    simpa [H, iteratedFDeriv_two_apply] using hdet
  have quad (s t : ℝ) :
      H (s • u + t • v) (s • u + t • v) =
        H u u * s^2 + 2 * H u v * s*t + H v v * t^2 := by
    simp [map_add, map_smul, smul_eq_mul, symm]
    ring
  apply planar_extr_of_definite_hessian q a hx hP
  rcases planar_quadratic_definite hp with hd | hd
  · left
    intro w hw hw0
    obtain ⟨s,t,rfl⟩ := hspan w hw
    have hn : (s,t) ≠ (0,0) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at hw0
    have hval := hd s t hn
    rw [← quad] at hval
    simpa [H, iteratedFDeriv_two_apply] using hval
  · right
    intro w hw hw0
    obtain ⟨s,t,rfl⟩ := hspan w hw
    have hn : (s,t) ≠ (0,0) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at hw0
    have hval := hd s t hn
    rw [← quad] at hval
    simpa [H, iteratedFDeriv_two_apply] using hval

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem complex_linear_decomposition (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = ((L 1 - Complex.I * L Complex.I)/2)*z +
      ((L 1 + Complex.I * L Complex.I)/2)*(starRingEnd ℂ z) := by
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem complex_linear_determinant (u v : ℂ) :
    ‖(u - Complex.I * v)/2‖^2 - ‖(u + Complex.I * v)/2‖^2 =
      u.re*v.im - u.im*v.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem neutral_chart_moment (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    (hq : q 0 ≠ 0) (hQ : ∑ i, q i = 0) : (∑ i, q i • siteCoordinate a ha i) ≠ 0 := by
  intro h
  have he := congrArg (fun z : ℂ => (planeAxes a ha z : E)) h
  simp only [map_sum, map_smul, map_zero, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
    siteCoordinate, LinearIsometryEquiv.apply_symm_apply, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hQ, zero_smul, sub_zero] at he
  exact neutral_dipole_ne_zero a q ha hq hQ he

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem farField_dominant (q : Fin 3 → ℝ) (s : Fin 3 → ℂ)
    (hp : ∑ i, q i = 0 → (∑ i, q i • s i) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ k : ℤ, 1 ≤ k ∧
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∃ d : ℝ, 0 < d ∧ ∀ u : Circle,
      ‖d • (∑ i, (-q i / ‖(t⁻¹ • (u:ℂ))-s i‖^3) • ((t⁻¹ • (u:ℂ))-s i)) -
        c * (u:ℂ)^k‖ < ‖c‖ := by
  let Q := ∑ i, q i
  let p := ∑ i, q i • s i
  have hscale (t : ℝ) (ht : 0 < t) (u : Circle) :
      farField q s t (u:ℂ) =
        (1/t^2) • ∑ i, (-q i / ‖(t⁻¹ • (u:ℂ))-s i‖^3) • ((t⁻¹ • (u:ℂ))-s i) := by
    simpa [smul_smul, ht.ne'] using rescale_force q s (t⁻¹ • (u:ℂ)) t ht
  by_cases hQ : Q = 0
  · have hpn := hp hQ
    let c := -3 * starRingEnd ℂ p / 2
    have hgap : ‖-p/2‖ < ‖c‖ := by
      norm_num [c,norm_div,norm_mul,norm_neg,RCLike.norm_conj]
      nlinarith [norm_pos_iff.mpr hpn]
    refine ⟨c,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),2,by decide,?_⟩
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ (Set.univ : Set Circle),
        ‖dipoleField q s t (u:ℂ) - c*(u:ℂ)^2‖ < ‖c‖ ∧ ∀ i, (u:ℂ)-t • s i ≠ 0 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro u _
      have hcont : ContinuousAt (fun z : ℝ × Circle => dipoleField q s z.1 (z.2:ℂ)) (0,u) := by
        apply continuous_sum_at
        intro i _
        unfold correction
        fun_prop (disch := simp [Circle.norm_coe])
      have hlim : ‖dipoleField q s 0 (u:ℂ) - c*(u:ℂ)^2‖ < ‖c‖ := by
        rw [dipoleField_zero _ _ _ (Circle.norm_coe _),complex_dipole]
        simpa [c,p] using hgap
      have hcont' : ContinuousAt (fun z : ℝ × Circle =>
          ‖dipoleField q s z.1 (z.2:ℂ) - c*(z.2:ℂ)^2‖) (0,u) := by fun_prop
      apply (hcont'.eventually_lt continuousAt_const hlim).and
      apply Filter.eventually_all.mpr
      intro i
      exact ContinuousAt.eventually_ne (g := fun z : ℝ × Circle => (z.2:ℂ)-z.1 • s i)
        (by fun_prop) (by simp)
    filter_upwards [hh] with t ht ht0
    refine ⟨t⁻¹*(1/t^2),by positivity,fun u => ?_⟩
    have he := hscale t ht0 u
    rw [neutral_farField _ _ hQ _ _ (Circle.norm_coe _) (ht u trivial).2] at he
    rw [mul_smul, ← he, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    simpa using (ht u trivial).1
  · refine ⟨(-Q:ℝ),by exact_mod_cast neg_ne_zero.mpr hQ,1,le_rfl,?_⟩
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ (Set.univ : Set Circle),
        ‖farField q s t (u:ℂ) - (-Q:ℝ) • (u:ℂ)‖ < ‖(-Q:ℝ)‖ := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro u _
      have hcont : ContinuousAt (fun z : ℝ × Circle => farField q s z.1 (z.2:ℂ)) (0,u) := by
        apply continuous_sum_at
        intro i _
        fun_prop (disch := simp)
      have hc : ContinuousAt (fun z : ℝ × Circle => ‖farField q s z.1 (z.2:ℂ) -
          (-Q:ℝ) • (z.2:ℂ)‖) (0,u) := by fun_prop
      apply hc.eventually_lt continuousAt_const
      simp only [farField, zero_smul, sub_zero, Circle.norm_coe, one_pow, div_one,
        ← Finset.sum_smul, Finset.sum_neg_distrib, Q, sub_self, norm_zero]
      exact norm_pos_iff.mpr (neg_ne_zero.mpr hQ)
    filter_upwards [hh] with t ht ht0
    refine ⟨1/t^2,by positivity,fun u => ?_⟩
    rw [← hscale t ht0 u]
    simpa [Complex.real_smul] using ht u trivial

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem chart_linearization (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    {z : ℂ} (hz : planePoint a ha z ∈ equilibria q a)
    (hnd : HasNondegenerateHessianAt (potential q a) (planePoint a ha z)) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => ∑ i, (-q i / ‖w-siteCoordinate a ha i‖^3) • (w-siteCoordinate a ha i)) L z ∧
      let D := (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re
      D ≠ 0 ∧ (0 < D → IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set E)
        (planePoint a ha z)) := by
  let s := siteCoordinate a ha
  let x := planePoint a ha z
  let T := planeAxes a ha
  let L := ∑ i, hessTerm (q i) (z-s i)
  have hp : x ∈ affineSpan ℝ (Set.range a) := by
    change x ∈ (affineSpan ℝ (Set.range a) : Set E)
    rw [← range_planePoint _ ha]
    exact ⟨z,rfl⟩
  have hsrc := ((plane_equilibrium_iff q a ha z).mp hz).1
  refine ⟨L, HasFDerivAt.fun_sum (fun i _ => force_derivative (q i) (fun e => hsrc ⟨i,e.symm⟩)),?_⟩
  have hT (u v : ℂ) : ⟪(T u : E),(T v : E)⟫_ℝ = ⟪u,v⟫_ℝ := T.inner_map_map u v
  have hx (i : Fin 3) : planePoint a ha z-a i = (T (z-s i) : E) := by
    simp [planePoint,T,s,siteCoordinate,map_sub]
    abel
  have hbil (u v : ℂ) :
      iteratedFDeriv ℝ 2 (potential q a) x ![(T u : E),(T v : E)] = ⟪L u,v⟫_ℝ := by
    rw [potential_hessian _ _ hz.1]
    simp only [L,sum_apply, sum_inner, hx, hT,
      show ∀ w : ℂ, ‖(T w : E)‖ = ‖w‖ from T.norm_map]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hessTerm,add_apply,smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      inner_add_left,real_inner_smul_left,smul_eq_mul,mul_assoc]
  have hs (u v : ℂ) : ⟪L u,v⟫_ℝ = ⟪L v,u⟫_ℝ := by
    rw [← hbil,← hbil,potential_hessian _ _ hz.1,potential_hessian _ _ hz.1]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (T u : E) (T v : E)]
    ring
  have hinj {w : ℂ} (hw : L w = 0) : w = 0 := by
    by_contra h
    have htw : (T w : E) ≠ 0 := by
      intro he
      apply h
      exact T.injective (Subtype.ext (he.trans (by simp)))
    obtain ⟨v,hv,hv'⟩ := planar_hessian_nondegenerate _ _ hz.1 hp hnd _ (T w).2 htw
    let v' := T.symm ⟨v,hv⟩
    have hV : (T v' : E) = v := by simp [v']
    exact hv' (by rw [← hV,hbil,hw,inner_zero_left])
  have hsym : (L 1).im = (L Complex.I).re := by simpa [Complex.inner] using hs 1 Complex.I
  have hrep (w : ℂ) : w = w.re • (1:ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  constructor
  · intro he
    have hcol : L 1 ≠ 0 := fun h => one_ne_zero (hinj h)
    have hkernel (u v : ℝ) (h : u • L 1 + v • L Complex.I = 0) : u = 0 ∧ v = 0 := by
      have H := hinj (w := u • 1 + v • Complex.I) (by simpa only [map_add,map_smul] using h)
      exact ⟨by simpa using congrArg Complex.re H, by simpa using congrArg Complex.im H⟩
    have h1 := hkernel (-(L Complex.I).re) (L 1).re (by
      apply Complex.ext <;> simp <;> nlinarith only [he])
    have h2 := hkernel (-(L Complex.I).im) (L 1).im (by
      apply Complex.ext <;> simp <;> nlinarith only [he])
    exact hcol (Complex.ext (by simpa using h1.2) (by simpa using h2.2))
  · intro hd
    apply planar_extr_of_positive_det q a hz hp (T 1) (T Complex.I)
    · intro w hw
      let v := T.symm ⟨w,hw⟩
      refine ⟨v.re,v.im,?_⟩
      have he := congrArg (fun y : ℂ => (T y : E)) (hrep v)
      simpa only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,v,
        LinearIsometryEquiv.apply_symm_apply] using he
    · rw [hbil,hbil,hbil]
      simpa [Complex.inner,hsym,pow_two] using hd

end MaxwellIndexCount

end
