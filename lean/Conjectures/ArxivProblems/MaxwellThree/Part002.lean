import Conjectures.ArxivProblems.MaxwellThree.Part001

section

namespace MaxwellIndexCount

open MaxwellThreeData Filter Set InnerProductSpace
open scoped BigOperators Topology unitInterval RealInnerProductSpace

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def regularForce (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  ∑ i, ((-q i) * ∏ j ∈ Finset.univ.erase i, ‖z-s j‖^3) • (z-s i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regularForce_continuous (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) :
    Continuous (regularForce q s) := by
  unfold regularForce
  fun_prop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regularForce_off_sites (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) {z : ℂ}
    (hz : z ∉ range s) :
    regularForce q s z = (∏ j, ‖z-s j‖^3) •
      ∑ i, (-q i / ‖z-s i‖^3) • (z-s i) := by
  rw [regularForce, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), smul_smul]
  congr 1
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩)
  field_simp [hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regularForce_site (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (i : Fin 3) :
    regularForce q s (s i) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · have he : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    have hh : (∏ k ∈ Finset.univ.erase j, ‖s i - s k‖^3) = 0 :=
      Finset.prod_eq_zero he (by simp)
    simp [hh]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regularForce_zero_iff (q : Fin 3 → ℝ) (a : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (ha : AffineIndependent ℝ a) (z : ℂ) :
    regularForce q (siteCoordinate a ha) z = 0 ↔
      z ∈ range (siteCoordinate a ha) ∨ planePoint a ha z ∈ equilibria q a := by
  by_cases hz : z ∈ range (siteCoordinate a ha)
  · obtain ⟨i,rfl⟩ := hz
    simp [regularForce_site]
  · rw [regularForce_off_sites _ _ hz, plane_equilibrium_iff, or_iff_right hz,
      and_iff_right hz, smul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem normCube_deriv_zero (b : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => ‖z-b‖^3) 0 b := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), sub_zero,
    zero_apply]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have h : ContinuousAt (fun z : ℂ => ‖z-b‖^2) b := by fun_prop
  filter_upwards [h.eventually_lt (g := fun _ => ε) continuousAt_const (by simpa using hε)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regularForce_hasFDerivAt_site (q : Fin 3 → ℝ) (s : Fin 3 → ℂ)
    (hs : Function.Injective s) (i : Fin 3) :
    HasFDerivAt (regularForce q s)
      (((-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i - s j‖^3) • ContinuousLinearMap.id ℝ ℂ)
      (s i) := by
  classical
  let f (j : Fin 3) (z : ℂ) := ((-q j) * ∏ k ∈ Finset.univ.erase j, ‖z-s k‖^3) • (z-s j)
  have own : HasFDerivAt (f i)
      (((-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i - s j‖^3) • ContinuousLinearMap.id ℝ ℂ)
      (s i) := by
    have hc : DifferentiableAt ℝ (fun z : ℂ => (-q i) * ∏ j ∈ Finset.univ.erase i,
        ‖z-s j‖^3) (s i) := by
      apply DifferentiableAt.const_mul
      apply HasFDerivAt.differentiableAt
      apply HasFDerivAt.finsetProd
      intro j hj
      exact (((differentiableAt_id.sub_const _).norm ℝ
        (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm))).pow 3).hasFDerivAt
    simpa only [f,id_eq, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] using hc.hasFDerivAt.fun_smul ((hasFDerivAt_id (𝕜 := ℝ) (s i)).sub_const (s i))
  have other (j : Fin 3) (hj : j ≠ i) : HasFDerivAt (𝕜 := ℝ) (f j) 0 (s i) := by
    let B := (Finset.univ.erase j).erase i
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    let g (z : ℂ) := ((-q j) * ∏ k ∈ B, ‖z-s k‖^3) • (z-s j)
    have hg : DifferentiableAt ℝ g (s i) := by
      unfold g
      apply DifferentiableAt.smul (c := fun z : ℂ => (-q j) * ∏ k ∈ B, ‖z-s k‖^3) (f := fun z : ℂ => z-s j) _ (differentiableAt_id.sub_const (s j))
      apply DifferentiableAt.const_mul
      apply HasFDerivAt.differentiableAt
      apply HasFDerivAt.finsetProd
      intro k hk
      exact (((differentiableAt_id.sub_const _).norm ℝ
        (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hk).symm))).pow 3).hasFDerivAt
    have he : f j = fun z => ‖z-s i‖^3 • g z := by
      funext z
      simp only [f,g,B]
      rw [← Finset.prod_erase_mul _ _ hi, smul_smul]
      congr 1
      ring
    rw [he]
    simpa only [sub_self,norm_zero,zero_pow (by decide : 3 ≠ 0),zero_smul,ContinuousLinearMap.zero_smulRight,add_zero,zero_add] using (normCube_deriv_zero (s i)).fun_smul hg.hasFDerivAt
  have h := own.add (HasFDerivAt.fun_sum (u := Finset.univ.erase i)
    (fun j hj => other j (Finset.ne_of_mem_erase hj)))
  have he : regularForce q s = (f i + fun z => ∑ j ∈ Finset.univ.erase i, f j z) := by
    funext z
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [he]
  simpa only [Finset.sum_const_zero,add_zero] using h

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem remove_halfPlane_zeros (B : Finset ℂ) (F : C(ℂ,ℂ))
    (hzero : ∀ z, F z = 0 → z ∈ B)
    (hhalf : ∀ b ∈ B, ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 b, 0 ≤ ⟪c,F z⟫_ℝ) :
    ∃ G : C(ℂ,ℂ), (∀ z, G z ≠ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → G z = F z := by
  classical
  induction B using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨F,fun z hz => Finset.notMem_empty z (hzero z hz),0,fun _ _ => rfl⟩
  | @insert b B hb ih =>
    obtain ⟨c,hc,hh⟩ := hhalf b (Finset.mem_insert_self b B)
    have havoid : ∀ᶠ z in 𝓝 b, z ∉ B :=
      B.finite_toSet.isClosed.isOpen_compl.mem_nhds hb
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hh.and havoid)
    let ρ (z : ℂ) := max 0 (r/2-dist z b)
    let F' : C(ℂ,ℂ) := ⟨fun z => F z + ρ z • c, by dsimp [ρ]; fun_prop⟩
    have houter {z : ℂ} (hz : r/2 ≤ dist z b) : F' z = F z := by
      change F z + max 0 (r/2-dist z b) • c = F z
      rw [max_eq_left (sub_nonpos.mpr hz), zero_smul, add_zero]
    have hzero' (z : ℂ) (hz : F' z = 0) : z ∈ B := by
      by_cases h : r/2 ≤ dist z b
      · rw [houter h] at hz
        rcases Finset.mem_insert.mp (hzero z hz) with rfl | hm
        · simp at h
          linarith
        · exact hm
      · have ht := lt_of_not_ge h
        have hinner := (hball (Metric.mem_ball.mpr (lt_trans ht (by linarith)))).1
        have hρ : 0 < ρ z := lt_of_lt_of_le (sub_pos.mpr ht) (le_max_right _ _)
        have hp := mul_pos hρ (real_inner_self_pos.mpr hc)
        change F z + ρ z • c = 0 at hz
        have he := congrArg (fun w : ℂ => ⟪c,w⟫_ℝ) hz
        simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at he
        linarith
    have hhalf' (d : ℂ) (hd : d ∈ B) :
        ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 d, 0 ≤ ⟪c,F' z⟫_ℝ := by
      obtain ⟨v,hv,hv'⟩ := hhalf d (Finset.mem_insert_of_mem hd)
      have hdist : r ≤ dist d b := le_of_not_gt fun h => (hball (Metric.mem_ball.mpr h)).2 hd
      have hn : ∀ᶠ z in 𝓝 d, r/2 < dist z b :=
        continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt
          (by linarith)
      exact ⟨v,hv, (hv'.and hn).mono fun z h => (houter h.2.le).symm ▸ h.1⟩
    obtain ⟨G,hG,R,hR⟩ := ih F' hzero' hhalf'
    refine ⟨G,hG,max R (‖b‖+r),fun z hz => (hR z (le_of_max_le_left hz)).trans (houter ?_)⟩
    have ht := norm_sub_norm_le z b
    rw [dist_eq_norm]
    linarith [le_of_max_le_right hz]

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem angleChange_global_field (G : C(ℂ,ℂ)) (hG : ∀ z, G z ≠ 0)
    (γ : C(unitInterval,ℂ)) (hγ : γ 0 = γ 1) :
    angleChange ((direction G hG).comp γ) = 0 := by
  let D := direction G hG
  let H : C(unitInterval × unitInterval,Circle) :=
    D.comp ⟨fun p => (p.1 : ℝ) • γ p.2, by fun_prop⟩
  have hh := angleChange_homotopy H (fun t => by
    change D ((t:ℝ) • γ 0) = D ((t:ℝ) • γ 1)
    rw [hγ])
  have h1 : along H (fun t => (1,t)) (by fun_prop) = D.comp γ := by
    ext t : 1
    change D ((1:ℝ) • γ t) = D (γ t)
    rw [one_smul]
  have h0 : along H (fun t => (0,t)) (by fun_prop) = ContinuousMap.const _ (D 0) := by
    ext t : 1
    change D ((0:ℝ) • γ t) = D 0
    rw [zero_smul]
  rw [h1,h0] at hh
  rw [hh, angleChange_of_lift _ (ContinuousMap.const _ ((D 0 : ℂ).arg))]
  · simp
  · exact fun _ => Circle.exp_arg _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def signedCoord (positive : Bool) (z : ℂ) : ℂ :=
  if positive then z else starRingEnd ℂ z

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem signedCoord_norm (p : Bool) (z : ℂ) : ‖signedCoord p z‖ = ‖z‖ := by
  cases p <;> simp [signedCoord]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem signedCoord_continuous (p : Bool) : Continuous (signedCoord p) := by
  cases p <;> unfold signedCoord <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cancelled_zero_halfPlane (F A : ℂ → ℂ) (b c : ℂ) (p : Bool) (d : ℝ)
    (_hc : c ≠ 0) (hd : d < ‖c‖) (hA : ContinuousAt A b) (hA0 : A b ≠ 0)
    (h : ∀ᶠ z in 𝓝 b, ‖F z - c * signedCoord p (z-b)‖ ≤ d * ‖z-b‖) :
    ∀ᶠ z in 𝓝 b, 0 ≤ ⟪c*A b, F z * starRingEnd ℂ (signedCoord p (z-b)) * A z⟫_ℝ := by
  have hc' : ContinuousAt (fun z => d * ‖A z‖ + ‖c‖ * ‖A z-A b‖) b := by fun_prop
  have hh : d * ‖A b‖ + ‖c‖ * ‖A b-A b‖ < ‖c*A b‖ := by
    simpa [norm_mul] using mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hA0)
  filter_upwards [h, hc'.eventually_lt continuousAt_const hh] with z hz he
  let w := signedCoord p (z-b)
  let v := c*A b
  let u := F z * starRingEnd ℂ w * A z
  let r := ‖z-b‖
  have hw : ‖w‖ = r := signedCoord_norm _ _
  have hsq : w * starRingEnd ℂ w = ((r^2:ℝ):ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  have hid : u - (r^2) • v =
      (F z - c*w) * starRingEnd ℂ w * A z + (r^2) • (c*(A z-A b)) := by
    dsimp [u,v]
    simp only [Complex.ofReal_pow] at *
    linear_combination c * A z * hsq
  have hbound : ‖u - (r^2) • v‖ ≤ (r^2) * ‖v‖ := by
    rw [hid]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = ‖F z - c*w‖ * (r*‖A z‖) + r^2*(‖c‖*‖A z-A b‖) := by
        simp [hw, Real.norm_eq_abs, mul_assoc]
      _ ≤ (d*r) * (r*‖A z‖) + r^2*(‖c‖*‖A z-A b‖) :=
        (add_le_add_left (mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))) _)
      _ = r^2 * (d*‖A z‖ + ‖c‖*‖A z-A b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he.le (sq_nonneg r)
  have hh' := (real_inner_le_norm v ((r^2) • v-u)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hbound) (norm_nonneg v))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh'
  change 0 ≤ ⟪v,u⟫_ℝ
  linarith only [hh']

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cancel_signed_zeros (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ G : C(ℂ,ℂ), (∀ z, G z ≠ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ →
      G z = F z * ∏ b ∈ B, starRingEnd ℂ (signedCoord (p b) (z-b)) := by
  classical
  let K (b z : ℂ) := starRingEnd ℂ (signedCoord (p b) (z-b))
  have hK (b : ℂ) : Continuous (K b) := by
    exact Complex.continuous_conj.comp ((signedCoord_continuous _).comp (continuous_id.sub continuous_const))
  have hn {b z : ℂ} (h : z ≠ b) : K b z ≠ 0 := by
    have hnorm : ‖K b z‖ = ‖z-b‖ := by simp [K,signedCoord_norm]
    exact norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  let T : C(ℂ,ℂ) := ⟨fun z => F z * ∏ b ∈ B, K b z, by fun_prop⟩
  apply remove_halfPlane_zeros B T
  · intro z h
    by_contra h'
    exact (mul_ne_zero (fun h => h' (hz z h)) (Finset.prod_ne_zero_iff.mpr
      (fun b hb => hn (b := b) (z := z) (fun e => h' (e.symm ▸ hb))))) h
  · intro b hb
    let A (z : ℂ) := ∏ j ∈ B.erase b, K j z
    obtain ⟨c,d,hc,hd,hm⟩ := hm b hb
    have hA : Continuous A := by dsimp [A]; fun_prop
    have hA0 : A b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      hn (Finset.ne_of_mem_erase hj).symm
    refine ⟨c*A b,mul_ne_zero hc hA0,?_⟩
    filter_upwards [cancelled_zero_halfPlane F A b c (p b) d hc hd hA.continuousAt hA0 hm] with z h
    convert h using 2
    change F z * ∏ j ∈ B, K j z = F z * K b z * A z
    rw [← Finset.prod_erase_mul _ _ hb]
    dsimp [A]
    ring

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def loopAngle (f : C(unitInterval,ℂ)) : ℝ := by
  classical exact if h : ∀ t, f t ≠ 0 then angleChange (direction f h) else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem loopAngle_mul (f g : C(unitInterval,ℂ)) (hf : ∀ t, f t ≠ 0) (hg : ∀ t, g t ≠ 0) :
    loopAngle (f*g) = loopAngle f + loopAngle g := by
  have hfg : ∀ t, (f*g) t ≠ 0 := fun t => mul_ne_zero (hf t) (hg t)
  have he : direction (f*g) hfg = direction f hf * direction g hg := by
    ext t : 2
    change f t * g t / (↑‖f t * g t‖ : ℂ) = f t / ↑‖f t‖ * (g t / ↑‖g t‖)
    rw [norm_mul,Complex.ofReal_mul]
    ring
  simp [loopAngle,hf,hg,he,angleChange_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem loopAngle_prod {ι : Type*} (B : Finset ι) (f : ι → C(unitInterval,ℂ))
    (hf : ∀ b ∈ B, ∀ t, f b t ≠ 0) :
    loopAngle (∏ b ∈ B, f b) = ∑ b ∈ B, loopAngle (f b) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    have he : (1 : C(unitInterval,ℂ)) = modelLoop 1 0 := by ext; simp [modelLoop]
    rw [he]
    simp [loopAngle, modelLoop_ne_zero one_ne_zero,modelLoop_angleChange one_ne_zero]
  | @insert a B ha ih =>
    have hB := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha,Finset.sum_insert ha,loopAngle_mul,ih hB]
    · exact hf a (Finset.mem_insert_self _ _)
    · intro t
      simpa using Finset.prod_ne_zero_iff.mpr (fun b hb => hB b hb t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conjugate_modelLoop (r : ℝ) (t : unitInterval) :
    starRingEnd ℂ (modelLoop (r:ℂ) 1 t) = modelLoop (r:ℂ) (-1) t := by
  change starRingEnd ℂ ((r:ℂ) * ↑(Circle.exp _)) = (r:ℂ) * ↑(Circle.exp _)
  rw [map_mul,Complex.conj_ofReal,← Circle.coe_inv_eq_conj,← Circle.exp_neg]
  congr 3
  push_cast
  ring

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cancelFactor_angle (b : ℂ) {r : ℝ} (hr : ‖b‖ < r) (p : Bool) :
    let γ := modelLoop (r:ℂ) 1
    let f : C(unitInterval,ℂ) := ⟨fun t => starRingEnd ℂ (signedCoord p (γ t-b)),
      Complex.continuous_conj.comp ((signedCoord_continuous _).comp (γ.continuous.sub continuous_const))⟩
    (∀ t, f t ≠ 0) ∧ loopAngle f = (if p then (-1:ℤ) else 1) * (2*Real.pi) := by
  intro γ f
  have hr0 := lt_of_le_of_lt (norm_nonneg b) hr
  have aux (v : ℂ) (hv : ‖v‖ = ‖b‖) (k : ℤ)
      (he : f = ContinuousMap.const _ (-v) + modelLoop (r:ℂ) k) :
      (∀ t, f t ≠ 0) ∧ loopAngle f = k * (2*Real.pi) := by
    obtain ⟨hn,hh⟩ := translated_model_angleChange (-v) (r:ℂ) k
      (by simpa [hv,abs_of_pos hr0] using hr)
    rw [he]
    exact ⟨hn,by simpa only [loopAngle, dif_pos hn] using hh⟩
  cases p
  · apply aux b rfl 1
    ext t : 1
    simp [f,signedCoord,γ,sub_eq_add_neg,add_comm]
  · apply aux (starRingEnd ℂ b) (RCLike.norm_conj _) (-1)
    ext t : 1
    simp [f,signedCoord,γ,conjugate_modelLoop,sub_eq_add_neg,add_comm]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem signed_index_balance (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ R : ℝ, ∀ r ≥ R, loopAngle (F.comp (modelLoop (r:ℂ) 1)) =
      (∑ b ∈ B, if p b then (1:ℤ) else -1) * (2*Real.pi) := by
  classical
  obtain ⟨G,hG,S,hS⟩ := cancel_signed_zeros B p F hz hm
  let M := ∑ b ∈ B, ‖b‖
  refine ⟨max S (M+1),fun r hr => ?_⟩
  have hM : M+1 ≤ r := le_of_max_le_right hr
  have hpos : 0 < r := by
    have h : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hb (b : ℂ) (hm : b ∈ B) : ‖b‖ < r := by
    have h := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun i _ => norm_nonneg i) hm
    change ‖b‖ ≤ M at h
    linarith
  let γ := modelLoop (r:ℂ) 1
  have hγ (t : unitInterval) : ‖γ t‖ = r := by
    change ‖(r:ℂ) * ((Circle.exp _) : ℂ)‖ = r
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  let K (b : ℂ) : C(unitInterval,ℂ) := ⟨fun t => starRingEnd ℂ (signedCoord (p b) (γ t-b)),
    Complex.continuous_conj.comp ((signedCoord_continuous _).comp (γ.continuous.sub continuous_const))⟩
  have hKn (b : ℂ) (hm : b ∈ B) := (cancelFactor_angle b (hb b hm) (p b)).1
  have hnF (t : unitInterval) : F.comp γ t ≠ 0 := by
    intro he
    have h := hb _ (hz _ he)
    rw [hγ] at h
    exact lt_irrefl _ h
  have hE : G.comp γ = (F.comp γ) * ∏ b ∈ B, K b := by
    ext t : 1
    simpa [K] using hS (γ t) ((hγ t).symm ▸ le_of_max_le_left hr)
  have h0 : loopAngle (G.comp γ) = 0 := by
    rw [loopAngle, dif_pos (show ∀ t, G.comp γ t ≠ 0 from fun t => hG _)]
    exact
      angleChange_global_field G hG γ (modelLoop_closed _ _)
  rw [hE,loopAngle_mul _ _ hnF (fun t => by
    rw [ContinuousMap.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr (fun b hb => hKn b hb t)),loopAngle_prod B K hKn] at h0
  have hi (b : ℂ) (h : b ∈ B) :
      loopAngle (K b) = -((if p b then (1:ℤ) else -1):ℝ) * (2*Real.pi) := by
    rw [(cancelFactor_angle b (hb b h) (p b)).2]
    cases p b <;> norm_num
  rw [Finset.sum_congr rfl hi] at h0
  push_cast
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h0
  change loopAngle (F.comp γ) = _
  norm_num at h0 ⊢
  linarith

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem derivative_dominates_mode (f : ℂ → ℂ) {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f L z) (hz : f z = 0)
    (D : ℝ) (hD : D = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re)
    (hn : D ≠ 0) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖f w - c*signedCoord (decide (0<D)) (w-z)‖ ≤ d*‖w-z‖ := by
  let A := (L 1 - Complex.I * L Complex.I)/2
  let B := (L 1 + Complex.I * L Complex.I)/2
  have hAB : ‖A‖^2 - ‖B‖^2 = D := (complex_linear_determinant _ _).trans hD.symm
  have approx (p : Bool) (c e : ℂ) (hgap : ‖e‖ < ‖c‖)
      (hlin : ∀ x, ‖L x - c*signedCoord p x‖ = ‖e‖*‖x‖) :
      ∃ d : ℝ, d < ‖c‖ ∧ ∀ᶠ w in 𝓝 z, ‖f w-c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
    let ε := (‖c‖-‖e‖)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
    refine ⟨ε+‖e‖,by dsimp [ε]; linarith,?_⟩
    filter_upwards [hf.isLittleO.bound hε] with w hw
    change ‖f w - f z - L (w-z)‖ ≤ ε*‖w-z‖ at hw
    rw [hz,sub_zero] at hw
    calc
      _ ≤ ‖f w-L (w-z)‖ + ‖L (w-z)-c*signedCoord p (w-z)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f w) (L (w-z)) (c*signedCoord p (w-z))
      _ ≤ _ := by rw [hlin,add_mul]; exact add_le_add_left hw _
  by_cases hp : 0 < D
  · have hgap : ‖B‖ < ‖A‖ := by nlinarith [norm_nonneg A,norm_nonneg B]
    obtain ⟨d,hd,hh⟩ := approx true A B hgap (fun x => by
      rw [complex_linear_decomposition L x]
      simp [A,B,signedCoord])
    exact ⟨A,d,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),hd,by simpa [hp] using hh⟩
  · have hgap : ‖A‖ < ‖B‖ := by nlinarith [norm_nonneg A,norm_nonneg B,lt_of_le_of_ne (le_of_not_gt hp) hn]
    obtain ⟨d,hd,hh⟩ := approx false B A hgap (fun x => by
      rw [complex_linear_decomposition L x]
      simp [A,B,signedCoord])
    exact ⟨B,d,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),hd,by simpa [hp] using hh⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unit_direction_smul (v : ℂ) (d : ℝ) (hd : 0 < d) :
    (d • v) / (↑‖d • v‖ : ℂ) = v / ↑‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, Complex.ofReal_mul, Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hd.ne')

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outer_index_lower (q : Fin 3 → ℝ) (s : Fin 3 → ℂ)
    (hp : ∑ i, q i = 0 → (∑ i, q i • s i) ≠ 0) :
    let F : C(ℂ,ℂ) := ⟨regularForce q s, regularForce_continuous q s⟩
    ∀ᶠ r : ℝ in atTop, 2*Real.pi ≤ loopAngle (F.comp (modelLoop (r:ℂ) 1)) := by
  intro F
  obtain ⟨c,hc,k,hk,hh⟩ := farField_dominant q s hp
  filter_upwards [tendsto_inv_atTop_zero.eventually hh, eventually_gt_atTop (∑ i, ‖s i‖)] with r hr hR
  have hr0 : 0 < r := (Finset.sum_nonneg fun i _ => norm_nonneg (s i)).trans_lt hR
  obtain ⟨d,hd,hm⟩ := hr (inv_pos.mpr hr0)
  let γ := modelLoop (r:ℂ) 1
  let u (t : unitInterval) := Circle.exp (2*Real.pi*(t:ℝ))
  have hγ (t : unitInterval) : γ t = r • (u t:ℂ) := by
    change (r:ℂ) * ↑(Circle.exp ((1:ℤ)*(2*Real.pi)*(t:ℝ))) = (r:ℂ)* ↑(u t)
    simp [u]
  have hs (t : unitInterval) (i : Fin 3) : γ t ≠ s i := by
    have hnorm : ‖γ t‖ = r := by rw [hγ,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,Circle.norm_coe,mul_one]
    intro he
    rw [he] at hnorm
    have h := Finset.single_le_sum (f := fun i => ‖s i‖) (fun i _ => norm_nonneg (s i)) (Finset.mem_univ i)
    linarith
  let f (z : ℂ) := ∑ i, (-q i / ‖z-s i‖^3) • (z-s i)
  let g : C(unitInterval,ℂ) := ⟨fun t => d • f (γ t),by
    apply continuous_const.fun_smul
    apply continuous_finsetSum
    intro i _
    fun_prop (disch := exact fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs t i))))⟩
  have hmode (t : unitInterval) : modelLoop c k t = c*(u t:ℂ)^k := by
    change c*↑(Circle.exp ((k:ℝ)*(2*Real.pi)*(t:ℝ))) = c*(u t:ℂ)^k
    rw [mul_assoc,Circle.exp_intCast_mul,Circle.coe_zpow]
  have hsmall (t : unitInterval) : ‖g t-modelLoop c k t‖ < ‖modelLoop c k t‖ := by
    change ‖d • f (γ t)-_‖ < _
    rw [hmode,hγ,norm_mul,norm_zpow,Circle.norm_coe,one_zpow,mul_one]
    simpa only [inv_inv] using hm (u t)
  have hg (t : unitInterval) : g t ≠ 0 := by
    intro he
    have hh := hsmall t
    simp [he] at hh
  have hv (t : unitInterval) : f (γ t) ≠ 0 := fun he => hg t (by change d • f (γ t) = 0; rw [he,smul_zero])
  let κ (t : unitInterval) := ∏ i, ‖γ t-s i‖^3
  have hκ (t : unitInterval) : 0 < κ t := Finset.prod_pos fun i _ =>
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hs t i))) _
  have hF (t : unitInterval) : F.comp γ t = κ t • f (γ t) :=
    regularForce_off_sites _ _ (by rintro ⟨i,hi⟩; exact hs t i hi.symm)
  have hn (t : unitInterval) : F.comp γ t ≠ 0 := by rw [hF]; exact smul_ne_zero (hκ t).ne' (hv t)
  have he : direction (F.comp γ) hn = direction g hg := by
    ext t : 2
    change F.comp γ t / ↑‖F.comp γ t‖ = (d • f (γ t)) / ↑‖d • f (γ t)‖
    rw [hF,unit_direction_smul _ _ (hκ t),unit_direction_smul _ _ hd]
  change 2*Real.pi ≤ loopAngle (F.comp γ)
  rw [loopAngle,dif_pos hn,he,angleChange_of_dominant_mode g
    (by change d • f (γ 0) = d • f (γ 1); rw [show γ 0 = γ 1 from modelLoop_closed _ _]) hc k hg hsmall]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Space := EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regular_equilibrium_mode (q : Fin 3 → ℝ) (a : Fin 3 → Space)
    (ha : AffineIndependent ℝ a) {z : ℂ} (hz : planePoint a ha z ∈ equilibria q a)
    (hnd : HasNondegenerateHessianAt (potential q a) (planePoint a ha z)) :
    ∃ p : Bool, (p = true → IsLocalExtrOn (potential q a) (affineSpan ℝ (Set.range a) : Set Space)
      (planePoint a ha z)) ∧ ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖regularForce q (siteCoordinate a ha) w - c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
  let s := siteCoordinate a ha
  let f (w : ℂ) := ∑ i, (-q i / ‖w-s i‖^3) • (w-s i)
  obtain ⟨hsrc,hzero⟩ := (plane_equilibrium_iff q a ha z).mp hz
  obtain ⟨L,hL,hD,hpos⟩ := chart_linearization q a ha hz hnd
  let D := (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re
  let κ (w : ℂ) := ∏ i, ‖w-s i‖^3
  have hs (i : Fin 3) : z ≠ s i := fun e => hsrc ⟨i,e.symm⟩
  have hk : 0 < κ z := Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hs i))) _
  have hκ : DifferentiableAt ℝ κ z := by
    apply HasFDerivAt.differentiableAt
    apply HasFDerivAt.finsetProd
    intro i _
    exact (((differentiableAt_id.sub_const _).norm ℝ (sub_ne_zero.mpr (hs i))).pow 3).hasFDerivAt
  have hder : HasFDerivAt (regularForce q s) (κ z • L) z := by
    have hprod := hκ.hasFDerivAt.smul hL
    simp only [hzero,ContinuousLinearMap.smulRight_zero,add_zero] at hprod
    apply hprod.congr_of_eventuallyEq
    filter_upwards [(Set.finite_range s).isClosed.isOpen_compl.mem_nhds hsrc] with w hw
    exact regularForce_off_sites _ _ hw
  have he : κ z ^2 * D = ((κ z • L) 1).re * ((κ z • L) Complex.I).im -
      ((κ z • L) 1).im * ((κ z • L) Complex.I).re := by
    simp [D,Complex.mul_re,Complex.mul_im]
    ring
  refine ⟨decide (0 < κ z ^2 * D),fun hp => hpos ?_,?_⟩
  · exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hk)).mp (of_decide_eq_true hp)
  · exact derivative_dominates_mode _ hder ((regularForce_zero_iff q a ha z).mpr (Or.inr hz))
      _ he (mul_ne_zero (pow_ne_zero _ hk.ne') hD)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regular_site_mode (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (hs : Function.Injective s)
    (i : Fin 3) (hq : q i ≠ 0) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧ ∀ᶠ w in 𝓝 (s i),
      ‖regularForce q s w - c*signedCoord true (w-s i)‖ ≤ d*‖w-s i‖ := by
  let k := (-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i-s j‖^3
  have hk : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) (Finset.prod_ne_zero_iff.mpr fun j hj =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm))))
  have he : k^2 = ((k • ContinuousLinearMap.id ℝ ℂ) 1).re * ((k • ContinuousLinearMap.id ℝ ℂ) Complex.I).im -
      ((k • ContinuousLinearMap.id ℝ ℂ) 1).im * ((k • ContinuousLinearMap.id ℝ ℂ) Complex.I).re := by
    simp [pow_two]
  simpa only [decide_eq_true (sq_pos_of_ne_zero hk)] using derivative_dominates_mode _
    (regularForce_hasFDerivAt_site q s hs i) (regularForce_site q s i) _ he (pow_ne_zero _ hk)

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem index_count_bound :
    ∀ (q : Fin 3 → ℝ) (a : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ a → (∀ i, q i ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      let P := (affineSpan ℝ (Set.range a) : Set (EuclideanSpace ℝ (Fin 3)))
      let e := {x | x ∈ P ∧ x ∈ equilibria q a ∧ IsLocalExtrOn (potential q a) P x}.encard
      {x | x ∈ P ∧ x ∉ Set.range a ∧
        (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) = 0}.encard ≤ 2 * e + 2 := by
  classical
  intro q a ha hq hnd
  apply bound_of_signed_equilibria q a ha hq hnd
  let s := siteCoordinate a ha
  let φ := planePoint a ha
  let P := (affineSpan ℝ (Set.range a) : Set Space)
  let X := {x | x ∈ P ∧ x ∈ equilibria q a ∧ IsLocalExtrOn (potential q a) P x}
  have hφ := (planePoint_isometry a ha).injective
  have hs : Function.Injective s := by
    intro i j he
    apply ha.injective
    simpa only [s,planePoint_site] using congrArg (planePoint a ha) he
  let Z := (equilibria_finite q a ha hq hnd).toFinset.filter (· ∈ P)
  let C := ((equilibria_finite q a ha hq hnd).preimage hφ.injOn).toFinset
  let S := Finset.univ.image s
  let B := S ∪ C
  let F : C(ℂ,ℂ) := ⟨regularForce q s,regularForce_continuous _ _⟩
  have hC (z : ℂ) : z ∈ C ↔ φ z ∈ equilibria q a := by simp [C,φ]
  have hS (z : ℂ) : z ∈ S ↔ z ∈ range s := by simp [S,Set.mem_range]
  have dis : Disjoint S C := Finset.disjoint_left.mpr fun z hz he =>
    ((plane_equilibrium_iff q a ha z).mp ((hC z).mp he)).1 ((hS z).mp hz)
  have hP (z : ℂ) : φ z ∈ P := by rw [show P = range φ from (range_planePoint a ha).symm]; exact ⟨z,rfl⟩
  have him : C.image φ = Z := by
    ext x
    simp only [Finset.mem_image, Z,Finset.mem_filter,Set.Finite.mem_toFinset,hC]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,hP z⟩
    · rintro ⟨hz,hp⟩
      rw [show P = range φ from (range_planePoint a ha).symm] at hp
      obtain ⟨z,rfl⟩ := hp
      exact ⟨z,hz,rfl⟩
  have hmode (z : ℂ) (hb : z ∈ B) : ∃ p : Bool, (p = true → z ∈ S ∨ φ z ∈ X) ∧
      ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧ ∀ᶠ w in 𝓝 z,
      ‖F w - c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
    rcases Finset.mem_union.mp hb with hz | hz
    · obtain ⟨i,rfl⟩ := (hS z).mp hz
      exact ⟨true,fun _ => Or.inl hz,regular_site_mode q s hs i (hq i)⟩
    · have he := (hC z).mp hz
      obtain ⟨p,hp,hh⟩ := regular_equilibrium_mode q a ha he (hnd _ he)
      exact ⟨p,fun ht => Or.inr ⟨hP z,he,hp ht⟩,hh⟩
  let p (z : ℂ) := if hb : z ∈ B then (hmode z hb).choose else false
  have hspec (z : ℂ) (hb : z ∈ B) := (hmode z hb).choose_spec
  have hz (z : ℂ) (he : F z = 0) : z ∈ B := by
    simpa only [B,Finset.mem_union,hS,hC] using (regularForce_zero_iff q a ha z).mp he
  obtain ⟨R,hR⟩ := signed_index_balance B p F hz (fun z hb => by simpa [p,hb] using (hspec z hb).2)
  obtain ⟨r,hr,ho⟩ := ((eventually_ge_atTop R).and
    (outer_index_lower q s (neutral_chart_moment q a ha (hq 0)))).exists
  change 2*Real.pi ≤ loopAngle (F.comp (modelLoop (r:ℂ) 1)) at ho
  rw [hR r hr] at ho
  let v (z : ℂ) : ℤ := if p z then 1 else -1
  have htotal : (1:ℤ) ≤ ∑ z ∈ B, v z := by
    have hh : (1:ℝ) ≤ (↑(∑ z ∈ B, v z):ℝ) := (le_of_mul_le_mul_right (by simpa only [one_mul] using ho : 1*(2*Real.pi) ≤ _) (by positivity : 0 < 2*Real.pi))
    exact_mod_cast hh
  have hsumS : ∑ z ∈ S, v z ≤ 3 := calc
    _ ≤ ∑ _z ∈ S, (1:ℤ) := Finset.sum_le_sum fun z _ => by dsimp [v]; split <;> decide
    _ = 3 := by simp [S,Finset.card_image_of_injective _ hs]
  have hsumC : ∑ z ∈ C, v z ≤ ∑ z ∈ C, (if φ z ∈ X then (1:ℤ) else -1) := by
    apply Finset.sum_le_sum
    intro z he
    by_cases hx : φ z ∈ X
    · simp only [hx,if_true,v]; split <;> decide
    · have hb : z ∈ B := Finset.mem_union_right _ he
      have hn : p z ≠ true := by
        intro ht
        have ht' : (hmode z hb).choose = true := by simpa [p,hb] using ht
        exact ((hspec z hb).1 ht').elim (fun hs => Finset.disjoint_left.mp dis hs he) hx
      simp [v,hx,hn]
  rw [show B = S ∪ C from rfl,Finset.sum_union dis] at htotal
  change (-2:ℤ) ≤ ∑ x ∈ Z, (if x ∈ X then (1:ℤ) else -1)
  rw [← him,Finset.sum_image (fun _ _ _ _ h => hφ h)]
  change (-2:ℤ) ≤ ∑ z ∈ C, (if φ z ∈ X then (1:ℤ) else -1)
  omega

end MaxwellIndexCount

end
