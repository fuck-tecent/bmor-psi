import Conjectures.Tfc.Tf031.Angular

namespace Tf031Proof

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Lens
variable {T : E →L[ℝ] E} {n c d k L a b C : ℝ}
  {u v f g z w : E}

def plus (n a : ℝ) := (max a 0)^n
def grad (n a : ℝ) := n*(max a 0)^(n-1)
def chord (a b t : ℝ) := b + t*(a-b)
def mean (n a b : ℝ) := ∫ t in (0:ℝ)..1, grad n (chord a b t)

theorem plus_deriv (hn : 1 < n) (x : ℝ) : HasDerivAt (plus n) (grad n x) x := by
  have hn' := zero_lt_one.trans hn
  have hm := sub_pos.mpr hn
  have hl (x : ℝ) (hx : x ≤ 0) : plus n x = 0 := by
    rw [plus,max_eq_right hx,Real.zero_rpow hn'.ne']
  have hr (x : ℝ) (hx : 0 ≤ x) : plus n x = x^n := by rw [plus,max_eq_left hx]
  have hp := Real.hasDerivAt_rpow_const (x:=x) (p:=n) (Or.inr hn.le)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [grad,max_eq_right hx.le,Real.zero_rpow hm.ne',mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun t ht => hl t (le_of_lt ht))
  · subst x
    have hd : HasDerivWithinAt (plus n) (grad n 0) (Iic 0) 0 := by
      rw [grad,max_self,Real.zero_rpow hm.ne',mul_zero]
      exact (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr hl (hl _ le_rfl)
    have he : HasDerivWithinAt (plus n) (grad n 0) (Ici 0) 0 := by
      rw [grad,max_self]
      exact hp.hasDerivWithinAt.congr hr (hr _ le_rfl)
    exact (hd.union he).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [grad,max_eq_left hx.le]
    exact hp.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun t ht => hr t (le_of_lt ht))

theorem grad_cont (hn : 1 < n) : Continuous (grad n) :=
  continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr hn.le)))

theorem along_cont (hn : 1 < n) (a b : ℝ) :
    Continuous (fun t => grad n (chord a b t)) :=
  (grad_cont hn).comp (show Continuous (chord a b) by unfold chord; fun_prop)

theorem mean_mul (hn : 1 < n) (a b : ℝ) : mean n a b * (a-b) = plus n a - plus n b := by
  have hd (t : ℝ) : HasDerivAt (fun s => plus n (chord a b s))
      (grad n (chord a b t) * (a-b)) t := by
    have hc : HasDerivAt (chord a b) (a-b) t := by
      simpa only [chord,one_mul] using! (((hasDerivAt_id' t).mul_const (a-b)).const_add b)
    exact (plus_deriv hn _).comp t hc
  rw [mean,← intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (((along_cont hn a b).mul continuous_const).intervalIntegrable _ _)]
  simp only [chord,one_mul,zero_mul,add_zero,add_sub_cancel]

theorem mean_cont (hn : 1 < n) : Continuous (fun x : ℝ × ℝ => mean n x.1 x.2) := by
  let F := fun (x : ℝ × ℝ) (t : ℝ) => grad n (chord x.1 x.2 t)
  have hc : Continuous (Function.uncurry F) := by
    apply (grad_cont hn).comp (f:=fun z : (ℝ × ℝ) × ℝ => chord z.1.1 z.1.2 z.2)
    unfold chord
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=0) (μ:=volume) hc (continuous_const (y:=(1:ℝ)))

theorem mean_mono (hn : 1 < n) {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    mean n a b ≤ mean n c d := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((along_cont hn _ _).intervalIntegrable _ _) ((along_cont hn _ _).intervalIntegrable _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hn).le
  apply Real.rpow_le_rpow (le_max_right _ _) _ (sub_nonneg.mpr hn.le)
  apply max_le_max _ le_rfl
  unfold chord
  nlinarith only [mul_le_mul_of_nonneg_left hac ht.1,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr ht.2)]

theorem mean_nonneg (hn : 1 < n) (a b : ℝ) : 0 ≤ mean n a b :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
    mul_nonneg (zero_lt_one.trans hn).le (Real.rpow_nonneg (le_max_right _ _) _))

theorem mean_self (n a : ℝ) : mean n a a = grad n a := by
  simp [mean,chord]

def bridge (hn : 1 < n) (u v : E) : E :=
  ⟨fun r => mean n (u r) (v r),by
    have hm : Continuous (fun r => (u r,v r)) := u.continuous.prodMk v.continuous
    simpa only [Function.comp_def] using! (mean_cont hn).comp hm⟩

theorem bridge_anti (hn : 1 < n) (hu : Antitone u) (hv : Antitone v) :
    Antitone (bridge hn u v) :=
  fun _ _ h => mean_mono hn (hu h) (hv h)

theorem bridge_nn (hn : 1 < n) (u v : E) (r : Segment) : 0 ≤ bridge hn u v r :=
  mean_nonneg hn _ _

theorem bridge_diag (hn : 1 < n) (hu : ∀ r, 0 ≤ u r) (r : Segment) :
    bridge hn u u r = n*(u r)^(n-1) := by
  change mean n (u r) (u r) = _
  rw [mean_self, grad,max_eq_left (hu r)]

theorem bridge_lim {U : ℕ → E} (hn : 1 < n) (ht : Tendsto U atTop (𝓝 v)) (u : E) :
    Tendsto (fun i => bridge hn (U i) u) atTop (𝓝 (bridge hn v u)) := by
  apply uniform_test
  intro j hj R r hr
  have ht' : Tendsto (fun i => (U (j i) (R i),u (R i))) atTop (𝓝 (v r,u r)) :=
    (eval_moving (ht.comp hj.tendsto_atTop) hr).prodMk_nhds
      (u.continuous.continuousAt.tendsto.comp hr)
  simpa only [bridge,Function.comp_def,ContinuousMap.coe_mk] using!
    (mean_cont hn).continuousAt.tendsto.comp ht'

theorem bridge_bound (hn : 1 < n) (hu : ∀ r, u r ≤ C) (hv : ∀ r, v r ≤ C) :
    ‖bridge hn u v‖ ≤ grad n C := by
  have hc := (mean_self n C).symm
  rw [hc]
  apply (ContinuousMap.norm_le _ (mean_nonneg hn C C)).mpr
  intro r
  rw [Real.norm_eq_abs,abs_of_nonneg (bridge_nn hn _ _ _)]
  exact mean_mono hn (hu r) (hv r)

end Lens
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Lens
variable {T : E →L[ℝ] E} {n c d k L a b C : ℝ}
  {u v f g z w : E}

theorem mean_strict (hn : 1 < n) {a b c d : ℝ} (hac : a ≤ c) (hb : 0 ≤ b) (hbd : b < d) :
    mean n a b < mean n c d := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (along_cont hn _ _).continuousOn (along_cont hn _ _).continuousOn
  · intro t ht
    apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hn).le
    apply Real.rpow_le_rpow (le_max_right _ _) _ (sub_nonneg.mpr hn.le)
    apply max_le_max _ le_rfl
    unfold chord
    nlinarith only [mul_le_mul_of_nonneg_left hac ht.1.le,
      mul_le_mul_of_nonneg_left hbd.le (sub_nonneg.mpr ht.2)]
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp only [grad,chord,zero_mul,add_zero,max_eq_left hb,max_eq_left (hb.trans hbd.le)]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hb hbd (sub_pos.mpr hn)) (zero_lt_one.trans hn)

theorem bridge_strict (hn : 1 < n) (hv : Antitone v) (hu : StrictAnti u) (h : ∀ r, 0 ≤ u r) :
    StrictAnti (bridge hn v u) :=
  fun _ _ hxy => mean_strict hn (hv hxy.le) (h _) (hu hxy)

theorem bridge_edge (hn : 1 < n) (hv : v edge ≤ 0) (hu : u edge = 0) :
    bridge hn v u edge = 0 := by
  have h := mean_mono hn hv hu.le
  rw [mean_self,grad,max_self,Real.zero_rpow (sub_pos.mpr hn).ne',mul_zero] at h
  exact le_antisymm h (bridge_nn hn _ _ _)

def Center (T : E →L[ℝ] E) : Prop :=
  ∀ {h : ℝ} {V z w : E}, StrictAnti V → (∀ r, 0 ≤ V r) → V edge = 0 →
    z axis = 0 → (∀ r, w r = V r*z r) → (∀ r, z r=T w r-h) → z=0 ∧ h=0

def Steep (T : E →L[ℝ] E) (n : ℝ) : Prop :=
  ∀ {c : ℝ} {u f : E}, ProfileLimit T n c u f → StrictAnti u

structure Twin (T : E →L[ℝ] E) (n d : ℝ) (v g : E) : Prop where
  pow : ∀ r, g r = plus n (v r)
  anti : Antitone v
  eq : ∀ r, v r = T g r - d
  tip : v edge ≤ 0

structure Compressed (T : E →L[ℝ] E) (n c k C : ℝ) (u v g : E) : Prop where
  twin : Twin T n (k*c) v g
  matchAxis : v axis = k * u axis
  drop : v edge ≤ -C*(k-1)

def Compression (T : E →L[ℝ] E) (n : ℝ) : Prop :=
  ∀ {c L : ℝ} {u f : E}, ProfileLimit T n c u f → 1 < L →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 < k → k ≤ L → ∃ v g : E, Compressed T n c k C u v g

theorem profile_twin (h : ProfileLimit T n c u f) : Twin T n c u f :=
  ⟨fun r => by rw [h.pow,plus,max_eq_left (h.nn r)],h.anti,h.eq,h.tip.le⟩

theorem twins_equal (hn : 1 < n) (hcenter : Center T) (hst : Steep T n)
    (hu : ProfileLimit T n c u f) (hv : Twin T n d v g) (he : v axis = u axis) :
    v=u ∧ d=c := by
  have htip := bridge_edge hn hv.tip hu.tip
  have hm := bridge_strict hn hv.anti (hst hu) hu.nn
  have hw (r : Segment) : (g-f) r = bridge hn v u r * (v-u) r := by
    change g r - f r = mean n (v r) (u r) * (v r - u r)
    rw [mean_mul hn,hv.pow,(profile_twin hu).pow]
  have heq (r : Segment) : (v-u) r = T (g-f) r - (d-c) := by
    rw [map_sub,ContinuousMap.sub_apply,ContinuousMap.sub_apply,hv.eq,hu.eq]
    ring
  obtain ⟨hz,hh⟩ := hcenter hm (bridge_nn hn v u) htip (sub_eq_zero.mpr he) hw heq
  exact ⟨sub_eq_zero.mp hz,sub_eq_zero.mp hh⟩

theorem axis_pos (hst : Steep T n) (hu : ProfileLimit T n c u f) : 0 < u axis := by
  have h := hst hu (show axis < edge from (show (0:ℝ) < 1 from zero_lt_one))
  rwa [hu.tip] at h

theorem axis_le (hn : 1 < n) (hcenter : Center T) (hst : Steep T n)
    (hsh : Compression T n) (hu : ProfileLimit T n c u f) (hv : ProfileLimit T n d v g) :
    v axis ≤ u axis := by
  by_contra! h
  have h0 := axis_pos hst hu
  let k := v axis / u axis
  have hk : 1 < k := (one_lt_div h0).mpr h
  obtain ⟨C,hC,hc⟩ := hsh hu hk
  obtain ⟨a,b,hb⟩ := hc k hk le_rfl
  obtain ⟨he,_⟩ := twins_equal hn hcenter hst hv hb.twin
    (hb.matchAxis.trans (div_mul_cancel₀ _ h0.ne'))
  have ht := hb.drop
  rw [he,hv.tip] at ht
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hC) (sub_pos.mpr hk)).not_ge ht

theorem unique (hn : 1 < n) (hcenter : Center T) (hst : Steep T n)
    (hsh : Compression T n) : profiles_unique T n := by
  intro c d u v f g hu hv
  exact twins_equal hn hcenter hst hv (profile_twin hu)
    (le_antisymm (axis_le hn hcenter hst hsh hv hu) (axis_le hn hcenter hst hsh hu hv))

end Lens
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Lens
variable {T : E →L[ℝ] E} {n c d k L a b C : ℝ}
  {u v f g z w : E}

open TfcTf000.HalfspacePolarization TfcTf000.PolarizationOrbit
  TfcTf000.PolarizationAlgebra TfcTf000.P2Mass
open scoped RealInnerProductSpace

variable {N : ℕ} {α : ℝ} {e : Space N}

theorem steep (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hn : 1 < n)
    (he : ‖e‖=1) (hT : Samples N α e T) : Steep T n := by
  intro c u f hu
  have hn0 := zero_lt_one.trans hn
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : Parameters.IsAdmissible ⟨N,α,2,4⟩ := by
    have hN0 : (0:ℝ) < N := by linarith
    change 1 ≤ N ∧ 0 < α ∧ α < (N:ℝ) ∧ ((N:ℝ)+α)/(N:ℝ) < 2 ∧
      2*(N:ℝ)*2/((N:ℝ)+α) < 4
    exact ⟨by omega,hα,ha.trans_le hN',(div_lt_iff₀ hN0).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have hf : Antitone f := by
    intro x y hxy
    rw [hu.pow,hu.pow]
    exact Real.rpow_le_rpow (hu.nn y) (hu.anti hxy) hn0.le
  let F : Profile N := fun y => f (coord y)
  have hcont : Continuous F :=
    f.continuous.comp ((continuous_norm.min continuous_const).subtype_mk _)
  have hpos (y : Space N) : 0 ≤ F y := by
    rw [show F y = f (coord y) from rfl,hu.pow]
    exact Real.rpow_nonneg (hu.nn _) _
  have hzero (y : Space N) (hy : y ∉ Metric.ball 0 1) : F y = 0 := by
    have ht : 1 ≤ ‖y‖ := not_lt.mp (fun hy' => hy (by simpa only [Metric.mem_ball,dist_zero_right] using hy'))
    have hco : coord y = edge := Subtype.ext (min_eq_right ht)
    dsimp only [F]
    rw [hco,hu.pow,hu.tip,Real.zero_rpow hn0.ne']
  have hs : HasCompactSupport F := HasCompactSupport.intro
    (isCompact_closedBall (0 : Space N) 1)
    (fun y hy => hzero y (fun hz => hy (Metric.ball_subset_closedBall hz)))
  have hi : Integrable F volume := hcont.integrable_of_hasCompactSupport hs
  let K (r : Segment) (y : Space N) := rieszKernel N α ((r:ℝ) • e-y) * F y
  have hpot (r : Segment) : (∫ y, K r y) = u r + c := by
    rw [hu.eq,sub_add_cancel,hT]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Metric.ball 0 1)
      (f:=K r) (fun y hy => by unfold K; rw [hzero y hy,mul_zero])).symm
  have hmass : 0 < ∫ y, F y := by
    refine lt_of_le_of_ne (integral_nonneg hpos) ?_
    intro hm
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hpos) hi).mp hm.symm
    have hk : (∫ y, K edge y) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with y hy
      change F y = 0 at hy
      unfold K
      rw [hy,mul_zero]
      rfl
    rw [hpot,hu.tip,zero_add] at hk
    exact hu.pos.ne' hk
  have hrow (r : Segment) : Integrable (K r) volume := by
    by_contra hj
    exact (add_pos_of_nonneg_of_pos (hu.nn r) hu.pos).ne'
      ((hpot r).symm.trans (integral_undef hj))
  intro r s hrs
  let t := ((r:ℝ)+(s:ℝ))/2
  have hr0 := r.property.1
  have hrs' : (r:ℝ) < (s:ℝ) := hrs
  have ht : 0 < t := by unfold t; linarith
  have hside : (s:ℝ) • e ∈ side e t := by
    change t < inner ℝ e ((s:ℝ) • e)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    unfold t
    linarith
  have href : reflection e t ((s:ℝ) • e) = (r:ℝ) • e := by
    rw [reflection_apply he,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    unfold t
    module
  have hcenter : F =ᵐ[volume] F ∘ reflection e 0 := by
    filter_upwards with y
    have hh : ‖reflection e 0 y‖ = ‖y‖ := by
      simpa only [reflection,zero_smul,sub_zero,map_zero,add_zero] using
        reflection_sub_norm e 0 y 0
    exact congrArg f (Subtype.ext (congrArg (fun v : ℝ => min v 1) hh.symm))
  have horder : ∀ᵐ z ∂volume, z ∈ side e t → F z ≤ F (reflection e t z) := by
    filter_upwards with z hz
    have hgap := cross_distance_sq_gap he t (0:Space N) z
    simp only [zero_sub,norm_neg,inner_zero_right] at hgap
    have hnorm : ‖reflection e t z‖ ≤ ‖z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have hprod : 0 < 4*t*(inner ℝ e z - t) := mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr hz)
      nlinarith
    exact hf (show coord (reflection e t z) ≤ coord z from min_le_min hnorm le_rfl)
  have hrow' : Integrable (fun y => rieszKernel N α (reflection e t ((s:ℝ) • e) - y) * F y)
      volume := by rw [href]; exact hrow r
  have hlt := riesz_potential_reflection_strict hp hi hmass he ht hside hcenter horder
    (hrow s) hrow'
  change (∫ y, K s y) < ∫ y, rieszKernel N α (reflection e t ((s:ℝ) • e) - y) * F y at hlt
  rw [href] at hlt
  change (∫ y, K s y) < ∫ y, K r y at hlt
  rw [hpot,hpot] at hlt
  exact lt_of_add_lt_add_right hlt

end Lens
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Lens
variable {T : E →L[ℝ] E} {n c d k L a b C : ℝ}
  {u v f g z w : E}


variable {l : ℝ}

structure Jet (T : E →L[ℝ] E) (hn : 1 < n) (c k C l : ℝ) (u v z : E) : Prop where
  norm : ‖z‖ + l = 1
  nn : 0 ≤ l
  anti : Antitone v
  tip : v edge ≤ 0
  tag : ∀ r, l * (v r - u r) = (k-1) * z r
  atAxis : z axis = l * u axis
  atEdge : z edge ≤ -C*l
  eq : ∀ r, z r = T (bridge hn v u * z) r - l*c

theorem makeJet (hn : 1 < n) (hu : ProfileLimit T n c u f) (hk : 1 < k)
    (hv : Compressed T n c k C u v g) : ∃ (l : ℝ) (z : E), Jet T hn c k C l u v z := by
  let d := ‖v-u‖ + (k-1)
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) (sub_pos.mpr hk)
  let z := d⁻¹ • (v-u)
  let l := d⁻¹ * (k-1)
  have hl : 0 < l := mul_pos (inv_pos.mpr hd) (sub_pos.mpr hk)
  have he : bridge hn v u * z = d⁻¹ • (g-f) := by
    ext r
    change mean n (v r) (u r) * (d⁻¹ * (v r-u r)) = d⁻¹ * (g r-f r)
    rw [mul_left_comm, mean_mul hn,hv.twin.pow,(profile_twin hu).pow]
  refine ⟨l,z,?_,hl.le,hv.twin.anti,hv.twin.tip,?_,?_,?_,?_⟩
  · unfold z l
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← mul_add]
    exact inv_mul_cancel₀ hd.ne'
  · intro r
    change d⁻¹ * (k-1) * (v r-u r) = (k-1) * (d⁻¹ * (v r-u r))
    ring
  · change d⁻¹ * (v axis-u axis) = d⁻¹*(k-1)*u axis
    rw [hv.matchAxis]
    ring
  · change d⁻¹ * (v edge-u edge) ≤ -C*(d⁻¹*(k-1))
    rw [hu.tip,sub_zero,mul_left_comm (-C)]
    exact mul_le_mul_of_nonneg_left hv.drop (inv_pos.mpr hd).le
  · intro r
    rw [he,map_smul,map_sub]
    change d⁻¹ * (v r - u r) = d⁻¹ * (T g r - T f r) - d⁻¹*(k-1)*c
    rw [hv.twin.eq,hu.eq]
    ring

theorem axis_max (hu : Antitone u) (r : Segment) : u r ≤ u axis :=
  hu (show axis ≤ r from r.property.1)

theorem cap_both (hu : ProfileLimit T n c u f) (hk : k ≤ 2)
    (hv : Compressed T n c k C u v g) (r : Segment) :
    v r ≤ 2*u axis ∧ u r ≤ 2*u axis := by
  have hh := hu.nn axis
  constructor
  · refine (axis_max hv.twin.anti r).trans ?_
    rw [hv.matchAxis]
    exact mul_le_mul_of_nonneg_right hk hh
  · exact (axis_max hu.anti r).trans (by linarith only [hh])

theorem g_bound (hn : 1 < n) (hu : ProfileLimit T n c u f) (hk : k ≤ 2)
    (hv : Compressed T n c k C u v g) : ‖g‖ ≤ (2*u axis)^n := by
  have h0 := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hu.nn axis)
  apply (ContinuousMap.norm_le _ (Real.rpow_nonneg h0 n)).mpr
  intro r
  rw [Real.norm_eq_abs,hv.twin.pow,plus,abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le (cap_both hu hk hv r).1 h0) (zero_lt_one.trans hn).le

theorem w_bound {hn : 1 < n} (hu : ProfileLimit T n c u f) (hk : k ≤ 2)
    (hv : Compressed T n c k C u v g) (hj : Jet T hn c k C l u v z) :
    ‖bridge hn v u * z‖ ≤ grad n (2*u axis) := by
  have hz : ‖z‖ ≤ 1 := by linarith only [hj.norm,hj.nn]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ?_)
  exact bridge_bound hn (fun r => (cap_both hu hk hv r).1) (fun r => (cap_both hu hk hv r).2)

theorem extract_shift {X W : ℕ → E} {A : ℕ → ℝ}
    (hT : IsCompactOperator T) (hC : 0 < C) (hW : ∀ i, ‖W i‖ ≤ C)
    (hA : Tendsto A atTop (𝓝 a)) (hX : ∀ i r, X i r = T (W i) r - A i) :
    ∃ (j : ℕ → ℕ) (u : E), StrictMono j ∧ Tendsto (X ∘ j) atTop (𝓝 u) := by
  obtain ⟨j,y,hj,ht⟩ := extract_input hT hC hW
  refine ⟨j,y - a • (1:E),hj,?_⟩
  apply (ht.sub ((hA.comp hj.tendsto_atTop).smul
    (tendsto_const_nhds (x:=(1:E))))).congr'
  filter_upwards with i
  ext r
  change T (W (j i)) r - A (j i) * 1 = X (j i) r
  rw [mul_one,hX]
end Lens
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Lens
variable {T : E →L[ℝ] E} {n c d k L a b C : ℝ}
  {u v f g z w : E}


variable {l : ℝ} {K A : ℕ → ℝ} {V G Z : ℕ → E}

theorem jet_limit (hn : 1 < n)
    (hj : ∀ i, Jet T hn c (K i) C (A i) u (V i) (Z i))
    (hK : Tendsto K atTop (𝓝 1)) (hA : Tendsto A atTop (𝓝 l))
    (hV : Tendsto V atTop (𝓝 v)) (hZ : Tendsto Z atTop (𝓝 z)) :
    Jet T hn c 1 C l u v z := by
  constructor
  · exact tendsto_nhds_unique (hZ.norm.add hA) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hj i).norm.symm))
  · exact ge_of_tendsto' hA (fun i => (hj i).nn)
  · intro r s hrs
    exact le_of_tendsto_of_tendsto' (eval_fix hV s) (eval_fix hV r) (fun i => (hj i).anti hrs)
  · exact le_of_tendsto' (eval_fix hV edge) (fun i => (hj i).tip)
  · intro r
    exact tendsto_nhds_unique (hA.mul ((eval_fix hV r).sub_const (u r)))
      ((((hK.sub_const 1).mul (eval_fix hZ r))).congr'
        (Eventually.of_forall fun i => ((hj i).tag r).symm))
  · exact tendsto_nhds_unique (eval_fix hZ axis)
      ((hA.mul_const (u axis)).congr' (Eventually.of_forall fun i => (hj i).atAxis.symm))
  · exact le_of_tendsto_of_tendsto' (eval_fix hZ edge) (hA.const_mul (-C))
      (fun i => (hj i).atEdge)
  · intro r
    have ht := T.continuous.continuousAt.tendsto.comp ((bridge_lim hn hV u).mul hZ)
    exact tendsto_nhds_unique (eval_fix hZ r)
      (((eval_fix ht r).sub (hA.mul_const c)).congr'
        (Eventually.of_forall fun i => ((hj i).eq r).symm))

theorem jet_extract (hn : 1 < n) (hT : IsCompactOperator T) (hst : Steep T n)
    (hu : ProfileLimit T n c u f) (hK : Tendsto K atTop (𝓝 1))
    (hK' : ∀ i, 1 < K i ∧ K i ≤ 2)
    (hv : ∀ i, Compressed T n c (K i) C u (V i) (G i)) :
    ∃ (l : ℝ) (v z : E), Jet T hn c 1 C l u v z := by
  have hu0 := axis_pos hst hu
  choose A Z hj using fun i => makeJet hn hu (hK' i).1 (hv i)
  have hl (i : ℕ) : A i ∈ Icc 0 1 :=
    ⟨(hj i).nn,by linarith only [(hj i).norm,norm_nonneg (Z i)]⟩
  obtain ⟨j,l,hj',_,hl'⟩ := compact_scalar hl
  have hC : 0 < (2*u axis)^n := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨k,v,hk,hV⟩ := extract_shift (X:=V ∘ j) (W:=G ∘ j) hT hC
    (fun i => g_bound hn hu (hK' (j i)).2 (hv (j i)))
    ((hK.comp hj'.tendsto_atTop).mul_const c) (fun i => (hv (j i)).twin.eq)
  let s := j ∘ k
  have hs : StrictMono s := hj'.comp hk
  have ht : Tendsto (A ∘ s) atTop (𝓝 l) := hl'.comp hk.tendsto_atTop
  have hm : 0 < grad n (2*u axis) :=
    mul_pos (zero_lt_one.trans hn) (Real.rpow_pos_of_pos
      (lt_max_of_lt_left (by positivity)) _)
  obtain ⟨m,z,hm',hZ⟩ := extract_shift (X:=Z ∘ s)
    (W:=fun i => bridge hn (V (s i)) u * Z (s i)) hT hm
    (fun i => w_bound hu (hK' (s i)).2 (hv (s i)) (hj (s i)))
    (ht.mul_const c) (fun i => (hj (s i)).eq)
  exact ⟨l,v,z,jet_limit (K:=K ∘ s ∘ m) hn (fun i => hj (s (m i)))
    (hK.comp (hs.comp hm').tendsto_atTop) (ht.comp hm'.tendsto_atTop)
    (hV.comp hm'.tendsto_atTop) hZ⟩

theorem jet_exists (hn : 1 < n) (hT : IsCompactOperator T) (hst : Steep T n)
    (hsh : Compression T n) (hu : ProfileLimit T n c u f) :
    ∃ (C l : ℝ) (v z : E), 0 < C ∧ Jet T hn c 1 C l u v z := by
  obtain ⟨C,hC,h⟩ := hsh hu (show (1:ℝ)<2 by norm_num)
  let K := fun i : ℕ => 1 + 1/((i:ℝ)+1)
  have hK : Tendsto K atTop (𝓝 1) := by
    have hl := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
    rwa [add_zero] at hl
  have hK' (i : ℕ) : 1 < K i ∧ K i ≤ 2 := by
    have hl : 0 < 1/((i:ℝ)+1) := by positivity
    have hr : 1/((i:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold K
    constructor <;> linarith
  choose V G hv using fun i => h (K i) (hK' i).1 (hK' i).2
  obtain ⟨l,v,z,hj⟩ := jet_extract hn hT hst hu hK hK' hv
  exact ⟨C,l,v,z,hC,hj⟩
end Lens
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Lens
variable {T : E →L[ℝ] E} {n c d k L a b C : ℝ}
  {u v f g z w : E}


variable {l : ℝ}

theorem jet_identify {hn : 1 < n} (hcenter : Center T) (hst : Steep T n)
    (hu : ProfileLimit T n c u f) (hj : Jet T hn c 1 C l u v z) :
    0 < l ∧ v=u := by
  have hpos : 0 < l := by
    by_contra! h
    have hl := le_antisymm h hj.nn
    have haxis := hj.atAxis
    rw [hl,zero_mul] at haxis
    have hn' := hj.norm
    have hm := bridge_strict hn hj.anti (hst hu) hu.nn
    have ht := bridge_edge hn hj.tip hu.tip
    obtain ⟨hz,_⟩ := hcenter hm (bridge_nn hn v u) ht haxis
      (fun _ => rfl) hj.eq
    simp only [hz,norm_zero,hl,zero_add,zero_ne_one] at hn'
  refine ⟨hpos,?_⟩
  ext r
  have htag := hj.tag r
  rw [sub_self,zero_mul] at htag
  exact sub_eq_zero.mp ((mul_eq_zero.mp htag).resolve_left hpos.ne')

theorem jacobi (hn : 1 < n) (hT : IsCompactOperator T) (hcenter : Center T)
    (hst : Steep T n) (hsh : Compression T n) : jacobi_unique T n := by
  intro c u f hu h z w he hw hq
  obtain ⟨C,l,v,y,hC,hj⟩ := jet_exists hn hT hst hsh hu
  obtain ⟨hl,rfl⟩ := jet_identify hcenter hst hu hj
  have ha : 0 < y axis := hj.atAxis.symm ▸ mul_pos hl (axis_pos hst hu)
  have hb : y edge < 0 := hj.atEdge.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hC) hl)
  let b := z axis / y axis
  let V := bridge hn v v
  let D := z - b • y
  let W := w - b • (V*y)
  have hD : D axis = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ ha.ne').symm
  have hW (r : Segment) : W r = V r * D r := by
    have hwr : w r = V r * z r := by unfold V; rw [bridge_diag hn hu.nn,hw]
    change w r - b*(V r * y r) = V r * (z r - b*y r)
    rw [hwr]
    ring
  have heq (r : Segment) : D r = T W r - (h-b*(l*c)) := by
    unfold W
    rw [map_sub,map_smul]
    change z r - b*y r = T w r - b*T (bridge hn v v * y) r - (h-b*(l*c))
    rw [hq,hj.eq]
    ring
  obtain ⟨hd,hh⟩ := hcenter (bridge_strict hn hu.anti (hst hu) hu.nn)
    (bridge_nn hn v v) (bridge_edge hn hu.tip.le hu.tip) hD hW heq
  have hx := congrArg (fun d : E => d edge) hd
  change z edge - b*y edge = 0 at hx
  rw [he,zero_sub,neg_eq_zero] at hx
  have hb' := (mul_eq_zero.mp hx).resolve_right hb.ne
  unfold D at hd
  rw [hb',zero_smul,sub_zero] at hd
  rw [hb',zero_mul,sub_zero] at hh
  exact ⟨hd,hh⟩

end Lens
end Transfer031
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Transfer031

def Rigid (N : ℕ) (α n : ℝ) : Prop :=
  ∀ {e : Space N} {T : E →L[ℝ] E}, ‖e‖ = 1 → Samples N α e T → IsCompactOperator T →
    profiles_unique T n ∧ jacobi_unique T n

theorem rigid_of_two {N : ℕ} {α n : ℝ}
    (hN : 2 ≤ N) (hα : 0 < α) (ha : α < 2) (hn : 1 < n)
    (hcenter : ∀ {e : Space N} {T : E →L[ℝ] E}, ‖e‖=1 → Samples N α e T → Lens.Center T)
    (hsh : ∀ {e : Space N} {T : E →L[ℝ] E}, ‖e‖=1 → Samples N α e T → Lens.Compression T n) :
    Rigid N α n := by
  intro e T he hT hk
  have hst : Lens.Steep T n := Lens.steep hN hα ha hn he hT
  exact ⟨Lens.unique hn (hcenter he hT) hst (hsh he hT),
    Lens.jacobi hn hk (hcenter he hT) hst (hsh he hT)⟩

namespace Strict

def target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {v : Profile m.N}
    (hu : target m.N m.alpha m.p m.q v) : IsGroundState m v := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem target_of_ground {m : Parameters} {v : Profile m.N} (hv : IsGroundState m v) :
    target m.N m.alpha m.p m.q v := by
  obtain ⟨_,⟨⟨h2,hq⟩,hpos,hn,he⟩,⟨_,_,hP⟩,hmin⟩ := hv
  rw [pohozaev_eq_localEnergy] at hP
  refine ⟨⟨h2,hq,hn,hP⟩,hpos,he,?_⟩
  rintro w ⟨hw2,hwq,hwn,hwP⟩
  apply hmin w
  exact ⟨⟨hw2,hwq⟩,hwn,(pohozaev_eq_localEnergy m w).trans hwP⟩


theorem width {N : ℕ} {α q : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (ha : α < min 2 (N:ℝ)) (hq : 4*(N:ℝ)/((N:ℝ)+α) < q) (hq' : q < 4)
    (hr : ∀ {n : ℝ}, 1 < n → Rigid N α n) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ, 2 < p → p < 2+d →
      (∃ u : Profile N, target N α p q u) ∧
        (∀ u v : Profile N, target N α p q u → target N α p q v →
          ∃ a : Space N, ∀ᵐ x ∂volume, u x = v (x-a)) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith only [hN']
  have haN := (lt_min_iff.mp ha).2
  have hq2 : 2 < q := lt_trans ((lt_div_iff₀ (by positivity)).mpr
    (show 2*((N:ℝ)+α) < 4*(N:ℝ) by linarith only [haN])) hq
  have hq4 : 2 < q*((N:ℝ)+α)/(2*(N:ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp hq]
  obtain ⟨e,T,η,C,he,hT,hk,hη,hC,hstate⟩ := occupied_data hN hα ha hq hq'
  obtain ⟨hpr,hjac⟩ := hr (Scalar.n_gt le_rfl hq2 hq') he hT hk
  obtain ⟨τ,hτ,huniq⟩ := state_unique hq2 hq' hC hk hpr hjac
  refine ⟨min η (min τ (q*((N:ℝ)+α)/(2*(N:ℝ))-2)),
    lt_min hη (lt_min hτ (sub_pos.mpr hq4)),?_⟩
  intro p hp hp'
  obtain ⟨hη',hrest⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hp')
  obtain ⟨hτ',hp2⟩ := lt_min_iff.mp hrest
  have hadm : Parameters.IsAdmissible ⟨N,α,p,q⟩ := by
    change 1 ≤ N ∧ 0 < α ∧ α < (N:ℝ) ∧ ((N:ℝ)+α)/(N:ℝ) < p ∧
      2*(N:ℝ)*p/((N:ℝ)+α) < q
    refine ⟨by omega,hα,haN,lt_trans ((div_lt_iff₀ hn).mpr (by linarith only [haN])) hp,?_⟩
    have hpp : p < q*((N:ℝ)+α)/(2*(N:ℝ)) := by linarith only [hp2]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(lt_div_iff₀ (by positivity)).mp hpp]
  obtain ⟨u,hu⟩ := Direct057.ground_exists hadm
  refine ⟨⟨u,target_of_ground hu⟩,?_⟩
  intro v w hv hw
  by_contra hne
  obtain ⟨c,d,x,y,hx,hy,hxy⟩ := hstate p hp (by linarith only [hη']) v w
    (ground_from_target hadm hv) (ground_from_target hadm hw) hne
  exact hxy (huniq p hp (by linarith only [hτ']) c d x y hx hy)

end Strict
end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal RealInnerProductSpace
open TfcTf000

noncomputable section
namespace Transfer031

variable {N : ℕ} {α : ℝ} {e : Space N}

theorem coord_cont : Continuous (@coord N) :=
  (continuous_norm.min continuous_const).subtype_mk _

theorem coord_scale (s : ℝ) (hs : 0 ≤ s) (y : Space N) :
    coord (s • y) = clamp (s*‖y‖) := by
  apply Subtype.ext
  rw [clamp_pos (mul_nonneg hs (norm_nonneg _))]
  change min ‖s • y‖ 1 = min (s*‖y‖) 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]

theorem coord_in {y : Space N} (hy : y ∈ Metric.ball (0 : Space N) 1) :
    (coord y : ℝ) = ‖y‖ := min_eq_left (mem_ball_zero_iff.mp hy).le

theorem coord_out {y : Space N} (hy : y ∉ Metric.ball (0 : Space N) 1) :
    coord y = edge := by
  apply Subtype.ext
  exact min_eq_right (le_of_not_gt (fun hx => hy (mem_ball_zero_iff.mpr hx)))

theorem capped_ball_covariance (f : E) (hf : f edge = 0) {t C r : ℝ} (ht : 1 ≤ t) :
    ballPotential N α e (compProfile f t C) r =
      C*(t^α)⁻¹ * ballPotential N α e f (t*r) := by
  have htp : 0 < t := zero_lt_one.trans_le ht
  let B : Set (Space N) := Metric.ball 0 1
  let F := B.indicator (fun y : Space N => f (coord y))
  let K := rieszKernel N α
  have htmem (y : Space N) (hy : t • y ∈ B) : y ∈ B := by
    change t • y ∈ Metric.ball (0 : Space N) 1 at hy
    have h := mem_ball_zero_iff.mp hy
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos htp] at h
    exact mem_ball_zero_iff.mpr ((le_mul_of_one_le_left (norm_nonneg y) ht).trans_lt h)
  have hF (y : Space N) :
      B.indicator (fun y => K (r • e-y)*(compProfile f t C) (coord y)) y =
        C*(K (r • e-y)*F (t • y)) := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      change K (r • e-y)*(C*f (clamp (t*(coord y:ℝ)))) = _
      rw [coord_in hy,← coord_scale t htp.le y]
      by_cases hty : t • y ∈ B
      · unfold F
        rw [indicator_of_mem hty]
        ring
      · unfold F
        rw [indicator_of_notMem hty,coord_out hty,hf]
        simp
    · unfold F
      rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (htmem y h))]
      simp
  have hI : (∫ y : Space N, K ((t*r) • e-y)*F y) = ballPotential N α e f (t*r) := by
    unfold ballPotential
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ B
    · simp [F,K,B,hy]
    · unfold F
      rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  unfold ballPotential
  rw [← integral_indicator measurableSet_ball]
  change (∫ y : Space N, B.indicator (fun y => K (r • e-y)*(compProfile f t C) (coord y)) y) = _
  simp_rw [hF]
  rw [integral_const_mul]
  have hsc := scale_convolution α (R:=t⁻¹) (inv_pos.mpr htp) F (r • e)
  simp only [inv_inv,smul_smul,Real.inv_rpow htp.le] at hsc
  change (∫ y : Space N, K (r • e-y)*F (t • y)) =
    (t^α)⁻¹ * ∫ y : Space N, K ((t*r) • e-y)*F y at hsc
  rw [hsc,hI]
  simp only [ballPotential, mul_assoc]

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal RealInnerProductSpace
open TfcTf000

noncomputable section
namespace Transfer031

variable {N : ℕ} {α : ℝ} {e : Space N}

theorem ballPotential_integrable (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (e : Space N) (f : E) (r : ℝ) :
    IntegrableOn (fun y => rieszKernel N α (r • e-y)*f (coord y)) (Metric.ball 0 1) := by
  let B : Set (Space N) := Metric.ball 0 1
  let F := B.indicator (fun y : Space N => f (coord y))
  have hf : Continuous (fun y : Space N => f (coord y)) := f.continuous.comp coord_cont
  have hm : Measurable F := hf.measurable.indicator measurableSet_ball
  have hc : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall (0 : Space N) 1)
    (fun _ hy => indicator_of_notMem (fun z => hy (ball_subset_closedBall z)) _)
  have hBound : ∀ᵐ y ∂lebesgue N, ‖F y‖ ≤ ‖f‖ := by
    filter_upwards [] with y
    by_cases hy : y ∈ B
    · rw [show F y = f (coord y) from indicator_of_mem hy _]
      exact f.norm_coe_le_norm _
    · rw [show F y = 0 from indicator_of_notMem hy _, norm_zero]
      exact norm_nonneg _
  have hi := rieszKernel_convolution_integrable_of_bounded_compact_density hN hα hαN
    hm.aestronglyMeasurable hc hBound (r • e)
  apply hi.integrableOn.congr_fun _ measurableSet_ball
  intro y hy
  dsimp only
  rw [show F y = f (coord y) from indicator_of_mem hy _]

theorem outside_ray_ne (he : ‖e‖ = 1) {s : ℝ} (hs : 1 ≤ s)
    {y : Space N} (hy : ‖y‖ < 1) : s • e-y ≠ 0 := by
  intro h
  have hz := congrArg norm (sub_eq_zero.mp h)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hs),he,mul_one] at hz
  linarith

theorem outside_kernel_le (hα : 0 < α) (hαN : α < N) (he : ‖e‖ = 1)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) {y : Space N} (hy : ‖y‖ < 1) :
    rieszKernel N α (t • e-y) ≤ rieszKernel N α (s • e-y) := by
  have ht := hs.trans hst
  have h0s := zero_le_one.trans hs
  have h0t := zero_le_one.trans ht
  have hinner := real_inner_le_norm e y
  rw [he,one_mul] at hinner
  have hprod := mul_nonneg (sub_nonneg.mpr hst)
    (show 0 ≤ t+s-2*inner ℝ e y by linarith)
  have hnorm : ‖s • e-y‖ ≤ ‖t • e-y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [norm_ray_diff (y:=y) he h0s h0t]
  rw [rieszKernel_eq_of_ne_zero N α (outside_ray_ne he ht hy),
    rieszKernel_eq_of_ne_zero N α (outside_ray_ne he hs hy)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (outside_ray_ne he hs hy)) hnorm
      (sub_nonpos.mpr hαN.le)) (rieszConstant_pos hα hαN).le

theorem outside_ballPotential_le (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (he : ‖e‖ = 1) {f : E} (hf : ∀ r, 0 ≤ f r) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) :
    ballPotential N α e f t ≤ ballPotential N α e f s := by
  unfold ballPotential
  apply integral_mono_ae (ballPotential_integrable hN hα hαN e f t)
    (ballPotential_integrable hN hα hαN e f s)
  exact (ae_restrict_mem measurableSet_ball).mono (fun y hy =>
    mul_le_mul_of_nonneg_right
      (outside_kernel_le hα hαN he hs hst (mem_ball_zero_iff.mp hy)) (hf (coord y)))

theorem negative_power_loss {q x y M : ℝ} (hq : q < 0) (hx : 0 < x)
    (hxy : x ≤ y) (hyM : y ≤ M) :
    (-q * M^(q-1))*(y-x) ≤ x^q-y^q := by
  rcases eq_or_lt_of_le hxy with heq|hlt
  · simp [heq]
  obtain ⟨w,hw,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^q)
    (fun z : ℝ => q*z^(q-1)) hlt
    (fun z hz => (Real.continuousAt_rpow_const z q (Or.inl (hx.trans_le hz.1).ne')).continuousWithinAt)
    (fun z hz => Real.hasDerivAt_rpow_const (Or.inl (hx.trans hz.1).ne'))
  have h1 := Real.rpow_le_rpow_of_nonpos (hx.trans hw.1) (hw.2.le.trans hyM)
    (show q-1 ≤ 0 by linarith)
  have h2 := mul_le_mul_of_nonpos_left h1 hq.le
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy)
  have h4 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
  linarith

theorem positive_power_gain {q L k : ℝ} (hq : 0 < q) (hk : 1 < k) (hkL : k ≤ L) :
    (q*min 1 (L^(q-1)))*(k-1) ≤ k^q-1 := by
  obtain ⟨w,hw,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^q)
    (fun z : ℝ => q*z^(q-1)) hk
    (fun z hz => (Real.continuousAt_rpow_const z q
      (Or.inl (zero_lt_one.trans_le hz.1).ne')).continuousWithinAt)
    (fun z hz => Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hz.1).ne'))
  have hx : min 1 (L^(q-1)) ≤ w^(q-1) := by
    by_cases h : 0 ≤ q-1
    · refine (min_le_left _ _).trans ?_
      simpa only [one_rpow] using Real.rpow_le_rpow zero_le_one hw.1.le h
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hw.1) (hw.2.le.trans hkL) (le_of_not_ge h))
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hq.le)
    (sub_nonneg.mpr hk.le)
  have h2 := (eq_div_iff (sub_ne_zero.mpr hk.ne')).mp hslope
  rw [one_rpow] at h2
  linarith

end Transfer031
end
end

section
open MeasureTheory Metric Set Filter Function Topology Real
open scoped ENNReal RealInnerProductSpace
open TfcTf000

noncomputable section
namespace Transfer031

variable {N : ℕ} {α : ℝ} {e : Space N}

def edgeGain (N : ℕ) (α L : ℝ) : ℝ :=
  rieszConstant N α * ((N:ℝ)-α) * (L+1)^(α-(N:ℝ)-1)/(2*(L+1))

theorem edgeGain_pos (hα : 0 < α) (hαN : α < N) {L : ℝ} (hL : 1 ≤ L) :
    0 < edgeGain N α L := by
  have hC := rieszConstant_pos hα hαN
  have hNα := sub_pos.mpr hαN
  have hLp : 0 < L+1 := by linarith
  unfold edgeGain
  positivity

theorem outside_kernel_gain (hα : 0 < α) (hαN : α < N) (he : ‖e‖ = 1)
    {t L : ℝ} (ht : 1 ≤ t) (htL : t ≤ L) {y : Space N} (hy : ‖y‖ ≤ (1:ℝ)/2) :
    edgeGain N α L*(t-1) ≤ rieszKernel N α (e-y)-rieszKernel N α (t • e-y) := by
  let x := ‖e-y‖
  let z := ‖t • e-y‖
  let M := L+1
  let q := α-(N:ℝ)
  have hLp : 0 < M := by dsimp [M]; linarith
  have hy1 : ‖y‖ < 1 := by linarith
  have hne1 : e-y ≠ 0 := by simpa only [one_smul] using outside_ray_ne he le_rfl hy1
  have hnet := outside_ray_ne he ht hy1
  have hx : 0 < x := norm_pos_iff.mpr hne1
  have hz : 0 < z := norm_pos_iff.mpr hnet
  have hq : q < 0 := sub_neg.mpr hαN
  have hi := real_inner_le_norm e y
  rw [he,one_mul] at hi
  have hdiff : z^2-x^2 = (t-1)*(t+1-2*inner ℝ e y) := by
    simpa only [x,z,one_smul] using
      norm_ray_diff (y:=y) he zero_le_one (zero_le_one.trans ht)
  have hdiff' : t-1 ≤ z^2-x^2 := by
    have h := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ t+1-2*inner ℝ e y by linarith) (sub_nonneg.mpr ht)
    simpa only [mul_one, hdiff] using h
  have hxz : x ≤ z := (sq_le_sq₀ hx.le hz.le).mp (by linarith)
  have hzM : z ≤ M := by
    have h := norm_sub_le (t • e) y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht),he,mul_one] at h
    dsimp [z,M]
    linarith
  have hsum : z+x ≤ 2*M := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hxz)
  have hgain : (t-1)/(2*M) ≤ z-x :=
    (div_le_iff₀ (mul_pos (by norm_num : 0 < (2:ℝ)) hLp)).mpr (by nlinarith [hdiff',hmul])
  have hP : 0 ≤ -q*M^(q-1) := mul_nonneg (neg_nonneg.mpr hq.le) (Real.rpow_nonneg hLp.le _)
  have hC := rieszConstant_pos hα hαN
  have hpp := (mul_le_mul_of_nonneg_left hgain hP).trans (negative_power_loss hq hx hxz hzM)
  rw [rieszKernel_eq_of_ne_zero N α hne1, rieszKernel_eq_of_ne_zero N α hnet, ← mul_sub]
  change edgeGain N α L*(t-1) ≤ rieszConstant N α*(x^q-z^q)
  calc
    _ = rieszConstant N α * ((-q*M^(q-1))*((t-1)/(2*M))) := by
      unfold edgeGain M q
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpp hC.le

theorem coord_zero : coord (0 : Space N) = axis := by
  apply Subtype.ext
  simp [coord,axis]

theorem ballPotential_gap (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < N)
    (he : ‖e‖ = 1) {f : E} (hf : ∀ r, 0 ≤ f r) (hf0 : 0 < f axis)
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → t ≤ L →
      C*(t-1) ≤ ballPotential N α e f 1 - ballPotential N α e f t := by
  let f₀ := f axis / 2
  have hf₀ : 0 < f₀ := by dsimp [f₀]; positivity
  have hfun : Continuous (fun y : Space N => f (coord y)) := f.continuous.comp coord_cont
  have hopen : IsOpen {y : Space N | f₀ < f (coord y)} := isOpen_lt continuous_const hfun
  have h0 : (0 : Space N) ∈ {y : Space N | f₀ < f (coord y)} := by
    change f₀ < f (coord (0 : Space N))
    rw [coord_zero]
    dsimp [f₀]
    linarith
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let r := min δ (1/2:ℝ)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hr' : r ≤ (1:ℝ)/2 := min_le_right _ _
  let B : Set (Space N) := Metric.ball 0 1
  let S : Set (Space N) := Metric.ball 0 r
  have hSB : S ⊆ B := ball_subset_ball (by linarith)
  have hSδ : S ⊆ Metric.ball 0 δ := ball_subset_ball (min_le_left _ _)
  have hm : 0 < (volume S).toReal := ENNReal.toReal_pos
    (measure_ball_pos (volume : Measure (Space N)) 0 hr).ne'
    (measure_ball_lt_top (μ:=(volume : Measure (Space N))) (x:=0) (r:=r)).ne
  let A := edgeGain N α L
  have hA : 0 < A := edgeGain_pos hα hαN hL
  refine ⟨(volume S).toReal*(A*f₀),by positivity,?_⟩
  intro t ht htL
  let D := fun y : Space N => rieszKernel N α ((1:ℝ) • e-y)*f (coord y) -
    rieszKernel N α (t • e-y)*f (coord y)
  have hD : IntegrableOn D B := (ballPotential_integrable hN hα hαN e f 1).sub
    (ballPotential_integrable hN hα hαN e f t)
  have hDnn : 0 ≤ᵐ[volume.restrict B] D := (ae_restrict_mem measurableSet_ball).mono
    (fun y hy => sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (outside_kernel_le hα hαN he le_rfl ht (mem_ball_zero_iff.mp hy)) (hf (coord y))))
  have hDs : IntegrableOn D S := hD.mono_set hSB
  have hconst : IntegrableOn (fun _ : Space N => (A*f₀)*(t-1)) S := by
    let : IsFiniteMeasure ((volume : Measure (Space N)).restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    exact integrable_const _
  have hbound : ∀ᵐ y ∂(volume : Measure (Space N)).restrict S, (A*f₀)*(t-1) ≤ D y :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy => by
      have hy' : ‖y‖ ≤ (1:ℝ)/2 := (mem_ball_zero_iff.mp hy).le.trans hr'
      have hD' := outside_kernel_gain hα hαN he ht htL hy'
      have hfy : f₀ ≤ f (coord y) := (hsub (hSδ hy)).le
      have hA' : 0 ≤ A*(t-1) := mul_nonneg hA.le (sub_nonneg.mpr ht)
      dsimp [D]
      rw [one_smul,← sub_mul]
      calc
        _ = (A*(t-1))*f₀ := by ring
        _ ≤ (A*(t-1))*f (coord y) := mul_le_mul_of_nonneg_left hfy hA'
        _ ≤ _ := mul_le_mul_of_nonneg_right hD' (hf (coord y))
  have h1 := integral_mono_ae hconst hDs hbound
  have h2 := setIntegral_le_integral (s:=S) hD.integrable hDnn
  rw [Measure.restrict_restrict measurableSet_ball,inter_eq_left.mpr hSB] at h2
  rw [setIntegral_const,smul_eq_mul] at h1
  have h3 : (∫ y in B, D y) = ballPotential N α e f 1 - ballPotential N α e f t :=
    integral_sub (ballPotential_integrable hN hα hαN e f 1)
      (ballPotential_integrable hN hα hαN e f t)
  rw [← h3, mul_assoc]
  exact h1.trans h2

end Transfer031
end
end

end Tf031Proof
