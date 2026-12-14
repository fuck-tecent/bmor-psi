import Conjectures.Tfc.Tf057Part05.Direct
import Conjectures.Tfc.Tf004.SolutionPotential
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.V2K3

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}
variable {a : Parameters}

def coreMeasure (N : ℕ) (R : ℝ) : Measure (Space N) :=
  volume.restrict (ball 0 R)

theorem core_pos {R : ℝ} (hR : 0 < R) : coreMeasure N R ≠ 0 := by
  intro h
  have hc := congrArg (fun ν : Measure (Space N) => ν Set.univ) h
  simp [coreMeasure] at hc
  exact (measure_ball_pos volume (0 : Space N) hR).ne' hc

instance core_finite (N : ℕ) (R : ℝ) : IsFiniteMeasure (coreMeasure N R) := by
  constructor
  rw [coreMeasure, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

theorem scale_int {r : ℝ} (hr : 0 < r) (f : Space N → ℝ) :
    (∫ x : Space N, f (r⁻¹ • x)) = r^(N:ℝ) * ∫ x, f x := by
  simpa only [Real.rpow_natCast, Space, finrank_euclideanSpace_fin,smul_eq_mul] using
    (volume : Measure (Space N)).integral_comp_inv_smul_of_nonneg f hr.le

theorem riesz_scale {r : ℝ} (hr : 0 < r) (α c : ℝ) :
    let K := fun x : Space N => if x = 0 then 0 else c * ‖x‖^(α-(N:ℝ))
    ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x := by
  intro K x
  by_cases hx : x = 0
  · simp [hx,K]
  · have hne := smul_ne_zero hr.ne' hx
    simp only [K,ite_eq_right hne,ite_eq_right hx,norm_smul,Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg _)]
    ring

abbrev Segment := Icc (0:ℝ) 1
abbrev E := C(Segment,ℝ)

def expo (p : ℝ) (w : E) : E := NormedSpace.exp (p • w)

theorem expo_apply (p : ℝ) (w : E) (x : Segment) :
    expo p w x = Real.exp (p*w x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (by change Continuous (fun f : E => f x); fun_prop) (p • w)

theorem expo_analytic (p : ℝ) (w : E) : AnalyticAt ℝ (expo p) w :=
  (NormedSpace.exp_analytic (𝕂:=ℝ) (p • w)).comp
    (f:=fun u : E => p • u) (analyticAt_id.const_smul (c:=p))

theorem expo_deriv (p : ℝ) (w : E) :
    HasFDerivAt (expo p) (ContinuousLinearMap.mul ℝ E (p • expo p w)) w := by
  have h := (hasFDerivAt_exp (𝕂:=ℝ) (x:=p • w)).comp w
    ((hasFDerivAt_id (𝕜:=ℝ) w).const_smul p)
  have he : (NormedSpace.exp (p • w) • (1 : E →L[ℝ] E)).comp
      (p • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.mul ℝ E (p • expo p w) := by
    ext v x
    change expo p w x * (p * v x) = p * expo p w x * v x
    ring
  rw [he] at h
  exact h


def coord (x : Space N) : Segment :=
  ⟨min ‖x‖ 1,le_min (norm_nonneg x) zero_le_one,min_le_right _ _⟩

theorem coord_cont : Continuous (coord (N:=N)) :=
  (continuous_norm.min continuous_const).subtype_mk _

def ray (e : Space N) (r : Segment) := (r:ℝ) • e

theorem ray_cont (e : Space N) : Continuous (ray e) :=
  continuous_subtype_val.smul continuous_const

theorem ray_norm {e : Space N} (he : ‖e‖ = 1) (r : Segment) :
    ‖ray e r‖ = (r:ℝ) := by
  rw [ray,norm_smul,Real.norm_of_nonneg r.property.1,he,mul_one]

theorem coord_ray {e : Space N} (he : ‖e‖ = 1) (r : Segment) :
    coord (ray e r) = r := by
  apply Subtype.ext
  change min ‖ray e r‖ 1 = (r:ℝ)
  rw [ray_norm he,min_eq_left r.property.2]

theorem ray_closed {e : Space N} (he : ‖e‖ = 1) (r : Segment) :
    ray e r ∈ closedBall (0:Space N) 1 := by
  rw [mem_closedBall,dist_zero_right,ray_norm he]
  exact r.property.2

theorem core_closed (hN : 1 ≤ N) :
    coreMeasure N 1 = volume.restrict (closedBall (0:Space N) 1) := by
  let : NeZero N := ⟨by omega⟩
  apply Measure.restrict_congr_set
  have hs : ∀ᵐ x : Space N ∂volume, x ∉ sphere (0:Space N) 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Space N) 1
  filter_upwards [hs] with x hx
  rw [← closedBall_sdiff_ball] at hx
  exact ⟨fun h => ball_subset_closedBall h,fun h => not_not.mp fun h' => hx ⟨h,h'⟩⟩

def V (a : Parameters) (f : E) (x : Space a.N) :=
  ∫ y, rieszKernel a.N a.alpha (x-y) * f (coord y) ∂coreMeasure a.N 1

theorem Vcompact (ha : a.IsAdmissible) (f : ℕ → E) {B : ℝ} (hb : 0 < B)
    (hf : ∀ n, ‖f n‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : Space a.N → ℝ), StrictMono σ ∧
      ContinuousOn v (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => V a (f (σ n))) v atTop (closedBall 0 1) := by
  have hm (n : ℕ) : Measurable (fun y : Space a.N => f n (coord y)) ∧
      ∀ x ∈ closedBall (0:Space a.N) 1, |f n (coord x)| ≤ B :=
    ⟨((f n).continuous.comp coord_cont).measurable,fun x _ =>
      (Real.norm_eq_abs _ ▸ (f n).norm_coe_le_norm (coord x)).trans (hf n)⟩
  unfold V
  rw [core_closed ha.1]
  exact (Conjectures.Tfc.V2K3 a.N a.alpha ha.1 ha.alpha_pos ha.alpha_lt_N
    (fun n y => f n (coord y)) B hb hm).1

theorem Vcont (ha : a.IsAdmissible) (f : E) :
    ContinuousOn (V a f) (closedBall 0 1) := by
  obtain ⟨σ,v,_,hv,ht⟩ := Vcompact ha (fun _ => f) (show 0 < ‖f‖ + 1 by positivity)
    (fun _ => le_add_of_nonneg_right zero_le_one)
  apply hv.congr
  intro x hx
  exact tendsto_nhds_unique tendsto_const_nhds (ht.tendsto_at hx)

theorem Vrow (ha : a.IsAdmissible) (x : Space a.N) :
    Integrable (fun y => rieszKernel a.N a.alpha (x-y)) (coreMeasure a.N 1) := by
  let D := ball (0:Space a.N) (‖x‖+1)
  let e := fun y => x-y
  have hsub : ball (0:Space a.N) 1 ⊆ e ⁻¹' D := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((norm_sub_le x y).trans_lt
      (add_lt_add_right (mem_ball_zero_iff.mp hy) _))
  have hm : MeasurePreserving e (volume.restrict (e ⁻¹' D)) (volume.restrict D) :=
    (Measure.measurePreserving_sub_left volume x).restrict_preimage measurableSet_ball
  have hi : IntegrableOn (fun y => rieszKernel a.N a.alpha (x-y)) (e ⁻¹' D) volume :=
    hm.integrable_comp_of_integrable
      (rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (‖x‖+1))
  exact hi.mono_set hsub

theorem Vint (ha : a.IsAdmissible) (x : Space a.N) (f : E) :
    Integrable (fun y => rieszKernel a.N a.alpha (x-y) * f (coord y)) (coreMeasure a.N 1) :=
  (Vrow ha x).mul_bdd (f.continuous.comp coord_cont).aestronglyMeasurable
    (Eventually.of_forall fun y => f.norm_coe_le_norm (coord y))

theorem Vbound (ha : a.IsAdmissible) (x : Space a.N) (f : E) :
    ‖V a f x‖ ≤ V a 1 x * ‖f‖ := by
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hi := Vrow ha x
  unfold V
  simp only [ContinuousMap.one_apply,mul_one]
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (Vint ha x f).norm (hi.mul_const _) ?_)
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hn _)

def Samples (a : Parameters) (e : Space a.N) (T : E →L[ℝ] E) : Prop :=
  ∀ f r, T f r = V a f (ray e r)

theorem exists_T (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1) :
    ∃ T : E →L[ℝ] E, Samples a e T := by
  let B : E →ₗ[ℝ] E := {
    toFun := fun f => ⟨fun r => V a f (ray e r),
      (Vcont ha f).comp_continuous (ray_cont e) (ray_closed he)⟩
    map_add' := by
      intro f g
      ext r
      change V a (f+g) (ray e r) = V a f (ray e r) + V a g (ray e r)
      unfold V
      simp only [ContinuousMap.add_apply,mul_add]
      rw [integral_add (Vint ha _ f) (Vint ha _ g)]
    map_smul' := by
      intro c f
      ext r
      change V a (c • f) (ray e r) = c * V a f (ray e r)
      unfold V
      simp only [ContinuousMap.smul_apply,smul_eq_mul, mul_left_comm _ c,integral_const_mul] }
  have hnorm : ∀ f, ‖B f‖ ≤ ‖B 1‖ * ‖f‖ := by
    intro f
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro r
    exact (Vbound ha (ray e r) f).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((B 1).norm_coe_le_norm r)) (norm_nonneg _))
  exact ⟨B.mkContinuous ‖B 1‖ hnorm,fun _ _ => rfl⟩

theorem compact_T (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (hT : Samples a e T) : IsCompactOperator T := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr
  apply IsSeqCompact.isCompact
  intro z hz
  have happ (n : ℕ) : ∃ f : E, ‖f‖ ≤ 1 ∧ dist (z n) (T f) < 1 / ((n:ℝ)+1) := by
    obtain ⟨y,⟨f,hf,rfl⟩,hd⟩ := mem_closure_iff.mp (hz n) (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨f,by simpa only [mem_closedBall,dist_zero_right] using hf,hd⟩
  choose f hf hd using happ
  obtain ⟨σ,v,hσ,hv,ht⟩ := Vcompact ha f zero_lt_one hf
  let g : E := ⟨fun r => v (ray e r),hv.comp_continuous (ray_cont e) (ray_closed he)⟩
  have hlim : Tendsto (fun n => T (f (σ n))) atTop (𝓝 g) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
    intro r
    rw [hT]
    exact hn _ (ray_closed he r)
  refine ⟨g,?_,σ,hσ,?_⟩
  · exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
      subset_closure ⟨f (σ n),by simpa only [mem_closedBall,dist_zero_right] using hf (σ n),rfl⟩)
  · have hdist : Tendsto (fun n => dist (z n) (T (f n))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (hd n).le)
    rw [tendsto_iff_dist_tendsto_zero]
    have hs := (hdist.comp hσ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hlim)
    rw [zero_add] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => dist_nonneg) (fun n => dist_triangle _ _ _)


variable {R : ℝ}
def index (R : ℝ) (x : Space N) : Segment := coord (R⁻¹ • x)

theorem index_cont (R : ℝ) : Continuous (index (N:=N) R) :=
  coord_cont.comp (show Continuous (fun x : Space N => R⁻¹ • x) by fun_prop)

theorem unit_mem (hr : 0 < R) (x : Space N) :
    R⁻¹ • x ∈ ball (0:Space N) 1 ↔ x ∈ ball 0 R := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_lt_iff₀ hr,mul_one]

theorem index_norm (hr : 0 < R) {x : Space N} (hx : x ∈ ball (0:Space N) R) :
    (index R x : ℝ) = ‖R⁻¹ • x‖ :=
  min_eq_left (mem_ball_zero_iff.mp ((unit_mem hr x).mpr hx)).le

theorem forall_of_ae (hN : 1 ≤ N) (hr : 0 < R) {P : Segment → Prop}
    (hc : IsClosed {r | P r}) (h : ∀ᵐ x ∂coreMeasure N R, P (index R x)) :
    ∀ r, P r := by
  let : NeZero N := ⟨by omega⟩
  have hh : IsClosed {x : Space N | P (index R x)} := hc.preimage (index_cont R)
  have hb : ball (0:Space N) R ⊆ {x | P (index R x)} := by
    intro x hx
    by_contra hbad
    let U := ball (0:Space N) R ∩ {x | P (index R x)}ᶜ
    have ho : IsOpen U := isOpen_ball.inter hh.isOpen_compl
    obtain ⟨y,⟨hy,hn⟩,hh'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ho.measure_pos volume ⟨x,hx,hbad⟩).ne' (ae_restrict_of_ae
        ((ae_restrict_iff' measurableSet_ball).mp h))
    exact hn (hh' hy)
  have hcl := closure_minimal hb hh
  rw [closure_ball _ hr.ne'] at hcl
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  intro r
  have hray : R • ray e r ∈ closedBall (0:Space N) R := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,ray_norm he]
    exact mul_le_of_le_one_right hr.le r.property.2
  have hp : P (index R (R • ray e r)) := hcl hray
  rwa [index, inv_smul_smul₀ hr.ne',coord_ray he] at hp

theorem set_scale (hr : 0 < R) (f : Space N → ℝ) :
    (∫ x, f (R⁻¹ • x) ∂coreMeasure N R) = R^(N:ℝ) * ∫ x, f x ∂coreMeasure N 1 := by
  unfold coreMeasure
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← scale_int hr]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball (0:Space N) R
  · rw [indicator_of_mem hx,indicator_of_mem ((unit_mem hr x).mpr hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt (unit_mem hr x).mp hx)]

theorem conv_scale (hr : 0 < R) (f : E) (x : Space a.N) :
    (∫ y, rieszKernel a.N a.alpha (x-y) * f (index R y) ∂coreMeasure a.N R) =
      R^a.alpha * V a f (R⁻¹ • x) := by
  let K := rieszKernel a.N a.alpha
  have hk (y : Space a.N) : K (R • y) = R^(a.alpha-(a.N:ℝ))*K y :=
    riesz_scale hr a.alpha (rieszConstant a.N a.alpha) y
  have he (y : Space a.N) : K (x-y) * f (index R y) =
      R^(a.alpha-(a.N:ℝ))*(K (R⁻¹ • x-R⁻¹ • y)*f (coord (R⁻¹ • y))) := by
    rw [← mul_assoc,← hk,← smul_sub,smul_inv_smul₀ hr.ne']
    rfl
  change (∫ y, K (x-y) * f (index R y) ∂coreMeasure a.N R) = _
  simp_rw [he]
  rw [integral_const_mul,set_scale hr (fun y => K (R⁻¹ • x-y)*f (coord y)),
    ← mul_assoc,← Real.rpow_add hr,sub_add_cancel]
  rfl


theorem law_iff {p q u W : ℝ} (hu : 0 < u) :
    u + u^(q-1) = W*u^(p-1) ↔ boundaryNonlinearity p q u = W := by
  have he : boundaryNonlinearity p q u * u^(p-1) = u + u^(q-1) := by
    unfold boundaryNonlinearity
    rw [add_mul,← Real.rpow_add hu,← Real.rpow_add hu,
        show 2-p+(p-1) = 1 by ring,show q-p+(p-1) = q-1 by ring,Real.rpow_one]
  rw [← he,mul_left_inj' (Real.rpow_pos_of_pos hu _).ne']


open OriginalPositiveInverse
theorem upper_inverse (ha : a.IsAdmissible) (hp : 2 < a.p) :
    ∃ G : C(ℝ,ℝ), ∀ s : ℝ, jumpValue a.p a.q ≤ s →
      G (boundaryNonlinearity a.p a.q s) = Real.log s := by
  let L := jumpValue a.p a.q
  let b := boundaryNonlinearity a.p a.q
  let k := fun t : ℝ => max (b L) t
  let F := branchInverse a.p a.q L
  have hpq := ha.q_gt_p
  have hL := Endpoint.jumpValue_pos hp hpq
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp hpq
  have hc : Continuous (F ∘ k) :=
    (jump_branch_continuousOn hp hpq).comp_continuous
      (continuous_const.max continuous_id) (fun t => mem_Ici.mpr (le_max_left (b L) t))
  have hbc : ContinuousOn b (Ici L) := fun s hs =>
    (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
  have hn (t : ℝ) : 0 < F (k t) := hL.trans_le
    (branchInverse_mem_and_right hm hbc hpq (le_max_left (b L) t)).1
  refine ⟨⟨fun t => Real.log (F (k t)),hc.log (fun t => (hn t).ne')⟩,?_⟩
  intro s hs
  change Real.log (F (max (b L) (b s))) = Real.log s
  rw [max_eq_right (hm.monotoneOn self_mem_Ici (mem_Ici.mpr hs) hs)]
  exact congrArg Real.log (branchInverse_left hm hs)

theorem gain (ha : a.IsAdmissible) :
    ∃ d t : ℝ, 0 < d ∧ d < a.p ∧ a.p-d < a.q-a.p ∧
      t.HolderConjugate (a.q/d) ∧ ((a.N:ℝ)-a.alpha)*t < (a.N:ℝ) := by
  have hN := ha.N_pos_real
  have hq := ha.q_pos
  have hpq := ha.q_gt_p
  have hplus := ha.N_add_alpha_pos
  have hs : 2*a.p-a.q < a.alpha*a.q/(a.N:ℝ) := by
    rw [lt_div_iff₀ hN]
    nlinarith [(div_lt_iff₀ hplus).mp ha.2.2.2.2]
  have hα := ha.alpha_pos
  have hgap : max 0 (2*a.p-a.q) < min a.p (a.alpha*a.q/(a.N:ℝ)) :=
    max_lt (lt_min ha.p_pos (by positivity)) (lt_min (by linarith) hs)
  obtain ⟨d,hd1,hd2⟩ := exists_between hgap
  obtain ⟨hd0,hdgap⟩ := max_lt_iff.mp hd1
  obtain ⟨hdp,hdα⟩ := lt_min_iff.mp hd2
  have hdq := sub_pos.mpr (hdp.trans hpq)
  refine ⟨d,a.q/(a.q-d),hd0,hdp,by linarith,?_,?_⟩
  · apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_div hdq).mpr (by linarith),?_⟩
    rw [inv_div,inv_div,← add_div,sub_add_cancel,div_self hq.ne']
  · rw [← mul_div_assoc, div_lt_iff₀ hdq]
    nlinarith [(lt_div_iff₀ hN).mp hdα]

theorem young_gain {p q d t M k z : ℝ} (_hq : 0 < q) (hd : 0 < d) (hdp : d < p)
    (hc : t.HolderConjugate (q/d)) (hk : 0 ≤ k) (hz : 0 ≤ z) (hm : z ≤ M) :
    k * z^p ≤ M^(p-d) * (k^t + z^q) := by
  have ht := (Real.holderConjugate_iff.mp hc).1
  have htd := (Real.holderConjugate_iff.mp hc.symm).1
  have hy : k*z^d ≤ k^t + z^q := by
    have hy' := Real.young_inequality_of_nonneg hk (Real.rpow_nonneg hz d) hc
    rw [← Real.rpow_mul hz,mul_div_cancel₀ _ hd.ne'] at hy'
    exact hy'.trans (add_le_add
      (div_le_self (Real.rpow_nonneg hk _) ht.le)
      (div_le_self (Real.rpow_nonneg hz _) htd.le))
  calc
    k*z^p = z^(p-d) * (k*z^d) := by
      rw [← mul_assoc, mul_comm _ k,mul_assoc, ← Real.rpow_add_of_nonneg hz (sub_nonneg.mpr hdp.le) hd.le,
        sub_add_cancel]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz hm (sub_nonneg.mpr hdp.le)) hy
      (mul_nonneg hk (Real.rpow_nonneg hz _)) (Real.rpow_nonneg (hz.trans hm) _)


end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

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


abbrev P := ℝ × ℝ
abbrev Y := E × ℝ

def atI (t : ℝ) : Segment := ⟨max 0 (min t 1), by constructor <;> simp⟩
def D (N : ℕ) (α : ℝ) : Set P :=
  {v | 0<v.1 ∧ v.1<1 ∧ 2/(1+α/(N:ℝ)) < v.2}
def p (v : P) := 2/v.1
def q (v : P) := 2*v.2/v.1
abbrev par (N : ℕ) (α : ℝ) (v : P) : Parameters := ⟨N,α,p v,q v⟩
def ρ (v : P) := (v.2*(1-v.1)/(v.1*(v.2-1)))^(1/(v.2-v.1))
def b (v : P) := (ρ v)^(v.1-1)+(ρ v)^(v.2-1)
def rad (α : ℝ) (v : P) (s : Y) := (s.2*b v/ρ v)^(1/α)
def phys (N : ℕ) (α : ℝ) (v : P) (s : Y) (x : Space N) : ℝ :=
  if ‖x‖ < rad α v s then (ρ v*s.1 (atI (‖x‖/rad α v s)))^(1/p v) else 0
def actual (N : ℕ) (α : ℝ) (v : P) (s : Y) : Prop :=
  v ∈ D N α ∧ 0<s.2 ∧ (∀ r : Segment, 1 ≤ s.1 r) ∧
    s.1 (atI 1)=1 ∧ Antitone s.1 ∧ target N α (p v) (q v) (phys N α v s)
def en (α : ℝ) (v : P) (f : Profile N) :=
  (∫ x : Space N, (f x)^2)/2+(∫ x : Space N, |f x|^(q v))/(q v) -
  (∫ x : Space N, (∫ y : Space N, rieszKernel N α (x-y)*|f y|^(p v))*|f x|^(p v))/(2*p v)
def minEnergy (N : ℕ) (α : ℝ) (v : P) :=
  sInf {r : ℝ | ∃ s, actual N α v s ∧ en α v (phys N α v s)=r}
def mix (v : P) := v.1*(v.2-1)/(v.2-v.1)
def F (v : P) (w : ℝ) := mix v*w^(v.1-1)+(1-mix v)*w^(v.2-1)
def stat (T : E →L[ℝ] E) (v : P) (s : Y) : Prop :=
  0<s.2 ∧ (∀ r : Segment, 0<s.1 r ∧ F v (s.1 r)=s.2*T s.1 r) ∧ s.1 (atI 1)=1
def eqB (T : E →L[ℝ] E) (v : P) (s d out : Y) : Prop :=
  (∀ r : Segment, out.1 r=deriv (F v) (s.1 r)*d.1 r-s.2*T d.1 r-d.2*T s.1 r) ∧
    out.2=d.1 (atI 1)
def iso (T : E →L[ℝ] E) (v : P) (s : Y) : Prop :=
  ∃ L : Y ≃L[ℝ] Y, ∀ d, eqB T v s d (L d)
def branch (N : ℕ) (α : ℝ) (T : E →L[ℝ] E) (v : P) (s : Y) (U : Set P) (f : P → Y) : Prop :=
  IsOpen U ∧ v ∈ U ∧ U ⊆ D N α ∧ ContDiffOn ℝ 1 f U ∧ f v=s ∧
  ∃ V : Set Y, IsOpen V ∧ s ∈ V ∧ ∀ w ∈ U, f w ∈ V ∧ ∀ h ∈ V, stat T w h ↔ h=f w
def good (N : ℕ) (α : ℝ) (T : E →L[ℝ] E) : Set P :=
  {v | v ∈ D N α ∧ ∃ s, actual N α v s ∧ iso T v s ∧ ∀ h, actual N α v h → h=s}

structure Range (N : ℕ) (α : ℝ) : Prop where
  dim : 1 ≤ N
  pos : 0 < α
  lt : α < (N : ℝ)

def Valid (v : P) : Prop := 0 < v.1 ∧ v.1 < 1 ∧ 1 < v.2

variable {v : P} {s : Y}

theorem D_open (N : ℕ) (α : ℝ) : IsOpen (D N α) :=
  by
  change IsOpen ({v : P | 0 < v.1} ∩ ({v : P | v.1 < 1} ∩ {v : P | 2/(1+α/(N:ℝ)) < v.2}))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd))

theorem Range.npos (h : Range N α) : 0 < (N:ℝ) := h.pos.trans h.lt

theorem Range.valid (h : Range N α) (hv : v ∈ D N α) : Valid v := by
  have hlt : α / (N:ℝ) < 1 := (div_lt_iff₀ h.npos).mpr (by simpa using h.lt)
  have hpos := div_pos h.pos h.npos
  exact ⟨hv.1,hv.2.1,lt_trans ((one_lt_div (by positivity)).mpr (by linarith)) hv.2.2⟩

theorem Range.par_adm (h : Range N α) (hv : v ∈ D N α) : (par N α v).IsAdmissible := by
  have h0 := h.npos
  have ha := h.pos
  have hp := hv.1
  have hq : 2*(N:ℝ)/((N:ℝ)+α) < v.2 := by
    have heq : 2*(N:ℝ)/((N:ℝ)+α) = 2/(1+α/(N:ℝ)) := by field_simp
    rw [heq]
    exact hv.2.2
  refine ⟨h.dim,ha,h.lt,?_,?_⟩
  · change ((N:ℝ)+α)/(N:ℝ) < 2 / v.1
    exact ((div_lt_iff₀ h0).mpr (show (N:ℝ)+α < 2*N by linarith only [h.lt])).trans
      ((lt_div_iff₀ hp).mpr (by linarith only [hv.2.1]))
  · change 2*(N:ℝ)*(2 / v.1)/((N:ℝ)+α) < 2*v.2/v.1
    field_simp
    nlinarith only [(div_lt_iff₀ (by positivity : 0 < (N:ℝ)+α)).mp hq]

theorem Valid.p_gt (hv : Valid v) : 2 < p v :=
  (lt_div_iff₀ hv.1).mpr (by linarith only [hv.2.1])

theorem Valid.p_pos (hv : Valid v) : 0 < p v := two_pos.trans hv.p_gt

theorem Valid.q_gt (hv : Valid v) : p v < q v :=
  (div_lt_div_iff_of_pos_right hv.1).mpr (by linarith only [hv.2.2])

theorem Valid.q_pos (hv : Valid v) : 0 < q v := hv.p_pos.trans hv.q_gt

theorem Valid.ρ_pos (hv : Valid v) : 0 < ρ v :=
  Real.rpow_pos_of_pos (div_pos
    (mul_pos (zero_lt_one.trans hv.2.2) (sub_pos.mpr hv.2.1))
    (mul_pos hv.1 (sub_pos.mpr hv.2.2))) _

theorem Valid.b_pos (hv : Valid v) : 0 < b v := add_pos (Real.rpow_pos_of_pos hv.ρ_pos _) (Real.rpow_pos_of_pos hv.ρ_pos _)

theorem Valid.rad_pos (hv : Valid v) (hs : 0 < s.2) : 0 < rad α v s :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hs hv.b_pos) hv.ρ_pos) _

theorem Valid.rad_power (hv : Valid v) (ha : 0 < α) (hs : 0 < s.2) :
    rad α v s ^ α = s.2*b v/ρ v := by
  rw [rad,one_div]
  exact Real.rpow_inv_rpow (div_pos (mul_pos hs hv.b_pos) hv.ρ_pos).le ha.ne'

theorem Valid.p_cont (hv : Valid v) : ContinuousAt p v :=
  continuousAt_const.div continuousAt_fst hv.1.ne'

theorem Valid.q_cont (hv : Valid v) : ContinuousAt q v :=
  (continuousAt_const.mul continuousAt_snd).div continuousAt_fst hv.1.ne'

theorem Valid.ρ_cont (hv : Valid v) : ContinuousAt ρ v := by
  have h1 := hv.1
  have h2 := sub_pos.mpr hv.2.1
  have h3 := sub_pos.mpr hv.2.2
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  have h5 := zero_lt_one.trans hv.2.2
  unfold ρ
  exact ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_fst)).div
    (continuousAt_fst.mul (continuousAt_snd.sub continuousAt_const)) (mul_pos h1 h3).ne').rpow
    (continuousAt_const.div (continuousAt_snd.sub continuousAt_fst) h4.ne')
    (Or.inl (div_pos (mul_pos h5 h2) (mul_pos h1 h3)).ne')

theorem Valid.b_cont (hv : Valid v) : ContinuousAt b v :=
  (hv.ρ_cont.rpow (continuousAt_fst.sub continuousAt_const)
    (Or.inl hv.ρ_pos.ne')).add
    (hv.ρ_cont.rpow (continuousAt_snd.sub continuousAt_const) (Or.inl hv.ρ_pos.ne'))

theorem Valid.mix_cont (hv : Valid v) : ContinuousAt mix v :=
  (continuousAt_fst.mul (continuousAt_snd.sub continuousAt_const)).div
    (continuousAt_snd.sub continuousAt_fst) (sub_pos.mpr (hv.2.1.trans hv.2.2)).ne'

theorem actual.ground (hs : actual N α v s) (h : Range N α) :
    IsGroundState (par N α v) (phys N α v s) :=
  ground_from_target (h.par_adm hs.1) hs.2.2.2.2.2

theorem actual.rad_pos (hs : actual N α v s) (h : Range N α) : 0 < rad α v s :=
  (h.valid hs.1).rad_pos hs.2.1

theorem en_eq (α : ℝ) (v : P) (f : Profile N) :
    en α v f = energy (par N α v) f := by
  simp only [en,energy,localEnergy,massL2,localLq,absPow,lebesgue,sq_abs,par]
  rfl

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

def amp (v : P) (t : ℝ) := (ρ v*t)^(1/p v)

theorem Valid.amp_pos (hv : Valid v) (ht : 0 < t) : 0 < amp v t :=
  Real.rpow_pos_of_pos (mul_pos hv.ρ_pos ht) _

theorem Valid.amp_p (hv : Valid v) (ht : 0 ≤ t) : (amp v t)^(p v) = ρ v*t := by
  rw [amp,one_div,Real.rpow_inv_rpow (mul_nonneg hv.ρ_pos.le ht) hv.p_pos.ne']

theorem Valid.amp_mono (hv : Valid v) : MonotoneOn (amp v) (Ici 0) := by
  intro t ht u _ h
  exact Real.rpow_le_rpow (mul_nonneg hv.ρ_pos.le ht) (mul_le_mul_of_nonneg_left h hv.ρ_pos.le)
    (div_nonneg zero_le_one hv.p_pos.le)

theorem Valid.amp_jump (hv : Valid v) : amp v 1 = jumpValue (p v) (q v) := by
  have h1 := hv.1
  have h2 := hv.2.1
  have h3 := hv.2.2
  have h4 := sub_pos.mpr (h2.trans h3)
  have h5 := sub_pos.mpr h3
  have h6 := sub_pos.mpr hv.q_gt
  have h7 := sub_pos.mpr (hv.p_gt.trans hv.q_gt)
  have h8 := div_pos (mul_pos (zero_lt_one.trans h3) (sub_pos.mpr h2)) (mul_pos h1 h5)
  have he : q v*(p v-2)/(2*(q v-p v)) = v.2*(1-v.1)/(v.1*(v.2-1)) := by
    apply (div_eq_div_iff (mul_pos two_pos h6).ne' (mul_pos h1 h5).ne').mpr
    unfold p q
    field_simp
  have hex : 1/(v.2-v.1)*(1/p v) = 1/(q v-2) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_pos h4 hv.p_pos).ne' h7.ne').mpr
    unfold p q
    field_simp
  rw [amp,mul_one,ρ,← Real.rpow_mul h8.le,hex,jumpValue,he]

theorem Valid.ρ_split (hv : Valid v) :
    ρ v^(v.2-1) = ρ v^(v.1-1)*(v.2*(1-v.1)/(v.1*(v.2-1))) := by
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  have h8 := div_pos (mul_pos (zero_lt_one.trans hv.2.2) (sub_pos.mpr hv.2.1))
    (mul_pos hv.1 (sub_pos.mpr hv.2.2))
  have hx : ρ v^(v.2-v.1) = v.2*(1-v.1)/(v.1*(v.2-1)) := by
    rw [ρ,one_div,Real.rpow_inv_rpow h8.le h4.ne']
  rw [← hx,← Real.rpow_add hv.ρ_pos]
  congr 1
  ring

theorem Valid.mix_left (hv : Valid v) : b v * mix v = ρ v^(v.1-1) := by
  have h1 := hv.1
  have h3 := sub_pos.mpr hv.2.2
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  rw [b,hv.ρ_split,mix]
  field_simp
  ring

theorem Valid.mix_right (hv : Valid v) : b v * (1-mix v) = ρ v^(v.2-1) := by
  rw [mul_sub,mul_one,hv.mix_left,b]
  ring

theorem Valid.boundary (hv : Valid v) (ht : 0 < t) :
    boundaryNonlinearity (p v) (q v) (amp v t) = b v * F v t := by
  have h1 := hv.1
  have he : 1/p v*(2-p v) = v.1-1 := by unfold p; field_simp
  have hf : 1/p v*(q v-p v) = v.2-1 := by unfold p q; field_simp
  rw [boundaryNonlinearity,amp,← Real.rpow_mul (mul_pos hv.ρ_pos ht).le,
    ← Real.rpow_mul (mul_pos hv.ρ_pos ht).le,he,hf,
    Real.mul_rpow hv.ρ_pos.le ht.le, Real.mul_rpow hv.ρ_pos.le ht.le,
    F,mul_add,← mul_assoc,← mul_assoc (b v) (1-mix v),hv.mix_left,hv.mix_right]

theorem F_one (v : P) : F v 1 = 1 := by simp [F]

theorem F_deriv (v : P) (ht : 0 < t) : deriv (F v) t =
    mix v*(v.1-1)*t^(v.1-2)+(1-mix v)*(v.2-1)*t^(v.2-2) := by
  have h := ((((hasDerivAt_id' t).rpow_const (p:=v.1-1) (Or.inl ht.ne')).const_mul (mix v)).add
    (((hasDerivAt_id' t).rpow_const (p:=v.2-1) (Or.inl ht.ne')).const_mul (1-mix v))).deriv
  simp only [one_mul,show v.1-1-1=v.1-2 by ring,show v.2-1-1=v.2-2 by ring,← mul_assoc] at h
  exact h

theorem Valid.deriv_pos (hv : Valid v) (ht : 1 ≤ t) : 0 < deriv (F v) t := by
  have h0 := zero_lt_one.trans_le ht
  have hn := sub_pos.mpr hv.2.2
  have hm := sub_pos.mpr hv.2.1
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  have he : mix v*(v.1-1)+(1-mix v)*(v.2-1)=(1-v.1)*(v.2-1) := by
    unfold mix
    field_simp
    ring
  have hp : 0 < 1-mix v := pos_of_mul_pos_right
    (by rw [hv.mix_right]; exact Real.rpow_pos_of_pos hv.ρ_pos _) hv.b_pos.le
  rw [F_deriv v h0]
  calc
    0 < ((1-v.1)*(v.2-1))*t^(v.1-2) := mul_pos (mul_pos hm hn) (Real.rpow_pos_of_pos h0 _)
    _ ≤ _ := by
      rw [← he,add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith only [h4])) (mul_pos hp hn).le)

theorem Valid.F_strict (hv : Valid v) : StrictMonoOn (F v) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro x hx
    have hx0 := zero_lt_one.trans_le (mem_Ici.mp hx)
    exact ((continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hx0.ne'))).add
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const
        (Or.inl hx0.ne')))).continuousWithinAt
  · exact fun _ hx => hv.deriv_pos (interior_subset hx)

theorem Valid.cont_F (hv : Valid v) (ht : 0 < t) :
    ContinuousAt (fun z : P × ℝ => F z.1 z.2) (v,t) := by
  have a : ContinuousAt (fun z : P × ℝ => mix z.1) (v,t) :=
    hv.mix_cont.comp' (f:=Prod.fst) (x:=(v,t)) continuousAt_fst
  exact (a.mul (continuousAt_snd.rpow (continuousAt_fst.fst.sub continuousAt_const)
      (Or.inl ht.ne'))).add
    ((continuousAt_const.sub a).mul
      (continuousAt_snd.rpow (continuousAt_fst.snd.sub continuousAt_const) (Or.inl ht.ne')))

theorem Valid.cont_amp (hv : Valid v) (ht : 0 < t) :
    ContinuousAt (fun z : P × ℝ => amp z.1 z.2) (v,t) := by
  have a : ContinuousAt (fun z : P × ℝ => ρ z.1) (v,t) :=
    hv.ρ_cont.comp' (f:=Prod.fst) (x:=(v,t)) continuousAt_fst
  have c : ContinuousAt (fun z : P × ℝ => p z.1) (v,t) :=
    hv.p_cont.comp' (f:=Prod.fst) (x:=(v,t)) continuousAt_fst
  exact (a.mul continuousAt_snd).rpow (continuousAt_const.div c hv.p_pos.ne')
    (Or.inl (mul_pos hv.ρ_pos ht).ne')

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

open TfcTf000.RadialBoundary
open scoped RealInnerProductSpace

variable {a : Parameters} {R : ℝ} {u : Profile a.N}

theorem atI_norm (x : Space N) : atI ‖x‖ = coord x := by
  apply Subtype.ext
  exact max_eq_right (le_min (norm_nonneg _) zero_le_one)

theorem atI_zero : (atI 0 : ℝ) = 0 := by simp [atI]

theorem atI_one : (atI 1 : ℝ) = 1 := by simp [atI]

theorem atI_cont : Continuous atI :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem atI_index (h : 0 < R) (x : Space N) : atI (‖x‖/R) = index R x := by
  rw [div_eq_inv_mul,← Real.norm_of_nonneg (inv_pos.mpr h).le,← norm_smul,atI_norm]
  rfl

theorem index_val (h : 0 < R) {x : Space N} (hx : x ∈ ball (0:Space N) R) :
    (index R x : ℝ) = ‖x‖/R := by
  rw [index_norm h hx,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,div_eq_inv_mul]

theorem potential_round (ha : a.IsAdmissible) (w : WeakRadialWitness u)
    {x z : Space a.N} (hxz : ‖x‖ = ‖z‖) : potential a u x = potential a u z := by
  let e : Space a.N ≃ₗᵢ[ℝ] Space a.N := (ℝ ∙ (x-z))ᗮ.reflection
  have he : e x = z := Submodule.reflection_sub hxz
  have hw : ∀ᵐ y ∂volume, u y = w.radial ‖y‖ := w.ae_eq
  change (∫ y, rieszKernel a.N a.alpha (x-y) * |u y|^a.p) =
    (∫ y, rieszKernel a.N a.alpha (z-y) * |u y|^a.p)
  rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel a.N a.alpha (z-y) * |u y|^a.p)]
  apply integral_congr_ae
  filter_upwards [hw,e.measurePreserving.quasiMeasurePreserving.ae hw] with y hy hey
  rw [hey,e.norm_map,hy,← he,← map_sub,rieszKernel_eq_norm_rpow ha.alpha_lt_N]
  simp only [e.norm_map]

theorem V_round (ha : a.IsAdmissible) (f : E)
    {x z : Space a.N} (hxz : ‖x‖ = ‖z‖) : V a f x = V a f z := by
  let e : Space a.N ≃ₗᵢ[ℝ] Space a.N := (ℝ ∙ (x-z))ᗮ.reflection
  have he : e x = z := Submodule.reflection_sub hxz
  have hpre : e ⁻¹' ball (0:Space a.N) 1 = ball 0 1 := by
    ext y
    simp only [mem_preimage,mem_ball_zero_iff,e.norm_map]
  have hm : MeasurePreserving e (coreMeasure a.N 1) (coreMeasure a.N 1) := by
    have h := e.measurePreserving.restrict_preimage
      (measurableSet_ball (x:=(0:Space a.N)) (ε:=1))
    rw [hpre] at h
    exact h
  unfold V
  rw [← hm.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel a.N a.alpha (z-y)*f (coord y))]
  apply integral_congr_ae
  filter_upwards with y
  rw [← he,← map_sub,rieszKernel_eq_norm_rpow ha.alpha_lt_N,
    ← atI_norm,← atI_norm]
  simp only [e.norm_map]

theorem conv_eval (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (ht : Samples a e T) (hr : 0 < R) (f : E)
    {x : Space a.N} (hx : x ∈ ball (0:Space a.N) R) :
    (∫ y, rieszKernel a.N a.alpha (x-y) * f (index R y) ∂coreMeasure a.N R) =
      R^a.alpha * T f (index R x) := by
  rw [conv_scale hr,ht]
  exact congrArg (R^a.alpha * ·) (V_round ha f
    ((index_norm hr hx).symm.trans (ray_norm he _).symm))

def Kernel (N : ℕ) (α : ℝ) (e : Space N) (T : E →L[ℝ] E) :=
  ∀ (f : E) (r : Segment), T f r =
    ∫ y in ball (0:Space N) 1, rieszKernel N α ((r:ℝ) • e-y)*f (atI ‖y‖)

theorem Kernel.toSamples {e : Space a.N} {T : E →L[ℝ] E}
    (ht : Kernel a.N a.alpha e T) : Samples a e T := by
  intro f r
  rw [ht]
  simp_rw [atI_norm]
  rfl

theorem Range.kernel (h : Range N α) {e : Space N} (he : ‖e‖ = 1) :
    ∃ T : E →L[ℝ] E, Kernel N α e T ∧ IsCompactOperator T := by
  let w : P := (1/2,2)
  have hw : w ∈ D N α := by
    refine ⟨by norm_num [w],by norm_num [w],?_⟩
    have ha := div_pos h.pos h.npos
    change 2/(1+α/(N:ℝ)) < 2
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have ha := h.par_adm hw
  obtain ⟨T,ht⟩ := exists_T ha he
  refine ⟨T,?_,compact_T ha he ht⟩
  intro f r
  rw [ht]
  simp_rw [atI_norm]
  rfl

theorem ae_norm_pos (hN : 1 ≤ N) : ∀ᵐ x ∂(volume : Measure (Space N)), 0 < ‖x‖ := by
  let : NeZero N := ⟨by omega⟩
  have h : ∀ᵐ x ∂(volume : Measure (Space N)), x ≠ 0 := by
    rw [ae_iff]
    simp
  exact h.mono (fun _ hx => norm_pos_iff.mpr hx)

theorem index_antitone (hN : 1 ≤ N) (hr : 0 < R) {A : ℝ → ℝ} (ha : AntitoneOn A (Ioi 0))
    (f : E) (hf : ∀ᵐ x ∂coreMeasure N R, f (index R x) = A ‖x‖) : Antitone f := by
  have aux : ∀ x y : Segment, y ≤ x ∨ f y ≤ f x := by
    refine forall_of_ae hN hr (P:=fun x => ∀ y, y ≤ x ∨ f y ≤ f x) ?_ ?_
    · rw [ofPred_forall]
      apply isClosed_iInter
      intro y
      exact (isClosed_le continuous_const continuous_id).union
        (isClosed_le continuous_const f.continuous)
    filter_upwards [hf,ae_restrict_of_ae (ae_norm_pos hN),ae_restrict_mem measurableSet_ball]
      with x hx hxp hxb
    refine forall_of_ae hN hr (P:=fun y => y ≤ index R x ∨ f y ≤ f (index R x)) ?_ ?_
    · exact (isClosed_le continuous_id continuous_const).union
        (isClosed_le f.continuous continuous_const)
    filter_upwards [hf,ae_restrict_of_ae (ae_norm_pos hN),ae_restrict_mem measurableSet_ball]
      with y hy hyp hyb
    rcases le_total (index R y) (index R x) with h|h
    · exact Or.inl h
    right
    rw [hx,hy]
    apply ha hxp hyp
    change (index R x : ℝ) ≤ (index R y : ℝ) at h
    rwa [index_val hr hxb,index_val hr hyb,div_le_div_iff_of_pos_right hr] at h
  intro x y hxy
  exact (aux x y).elim (fun h => (congrArg f (le_antisymm h hxy)).le) id

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

structure Shape (s : Y) : Prop where
  pos : 0 < s.2
  floor : ∀ r, 1 ≤ s.1 r
  edge : s.1 (atI 1) = 1
  anti : Antitone s.1

theorem actual.shape (hs : actual N α v s) : Shape s :=
  ⟨hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩

theorem Shape.positive (hs : Shape s) (r : Segment) : 0 < s.1 r :=
  zero_lt_one.trans_le (hs.floor r)

theorem Shape.max (hs : Shape s) (r : Segment) : s.1 r ≤ s.1 (atI 0) := by
  apply hs.anti
  change (atI 0 : ℝ) ≤ (r:ℝ)
  rw [atI_zero]
  exact r.property.1

theorem phys_inside (hv : Valid v) (hs : Shape s)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    phys N α v s x = amp v (s.1 (index (rad α v s) x)) := by
  rw [phys,ite_eq_left (mem_ball_zero_iff.mp hx),atI_index (hv.rad_pos hs.pos)]
  rfl

theorem phys_outside {x : Space N} (hx : rad α v s ≤ ‖x‖) : phys N α v s x = 0 :=
  ite_eq_right (not_lt.mpr hx)

theorem phys_pos (hv : Valid v) (hs : Shape s)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    0 < phys N α v s x := by
  rw [phys_inside hv hs hx]
  exact hv.amp_pos (hs.positive _)

theorem phys_bounds (hv : Valid v) (hs : Shape s) (x : Space N) :
    0 ≤ phys N α v s x ∧ phys N α v s x ≤ amp v (s.1 (atI 0)) := by
  rcases lt_or_ge ‖x‖ (rad α v s) with hx|hx
  · rw [phys_inside hv hs (mem_ball_zero_iff.mpr hx)]
    exact ⟨(hv.amp_pos (hs.positive _)).le,hv.amp_mono
      (hs.positive _).le (hs.positive _).le (hs.max _)⟩
  · rw [phys_outside hx]
    exact ⟨le_rfl,(hv.amp_pos (hs.positive _)).le⟩

theorem phys_meas (N : ℕ) (α : ℝ) (v : P) (s : Y) : Measurable (phys N α v s) := by
  apply Measurable.ite (measurableSet_lt measurable_norm measurable_const) _ measurable_const
  exact (measurable_const.mul
    (s.1.continuous.measurable.comp (atI_cont.measurable.comp
      (measurable_norm.div_const (rad α v s))))).pow_const _

theorem phys_nonzero (hv : Valid v) (hs : Shape s) : NonzeroAE (phys N α v s) := by
  intro h
  obtain ⟨x,hx,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_ball (x:=(0:Space N)) (ε:=rad α v s)).measure_pos volume
      ⟨0,mem_ball_self (hv.rad_pos hs.pos)⟩).ne'
    (ae_restrict_of_ae (show ∀ᵐ x ∂volume, phys N α v s x = 0 from h))
  exact (phys_pos hv hs hx).ne hz.symm

variable {e : Space N} {T : E →L[ℝ] E}

theorem phys_potential (h : Range N α) (hd : v ∈ D N α) (hs : Shape s)
    (he : ‖e‖ = 1) (ht : Kernel N α e T)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    potential (par N α v) (phys N α v s) x =
      b v * (s.2 * T s.1 (index (rad α v s) x)) := by
  have hv := h.valid hd
  have hr := hv.rad_pos (α:=α) hs.pos
  have hconv := conv_eval (h.par_adm hd) he (Kernel.toSamples ht) hr s.1 hx
  let K := rieszKernel N α
  let R := rad α v s
  calc
    _ = ∫ y, ρ v * (K (x-y)*s.1 (index R y)) ∂coreMeasure N R := by
      unfold coreMeasure
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with y
      change K (x-y)*|phys N α v s y|^(p v) = _
      by_cases hy : y ∈ ball (0:Space N) R
      · rw [indicator_of_mem hy,abs_of_pos (phys_pos hv hs hy),phys_inside hv hs hy,
          hv.amp_p (hs.positive _).le]
        ring
      · rw [indicator_of_notMem hy,phys_outside (not_lt.mp (mt mem_ball_zero_iff.mpr hy)),
          abs_zero,Real.zero_rpow hv.p_pos.ne',mul_zero]
    _ = _ := by
      rw [integral_const_mul]
      change ρ v * (∫ y, rieszKernel N α (x-y)*s.1 (index (rad α v s) y)
        ∂coreMeasure N (rad α v s)) = _
      change (∫ y, rieszKernel N α (x-y)*s.1 (index (rad α v s) y)
        ∂coreMeasure N (rad α v s)) = rad α v s ^ α * T s.1 (index (rad α v s) x) at hconv
      rw [hconv,hv.rad_power h.pos hs.pos]
      have hp := hv.ρ_pos
      field_simp

theorem phys_equation_at (h : Range N α) (hd : v ∈ D N α) (hs : Shape s)
    (he : ‖e‖ = 1) (ht : Kernel N α e T)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    phys N α v s x + (phys N α v s x)^(q v-1) =
      potential (par N α v) (phys N α v s) x * (phys N α v s x)^(p v-1) ↔
    F v (s.1 (index (rad α v s) x)) = s.2 * T s.1 (index (rad α v s) x) := by
  have hv := h.valid hd
  rw [law_iff (phys_pos hv hs hx),phys_potential h hd hs he ht hx,phys_inside hv hs hx,
    hv.boundary (hs.positive _),mul_right_inj' hv.b_pos.ne']

theorem actual.stat (ha : actual N α v s) (h : Range N α)
    (he : ‖e‖ = 1) (ht : Kernel N α e T) : Control057.stat T v s := by
  have hv := h.valid ha.1
  have hs := ha.shape
  refine ⟨hs.pos,fun r => ⟨hs.positive r,?_⟩,hs.edge⟩
  have hc : Continuous (fun t => F v (s.1 t)) :=
    continuous_iff_continuousAt.mpr fun t => (hv.cont_F (hs.positive t)).comp'
      (f:=fun t => (v,s.1 t)) (x:=t) (continuousAt_const.prodMk s.1.continuous.continuousAt)
  refine forall_of_ae h.dim (ha.rad_pos h) (P:=fun r => F v (s.1 r) = s.2 * T s.1 r)
    (isClosed_eq hc (continuous_const.mul (T s.1).continuous)) ?_ r
  have heq : ∀ᵐ x ∂volume, phys N α v s x + (phys N α v s x)^(q v-1) =
      potential (par N α v) (phys N α v s) x * (phys N α v s x)^(p v-1) :=
    (ha.ground h).isSolution.2.2.2
  filter_upwards [ae_restrict_of_ae heq,ae_restrict_mem measurableSet_ball] with x hxe hx
  exact (phys_equation_at h ha.1 hs he ht hx).mp hxe

theorem stat.equation (hz : stat T v s) (h : Range N α) (hd : v ∈ D N α) (hs : Shape s)
    (he : ‖e‖ = 1) (ht : Kernel N α e T) :
    SatisfiesEquation (par N α v) (phys N α v s) := by
  have hv := h.valid hd
  filter_upwards with x
  rcases lt_or_ge ‖x‖ (rad α v s) with hx|hx
  · exact (phys_equation_at h hd hs he ht (mem_ball_zero_iff.mpr hx)).mpr (hz.2.1 _).2
  · have hp : 0 < p v - 1 := by linarith only [hv.p_gt]
    have hq : 0 < q v - 1 := by linarith only [hv.p_gt,hv.q_gt]
    rw [phys_outside hx,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',add_zero,mul_zero]

theorem stat.edge (hz : stat T v s) : 1 = s.2 * T s.1 (atI 1) := by
  have h := (hz.2.1 (atI 1)).2
  rwa [hz.2.2,F_one] at h

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

open TfcTf000.RadialBoundary

set_option maxHeartbeats 800000 in
theorem continuous_witness {a : Parameters} {u : Profile a.N}
    (hu : IsGroundState a u) (hp : 2 < a.p) (w : WeakRadialWitness u) :
    ∃ (R : ℝ) (A : E), 0 < R ∧ Antitone A ∧ A (atI 1) = jumpValue a.p a.q ∧
      ∀ᵐ x ∂volume, u x = if ‖x‖ < R then A (index R x) else 0 := by
  have ha := hu.isAdmissible
  have hs := hu.isSolution
  let : NeZero a.N := ⟨Nat.ne_of_gt ha.1⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨G,hG⟩ := upper_inverse ha hp
  let R := w.supportRadius
  have hr : 0 < R := w.supportRadius_pos ha hs hp
  have hj : w.innerTrace R = jumpValue a.p a.q := (w.jump_law_of_groundState hu hp).2.1
  have hpos := Endpoint.jumpValue_pos hp ha.q_gt_p
  let A : E := ⟨fun r => Real.exp (G (potential a u (R • ray e r))),
    by
      have hc : Continuous (fun r => R • ray e r) := (continuous_const (y:=R)).smul (ray_cont e)
      exact (G.continuous.comp ((hs.potential_continuous ha).comp hc)).rexp⟩
  have heq : ∀ᵐ x ∂volume, u x = if ‖x‖ < R then A (index R x) else 0 := by
    have hw : ∀ᵐ x ∂volume, u x = w.radial ‖x‖ := w.ae_eq
    have ho : ∀ᵐ x ∂volume, R ≤ ‖x‖ → u x = 0 := w.ae_zero_outside_ball ha hs hp
    have hsol : ∀ᵐ x ∂volume, u x + u x^(a.q-1) = potential a u x * u x^(a.p-1) := hs.2.2.2
    filter_upwards [ae_norm_pos ha.1,hw,ho,hsol] with x hx hxw hxo hxs
    split
    next h =>
      have hl : jumpValue a.p a.q ≤ u x := by
        rw [hxw,← hj]
        exact w.innerTrace_le_radial hr hx h
      have hp0 := hpos.trans_le hl
      have hh : ‖R • ray e (index R x)‖ = ‖x‖ := by
        rw [norm_smul,Real.norm_of_nonneg hr.le,ray_norm he,
          index_val hr (mem_ball_zero_iff.mpr h),mul_div_cancel₀ _ hr.ne']
      change u x = Real.exp (G (potential a u (R • ray e (index R x))))
      rw [potential_round ha w hh,← (law_iff (p:=a.p) (q:=a.q) (W:=potential a u x) hp0).mp hxs,hG _ hl,Real.exp_log hp0]
    next h => exact hxo (le_of_not_gt h)
  refine ⟨R,A,hr,?_,?_,heq⟩
  · refine index_antitone ha.1 hr w.antitone A ?_
    have hw : ∀ᵐ x ∂volume, u x = w.radial ‖x‖ := w.ae_eq
    filter_upwards [ae_restrict_of_ae hw,ae_restrict_of_ae heq,ae_restrict_mem measurableSet_ball]
      with x hx he' hb
    rw [he',ite_eq_left (mem_ball_zero_iff.mp hb)] at hx
    exact hx
  · have hb : ‖R • ray e (atI 1)‖ = R := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,ray_norm he,atI_one,mul_one]
    change Real.exp (G (potential a u (R • ray e (atI 1)))) = _
    rw [w.potential_eq_on_support_sphere ha hs hp _ hb, (w.jump_law_of_groundState hu hp).2.1,hG _ le_rfl,Real.exp_log hpos]

theorem Range.make_actual (h : Range N α) (hd : v ∈ D N α) {u : Profile N}
    (hu : IsGroundState (par N α v) u) {R : ℝ} {A : E} (hr : 0 < R)
    (hm : Antitone A) (hj : A (atI 1) = jumpValue (p v) (q v))
    (heq : ∀ᵐ x ∂volume, u x = if ‖x‖ < R then A (index R x) else 0) :
    ∃ s : Y, actual N α v s ∧ u =ᵐ[volume] phys N α v s := by
  have hv := h.valid hd
  have hjp : A (atI 1)^(p v) = ρ v := by
    rw [hj,← hv.amp_jump,hv.amp_p zero_le_one,mul_one]
  have hA (r : Segment) : A (atI 1) ≤ A r := by
    apply hm
    change (r:ℝ) ≤ (atI 1 : ℝ)
    rw [atI_one]
    exact r.property.2
  have hA0 (r : Segment) : 0 < A r := by
    apply lt_of_lt_of_le _ (hA r)
    rw [hj]
    exact Endpoint.jumpValue_pos hv.p_gt hv.q_gt
  let f : E := ⟨fun r => A r^(p v)/ρ v, (A.continuous.rpow_const
    (fun r => Or.inl (hA0 r).ne')).div_const _⟩
  let s : Y := (f, R^α*ρ v/b v)
  have hlam : 0 < s.2 :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hr _) hv.ρ_pos) hv.b_pos
  have hrad : rad α v s = R := by
    change (R^α*ρ v/b v*b v/ρ v)^(1/α) = R
    rw [div_mul_cancel₀ _ hv.b_pos.ne',mul_div_cancel_right₀ _ hv.ρ_pos.ne',one_div,
      Real.rpow_rpow_inv hr.le h.pos.ne']
  have ha : u =ᵐ[volume] phys N α v s := by
    filter_upwards [heq] with x hx
    rw [hx,phys,hrad,atI_index hr]
    split
    · change _ = (ρ v*(A (index R x) ^ p v / ρ v))^(1/p v)
      rw [mul_div_cancel₀ _ hv.ρ_pos.ne',one_div,Real.rpow_rpow_inv (hA0 _).le hv.p_pos.ne']
    · rfl
  have hf : Antitone f := fun r t hrt => div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (hA0 t).le (hm hrt) hv.p_pos.le) hv.ρ_pos.le
  have hf1 : f (atI 1) = 1 := by
    change A (atI 1)^(p v)/ρ v = 1
    rw [hjp,div_self hv.ρ_pos.ne']
  refine ⟨s,⟨hd,hlam,?_,hf1,hf,?_⟩,ha⟩
  · intro r
    rw [← hf1]
    apply hf
    change (r:ℝ) ≤ (atI 1 : ℝ)
    rw [atI_one]
    exact r.property.2
  · exact target_of_ground ((isGroundState_congr_ae (params:=par N α v) ha).mp hu)

theorem Range.represent (h : Range N α) (hd : v ∈ D N α) (u : Profile N)
    (hu : target N α (p v) (q v) u) :
    ∃ (z : Space N) (s : Y), actual N α v s ∧ (∀ᵐ x ∂volume, u (x+z)=phys N α v s x) := by
  have hg := ground_from_target (h.par_adm hd) (v:=u) hu
  obtain ⟨w,hw,⟨z,hz⟩,⟨w'⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hg
  obtain ⟨_,_,hr,hm,hj,he⟩ := continuous_witness hw (h.valid hd).p_gt w'
  obtain ⟨s,hs,heq⟩ := h.make_actual hd hw hr hm hj he
  refine ⟨z,s,hs,?_⟩
  have ht : ∀ᵐ x ∂volume, u x = w (x-z) := hz
  filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae ht,heq]
    with x hx hy
  change u (x+z) = w (x+z-z) at hx
  rw [hx,add_sub_cancel_right,hy]

theorem Range.exists_actual (h : Range N α) (hd : v ∈ D N α) :
    ∃ s : Y, actual N α v s := by
  obtain ⟨u,hu⟩ := Direct057.ground_exists (h.par_adm hd)
  obtain ⟨_,s,hs,_⟩ := h.represent hd u (target_of_ground hu)
  exact ⟨s,hs⟩

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

open TfcTf000.CriticalProfile

variable {R M : ℝ} {u : Profile N}

structure Env (R M : ℝ) (u : Profile N) : Prop where
  meas : Measurable u
  bound : ∀ x, 0 ≤ u x ∧ u x ≤ M
  supp : ∀ x, R < ‖x‖ → u x = 0

theorem Env.mem (hu : Env R M u) (e : ℝ≥0∞) : MemLp u e (lebesgue N) :=
  bounded_compact_memLp hu.meas.aestronglyMeasurable hu.bound hu.supp e

theorem Env.adm (hu : Env R M u) (v : P) : AdmissibleFunction (par N α v) u :=
  ⟨hu.mem _,hu.mem _⟩

theorem Env.nonneg (hu : Env R M u) : NonnegativeAE u :=
  Eventually.of_forall fun x => (hu.bound x).1

theorem Env.expand (hu : Env R M u) {R' M' : ℝ} (hr : R ≤ R') (hm : M ≤ M') :
    Env R' M' u :=
  ⟨hu.meas,fun x => ⟨(hu.bound x).1,(hu.bound x).2.trans hm⟩,
    fun x hx => hu.supp x (hr.trans_lt hx)⟩

theorem Env.diff {w : Profile N} (hu : Env R M u) (hw : Env R M w) :
    Env R (2*M) (fun x => |u x - w x|) := by
  refine ⟨(hu.meas.sub hw.meas).abs,fun x => ⟨abs_nonneg _,?_⟩,?_⟩
  · exact abs_le.mpr ⟨by linarith only [hu.bound x,hw.bound x],
      by linarith only [hu.bound x,hw.bound x]⟩
  · intro x hx
    rw [hu.supp x hx,hw.supp x hx,sub_zero,abs_zero]

theorem Env.power (hu : Env R M u) {a r : ℝ} (hr : 0 < r) (ha : r ≤ a) :
    Env R ((max M 1)^a) (absPow r u) := by
  refine ⟨hu.meas.abs.pow_const r,fun x => ⟨Real.rpow_nonneg (abs_nonneg _) _,?_⟩,?_⟩
  · unfold absPow
    rw [abs_of_nonneg (hu.bound x).1]
    exact (Real.rpow_le_rpow (hu.bound x).1
      ((hu.bound x).2.trans (le_max_left _ _)) hr.le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) ha)
  · intro x hx
    rw [absPow,hu.supp x hx,abs_zero,Real.zero_rpow hr.ne']

theorem Shape.env (hs : Shape s) (hv : Valid v) :
    Env (rad α v s) (amp v (s.1 (atI 0))) (phys N α v s) :=
  ⟨phys_meas _ _ _ _,phys_bounds hv hs,fun _ hx => phys_outside hx.le⟩

variable {f : ℕ → Profile N} {r : ℕ → ℝ} {a : ℝ}

theorem power_limit (hf : ∀ i, Env R M (f i)) (hr : ∀ i, 0 < r i)
    (ha : 0 < a) (hrt : Tendsto r atTop (𝓝 a))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i, Env R B (absPow (r i) (f i))) ∧
      (∀ᵐ x ∂volume, Tendsto (fun i => absPow (r i) (f i) x) atTop (𝓝 (absPow a u x))) := by
  obtain ⟨b,hb⟩ := hrt.bddAbove_range
  refine ⟨(max M 1)^b,Real.rpow_nonneg (zero_le_one.trans (le_max_right _ _)) _,
    fun i => (hf i).power (hr i) (hb ⟨i,rfl⟩),?_⟩
  filter_upwards [ht] with x hx
  exact hx.abs.rpow hrt (Or.inr ha)

theorem moment_limit (hf : ∀ i, Env R M (f i)) (hr : ∀ i, 0 < r i)
    (ha : 0 < a) (hrt : Tendsto r atTop (𝓝 a))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    Tendsto (fun i => localLq (r i) (f i)) atTop (𝓝 (localLq a u)) := by
  obtain ⟨B,hB,hg,hl⟩ := power_limit hf hr ha hrt ht
  have h := bounded_ae_power_tendsto zero_lt_one hB
    (fun i => (hg i).meas.aestronglyMeasurable) (fun i => (hg i).bound)
    (fun i => (hg i).supp) hl
  simpa only [localLq,absPow,Real.rpow_one,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using h

variable {V : ℕ → P}

theorem local_limit (hf : ∀ i, Env R M (f i)) (hV : ∀ i, Valid (V i))
    (hv : Valid v) (hvt : Tendsto V atTop (𝓝 v))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    Tendsto (fun i => localEnergy (par N α (V i)) (f i)) atTop
      (𝓝 (localEnergy (par N α v) u)) := by
  have hq := hv.q_cont.tendsto.comp hvt
  have h₂ : Tendsto (fun i => massL2 (f i)) atTop (𝓝 (massL2 u)) := by
    have h := moment_limit hf (r:=fun _ => 2) (fun _ => two_pos) two_pos tendsto_const_nhds ht
    simpa only [localLq,absPow,Real.rpow_two,massL2] using h
  have hq' := moment_limit hf (r:=q ∘ V) (fun i => (hV i).q_pos) hv.q_pos hq ht
  exact (h₂.div_const 2).add (hq'.div hq hv.q_pos.ne')

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

open TfcTf000.CriticalProfile
variable {R M : ℝ} {u : Profile N} {f : ℕ → Profile N} {V : ℕ → P}

theorem interaction_limit (h : Range N α) (hd : v ∈ D N α) (hV : ∀ i, V i ∈ D N α)
    (hf : ∀ i, Env R M (f i)) (hu : AdmissibleFunction (par N α v) u)
    (hvt : Tendsto V atTop (𝓝 v))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    Tendsto (fun i => interaction (par N α (V i)) (f i)) atTop
      (𝓝 (interaction (par N α v) u)) := by
  have hv := h.valid hd
  obtain ⟨B,hB,hg,hl⟩ := power_limit hf (r:=p ∘ V) (fun i => (h.valid (hV i)).p_pos)
    hv.p_pos (hv.p_cont.tendsto.comp hvt) ht
  have hc := bounded_ae_rieszDensityEnergy_tendsto h.dim h.pos h.lt hB
    (fun i => (hg i).meas.aestronglyMeasurable) (fun i => (hg i).bound)
    (fun i => (hg i).supp) hl
  rw [AlphaZero.interaction_eq_pairEnergy (h.par_adm hd) hu]
  exact hc.congr' (Eventually.of_forall fun i =>
    (AlphaZero.interaction_eq_pairEnergy (h.par_adm (hV i)) ((hf i).adm _)).symm)

theorem pohozaev_limit (h : Range N α) (hd : v ∈ D N α) (hV : ∀ i, V i ∈ D N α)
    (hf : ∀ i, Env R M (f i)) (hu : AdmissibleFunction (par N α v) u)
    (hvt : Tendsto V atTop (𝓝 v))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (u x)))
    (hp : ∀ i, pohozaev (par N α (V i)) (f i) = 0) :
    pohozaev (par N α v) u = 0 := by
  have hv := h.valid hd
  have hc := local_limit (α:=α) hf (fun i => h.valid (hV i)) hv hvt ht
  have hi := interaction_limit h hd hV hf hu hvt ht
  have ht' := (hc.const_mul (N:ℝ)).sub ((hi.const_mul ((N:ℝ)+α)).div
    ((hv.p_cont.tendsto.comp hvt).const_mul (2:ℝ)) (mul_pos two_pos hv.p_pos).ne')
  rw [pohozaev_eq_localEnergy]
  refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
  filter_upwards with i
  have hi' := hp i
  rw [pohozaev_eq_localEnergy] at hi'
  exact hi'.symm

theorem energy_at {a : Parameters} {w : Profile a.N} (ha : a.IsAdmissible)
    (hw : IsPohozaevCompetitor a w) :
    energy a w = a.alpha / ((a.N:ℝ)+a.alpha) * localEnergy a w := by
  have hp := hw.2.2
  rw [pohozaev_eq_localEnergy] at hp
  rw [energy_eq_localEnergy,div_mul_eq_mul_div,eq_div_iff ha.N_add_alpha_pos.ne']
  linear_combination hp

theorem local_min {a : Parameters} {w f : Profile a.N} (hw : IsGroundState a w)
    (hf : IsPohozaevCompetitor a f) : localEnergy a w ≤ localEnergy a f := by
  have ha := hw.isAdmissible
  have he := hw.minimizes f hf
  rw [energy_at ha hw.isPohozaevCompetitor,energy_at ha hf] at he
  exact (mul_le_mul_iff_right₀ (div_pos ha.alpha_pos ha.N_add_alpha_pos)).mp he

theorem scale_ratio {a : Parameters} {w : Profile a.N} (ha : a.IsAdmissible)
    (hw : IsPohozaevCompetitor a w) :
    Restoration.restoringRatio (a.N:ℝ) a.alpha a.p
      (localEnergy a w) (interaction a w) = 1 := by
  have hp := hw.2.2
  have hi := hw.1.interaction_pos ha hw.2.1
  rw [pohozaev_eq_localEnergy,sub_eq_zero] at hp
  rw [Restoration.restoringRatio,div_eq_iff (mul_pos ha.N_add_alpha_pos hi).ne',one_mul,
    mul_assoc (2*a.p),hp,mul_div_cancel₀ _ (mul_pos two_pos ha.p_pos).ne']

theorem local_comparison (h : Range N α) (hd : v ∈ D N α) (hV : ∀ i, V i ∈ D N α)
    (hvt : Tendsto V atTop (𝓝 v)) (hu : Env R M u)
    (hc : IsPohozaevCompetitor (par N α v) u) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 (localEnergy (par N α v) u)) ∧
      ∀ i w, IsGroundState (par N α (V i)) w → localEnergy (par N α (V i)) w ≤ c i := by
  have hv := h.valid hd
  have hs : ∀ᵐ x ∂volume, Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) :=
    Eventually.of_forall fun _ => tendsto_const_nhds
  have hC := local_limit (α:=α) (f:=fun _ => u) (fun _ => hu) (fun i => h.valid (hV i))
    hv hvt hs
  have hI := interaction_limit h hd hV (f:=fun _ => u) (fun _ => hu) hc.1 hvt hs
  let A := fun i => par N α (V i)
  let a := par N α v
  let r := fun i => originalRestoringScale (A i) u
  have hR : Tendsto r atTop (𝓝 1) := by
    have hp := hv.p_cont.tendsto.comp hvt
    have hi := hc.1.interaction_pos (h.par_adm hd) hc.2.1
    have hq : Tendsto (fun i => Restoration.restoringRatio (N:ℝ) α (p (V i))
        (localEnergy (A i) u) (interaction (A i) u)) atTop
        (𝓝 (Restoration.restoringRatio (a.N:ℝ) a.alpha a.p
          (localEnergy a u) (interaction a u))) :=
      (((hp.const_mul 2).mul_const (N:ℝ)).mul hC).div
        (hI.const_mul ((N:ℝ)+α)) (mul_pos (add_pos h.npos h.pos) hi).ne'
    rw [scale_ratio (h.par_adm hd) hc] at hq
    have ht := hq.rpow_const (p:=α⁻¹) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at ht
    exact ht
  refine ⟨fun i => r i ^ N * localEnergy (A i) u,?_,?_⟩
  · simpa only [one_pow,one_mul] using (hR.pow N).mul hC
  intro i w hw
  have ha := h.par_adm (hV i)
  have hf : AdmissibleFunction (A i) u := hu.adm _
  have hp := hf.localEnergy_pos ha hc.2.1
  have hi := hf.interaction_pos ha hc.2.1
  have ht := originalRestoringScale_pos ha u hp hi
  have hl := local_min hw (original_restoration_competitor ha u hf hc.2.1 hp hi)
  rw [localEnergy_dilate _ _ ht] at hl
  exact hl

theorem local_upper (h : Range N α) (hd : v ∈ D N α) (hV : ∀ i, V i ∈ D N α)
    (hvt : Tendsto V atTop (𝓝 v))
    (hf : ∀ i, IsGroundState (par N α (V i)) (f i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, localEnergy (par N α (V i)) (f i) ≤ C := by
  obtain ⟨s,hs⟩ := h.exists_actual hd
  obtain ⟨_,ht,hm⟩ := local_comparison h hd hV hvt (hs.shape.env (h.valid hd))
    (hs.ground h).isPohozaevCompetitor
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun i =>
    ((hm i _ (hf i)).trans (hC ⟨i,rfl⟩)).trans (le_max_left _ _)⟩

end Control057
end
end
