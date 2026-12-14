import Conjectures.Tfc.Tf079Part01.Compact
import Conjectures.Tfc.V2K3
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf004.SolutionPotential

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem inverse_local {H : E → E} {z : E} (ha : AnalyticAt ℝ H z)
    (hb : Function.Bijective (fderiv ℝ H z)) :
    ∃ G : E → E, AnalyticAt ℝ G (H z) ∧ G (H z) = z ∧
      (∀ᶠ w in 𝓝 z, G (H w) = w) ∧ (∀ᶠ y in 𝓝 (H z), H (G y) = y) := by
  let i : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ H z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasStrictFDerivAt H i.toContinuousLinearMap z := ha.hasStrictFDerivAt
  let e : OpenPartialHomeomorph E E := hd.toOpenPartialHomeomorph _
  have hz : z ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  refine ⟨hd.localInverse _ _ _,?_,hd.localInverse_apply_image,hd.eventually_left_inverse,
    hd.eventually_right_inverse⟩
  obtain ⟨p,hp⟩ := ha
  refine (e.hasFPowerSeriesAt_symm hz hp (i:=i) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℝ E E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hp.hasFDerivAt.fderiv.symm

theorem block_bijective (D : (ℝ × E) →L[ℝ] (ℝ × E))
    (hfst : ∀ v, (D v).1 = v.1)
    (hsnd : Function.Bijective (fun x : E => (D (0,x)).2)) : Function.Bijective D := by
  constructor
  · intro z w h
    have h1 : z.1 = w.1 := (hfst z).symm.trans ((congrArg Prod.fst h).trans (hfst w))
    have h0 : (0,z.2-w.2) = z-w := Prod.ext (by simp [h1]) rfl
    have h2 : z.2-w.2 = 0 := by
      apply hsnd.1
      dsimp only
      rw [h0,map_sub,h,sub_self,show ((0:ℝ),(0:E)) = 0 from rfl,map_zero]
    exact Prod.ext h1 (sub_eq_zero.mp h2)
  · rintro ⟨s,x⟩
    obtain ⟨v,hv⟩ := hsnd.2 (x-(D (s,0)).2)
    refine ⟨(0,v)+(s,0),Prod.ext ?_ ?_⟩
    · rw [hfst]
      simp
    · dsimp only at hv
      rw [map_add,Prod.snd_add,hv,sub_add_cancel]

theorem graphs {S : Set (ℝ × E)} {H : (ℝ × E) → (ℝ × E)} {J : (ℝ × E) → ℝ}
    (hs : ∀ z, z ∈ S ↔ H z = (z.1,0) ∧ J z = 0)
    (hh : ∀ z, (H z).1 = z.1)
    (ha : ∀ z ∈ S, AnalyticAt ℝ H z) (hj : ∀ z ∈ S, AnalyticAt ℝ J z)
    (hb : ∀ z ∈ S, Function.Bijective (fderiv ℝ H z)) :
    Charts S Prod.fst := by
  intro z hz
  have he := ((hs z).mp hz).1
  obtain ⟨G,hg,hgz,hl,hr⟩ := inverse_local (ha z hz) (hb z hz)
  rw [he] at hg hgz hr
  let F := fun t : ℝ => G (t,0)
  have ht : AnalyticAt ℝ (fun t : ℝ => (t,(0:E))) z.1 :=
    analyticAt_id.prod analyticAt_const
  have hF : AnalyticAt ℝ F z.1 := hg.comp (f:=fun t : ℝ => (t,(0:E))) ht
  have hj' := hj z hz
  rw [← show F z.1 = z from hgz] at hj'
  refine ⟨J ∘ F,F,hj'.comp hF,hgz,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hl]
      with w hw hw'
    obtain ⟨he',hjw⟩ := (hs w).mp hw
    have hFw : F w.1 = w := (congrArg G he'.symm).trans hw'
    exact ⟨(congrArg J hFw).trans hjw,hFw⟩
  · filter_upwards [ht.continuousAt.tendsto.eventually hr,hF.eventually_analyticAt] with t he' ht'
    intro hzero
    have hh' : H (F t) = (t,0) := he'
    have hfst : (F t).1 = t := (hh _).symm.trans (congrArg Prod.fst hh')
    exact ⟨ht'.continuousAt,(hs _).mpr ⟨by rw [hfst,hh'],hzero⟩,hfst⟩

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart

abbrev Segment := Icc (0:ℝ) 1
abbrev E := C(Segment,ℝ)
abbrev Z := ℝ × E

theorem resolvent (C : E →L[ℝ] E) (hc : IsCompactOperator C)
    (he : ∀ h : E, C h = h → h = 0) : Function.Bijective (fun h => h - C h) := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h|h
  · obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have heq : C v = (1:ℝ) • v := hv.apply_eq_smul
    rw [one_smul] at heq
    exact (hv.2 (he v heq)).elim
  · rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at h
    exact h

theorem fredholm (D : E) (hd : ∀ x, D x ≠ 0) (T : E →L[ℝ] E)
    (hc : IsCompactOperator T) (he : ∀ h, D * h = T h → h = 0) :
    Function.Bijective (fun h => D * h - T h) := by
  let J : E := ⟨fun x => (D x)⁻¹, D.continuous.inv₀ hd⟩
  have hdj : D*J = 1 := by
    ext x
    exact mul_inv_cancel₀ (hd x)
  have hjd : J*D = 1 := by rw [mul_comm,hdj]
  let C := (ContinuousLinearMap.mul ℝ E J).comp T
  have hc' : IsCompactOperator C := hc.clm_comp (ContinuousLinearMap.mul ℝ E J)
  have hmul (h : E) : D * C h = T h := by
    change D * (J * T h) = _
    rw [← mul_assoc,hdj,one_mul]
  have hbij := resolvent C hc' (fun h hh => he h ((congrArg (D*·) hh.symm).trans (hmul h)))
  have hD : Function.Bijective (fun h : E => D * h) := by
    refine ⟨?_,fun h => ⟨J*h,by dsimp only; rw [← mul_assoc,hdj,one_mul]⟩⟩
    intro f g hfg
    have h := congrArg (J*·) hfg
    simpa only [← mul_assoc,hjd,one_mul] using h
  have heq : (fun h => D*h - T h) = (fun h : E => D*h) ∘ (fun h => h-C h) := by
    funext h
    dsimp only [Function.comp_apply]
    rw [mul_sub,hmul]
  rw [heq]
  exact hD.comp hbij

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

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000

variable {a : Parameters} {T : E →L[ℝ] E} {J : E →L[ℝ] ℝ}

def scalar (a : Parameters) (w : E) := expo (2-a.p) w + expo (a.q-a.p) w
def slope (a : Parameters) (w : E) : E :=
  (2-a.p) • expo (2-a.p) w + (a.q-a.p) • expo (a.q-a.p) w
def response (a : Parameters) (T : E →L[ℝ] E) (z : Z) : E →L[ℝ] E :=
  Real.exp (a.alpha*z.1) • (T.comp (ContinuousLinearMap.mul ℝ E (a.p • expo a.p z.2)))
def system (a : Parameters) (T : E →L[ℝ] E) (z : Z) : Z :=
  (z.1, scalar a z.2 - Real.exp (a.alpha*z.1) • T (expo a.p z.2))
def obs (N : ℕ) (J : E →L[ℝ] ℝ) (r : ℝ) (z : Z) : ℝ :=
  Real.exp ((N:ℝ)*z.1) * J (expo r z.2)
def test (a : Parameters) (J : E →L[ℝ] ℝ) (A B : ℝ) (z : Z) : ℝ :=
  (obs a.N J 2 z - A)^2 + (obs a.N J a.q z - B)^2

theorem system_analytic (z : Z) : AnalyticAt ℝ (system a T) z := by
  have h₁ : AnalyticAt ℝ (fun y : Z => y.1) z := (ContinuousLinearMap.fst ℝ ℝ E).analyticAt z
  have h₂ : AnalyticAt ℝ (fun y : Z => y.2) z := (ContinuousLinearMap.snd ℝ ℝ E).analyticAt z
  have ht (r : ℝ) : AnalyticAt ℝ (fun y : Z => expo r y.2) z :=
    (expo_analytic r z.2).comp (f:=fun y : Z => y.2) h₂
  have hc : AnalyticAt ℝ (fun y : Z => Real.exp (a.alpha*y.1)) z :=
    (analyticAt_const.mul h₁).rexp'
  have hr : AnalyticAt ℝ (fun y : Z => T (expo a.p y.2)) z :=
    (T.analyticAt _).comp (ht a.p)
  exact h₁.prod (((ht (2-a.p)).add (ht (a.q-a.p))).sub (hc.smul hr))

theorem obs_analytic (N : ℕ) (r : ℝ) (z : Z) : AnalyticAt ℝ (obs N J r) z := by
  have h₁ : AnalyticAt ℝ (fun y : Z => y.1) z := (ContinuousLinearMap.fst ℝ ℝ E).analyticAt z
  have h₂ : AnalyticAt ℝ (fun y : Z => y.2) z := (ContinuousLinearMap.snd ℝ ℝ E).analyticAt z
  have ht : AnalyticAt ℝ (fun y : Z => expo r y.2) z :=
    (expo_analytic r z.2).comp (f:=fun y : Z => y.2) h₂
  exact (analyticAt_const.mul h₁).rexp'.mul ((J.analyticAt _).comp ht)

theorem test_analytic (A B : ℝ) (z : Z) : AnalyticAt ℝ (test a J A B) z :=
  (((obs_analytic a.N 2 z).sub analyticAt_const).pow 2).add
    (((obs_analytic a.N a.q z).sub analyticAt_const).pow 2)

theorem system_fst (z v : Z) : (fderiv ℝ (system a T) z v).1 = v.1 := by
  have hd := (system_analytic (a:=a) (T:=T) z).differentiableAt.hasFDerivAt.fst
  have hf : HasFDerivAt (fun y : Z => (system a T y).1) (ContinuousLinearMap.fst ℝ ℝ E) z :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
  exact DFunLike.congr_fun (hd.unique hf) v

theorem system_partial (z : Z) (h : E) :
    (fderiv ℝ (system a T) z (0,h)).2 = slope a z.2 * h - response a T z h := by
  let L := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hi : HasFDerivAt (fun w : E => (z.1,w)) L z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  have hsys := (system_analytic (a:=a) (T:=T) z).differentiableAt.hasFDerivAt
  have hz := (hsys.comp z.2 hi).snd
  have hp := (expo_deriv (2-a.p) z.2).add (expo_deriv (a.q-a.p) z.2)
  have ht := (T.hasFDerivAt.comp z.2 (expo_deriv a.p z.2)).const_smul
    (Real.exp (a.alpha*z.1))
  have hder := DFunLike.congr_fun (hz.unique (hp.sub ht)) h
  change (fderiv ℝ (system a T) z (0,h)).2 =
    (2-a.p) • expo (2-a.p) z.2 * h + (a.q-a.p) • expo (a.q-a.p) z.2 * h -
      response a T z h at hder
  rw [slope,add_mul]
  exact hder

def Regular (a : Parameters) (T : E →L[ℝ] E) (z : Z) : Prop :=
  (∀ x, slope a z.2 x ≠ 0) ∧ (∀ h : E, slope a z.2 * h = response a T z h → h = 0)

theorem system_regular {z : Z} (ht : IsCompactOperator T) (hr : Regular a T z) :
    Function.Bijective (fderiv ℝ (system a T) z) := by
  apply block_bijective _ (system_fst z)
  have hc : IsCompactOperator (response a T z) :=
    (ht.comp_clm (ContinuousLinearMap.mul ℝ E (a.p • expo a.p z.2))).smul
      (Real.exp (a.alpha*z.1))
  simp only [system_partial]
  exact fredholm _ hr.1 _ hc hr.2

theorem lifted_finite {S : Set Z} {A B : ℝ}
    (hs : ∀ z, z ∈ S ↔ system a T z = (z.1,0) ∧ test a J A B z = 0)
    (hc : IsCompact S) (ht : IsCompactOperator T) (hr : ∀ z ∈ S, Regular a T z) :
    S.Finite := by
  have hcharts := graphs hs (fun _ => rfl) (fun z _ => system_analytic z)
    (fun z _ => test_analytic A B z) (fun z hz => system_regular ht (hr z hz))
  exact hc.finite (discrete_of_charts hc continuous_fst.continuousOn hcharts)

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}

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

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}

def Samples (a : Parameters) (e : Space a.N) (T : E →L[ℝ] E) : Prop :=
  ∀ f r, T f r = V a f (ray e r)

def Averages (N : ℕ) (J : E →L[ℝ] ℝ) : Prop :=
  ∀ f, J f = ∫ x, f (coord x) ∂coreMeasure N 1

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

theorem Ji (N : ℕ) (f : E) : Integrable (fun x => f (coord x)) (coreMeasure N 1) := by
  have : IsFiniteMeasure (coreMeasure N 1) :=
    ⟨by simpa only [coreMeasure,Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ:=volume) (x:=(0:Space N)) (r:=1))⟩
  exact (integrable_const ‖f‖).mono' (f.continuous.comp coord_cont).aestronglyMeasurable
    (Eventually.of_forall fun x => f.norm_coe_le_norm (coord x))

theorem exists_J (N : ℕ) : ∃ J : E →L[ℝ] ℝ, Averages N J := by
  let μ := coreMeasure N 1
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ,coreMeasure,Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ:=volume) (x:=(0:Space N)) (r:=1))⟩
  let B : E →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f (coord x) ∂μ
    map_add' := fun f g => integral_add (Ji N f) (Ji N g)
    map_smul' := fun c f => integral_const_mul c (fun x => f (coord x)) }
  have hb : ∀ f, ‖B f‖ ≤ μ.real univ * ‖f‖ := by
    intro f
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
      f.norm_coe_le_norm (coord x))
  exact ⟨B.mkContinuous _ hb,fun _ => rfl⟩

end Spectral079.Chart
end
end

section
open scoped InnerProductSpace

noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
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

theorem V_round (ha : a.IsAdmissible) (f : E) : Round (V a f) := by
  let g : Space a.N → ℝ := fun y => f (coord y)
  let μ := coreMeasure a.N 1
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ,coreMeasure,Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ:=volume) (x:=(0:Space a.N)) (r:=1))⟩
  have hg : MemLp g 2 μ :=
    (memLp_const ‖f‖).mono' (f.continuous.comp coord_cont).aestronglyMeasurable
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hr : hg.toLp g ∈ radial μ := by
    let F : ℝ → ℝ := fun t => f ⟨min |t| 1,le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
    refine ⟨F,?_⟩
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    unfold F g coord
    congr 2
    simp only [abs_norm]
  have hk : Round (rieszKernel a.N a.alpha) := by
    rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
    intro x y hxy
    dsimp
    rw [hxy]
  obtain ⟨G,hG⟩ := radial_convolution hk ⟨hg.toLp g,hr⟩
  have he (x : Space a.N) : V a f x = G ‖x‖ := by
    rw [← hG x]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    exact congrArg (rieszKernel a.N a.alpha (x-y) * ·) hy.symm
  intro x y hxy
  rw [he,he,hxy]

theorem conv_eval (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (ht : Samples a e T) (hr : 0 < R) (f : E)
    {x : Space a.N} (hx : x ∈ ball (0:Space a.N) R) :
    (∫ y, rieszKernel a.N a.alpha (x-y) * f (index R y) ∂coreMeasure a.N R) =
      R^a.alpha * T f (index R x) := by
  rw [conv_scale hr,ht]
  exact congrArg (R^a.alpha * ·) (V_round ha f
    ((index_norm hr hx).symm.trans (ray_norm he _).symm))

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
open BoundaryScalar

def wave (N : ℕ) (z : Z) : Profile N :=
  (ball (0:Space N) (Real.exp z.1)).indicator (fun x => Real.exp (z.2 (index (Real.exp z.1) x)))

theorem wave_out (z : Z) {x : Space N} (hx : x ∉ ball (0:Space N) (Real.exp z.1)) :
    wave N z x = 0 := indicator_of_notMem hx _

theorem wave_in (z : Z) {x : Space N} (hx : x ∈ ball (0:Space N) (Real.exp z.1)) :
    wave N z x = Real.exp (z.2 (index (Real.exp z.1) x)) := indicator_of_mem hx _

theorem wave_occ (z : Z) (x : Space N) :
    0 < wave N z x ↔ ‖x‖ < Real.exp z.1 := by
  rw [← mem_ball_zero_iff]
  by_cases hx : x ∈ ball (0:Space N) (Real.exp z.1)
  · rw [wave_in z hx]
    exact iff_of_true (Real.exp_pos _) hx
  · rw [wave_out z hx]
    exact iff_of_false (lt_irrefl _) hx

theorem wave_nonneg (z : Z) (x : Space N) : 0 ≤ wave N z x := by
  by_cases h : x ∈ ball (0:Space N) (Real.exp z.1)
  · rw [wave_in z h]
    exact (Real.exp_pos _).le
  · exact (wave_out z h).ge

theorem wave_upper (z : Z) (x : Space N) : wave N z x ≤ Real.exp ‖z.2‖ := by
  by_cases h : x ∈ ball (0:Space N) (Real.exp z.1)
  · rw [wave_in z h]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (z.2.norm_coe_le_norm _))
  · rw [wave_out z h]
    exact (Real.exp_pos _).le

theorem wave_env (z : Z) :
    Compact.Envelope (Real.exp z.1) (Real.exp ‖z.2‖) (wave N z) := by
  refine ⟨?_,Eventually.of_forall (fun _ hx => wave_out z hx),?_⟩
  · exact ((Real.continuous_exp.comp (z.2.continuous.comp (index_cont _))).measurable.indicator
      measurableSet_ball).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (wave_nonneg z x)]
    exact wave_upper z x

theorem exp_rpow (s r : ℝ) : (Real.exp s)^r = Real.exp (r*s) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,mul_comm]

theorem wave_pow (z : Z) (r : ℝ) {x : Space N} (hx : x ∈ ball (0:Space N) (Real.exp z.1)) :
    (wave N z x)^r = expo r z.2 (index (Real.exp z.1) x) := by
  rw [wave_in z hx,exp_rpow,expo_apply]

theorem wave_obs {J : E →L[ℝ] ℝ} (hj : Averages N J) (z : Z) {r : ℝ} (hr : 0 < r) :
    localLq r (wave N z) = obs N J r z := by
  have hr' := Real.exp_pos z.1
  unfold localLq obs
  rw [hj, ← exp_rpow, ← set_scale hr']
  change (∫ x, absPow r (wave N z) x) = _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
    (s:=ball (0:Space N) (Real.exp z.1)) (by
      filter_upwards with x
      intro h
      simp only [absPow,wave_out z h,abs_zero,Real.zero_rpow hr.ne'])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [absPow,abs_of_nonneg (wave_nonneg z x)]
  exact wave_pow z r hx

theorem wave_mass {J : E →L[ℝ] ℝ} (hj : Averages N J) (z : Z) :
    massL2 (wave N z) = obs N J 2 z := by
  simpa only [localLq,absPow,Real.rpow_two,massL2] using wave_obs hj z zero_lt_two

theorem wave_pot (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (ht : Samples a e T) (z : Z)
    {x : Space a.N} (hx : x ∈ ball (0:Space a.N) (Real.exp z.1)) :
    potential a (wave a.N z) x = Real.exp (a.alpha*z.1) *
      T (expo a.p z.2) (index (Real.exp z.1) x) := by
  rw [Compact.pot_eq ha (wave_env z).supp,← exp_rpow,← conv_eval ha he ht (Real.exp_pos _) _ hx]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [absPow,abs_of_nonneg (wave_nonneg z y),wave_pow z a.p hy]

theorem law_iff {p q u W : ℝ} (hu : 0 < u) :
    u + u^(q-1) = W*u^(p-1) ↔ boundaryNonlinearity p q u = W := by
  have he : boundaryNonlinearity p q u * u^(p-1) = u + u^(q-1) := by
    unfold boundaryNonlinearity
    rw [add_mul,← Real.rpow_add hu,← Real.rpow_add hu,
        show 2-p+(p-1) = 1 by ring,show q-p+(p-1) = q-1 by ring,Real.rpow_one]
  rw [← he,mul_left_inj' (Real.rpow_pos_of_pos hu _).ne']

theorem wave_law (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (ht : Samples a e T) (z : Z) :
    SatisfiesEquation a (wave a.N z) ↔ system a T z = (z.1,0) := by
  let R := Real.exp z.1
  have hR := Real.exp_pos z.1
  have hpoint (x : Space a.N) (hx : x ∈ ball 0 R) :
      (wave a.N z x + (wave a.N z x)^(a.q-1) =
        potential a (wave a.N z) x * (wave a.N z x)^(a.p-1)) ↔
        (system a T z).2 (index R x) = 0 := by
    rw [law_iff ((wave_occ z x).mpr (mem_ball_zero_iff.mp hx)),wave_pot ha he ht z hx]
    unfold boundaryNonlinearity
    rw [wave_pow z _ hx,wave_pow z _ hx]
    exact sub_eq_zero.symm
  constructor
  · intro h
    refine Prod.ext rfl ?_
    apply ContinuousMap.ext
    apply forall_of_ae ha.1 hR
      (P:=fun r => (system a T z).2 r = 0)
      (isClosed_eq (system a T z).2.continuous continuous_const)
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae h] with x hx hx'
    exact (hpoint x hx).mp hx'
  · intro h
    filter_upwards with x
    by_cases hx : x ∈ ball (0:Space a.N) R
    · exact (hpoint x hx).mpr (by rw [h]; rfl)
    · have hp := sub_pos.mpr ha.p_gt_one
      have hq := sub_pos.mpr (ha.p_gt_one.trans ha.q_gt_p)
      simp only [wave_out z hx,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',mul_zero,add_zero]

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
variable {u v : Profile a.N}

theorem reflection_center {R : ℝ} (hr : 0 < R) {c : Space N}
    (hs : ∀ᵐ x : Space N ∂volume, ‖x‖ < R → ‖c+c-x‖ < R) : c = 0 := by
  by_contra hc
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let U := {x : Space N | ‖x‖ < R ∧ R < ‖c+c-x‖}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm)
  have hu : U.Nonempty := by
    obtain ⟨r,h₁,h₂⟩ := exists_between (max_lt hr (show R-2*‖c‖ < R by linarith))
    obtain ⟨h₀,h₃⟩ := max_lt_iff.mp h₁
    let d := r/‖c‖
    have hd : 0 < d := div_pos h₀ hn
    have he : d * ‖c‖ = r := div_mul_cancel₀ r hn.ne'
    refine ⟨-(d • c),?_,?_⟩
    · rw [norm_neg,norm_smul,Real.norm_of_nonneg hd.le,he]
      exact h₂
    · rw [sub_neg_eq_add,← two_smul ℝ c,← add_smul,norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2+d),add_mul,he]
      linarith
  obtain ⟨x,⟨hx,hy⟩,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume hu).ne' (ae_restrict_of_ae hs)
  exact hy.not_ge (he hx).le

theorem centered {z : Z} (h : IsGroundState a (wave a.N z)) : Compact.Central (wave a.N z) := by
  obtain ⟨c,f,hf,_,he⟩ := OriginalSymmetry.original_ground_translated_weak_radial h
  have hc : c = 0 := by
    apply reflection_center (Real.exp_pos z.1)
    have hmp := Measure.measurePreserving_sub_left volume (c+c)
    filter_upwards [he,hmp.quasiMeasurePreserving.ae he] with x hx hy
    intro hx'
    have hy' : ‖c+c-x-c‖ = ‖x-c‖ := by
      rw [show c+c-x-c = -(x-c) by abel,norm_neg]
    change wave a.N z (c+c-x) = f ‖c+c-x-c‖ at hy
    rw [hy',← hx] at hy
    exact (wave_occ z _).mp (hy.symm ▸ (wave_occ z x).mpr hx')
  subst c
  let M := Real.exp ‖z.2‖
  let g := fun r : ℝ => if r = 0 then M else min (f r) M
  have hg : AntitoneOn g (Ici 0) := by
    intro r hr s _ hrs
    by_cases hr0 : r = 0
    · simp only [g,hr0,ite_true]
      split
      · exact le_rfl
      · exact min_le_right _ _
    · have hpr := lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hr0)
      have hps := hpr.trans_le hrs
      simp only [g,ite_eq_right hr0,ite_eq_right hps.ne']
      exact min_le_min (hf hpr hps hrs) le_rfl
  have hN := h.isAdmissible.1
  let : NeZero a.N := ⟨by omega⟩
  refine ⟨g,hg,?_⟩
  filter_upwards [he,(volume : Measure (Space a.N)).ae_ne 0] with x hx hx0
  rw [sub_zero] at hx
  simp only [g,sub_zero,ite_eq_right (norm_ne_zero_iff.mpr hx0),← hx]
  exact (min_eq_left (wave_upper z x)).symm

def lifted (a : Parameters) : Set Z := {z | IsGroundState a (wave a.N z)}

theorem state_equations (hv : IsGroundState a v) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} {J : E →L[ℝ] ℝ} (ht : Samples a e T) (hj : Averages a.N J) (z : Z) :
    z ∈ lifted a ↔ system a T z = (z.1,0) ∧ test a J (massL2 v) (localLq a.q v) z = 0 := by
  have ha := hv.isAdmissible
  unfold test
  rw [← wave_mass hj,← wave_obs hj z ha.q_pos,← wave_law ha he ht]
  constructor
  · intro hz
    have hw : IsGroundState a (wave a.N z) := hz
    exact ⟨hw.isSolution.2.2.2,by rw [hw.common_massL2 hv,hw.common_localLq hv]; ring⟩
  · rintro ⟨heq,hzero⟩
    have hm : massL2 (wave a.N z) = massL2 v := by
      nlinarith [sq_nonneg (localLq a.q (wave a.N z)-localLq a.q v)]
    have hq : localLq a.q (wave a.N z) = localLq a.q v := by
      nlinarith [sq_nonneg (massL2 (wave a.N z)-massL2 v)]
    have hadm : AdmissibleFunction a (wave a.N z) :=
      ⟨(wave_env z).mem _,(wave_env z).mem _⟩
    have hn : NonzeroAE (wave a.N z) := by
      intro h
      exact (hv.isSolution.1.massL2_pos hv.isSolution.2.2.1).ne'
        (hm.symm.trans (hadm.massL2_eq_zero_iff.mpr h))
    have hs : IsSolution a (wave a.N z) :=
      ⟨hadm,Eventually.of_forall (wave_nonneg z),hn,heq⟩
    have hd : interaction a (wave a.N z) = interaction a v := by
      rw [hs.nehari ha,hv.isSolution.nehari ha,hm,hq]
    have hc : localEnergy a (wave a.N z) = localEnergy a v := by
      unfold localEnergy
      rw [hm,hq]
    refine ⟨ha,hs,⟨hadm,hn,?_⟩,?_⟩
    · rw [pohozaev_eq_localEnergy,hc,hd,← pohozaev_eq_localEnergy]
      exact hv.isPohozaevCompetitor.2.2
    · intro y hy
      rw [energy_eq_localEnergy,hc,hd]
      exact hv.minimizes y hy

theorem lifted_closed (hv : IsGroundState a v) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} {J : E →L[ℝ] ℝ} (ht : Samples a e T) (hj : Averages a.N J) :
    IsClosed (lifted a) := by
  have hs : lifted a = {z | system a T z = (z.1,0)} ∩
      {z | test a J (massL2 v) (localLq a.q v) z = 0} :=
    Set.ext (state_equations hv he ht hj)
  rw [hs]
  exact (isClosed_eq (continuous_iff_continuousAt.mpr fun z => (system_analytic z).continuousAt)
    (continuous_fst.prodMk continuous_const)).inter
    (isClosed_eq (continuous_iff_continuousAt.mpr fun z => (test_analytic _ _ z).continuousAt)
      continuous_const)

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
open BoundaryScalar OriginalPositiveInverse
variable {u : Profile a.N} {R R' : ℝ}

theorem jump_edge (hp : 2 < a.p) (hu : Compact.Ground a u) :
    ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      (∀ᵐ x ∂coreMeasure a.N R, jumpValue a.p a.q ≤ u x) := by
  obtain ⟨R,L,hR,hL,he,hs,hj⟩ := Compact.ground_edge hp hu
  have ha := hu.1.isAdmissible
  have hpq := ha.q_gt_p
  have hJ := Endpoint.jumpValue_pos hp hpq
  have hle : jumpValue a.p a.q ≤ L :=
    (Real.rpow_le_rpow_iff hJ.le hL.le (sub_pos.mpr ha.q_gt_two)).mp
      ((Endpoint.jumpValue_power hp hpq).trans he.symm).le
  exact ⟨R,hR,hs,hj.mono fun _ hx => hle.trans hx⟩

theorem radius_unique (hN : 1 ≤ N) (hr : 0 < R) (hr' : 0 < R')
    (h : ∀ᵐ x : Space N ∂volume, ‖x‖ < R ↔ ‖x‖ < R') : R = R' := by
  let : NeZero N := ⟨by omega⟩
  have hle {s t : ℝ} (ht : 0 < t)
      (he : ∀ᵐ x : Space N ∂volume, ‖x‖ < s ↔ ‖x‖ < t) : s ≤ t := by
    by_contra! hts
    let U := {x : Space N | t < ‖x‖ ∧ ‖x‖ < s}
    have ho : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hn : U.Nonempty := by
      obtain ⟨r,hrt,hrs⟩ := exists_between hts
      obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (ht.trans hrt).le
      exact ⟨x,hx.symm ▸ hrt,hx.symm ▸ hrs⟩
    obtain ⟨x,⟨hx,hy⟩,he'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ho.measure_pos volume hn).ne' (ae_restrict_of_ae he)
    exact hx.not_ge (he'.mp hy).le
  exact le_antisymm (hle hr' h) (hle hr (h.mono fun _ hx => hx.symm))

theorem wave_jump (hp : 2 < a.p) {z : Z} (hz : z ∈ lifted a) :
    ∀ᵐ x ∂coreMeasure a.N (Real.exp z.1), jumpValue a.p a.q ≤ wave a.N z x := by
  have hu : IsGroundState a (wave a.N z) := hz
  obtain ⟨R,hR,hs,hj⟩ := jump_edge hp ⟨hu,centered hu⟩
  have h := radius_unique hu.isAdmissible.1 hR (Real.exp_pos z.1)
    (hs.mono fun x hx => hx.symm.trans (wave_occ z x))
  rwa [← h]

theorem wave_floor (hp : 2 < a.p) {z : Z} (hz : z ∈ lifted a) :
    ∀ r : Segment, jumpValue a.p a.q ≤ Real.exp (z.2 r) := by
  have hu : IsGroundState a (wave a.N z) := hz
  apply forall_of_ae hu.isAdmissible.1 (Real.exp_pos z.1)
    (isClosed_le continuous_const (Real.continuous_exp.comp z.2.continuous))
  filter_upwards [wave_jump hp hz,ae_restrict_mem measurableSet_ball] with x hx hy
  rwa [wave_in z hy] at hx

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

theorem recover (ha : a.IsAdmissible) (hp : 2 < a.p) :
    ∃ G : C(ℝ,ℝ), ∀ z ∈ lifted a, G.comp (scalar a z.2) = z.2 := by
  obtain ⟨G,hG⟩ := upper_inverse ha hp
  refine ⟨G,?_⟩
  intro z hz
  ext r
  have h := hG _ (wave_floor hp hz r)
  simp only [boundaryNonlinearity,exp_rpow,Real.log_exp] at h
  simpa only [ContinuousMap.comp_apply,scalar,ContinuousMap.add_apply,expo_apply] using h

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
open BoundaryScalar
variable {u : Profile a.N}

theorem log_radius_compact (ha : a.IsAdmissible) (hp : 2 < a.p) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ z ∈ lifted a, z.1 ∈ K := by
  classical
  let S := centeredClasses (Compact.Ground a)
  have hocc (v : SphereClass a.N) :
      ∃ R : ℝ, v ∈ S → Occ a.p a.q v R ∧ (∀ᵐ x ∂volume, 0 < v x ↔ ‖x‖ < R) := by
    by_cases hv : v ∈ S
    · obtain ⟨f,hf,he⟩ := hv
      obtain ⟨R,hR,hs,hj⟩ := jump_edge hp hf
      have hj' := (ae_restrict_iff' measurableSet_ball).mp hj
      refine ⟨R,fun _ => ⟨⟨hR,jumpValue a.p a.q,Endpoint.jumpValue_pos hp ha.q_gt_p,
        Endpoint.jumpValue_power hp ha.q_gt_p,?_⟩,?_⟩⟩
      · filter_upwards [he,hs,hj',hf.1.isSolution.2.1] with x hx hs' hj'' hnn
        rw [← hx]
        exact ⟨fun h => hj'' (mem_ball_zero_iff.mpr h),fun h =>
          le_antisymm (le_of_not_gt fun h' => h.not_gt (hs'.mp h')) hnn⟩
      · filter_upwards [he,hs] with x hx hs'
        rwa [← hx]
    · exact ⟨0,fun h => (hv h).elim⟩
  choose θ hθ using hocc
  have ht : ContinuousOn θ S :=
    occ_continuous ha.1 ha.q_gt_two (fun v hv => (hθ v hv).1)
  have hg : ContinuousOn (Real.log ∘ θ) S :=
    ht.log (fun v hv => (hθ v hv).1.1.ne')
  refine ⟨_,(Compact.actual_compact hp).image_of_continuousOn hg,?_⟩
  intro z hz
  have hw : IsGroundState a (wave a.N z) := hz
  have h2 : MemLp (wave a.N z) 2 volume := hw.isSolution.1.1
  let v : SphereClass a.N := h2.toLp _
  have hv : v ∈ S := ⟨_,⟨hw,centered hw⟩,h2.coeFn_toLp.symm⟩
  have he : θ v = Real.exp z.1 := by
    apply radius_unique ha.1 (hθ v hv).1.1 (Real.exp_pos _)
    filter_upwards [(hθ v hv).2,h2.coeFn_toLp] with x hx hy
    change v x = wave a.N z x at hy
    rw [hy] at hx
    exact hx.symm.trans (wave_occ z x)
  exact ⟨v,hv,by rw [Function.comp_apply,he,Real.log_exp]⟩

theorem lifted_uniform (hp : 2 < a.p) (hu : Compact.Ground a u) :
    ∃ B : ℝ, ∀ z ∈ lifted a, expo a.p z.2 ∈ closedBall (0:E) B := by
  have ha := hu.1.isAdmissible
  obtain ⟨_,M,_,hM,hall⟩ := Compact.uniform hp hu
  refine ⟨M^a.p,?_⟩
  intro z hz
  have hw : IsGroundState a (wave a.N z) := hz
  have hb : ∀ r : Segment, Real.exp (z.2 r) ≤ M := by
    apply forall_of_ae ha.1 (Real.exp_pos z.1)
      (isClosed_le (Real.continuous_exp.comp z.2.continuous) continuous_const)
    filter_upwards [ae_restrict_of_ae (hall _ ⟨hw,centered hw⟩).2,
      ae_restrict_mem measurableSet_ball] with x hx hy
    rwa [wave_in z hy] at hx
  rw [mem_closedBall,dist_zero_right]
  apply (ContinuousMap.norm_le _ (Real.rpow_nonneg hM.le _)).mpr
  intro r
  rw [expo_apply,Real.norm_of_nonneg (Real.exp_pos _).le,← exp_rpow]
  exact Real.rpow_le_rpow (Real.exp_pos _).le (hb r) ha.p_pos.le

theorem lifted_compact (hp : 2 < a.p) (hu : Compact.Ground a u) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} {J : E →L[ℝ] ℝ} (ht : Samples a e T) (hj : Averages a.N J)
    (hc : IsCompactOperator T) :
    IsCompact (lifted a) := by
  have ha := hu.1.isAdmissible
  obtain ⟨G,hG⟩ := recover ha hp
  obtain ⟨K,hK,hk⟩ := log_radius_compact ha hp
  obtain ⟨B,hB⟩ := lifted_uniform hp hu
  let F : Z → Z := fun z => (z.1,G.comp (Real.exp (a.alpha*z.1) • z.2))
  have hF : Continuous F := continuous_fst.prodMk
    ((ContinuousMap.continuous_postcomp G).comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_snd))
  have hcomp := (hK.prod (hc.isCompact_closure_image_closedBall B)).image hF
  apply hcomp.of_isClosed_subset (lifted_closed hu.1 he ht hj)
  intro z hz
  have hs := ((state_equations hu.1 he ht hj z).mp hz).1
  have heq : scalar a z.2 = Real.exp (a.alpha*z.1) • T (expo a.p z.2) :=
    sub_eq_zero.mp (congrArg Prod.snd hs)
  refine ⟨(z.1,T (expo a.p z.2)),⟨hk z hz,subset_closure ⟨_,hB z hz,rfl⟩⟩,?_⟩
  change (z.1,G.comp (Real.exp (a.alpha*z.1) • T (expo a.p z.2))) = z
  rw [← heq,hG z hz]

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
open BoundaryScalar
variable {u : Profile a.N}

theorem confined_of_occ {R : ℝ} (hu : IsGroundState a u)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) :
    Compact.Confined R u := by
  filter_upwards [hu.isSolution.2.1,hs] with x hx hy
  intro h
  exact le_antisymm (le_of_not_gt fun hp => h (mem_ball_zero_iff.mpr (hy.mp hp))) hx

theorem potential_round (hp : 2 < a.p) (hu : Compact.Ground a u) :
    Round (potential a u) := by
  have ha := hu.1.isAdmissible
  obtain ⟨R,_,hs,hj⟩ := jump_edge hp hu
  have hf := confined_of_occ hu.1 hs
  have hJ := Endpoint.jumpValue_pos hp ha.q_gt_p
  obtain ⟨_,_,r,_,hr⟩ := core_bounds ha.p_pos hJ hj hu.1.isSolution.1.1 hu.2
  have hk : Round (rieszKernel a.N a.alpha) := by
    rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
    intro x y hxy
    dsimp
    rw [hxy]
  obtain ⟨G,hG⟩ := radial_convolution hk r
  have he (x : Space a.N) : potential a u x = G ‖x‖ := by
    rw [Compact.pot_eq ha hf,← hG x]
    apply integral_congr_ae
    filter_upwards [hr,ae_restrict_of_ae hu.1.isSolution.2.1] with y hy hnn
    rw [absPow,abs_of_nonneg hnn,hy]
  intro x y hxy
  rw [he,he,hxy]

theorem represented (hp : 2 < a.p) (hu : Compact.Ground a u) {e : Space a.N}
    (he : ‖e‖ = 1) : ∃ z ∈ lifted a, u =ᵐ[volume] wave a.N z := by
  have ha := hu.1.isAdmissible
  obtain ⟨R,hR,hs,hj⟩ := jump_edge hp hu
  obtain ⟨G,hG⟩ := upper_inverse ha hp
  have hv := hu.1.isSolution.potential_continuous ha
  let w : E := ⟨fun r => G (potential a u (R • ray e r)),
    G.continuous.comp (hv.comp (show Continuous (fun r => R • ray e r) by unfold ray; fun_prop))⟩
  let z : Z := (Real.log R,w)
  have hz : Real.exp z.1 = R := Real.exp_log hR
  have heq : u =ᵐ[volume] wave a.N z := by
    filter_upwards [confined_of_occ hu.1 hs,(ae_restrict_iff' measurableSet_ball).mp hj,
      hu.1.isSolution.2.2.2] with x hxo hxj hxe
    by_cases hx : x ∈ ball (0:Space a.N) R
    · have hx' : x ∈ ball (0:Space a.N) (Real.exp z.1) := hz.symm ▸ hx
      have hx0 := (Endpoint.jumpValue_pos hp ha.q_gt_p).trans_le (hxj hx)
      have hxv : ‖R • ray e (index R x)‖ = ‖x‖ := by
        rw [norm_smul,ray_norm he,index_norm hR hx,← norm_smul,smul_inv_smul₀ hR.ne']
      rw [wave_in z hx',hz]
      change u x = Real.exp (G (potential a u (R • ray e (index R x))))
      rw [potential_round hp hu hxv,← (law_iff hx0).mp hxe,hG _ (hxj hx),Real.exp_log hx0]
    · rw [hxo hx,wave_out z (by rwa [hz])]
  exact ⟨z,(isGroundState_congr_ae heq).mp hu.1,heq⟩

theorem finite_of_regular (hp : 2 < a.p)
    (hr : ∀ (e : Space a.N), ‖e‖ = 1 → ∀ T : E →L[ℝ] E, Samples a e T →
      ∀ z ∈ lifted a, Regular a T z) :
    ∃ F : Finset (Profile a.N), (∀ u ∈ F, Compact.Ground a u) ∧
      ∀ u, Compact.Ground a u → ∃ v ∈ F, u =ᵐ[volume] v := by
  classical
  by_cases h : ∃ u, Compact.Ground a u
  · obtain ⟨u,hu⟩ := h
    have ha := hu.1.isAdmissible
    have hN := ha.1
    let : NeZero a.N := ⟨by omega⟩
    obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
    obtain ⟨T,ht⟩ := exists_T ha he
    obtain ⟨J,hj⟩ := exists_J a.N
    have htc := compact_T ha he ht
    have hfin := lifted_finite (state_equations hu.1 he ht hj)
      (lifted_compact hp hu he ht hj htc) htc (hr e he T ht)
    refine ⟨hfin.toFinset.image (wave a.N),?_,?_⟩
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
      have hw : IsGroundState a (wave a.N z) := hfin.mem_toFinset.mp hz
      exact ⟨hw,centered hw⟩
    · intro v hv
      obtain ⟨z,hz,heq⟩ := represented hp hv he
      exact ⟨wave a.N z,Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hz),heq⟩
  · exact ⟨∅,by simp,fun u hu => (h ⟨u,hu⟩).elim⟩

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
open BoundaryScalar
variable {u : Profile a.N} {R : ℝ}

def Core (a : Parameters) (u : Profile a.N) (R : ℝ) : Prop :=
  let μ := coreMeasure a.N R
  let ρ := fun x => (u x)^a.p
  ∃ H : Submodule ℝ (Lp ℝ 2 μ),
      (∀ f : Lp ℝ 2 μ, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ t ∂μ, f t = g ‖t‖) ∧
      ∃ T : H ≃L[ℝ] H,
        (∀ f : H, ∀ᵐ t ∂μ, (T f).val t =
          coeff (2/a.p) (a.q/a.p) ρ t * f.val t -
            ∫ y, rieszKernel a.N a.alpha (t-y) * f.val y ∂μ) ∧
        (∃ f : H, inner ℝ f (T f) < 0) ∧
        (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (T f) < 0) →
          Module.rank ℝ M ≤ 1)

def Crossing (a : Parameters) : Prop :=
  ∀ u : Profile a.N, Compact.Ground a u → ∀ R : ℝ, 0 < R →
    (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) →
    (∀ᵐ x ∂coreMeasure a.N R, jumpValue a.p a.q ≤ u x) →
    CrossInput a.p a.q R (rieszKernel a.N a.alpha) u

theorem spectral_core (hp : 2 < a.p) (hq : a.q ≤ 2*a.p-2)
    (hx : Crossing a) (hu : Compact.Ground a u) (hR : 0 < R)
    (hs : ∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R)
    (hj : ∀ᵐ x ∂coreMeasure a.N R, jumpValue a.p a.q ≤ u x) :
    Core a u R := by
  have ha := hu.1.isAdmissible
  have hn := hu.1.isSolution
  have hL := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hbal := Endpoint.jumpValue_power hp ha.q_gt_p
  have hk : ∀ r : ℝ, 0 < r → ∀ x : Space a.N,
      rieszKernel a.N a.alpha (r • x) = r^(a.alpha-(a.N:ℝ))*rieszKernel a.N a.alpha x :=
    fun r hr => riesz_scale hr a.alpha (rieszConstant a.N a.alpha)
  have hcore := diag_operator hp ha.q_gt_p hL hbal hj hn.1.1 hu.2
    (actual_riesz ha.1 ha.alpha_pos ha.alpha_lt_N R) (hx u hu R hR hs hj)
  have hpoh := (pohozaev_eq_localEnergy a u).symm.trans hu.1.isPohozaevCompetitor.2.2
  have hmin : PhysicalMin a.N a.alpha a.p a.q (localEnergy a u) (interaction a u)
      (rieszKernel a.N a.alpha) :=
    fun w hw => hu.1.minimizes w
      ⟨⟨hw.1,hw.2.1⟩,hw.2.2.1,(pohozaev_eq_localEnergy a w).trans hw.2.2.2⟩
  refine spectral_from_core ha.alpha_pos ha.alpha_lt_N hp ha.2.2.2.2 hq hR hs
    ⟨_,hL,hj⟩ hn.1.1 hn.2.1 hu.2 hn.2.2.2 hu.1.localEnergy_pos hpoh ?_
  exact physical_jet hR ha.N_pos_real ha.alpha_pos ha.p_pos ha.q_pos hn.1.1 hn.1.2 hn.2.2.1
    hpoh hn.2.1 hs ⟨_,hL,hj⟩ hu.2 hn.2.2.2 hk hmin hcore

theorem core_injective (hs : Core a u R) (f : Profile a.N)
    (fm : MemLp f 2 (coreMeasure a.N R))
    (fr : ∃ g : ℝ → ℝ, ∀ᵐ x ∂coreMeasure a.N R, f x = g ‖x‖)
    (he : ∀ᵐ x ∂coreMeasure a.N R, diag a.p a.q (u x) * f x =
      ∫ y, rieszKernel a.N a.alpha (x-y)*f y ∂coreMeasure a.N R) :
    f =ᵐ[coreMeasure a.N R] 0 := by
  obtain ⟨H,hH,T,hT,-⟩ := hs
  obtain ⟨g,hg⟩ := fr
  let v : H := ⟨fm.toLp f,(hH _).mpr ⟨g,fm.coeFn_toLp.trans hg⟩⟩
  have hv : v.val =ᵐ[coreMeasure a.N R] f := fm.coeFn_toLp
  have hzero : T v = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hT v,hv,he,Lp.coeFn_zero ℝ 2 (coreMeasure a.N R)] with x hx hy hz h0
    have hI : (∫ y, rieszKernel a.N a.alpha (x-y)*v.val y ∂coreMeasure a.N R) =
        ∫ y, rieszKernel a.N a.alpha (x-y)*f y ∂coreMeasure a.N R := by
      apply integral_congr_ae
      filter_upwards [hv] with y h
      rw [h]
    rw [hx,hy,hI,← hz,Submodule.coe_zero,h0]
    exact sub_self _
  have hv0 : v = 0 := T.injective (hzero.trans (map_zero T).symm)
  rw [hv0,Submodule.coe_zero] at hv
  exact hv.symm.trans (Lp.coeFn_zero _ _ _)

end Spectral079.Chart
end
end

section
noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace Spectral079.Chart
open TfcTf000
variable {a : Parameters} {N : ℕ}
open BoundaryScalar

theorem slope_identity (ha : a.IsAdmissible) (w : E) (r : Segment) :
    slope a w r = diag a.p a.q (Real.exp (w r)) * (a.p * expo a.p w r) := by
  let u := Real.exp (w r)
  have hu : 0 < u := Real.exp_pos _
  have hp := ha.p_pos
  have hpow : ∀ k : ℝ, expo k w r = u^k := fun k => (expo_apply _ _ _).trans (exp_rpow _ _).symm
  have hterm (k : ℝ) :
      (k/a.p-1)*(u^a.p)^(k/a.p-2)*(a.p*u^a.p) = (k-a.p)*u^(k-a.p) := by
    have hpow' : (u^a.p)^(k/a.p-2)*u^a.p = u^(k-a.p) := by
      rw [← Real.rpow_add_one (Real.rpow_pos_of_pos hu _).ne',← Real.rpow_mul hu.le,
        show a.p*(k/a.p-2+1) = k-a.p by field_simp; ring]
    rw [← hpow']
    field_simp
  simp only [slope,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hpow]
  change _ = diag a.p a.q u * (a.p*u^a.p)
  rw [diag,add_mul,hterm,hterm]

def linearized (a : Parameters) (w h : E) := (a.p • expo a.p w) * h

theorem transfer (hp : 2 < a.p) (hq : a.q ≤ 2*a.p-2) (hx : Crossing a)
    {e : Space a.N} (he : ‖e‖ = 1) {T : E →L[ℝ] E} (ht : Samples a e T)
    {z : Z} (hz : z ∈ lifted a) : Regular a T z := by
  have hu : IsGroundState a (wave a.N z) := hz
  have ha := hu.isAdmissible
  have hp' := ha.p_pos
  have hL := Endpoint.jumpValue_pos hp ha.q_gt_p
  have hbal := Endpoint.jumpValue_power hp ha.q_gt_p
  let R := Real.exp z.1
  have hr : 0 < R := Real.exp_pos _
  have hs := spectral_core hp hq hx ⟨hu,centered hu⟩ hr
    (Eventually.of_forall (wave_occ z)) (wave_jump hp hz)
  constructor
  · intro r
    rw [slope_identity ha]
    have hd := diag_pos hp ha.q_gt_p hL hbal (wave_floor hp hz r)
    rw [expo_apply]
    exact (mul_pos hd (mul_pos hp' (Real.exp_pos _))).ne'
  · intro h hh
    let g := linearized a z.2 h
    let f : Profile a.N := fun x => g (index R x)
    let μ := coreMeasure a.N R
    have : IsFiniteMeasure μ := ⟨by
      simpa only [μ,coreMeasure,Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ:=volume) (x:=(0:Space a.N)) (r:=R))⟩
    have fm : MemLp f 2 μ :=
      MemLp.of_bound (g.continuous.comp (index_cont R)).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun x => g.norm_coe_le_norm (index R x))
    have fr : ∃ F : ℝ → ℝ, ∀ᵐ x ∂μ, f x = F ‖x‖ := by
      refine ⟨fun t => g (index R (t • e)),Eventually.of_forall ?_⟩
      intro x
      unfold f
      apply congrArg g
      apply Subtype.ext
      change min ‖R⁻¹ • x‖ 1 = min ‖R⁻¹ • (‖x‖ • e)‖ 1
      rw [norm_smul,norm_smul,norm_smul,he,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
    have hker : ∀ᵐ x ∂μ, diag a.p a.q (wave a.N z x) * f x =
        ∫ y, rieszKernel a.N a.alpha (x-y)*f y ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx'
      have hx : x ∈ ball (0:Space a.N) (Real.exp z.1) := hx'
      have heq := DFunLike.congr_fun hh (index R x)
      change slope a z.2 (index R x) * h (index R x) =
        Real.exp (a.alpha*z.1)* T g (index R x) at heq
      rw [slope_identity ha] at heq
      unfold f μ
      rw [wave_in z hx,conv_eval ha he ht hr g hx',exp_rpow]
      change diag a.p a.q (Real.exp (z.2 (index R x))) *
        (a.p * expo a.p z.2 (index R x) * h (index R x)) = _
      rw [← mul_assoc]
      exact heq
    have hf := core_injective hs f fm fr hker
    have hg : ∀ r, g r = 0 :=
      forall_of_ae ha.1 hr (P:=fun r => g r = 0)
        (isClosed_eq g.continuous continuous_const) hf
    ext r
    have hzero : a.p * expo a.p z.2 r * h r = 0 := hg r
    rw [expo_apply] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (mul_pos hp' (Real.exp_pos _)).ne'

theorem finite_centers (hp : 2 < a.p) (hq : a.q ≤ 2*a.p-2) (hx : Crossing a) :
    ∃ F : Finset (Profile a.N), (∀ u ∈ F, Compact.Ground a u) ∧
      ∀ u, Compact.Ground a u → ∃ v ∈ F, u =ᵐ[volume] v :=
  finite_of_regular hp (fun _ he _ ht _ hz => transfer hp hq hx he ht hz)

end Spectral079.Chart
end
end

section
namespace Spectral079

def OnlyCrossing : Prop :=
  ∀ a : TfcTf000.Parameters, a.IsAdmissible → a.alpha < 2 → 2 < a.p → a.q ≤ 2*a.p-2 →
    Chart.Crossing a

theorem crossing_inputs (input : OnlyCrossing) : Remaining := by
  classical
  intro N α p q hN hα hαN hp hl hq X K potential D C E P admissible ground _rad dec
  let a : TfcTf000.Parameters := ⟨N,α,p,q⟩
  have halpha : α < (N:ℝ) := hαN.trans_le (min_le_right _ _)
  have ha : a.IsAdmissible :=
    ⟨hN,hα,halpha,(show ((N:ℝ)+α)/(N:ℝ) < 2 from
      (div_lt_iff₀ (hα.trans halpha)).mpr (by linarith)).trans hp,hl⟩
  have he (w : X → ℝ) : TfcTf000.pohozaev a w = P w :=
    TfcTf000.pohozaev_eq_localEnergy a w
  have heq : (fun u => ground u ∧ dec 0 u) = Compact.Ground a := by
    funext u
    apply propext
    constructor
    · rintro ⟨⟨⟨h2,hq,hn,hpoh⟩,hpos,heq,hmin⟩,hc⟩
      exact ⟨⟨ha,⟨⟨h2,hq⟩,hpos,hn,heq⟩,⟨⟨h2,hq⟩,hn,(he u).trans hpoh⟩,
        fun w hw => hmin w ⟨hw.1.1,hw.1.2,hw.2.1,(he w).symm.trans hw.2.2⟩⟩,hc⟩
    · rintro ⟨hg,hc⟩
      have hs := hg.isSolution
      exact ⟨⟨⟨hs.1.1,hs.1.2,hs.2.2.1,(he u).symm.trans hg.isPohozaevCompetitor.2.2⟩,
        hs.2.1,hs.2.2.2,fun w hw => hg.minimizes w
          ⟨⟨hw.1,hw.2.1⟩,hw.2.2.1,(he w).trans hw.2.2.2⟩⟩,hc⟩
  have hc : Chart.Crossing a := input a ha (hαN.trans_le (min_le_left _ _)) hp hq
  constructor
  · obtain ⟨F,hF,hF'⟩ := Chart.finite_centers hp hq hc
    rw [← heq] at hF hF'
    exact ⟨F,hF,fun u hu hd => hF' u ⟨hu,hd⟩⟩
  · intro u hu hd
    have h : Compact.Ground a u := by rw [← heq]; exact ⟨hu,hd⟩
    obtain ⟨R,hR,hs,hj⟩ := Chart.jump_edge hp h
    have hJ := TfcTf000.Endpoint.jumpValue_pos hp ha.q_gt_p
    have hjump := TfcTf000.Endpoint.jumpValue_power hp ha.q_gt_p
    refine ⟨R,hR,hs,⟨_,hJ,hj⟩,?_⟩
    exact diag_operator (N:=N) (K:=K) hp ha.q_gt_p hJ hjump hj hu.1.1 hd
      (actual_riesz hN hα halpha R) (hc u h R hR hs hj)

theorem crossing_reduction (input : OnlyCrossing) : (by
    classical
    exact open MeasureTheory in
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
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
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧
        ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x-a‖;
    (∃ F : Finset (X → ℝ), (∀ u ∈ F, ground u ∧ dec 0 u) ∧
      ∀ u : X → ℝ, ground u → dec 0 u → ∃ v ∈ F, u =ᵐ[volume] v) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂volume, 0 < u x ↔ ‖x‖ < R) ∧
      let μ := (volume : Measure X).restrict (Metric.ball 0 R);
      let Y := Lp ℝ 2 μ;
      let m := 2/p; let n := q/p; let ρ := fun x => (u x)^p;
      let ell := fun x => (m-1)*(ρ x)^(m-2)+(n-1)*(ρ x)^(n-2);
      ∃ H : Submodule ℝ Y, (∀ f : Y, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖) ∧
       ∃ L : H ≃L[ℝ] H,
         (∀ f : H, ∀ᵐ x ∂μ, ((L f).val : Y) x = ell x * (f.val : Y) x -
           ∫ y, K (x-y)*(f.val : Y) y ∂μ) ∧
         (∃ f : H, inner ℝ f (L f) < 0) ∧
         (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
           Module.rank ℝ M ≤ 1))) :=
  reduction (crossing_inputs input)

end Spectral079
end

