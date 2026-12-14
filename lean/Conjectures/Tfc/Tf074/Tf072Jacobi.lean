import Conjectures.Tfc.Tf074.Tf072Contact
import Conjectures.Tfc.Tf074.Tf072KernelGeometry
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf072 by kamyururi (b85dd8cba), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf072.Jacobi
section
/- The linearized equation, scaling mode and difference quotients. -/

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000
open scoped ENNReal Topology
noncomputable section

def jdens (u : X → ℝ) (y : X) :=
  if pot u y < 1 then 3*(pot u y)^2 else 0
def jspace (u : X → ℝ) (x : X) :=
  ∫ y, k (x-y) * jdens u y

lemma jdens_nonneg (u : X → ℝ) (y : X) : 0 ≤ jdens u y := by
  unfold jdens
  split_ifs <;> positivity

lemma jdens_bound (u : X → ℝ) (y : X) : jdens u y ≤ 3 := by
  unfold jdens
  split_ifs with h
  · nlinarith [pot_nonneg u y]
  · norm_num

lemma jdens_le (u : X → ℝ) (y : X) : jdens u y ≤ 3*(pot u y)^2 := by
  unfold jdens
  split_ifs <;> first | exact le_rfl | positivity

lemma jdens_meas {u : X → ℝ} (hu : cap u) : Measurable (jdens u) := by
  have hm := (pot_cont hu).measurable
  exact Measurable.ite (measurableSet_lt hm measurable_const)
    (measurable_const.mul (hm.pow_const (2:ℕ))) measurable_const

lemma pot_decay_bound {u : X → ℝ} (hu : cap u) (x : X) (hx : 0 < ‖x‖) :
    pot u x ≤ (tailBound u/ck) * k x := by
  have hn : ‖‖x‖ • pole‖ = ‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hx.le,pole_norm,mul_one]
  have hb := pot_quadratic_bound hu hx pole_norm
  rw [pot_radial hu _ _ hn] at hb
  rw [kernel_simplify]
  have hck := ck_pos
  unfold ck at hck ⊢
  field_simp
  nlinarith only [hb]

lemma jdens_int {u : X → ℝ} (hu : cap u) : Integrable (jdens u) volume := by
  let B := Metric.ball (0:X) 1
  have hi : IntegrableOn (jdens u) B := by
    apply (integrableOn_const (C := (3:ℝ)) measure_ball_lt_top.ne).mono'
      (jdens_meas hu).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (jdens_nonneg u x)]
      exact jdens_bound u x
  have hf : MemLp (rieszFarKernel 3 1) 2 (lebesgue 3) := by
    have hm := rieszFarKernel_memLp (N:=3) (alpha:=1) (t:=2)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hm
    exact hm
  have ho : IntegrableOn (jdens u) Bᶜ := by
    apply (hf.integrable_sq.integrableOn.const_mul (3*(tailBound u/ck)^2)).mono'
      (jdens_meas hu).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := by
      simpa only [B,mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] using hx
    rw [Real.norm_eq_abs,abs_of_nonneg (jdens_nonneg u x),rieszFarKernel,indicator_of_mem hx]
    apply (jdens_le u x).trans
    have hb := pow_le_pow_left₀ (pot_nonneg u x)
      (pot_decay_bound hu x (zero_lt_one.trans_le hx')) 2
    rw [mul_pow] at hb
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3)).trans_eq (mul_assoc _ _ _).symm
  exact (integrableOn_univ.mp (by simpa using hi.union ho))

lemma jdens_local (u : X → ℝ) (x : X) :
    ∃ R > 0, ∃ b ≥ 0, ∀ᵐ y ∂lebesgue 3, y ∈ Metric.ball x R → ‖jdens u y‖ ≤ b := by
  refine ⟨1,zero_lt_one,3,by norm_num,Eventually.of_forall fun y _ => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (jdens_nonneg u y)]
  exact jdens_bound u y

theorem jspace_int {u : X → ℝ} (hu : cap u) (x : X) :
    Integrable (fun y => k (x-y)*jdens u y) volume :=
  PotentialRegularity.densityPotential_row_integrable (N:=3) (alpha:=1)
    (by decide) (by norm_num) (by norm_num) (jdens_int hu) (jdens_local u x)

theorem jspace_cont {u : X → ℝ} (hu : cap u) : Continuous (jspace u) :=
  continuous_iff_continuousAt.mpr fun x =>
    PotentialRegularity.densityPotential_continuousAt (N:=3) (alpha:=1)
      (by decide) (by norm_num) (by norm_num) (jdens_int hu) (jdens_local u x)

theorem jspace_decay {u : X → ℝ} (hu : cap u) :
    Tendsto (jspace u) (cocompact X) (𝓝 0) := by
  refine PotentialRegularity.densityPotential_tendsto_zero (N:=3) (alpha:=1)
    (by decide) (by norm_num) (by norm_num) (jdens_int hu) ?_
  intro ε hε
  have hd : Tendsto (fun y => 3*(pot u y)^2) (cocompact X) (𝓝 0) := by
    simpa using ((pot_decay hu).pow 2).const_mul (3:ℝ)
  have he : ∀ᶠ y in cocompact X, 3*(pot u y)^2 < ε := hd.eventually (gt_mem_nhds hε)
  rw [← Metric.cobounded_eq_cocompact] at he
  obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨max 1 R,by positivity,Eventually.of_forall fun y hy => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (jdens_nonneg u y)]
  exact (jdens_le u y).trans (hR (le_trans (le_max_right _ _) hy)).le

lemma ray_to_inf {R : ℝ} (hR : 0 < R) {e : X} (he : ‖e‖=1) :
    Tendsto (fun t : ℝ => (R*t) • e) atTop (cocompact X) := by
  rw [← Metric.cobounded_eq_cocompact]
  apply (Filter.hasBasis_cobounded_norm.tendsto_right_iff).mpr
  intro M _
  filter_upwards [eventually_ge_atTop (M/R),eventually_ge_atTop (0:ℝ)] with t ht ht'
  change M ≤ ‖(R*t) • e‖
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hR.le ht'),he,mul_one,mul_comm]
  exact (div_le_iff₀ hR).mp ht

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

def jray (R : ℝ) (e : X) (W : X → ℝ) (s : ℝ) := W ((R*s) • e)
def jcoef (h : ℝ → ℝ) (t s : ℝ) := K t s * (3*(h s)^2)

lemma jray_meas {W : X → ℝ} (hm : Measurable W) (R : ℝ) (e : X) :
    Measurable (jray R e W) := hm.comp (by fun_prop)

lemma jray_bdd {W : X → ℝ} (hw : ∃ b : ℝ, ∀ x, |W x| ≤ b) (R : ℝ) (e : X) :
    bdd (jray R e W) := by
  obtain ⟨b,hb⟩ := hw
  exact ⟨b,(abs_nonneg _).trans (hb 0),fun t _ => hb _⟩

lemma jdens_radial {u : X → ℝ} (hu : cap u) {x y : X} (he : ‖x‖=‖y‖) :
    jdens u x = jdens u y := by
  rw [jdens,jdens,pot_radial hu _ _ he]

lemma jdens_ray {u : X → ℝ} {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {s : ℝ} (hs : 0 < s) :
    jdens u ((R*s) • e) = if 1 < s then 3*(ray u R e s)^2 else 0 := by
  have hiff : pot u ((R*s) • e) < 1 ↔ 1 < s := by
    rw [← (hc.2 _).2.2,norm_smul,Real.norm_of_nonneg (mul_pos hc.1 hs).le,
      he,mul_one,lt_mul_iff_one_lt_right hc.1]
  simp only [jdens,hiff,ray]

lemma jpolar {u W : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (hr : ∀ x y, ‖x‖=‖y‖ → W x=W y)
    (hm : Measurable W) (hw : ∃ b : ℝ, ∀ x, |W x| ≤ b) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => K t s * (3 * (ray u R e s)^2) * jray R e W s) (Ioi 1) ∧
    (∫ y, k ((R*t) • pole-y)*jdens u y*W y) = jac R (ray u R e) (jray R e W) t := by
  let x := (R*t) • pole
  let g := fun s : ℝ => jdens u (s • e) * W (s • e)
  have hg : Measurable g := ((jdens_meas hu).comp (by fun_prop : Measurable (fun s : ℝ => s • e))).mul
    (hm.comp (by fun_prop))
  have hi : Integrable (fun y => k (x-y)*jdens u y*W y) volume := by
    obtain ⟨b,hb⟩ := hw
    have hi := jspace_int hu x
    apply (hi.norm.mul_const b).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    refine Eventually.of_forall fun y => ?_
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
  have heq (y : X) : k (x-y) * g ‖y‖ = k (x-y)*jdens u y*W y := by
    have hn : ‖‖y‖ • e‖ = ‖y‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),he,mul_one]
    dsimp only [g]
    rw [jdens_radial hu hn,hr _ _ hn,mul_assoc]
  have hi' : Integrable (fun y : X => k (x-y) * g ‖y‖) volume := by
    simpa only [heq] using hi
  obtain ⟨hA,hE⟩ := normalized_polar hg hc.1 ht hi'
  let f := fun s => K t s * g (R*s)
  let F := fun s => K t s * (3 * (ray u R e s)^2) * jray R e W s
  have h₁ : IntegrableOn f (Ioi 1) := hA.mono_set (Ioi_subset_Ioi zero_le_one)
  have h₀ : IntegrableOn f (Ioc 0 1) := hA.mono_set Ioc_subset_Ioi_self
  have hEq₁ : EqOn f F (Ioi 1) := by
    intro s hs
    dsimp only [f,F,g,jray]
    rw [jdens_ray hc he (zero_lt_one.trans hs),ite_eq_left (mem_Ioi.mp hs),← mul_assoc]
  have hEq₀ : EqOn f (fun _ => 0) (Ioc 0 1) := by
    intro s hs
    dsimp only [f,g]
    rw [jdens_ray hc he hs.1,ite_eq_right (not_lt.mpr hs.2),zero_mul,mul_zero]
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun _ ha hb => (not_lt_of_ge ha.2) hb)
  refine ⟨(integrableOn_congr_fun hEq₁ measurableSet_Ioi).mp h₁,?_⟩
  change (∫ y, k (x-y)*jdens u y*W y) = _
  simp_rw [← heq]
  rw [hE,← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union hd measurableSet_Ioi h₀ h₁,
    setIntegral_congr_fun measurableSet_Ioc hEq₀,setIntegral_congr_fun measurableSet_Ioi hEq₁,
    integral_zero,zero_add]
  rfl

theorem jac_base {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (jcoef (ray u R e) t) (Ioi 1) ∧
    jspace u ((R*t) • pole) = R/Real.pi * ∫ s in Ioi (1:ℝ), jcoef (ray u R e) t s := by
  simpa only [jspace,jac,jcoef,jray,mul_one] using! jpolar (W := fun _ => 1) hu hc he
    (fun _ _ _ => rfl) measurable_const ⟨1,fun _ => by simp⟩ ht

theorem jac_base_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => K t s * (3*(ray u R e s)^2)) (Ioi 1) := (jac_base hu hc he ht).1

theorem physical_jac {u W : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (hr : ∀ x y, ‖x‖=‖y‖ → W x=W y)
    (hm : Measurable W) (hw : ∃ b : ℝ, ∀ x, |W x| ≤ b)
    (hE : ∀ x, W x = ∫ y, k (x-y)*jdens u y*W y)
    {t : ℝ} (ht : 0 < t) : jray R e W t = jac R (ray u R e) (jray R e W) t := by
  have hx : ‖(R*t) • e‖ = ‖(R*t) • pole‖ := by rw [norm_smul,norm_smul,he,pole_norm]
  rw [jray,hr _ _ hx,hE]
  exact (jpolar hu hc he hr hm hw ht).2

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

def jdiff (h : ℝ → ℝ) (t s : ℝ) := jcoef h t s - h t * jcoef h 1 s
def jgap (h : ℝ → ℝ) (t s : ℝ) := |jdiff h t s| - jcoef h t s
def jnorm (R : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  R/Real.pi * ∫ s in Ioi (1:ℝ), |jdiff h t s|

lemma jcoef_nn (h : ℝ → ℝ) {t s : ℝ} (ht : 0 < t) (hs : 1 < s) :
    0 ≤ jcoef h t s := by
  have hs' : 0 < s := by linarith
  unfold jcoef K
  by_cases he : s=t
  · simp [he]
  have hp : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr he)
  have hh : 1 ≤ (s+t)/|s-t| := (one_le_div hp).mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hh)) (by positivity)

lemma jcoef_cont (h : ℝ → ℝ) {t s : ℝ} (ht : 0 < t) (hs : 1 < s) (hne : s ≠ t) :
    ContinuousAt (fun r => jcoef h r s) t := by
  have hs' : 0 < s := by linarith
  have hn := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hm : ContinuousAt (fun r => (s+r)/|s-r|) t :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id).abs hn
  have hp : (s+t)/|s-t| ≠ 0 := div_ne_zero (by positivity) hn
  exact ((continuousAt_const.div continuousAt_id ht.ne').mul (hm.log hp)).mul continuousAt_const

lemma jdiff_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (jdiff (ray u R e) t) (Ioi 1) :=
  (jac_base hu hc he ht).1.sub ((jac_base hu hc he zero_lt_one).1.const_mul _)

lemma jgap_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (jgap (ray u R e) t) (Ioi 1) :=
  (jdiff_int hu hc he ht).abs.sub (jac_base hu hc he ht).1

lemma jgap_abs {h : ℝ → ℝ} {t s : ℝ} (ht : 0 < t) (hs : 1 < s) :
    |jgap h t s| ≤ |h t| * jcoef h 1 s := by
  change abs (|jcoef h t s - h t*jcoef h 1 s| - jcoef h t s) ≤ _
  have hn := jcoef_nn h ht hs
  have hp := jcoef_nn h zero_lt_one hs
  calc
    _ = abs (|jcoef h t s - h t*jcoef h 1 s| - |jcoef h t s|) := by rw [abs_of_nonneg hn]
    _ ≤ |jcoef h t s - h t*jcoef h 1 s - jcoef h t s| := abs_abs_sub_abs_le_abs_sub _ _
    _ = _ := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg hp]

lemma jgap_cont {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    ContinuousOn (fun t => ∫ s in Ioi (1:ℝ), jgap (ray u R e) t s) (Ici 1) := by
  let h := ray u R e
  have hh : Continuous h := (pot_cont hu).comp (by fun_prop)
  have hb (t : ℝ) (ht : 1 ≤ t) : |h t| ≤ 1 := by
    rcases ht.eq_or_lt with ha|ha
    · subst t
      rw [show h 1 = 1 from contact_one hc he,abs_one]
    · exact ray_bounded hc he t ha
  intro t ht
  have ht' := zero_lt_one.trans_le (mem_Ici.mp ht)
  refine tendsto_integral_filter_of_dominated_convergence (F := jgap h)
    (f := jgap h t) (jcoef h 1) ?_ ?_ (jac_base hu hc he zero_lt_one).1 ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (jgap_int hu hc he (zero_lt_one.trans_le hr)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact (jgap_abs (zero_lt_one.trans_le hr) hs).trans
      (mul_le_of_le_one_left (jcoef_nn h zero_lt_one hs) (hb r hr))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne t)] with s hs hne
    have hg := jcoef_cont h ht' hs hne
    exact (((hg.sub (hh.continuousAt.mul continuousAt_const)).abs.sub hg).continuousWithinAt)

lemma jnorm_split {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    jnorm R (ray u R e) t =
      jspace u ((R*t) • pole) + R/Real.pi * ∫ s in Ioi (1:ℝ), jgap (ray u R e) t s := by
  rw [jnorm,(jac_base hu hc he ht).2]
  unfold jgap
  rw [integral_sub (jdiff_int hu hc he ht).abs (jac_base hu hc he ht).1]
  ring

theorem jnorm_cont {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    ContinuousOn (jnorm R (ray u R e)) (Ici 1) := by
  have hc' : Continuous (fun t : ℝ => jspace u ((R*t) • pole)) := (jspace_cont hu).comp (by fun_prop)
  exact (hc'.continuousOn.add (continuousOn_const.mul (jgap_cont hu hc he))).congr
    (fun _ ht => jnorm_split hu hc he (zero_lt_one.trans_le ht))

lemma jnorm_one {u : X → ℝ} {R : ℝ} (hc : contact u R) {e : X} (he : ‖e‖=1) :
    jnorm R (ray u R e) 1 = 0 := by
  simp only [jnorm,jdiff,contact_one hc he,one_mul,sub_self,abs_zero,integral_zero,mul_zero]

lemma jnorm_le {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    jnorm R (ray u R e) t ≤ jspace u ((R*t) • pole) +
      |ray u R e t| * jspace u ((R*1) • pole) := by
  rw [jnorm_split hu hc he ht,(jac_base hu hc he zero_lt_one).2,mul_left_comm |ray u R e t|,
    ← integral_const_mul |ray u R e t|]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono_ae (jgap_int hu hc he ht)
      ((jac_base hu hc he zero_lt_one).1.const_mul _) ?_) (div_pos hc.1 Real.pi_pos).le)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (le_abs_self _).trans (jgap_abs ht hs)

theorem jnorm_decay {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) : Tendsto (jnorm R (ray u R e)) atTop (𝓝 0) := by
  have hj : Tendsto (fun t : ℝ => jspace u ((R*t) • pole)) atTop (𝓝 0) :=
    (jspace_decay hu).comp (ray_to_inf hc.1 pole_norm)
  have hh : Tendsto (ray u R e) atTop (𝓝 0) :=
    (pot_decay hu).comp (ray_to_inf hc.1 he)
  have hh' := hj.add (hh.abs.mul_const (jspace u ((R*1) • pole)))
  rw [abs_zero,zero_mul,zero_add] at hh'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh' ?_ ?_
  · exact Eventually.of_forall fun t => mul_nonneg (div_pos hc.1 Real.pi_pos).le
      (integral_nonneg fun _ => abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact jnorm_le hu hc he ht

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

lemma collar_bound {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 1)) (ho : f 1 = 0)
    (ht : Tendsto f atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 < t → f t ≤ 1/2 + C*w t := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hc 1 (mem_Ici.mpr le_rfl))
    (1/2) (by norm_num)
  obtain ⟨M,hfar⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  let S := Icc (1+δ) M
  have sub : S ⊆ Ici 1 := fun x hx => (show 1 ≤ 1+δ by linarith).trans hx.1
  have hw : ContinuousOn w S := by
    unfold w
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.pow 3) (fun t ht =>
      pow_ne_zero 3 (zero_lt_one.trans_le (mem_Ici.mp (sub ht))).ne')
  have hp (t : ℝ) (ht : t ∈ S) : 0 < w t :=
    weight_pos ((lt_add_of_pos_right 1 hδ).trans_le ht.1)
  have hq : ContinuousOn (fun t => f t/w t) S :=
    (hc.mono sub).div hw (fun t ht => (hp t ht).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hq
  refine ⟨max C 0,le_max_right _ _,fun t ht => ?_⟩
  have hwt := weight_pos ht
  have hc0 : 0 ≤ max C 0 * w t := mul_nonneg (le_max_right _ _) hwt.le
  rcases lt_or_ge t (1+δ) with hl|hl
  · have hd : dist t 1 < δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]; linarith
    have h := hnear (mem_Ici.mpr ht.le) hd
    rw [ho,dist_zero_right,Real.norm_eq_abs] at h
    linarith [(le_abs_self (f t)).trans h.le]
  rcases le_or_gt M t with hr|hr
  · linarith [hfar t hr]
  have hb : f t/w t ≤ C := hC ⟨t,⟨hl,hr.le⟩,rfl⟩
  have hle := (div_le_iff₀ hwt).mp (hb.trans (le_max_left _ 0))
  linarith

lemma tilt_numeric {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x y : ℝ), 0 ≤ x → y ≤ 1/2 + C*x →
      1589/1600*x + ε*y ≤ 1590/1600*(x+ε) := by
  let ε := 1/(1600*(C+1))
  have he : 0 < ε := by unfold ε; positivity
  have hec : ε*C ≤ 1/1600 := by
    unfold ε
    field_simp
    linarith
  refine ⟨ε,he,fun x y hx hy => ?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hec hx,mul_le_mul_of_nonneg_left hy he.le]

theorem jac_tilt {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 1 < t →
      1589/1600*w t + ε*jnorm R (ray u R e) t ≤ 1590/1600*(w t+ε) := by
  obtain ⟨C,hC,hb⟩ := collar_bound (jnorm_cont hu hc he) (jnorm_one hc he) (jnorm_decay hu hc he)
  obtain ⟨ε,hε,hε'⟩ := tilt_numeric hC
  exact ⟨ε,hε,fun t ht => hε' _ _ (weight_pos ht).le (hb t ht)⟩

lemma jdiff_row (h : ℝ → ℝ) (t s : ℝ) :
    |jdiff h t s| * w s = row h h t s := by
  have he : jdiff h t s = L h t s * Q h h s := by
    unfold jdiff jcoef L Q
    ring
  rw [he,abs_mul,abs_of_nonneg (Q_pos _ _ _)]
  rfl

theorem jac_int {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {g : ℝ → ℝ} (hm : Measurable g) (hb : bdd g)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => jcoef (ray u R e) t s * g s) (Ioi 1) := by
  obtain ⟨C,_,hC⟩ := hb
  have hi := (jac_base hu hc he ht).1
  apply (hi.abs.mul_const C).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hC s (mem_Ioi.mp hs).le) (abs_nonneg _)

lemma jac_diff_eq {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {g : ℝ → ℝ} (hm : Measurable g) (hb : bdd g)
    {t : ℝ} (ht : 0 < t) :
    jac R (ray u R e) g t - ray u R e t * jac R (ray u R e) g 1 =
      R/Real.pi * ∫ s in Ioi (1:ℝ), jdiff (ray u R e) t s * g s := by
  let h := ray u R e
  change R/Real.pi * (∫ s in Ioi (1:ℝ), jcoef h t s * g s) -
    h t * (R/Real.pi * ∫ s in Ioi (1:ℝ), jcoef h 1 s * g s) = _
  rw [mul_left_comm (h t),← mul_sub,← integral_const_mul (h t),
    ← integral_sub (jac_int hu hc he hm hb ht) ((jac_int hu hc he hm hb zero_lt_one).const_mul _)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only [jdiff,h]
  ring

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

lemma jdiff_majorize {R C ε t : ℝ} {h g : ℝ → ℝ} (hR : 0 < R)
    (ht : 1 < t) (hr : regularRow h h) (hi : IntegrableOn (jdiff h t) (Ioi 1))
    (hb : rowBound R h h) (hC : 0 ≤ C) (hε : 0 < ε)
    (hg : ∀ s, 1 < s → |g s| ≤ C*(w s+ε)) :
    |R/Real.pi * ∫ s in Ioi (1:ℝ), jdiff h t s * g s| ≤
      C*(1589/1600*w t + ε*jnorm R h t) := by
  have hRp := div_pos hR Real.pi_pos
  have hw := weight_pos ht
  have hm : (∫ s in Ioi (1:ℝ), |jdiff h t s * g s|) ≤
      C*((∫ s in Ioi (1:ℝ), row h h t s) + ε*(∫ s in Ioi (1:ℝ), |jdiff h t s|)) := by
    by_cases hgint : IntegrableOn (fun s => |jdiff h t s * g s|) (Ioi 1)
    · rw [← integral_const_mul ε,← integral_add (hr t ht) (hi.abs.const_mul ε),
        ← integral_const_mul C]
      apply integral_mono_ae hgint (((hr t ht).add (hi.abs.const_mul ε)).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [abs_mul,Pi.add_apply,← jdiff_row]
      exact (mul_le_mul_of_nonneg_left (hg s hs) (abs_nonneg _)).trans_eq (by ring)
    · rw [integral_undef hgint]
      refine mul_nonneg hC (add_nonneg ?_ (mul_nonneg hε.le (integral_nonneg fun _ => abs_nonneg _)))
      exact setIntegral_nonneg measurableSet_Ioi fun s hs => by
        rw [← jdiff_row]
        exact mul_nonneg (abs_nonneg _) (weight_pos hs).le
  have hrow : R/Real.pi * (∫ s in Ioi (1:ℝ), row h h t s) ≤ 1589/1600 * w t := by
    have hbt := hb t ht
    rw [div_mul_eq_mul_div] at hbt
    exact (div_le_iff₀ hw).mp hbt
  rw [abs_mul,abs_of_pos hRp]
  calc
    _ ≤ R/Real.pi * (C*((∫ s in Ioi (1:ℝ), row h h t s) +
        ε*(∫ s in Ioi (1:ℝ), |jdiff h t s|))) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hm) hRp.le
    _ = C*((R/Real.pi * (∫ s in Ioi (1:ℝ), row h h t s)) + ε*jnorm R h t) := by
      unfold jnorm
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hrow le_rfl) hC

theorem jac_zero {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (hb : rowBound R (ray u R e) (ray u R e))
    {g : ℝ → ℝ} (hm : Measurable g) (hw : bdd g)
    (hg : ∀ t : ℝ, 1 < t → g t = jac R (ray u R e) g t - ray u R e t * jac R (ray u R e) g 1) :
    ∀ t : ℝ, 1 < t → g t = 0 := by
  let h := ray u R e
  have heq (t : ℝ) (ht : 1 < t) :
      g t = R/Real.pi * ∫ s in Ioi (1:ℝ), jdiff h t s * g s :=
    (hg t ht).trans (jac_diff_eq hu hc he hm hw (zero_lt_one.trans ht))
  obtain ⟨ε,hε,hε'⟩ := jac_tilt hu hc he
  obtain ⟨B,hB,hbound⟩ := hw
  have hr := ray_regular hc hc he (pot_cont hu) (pot_cont hu)
  have hi (n : ℕ) : ∀ t : ℝ, 1 < t →
      |g t| ≤ ((1590/1600:ℝ)^n*(B/ε))*(w t+ε) := by
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero,one_mul]
      exact (hbound t ht.le).trans <| by
        rw [mul_add,div_mul_cancel₀ _ hε.ne']
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) (weight_pos ht).le)
    | succ n ih =>
      intro t ht
      let C := (1590/1600:ℝ)^n*(B/ε)
      have hC : 0 ≤ C := by unfold C; positivity
      rw [heq t ht]
      apply (jdiff_majorize hc.1 ht hr (jdiff_int hu hc he (zero_lt_one.trans ht))
        hb hC hε ih).trans
      exact (mul_le_mul_of_nonneg_left (hε' t ht) hC).trans_eq (by unfold C; rw [pow_succ]; ring)
  intro t ht
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1590/1600) (by norm_num : (1590:ℝ)/1600 < 1)
  have hlim := ge_of_tendsto ((hz.mul_const (B/ε)).mul_const (w t+ε))
    (Eventually.of_forall fun n => hi n t ht)
  exact abs_nonpos_iff.mp (by simpa using hlim)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def dilBound (f : ℝ → ℝ) (A : ℝ) :=
    0 ≤ A ∧ ∀ (a : ℝ), 1 < a → ∀ s : ℝ,
      0 ≤ f (a*s) ∧ f (a*s) ≤ f s ∧ f s - f (a*s) ≤ A*(a-1)

lemma ray_dilBound {u : X → ℝ} (h : cap u) (R : ℝ) (e : X) :
    ∃ A : ℝ, dilBound (ray u R e) A := by
  obtain ⟨A,hA,hA'⟩ := cap_dilation_lipschitz h
  refine ⟨A,hA,fun a ha s => ?_⟩
  rw [ray_scaledD]
  exact ⟨pot_nonneg _ _,pot_smul_le h ha _,hA' a ha _⟩

lemma diffD_bound {f : ℝ → ℝ} {A : ℝ} (hb : dilBound f A)
    {a : ℝ} (ha : 1 < a) (s : ℝ) : |diffD f a s| ≤ A := by
  obtain ⟨_,hle,hbd⟩ := hb.2 a ha s
  rw [diffD,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ha.le))]
  exact (div_le_iff₀ (sub_pos.mpr ha)).mpr hbd

lemma diffD_cap_nonneg {f : ℝ → ℝ} {A : ℝ} (hb : dilBound f A)
    {a : ℝ} (ha : 1 < a) (s : ℝ) : 0 ≤ diffD (capD f) a s := by
  obtain ⟨hn,hle,_⟩ := hb.2 a ha s
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (le_min hn zero_le_one)
    (min_le_min_right 1 hle) _)) (sub_nonneg.mpr ha.le)

lemma diffD_cap_core_bound {f : ℝ → ℝ} {A : ℝ} (hb : dilBound f A)
    {a : ℝ} (ha : 1 < a) (s : ℝ) : |diffD (capD f) a s| ≤ 3*A := by
  obtain ⟨hn,hle,hbd⟩ := hb.2 a ha s
  rw [abs_of_nonneg (diffD_cap_nonneg hb ha s),diffD,div_le_iff₀ (sub_pos.mpr ha)]
  exact (cube_drop_le (hn.trans hle) hn hle).trans (by linarith only [hbd])

lemma diffD_cap_ext_bound {f : ℝ → ℝ} {A : ℝ} (hb : dilBound f A)
    {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : f s < 1) : |diffD (capD f) a s| ≤ 3*(f s)^2*A := by
  obtain ⟨hn,hle,hbd⟩ := hb.2 a ha s
  rw [abs_of_nonneg (diffD_cap_nonneg hb ha s),diffD,div_le_iff₀ (sub_pos.mpr ha)]
  unfold capD
  rw [min_eq_left hs.le,min_eq_left (hle.trans hs.le)]
  have hq : (f s)^2 + f s*f (a*s) + (f (a*s))^2 ≤ 3*(f s)^2 := by nlinarith
  calc
    _ = ((f s)^2 + f s*f (a*s) + (f (a*s))^2)*(f s-f (a*s)) := by ring
    _ ≤ 3*(f s)^2*(f s-f (a*s)) := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hle)
    _ ≤ 3*(f s)^2*(A*(a-1)) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

lemma meas_D {f : ℝ → ℝ} (hf : Measurable f) (a t : ℝ) :
    Measurable (fun s => K t s * diffD (capD f) a s) := by
  unfold K diffD capD
  fun_prop

lemma diffD_core_tendsto {u : X → ℝ} (h : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a => ∫ s in Ioc (0:ℝ) 1,
      K t s * diffD (capD (ray u R e)) a s) (𝓝[>] (1:ℝ)) (𝓝 0) := by
  obtain ⟨A,hA⟩ := ray_dilBound h R e
  have hi := (K_core_D h hc he ht).abs.mul_const (3*A)
  have hz : (∫ _s in Ioc (0:ℝ) 1, (0:ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun s => |K t s| * (3*A)) _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne (1:ℝ))] with s hs hn
    simpa using (capD_core_lim hc he hs.1 (lt_of_le_of_ne hs.2 hn)).const_mul (K t s)
  · exact Eventually.of_forall fun a =>
      (meas_D (ray_contD h R e).measurable a t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (diffD_cap_core_bound hA ha s) (abs_nonneg _)

lemma diffD_ext_tendsto {u : X → ℝ} (h : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ}
    (hi : IntegrableOn (fun s => K t s * (3*(ray u R e s)^2)) (Ioi 1)) :
    Tendsto (fun a => ∫ s in Ioi (1:ℝ),
      K t s * diffD (capD (ray u R e)) a s) (𝓝[>] (1:ℝ))
        (𝓝 (∫ s in Ioi (1:ℝ), K t s * (3*(ray u R e s)^2) * coeffD (ray u R e) s)) := by
  obtain ⟨A,hA⟩ := ray_dilBound h R e
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s => |K t s * (3*(ray u R e s)^2)| * A) _ _ (hi.abs.mul_const A)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,ray_diff_ae h hc.1 he] with s hs hd
    rw [mul_assoc]
    exact (diffD_cap_lim hd (ray_belowD hc he hs)).const_mul _
  · exact Eventually.of_forall fun a =>
      (meas_D (ray_contD h R e).measurable a t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ 3*(ray u R e s)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (diffD_cap_ext_bound hA ha (ray_belowD hc he hs))
      (abs_nonneg _)

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def radialD (R : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  jac R f (coeffD f) t - f t

lemma radialD_meas {f : ℝ → ℝ} (hf : Measurable f) (R : ℝ) :
    Measurable (radialD R f) := (jac_meas_D hf (coeffD_meas _) R).sub hf

theorem cap_dilation_tendsto {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a => diffD (ray u R e) a t) (𝓝[>] (1:ℝ))
      (𝓝 (radialD R (ray u R e) t)) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] (1:ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := diffD_core_tendsto hu hc he ht
  have h₂ := diffD_ext_tendsto hu hc he (jac_base_int hu hc he ht)
  have hlim := ((ha.mul_const (R/Real.pi)).mul (h₁.add h₂)).sub_const (ray u R e t)
  simp only [one_mul,zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with a hagt
  exact (diffD_eq_split hu hc.1 he hagt ht).symm

theorem radialD_ae {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    radialD R (ray u R e) =ᵐ[volume.restrict (Ioi (1:ℝ))] coeffD (ray u R e) := by
  filter_upwards [ray_diff_ae hu hc.1 he,ae_restrict_mem measurableSet_Ioi] with t hd ht
  exact tendsto_nhds_unique (cap_dilation_tendsto hu hc he (zero_lt_one.trans ht)) (diffD_lim hd)

theorem radialD_bdd {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) : bdd (radialD R (ray u R e)) := by
  obtain ⟨A,hA⟩ := ray_dilBound hu R e
  refine ⟨A,hA.1,fun t ht => ?_⟩
  apply le_of_tendsto (cap_dilation_tendsto hu hc he (zero_lt_one.trans_le ht)).abs
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact diffD_bound hA ha t

theorem radialD_equation {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (t : ℝ) :
    radialD R (ray u R e) t =
      jac R (ray u R e) (radialD R (ray u R e)) t - ray u R e t := by
  unfold radialD jac
  apply congrArg (fun z => R/Real.pi*z - ray u R e t)
  apply integral_congr_ae
  filter_upwards [radialD_ae hu hc he] with s hs
  exact congrArg (fun z => K t s * (3*(ray u R e s)^2) * z) hs.symm

theorem cap_dilation {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) :
    ∃ d : ℝ → ℝ, Measurable d ∧ bdd d ∧ ∀ t, 1 ≤ t →
      d t = jac R (ray u R e) d t - ray u R e t :=
  ⟨radialD R (ray u R e),radialD_meas (ray_contD hu R e).measurable R,
    radialD_bdd hu hc he,fun t _ => radialD_equation hu hc he t⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
noncomputable section

lemma jac_vanish {R : ℝ} {h g : ℝ → ℝ} (hg : ∀ s : ℝ, 1 < s → g s = 0)
    (t : ℝ) : jac R h g t = 0 := by
  unfold jac
  rw [setIntegral_congr_fun measurableSet_Ioi
    (f := fun s => K t s * (3*(h s)^2) * g s) (g := fun _ => 0)
    (fun s hs => by dsimp only; rw [hg s hs,mul_zero]),integral_zero,mul_zero]

lemma bdd_comb {χ d : ℝ → ℝ} (hχ : bdd χ) (hd : bdd d) (a b : ℝ) :
    bdd (fun t => a*χ t - b*d t) := by
  obtain ⟨B,hB,hB'⟩ := hχ
  obtain ⟨C,hC,hC'⟩ := hd
  refine ⟨|a| * B + |b| * C,by positivity,fun t ht => ?_⟩
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hB' t ht) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hC' t ht) (abs_nonneg _))

lemma jac_comb {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) {χ d : ℝ → ℝ}
    (hχ : Measurable χ) (hbχ : bdd χ) (hd : Measurable d) (hbd : bdd d)
    (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    jac R (ray u R e) (fun s => a*χ s - b*d s) t =
      a*jac R (ray u R e) χ t - b*jac R (ray u R e) d t := by
  let h := ray u R e
  change R/Real.pi * (∫ s in Ioi (1:ℝ), jcoef h t s * (a*χ s - b*d s)) =
    a*(R/Real.pi * ∫ s in Ioi (1:ℝ), jcoef h t s * χ s) -
    b*(R/Real.pi * ∫ s in Ioi (1:ℝ), jcoef h t s * d s)
  rw [mul_left_comm a,mul_left_comm b,← mul_sub,
    ← integral_const_mul a,← integral_const_mul b,
    ← integral_sub ((jac_int hu hc he hχ hbχ ht).const_mul a)
      ((jac_int hu hc he hd hbd ht).const_mul b)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  ring

theorem jacobi_exterior_zero {u : X → ℝ} (hu : cap u) {R : ℝ} (hc : contact u R)
    {e : X} (he : ‖e‖=1) (hb : rowBound R (ray u R e) (ray u R e))
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hbχ : bdd χ)
    (hE : ∀ t : ℝ, 1 ≤ t → χ t = jac R (ray u R e) χ t) :
    ∀ t : ℝ, 1 < t → χ t = 0 := by
  obtain ⟨d,hd,hbd,hD⟩ := cap_dilation hu hc he
  let g := fun s : ℝ => d 1 * χ s - χ 1 * d s
  have hg : Measurable g := (measurable_const.mul hχ).sub (measurable_const.mul hd)
  have hbg : bdd g := bdd_comb hbχ hbd _ _
  have hJ (t : ℝ) (ht : 1 ≤ t) :
      jac R (ray u R e) g t = g t - χ 1 * ray u R e t := by
    unfold g
    rw [jac_comb hu hc he hχ hbχ hd hbd _ _ (zero_lt_one.trans_le ht),← hE t ht]
    linear_combination χ 1 * hD t ht
  have hJ1 : jac R (ray u R e) g 1 = -χ 1 := by
    rw [hJ 1 le_rfl,contact_one hc he]
    unfold g
    ring
  have hzero : ∀ t : ℝ, 1 < t → g t = 0 := by
    refine jac_zero hu hc he hb hg hbg (fun t ht => ?_)
    rw [hJ t ht.le,hJ1]
    ring
  have h₁ : jac R (ray u R e) χ 1 = 0 := by
    rw [← hE 1 le_rfl]
    rw [jac_vanish hzero] at hJ1
    linarith
  refine jac_zero hu hc he hb hχ hbχ (fun t ht => ?_)
  rw [h₁,mul_zero,sub_zero]
  exact hE t ht.le

theorem row_jacobi (hb : RowGoal) : JacobiGoal := by
  intro u hu W hr hm hw hE
  obtain ⟨R,hc⟩ := cap_contact hu
  have hz := jacobi_exterior_zero hu hc pole_norm (hb u u hu hu R R pole hc hc pole_norm)
    (jray_meas hm.measurable R pole) (jray_bdd hw R pole)
    (fun _ ht => physical_jac hu hc pole_norm hr hm.measurable hw hE (zero_lt_one.trans_le ht))
  have hW (y : X) (hp : pot u y < 1) : W y = 0 := by
    have hy := (hc.2 y).2.2.mpr hp
    have ht := (one_lt_div hc.1).mpr hy
    have heq : ‖(R*(‖y‖/R)) • pole‖ = ‖y‖ := by
      rw [mul_div_cancel₀ _ hc.1.ne',norm_smul,Real.norm_of_nonneg (norm_nonneg _),
        pole_norm,mul_one]
    exact (hr _ _ heq).symm.trans (hz _ ht)
  funext x
  rw [hE]
  change (∫ y, k (x-y)*jdens u y*W y) = 0
  have heq (y : X) : k (x-y)*jdens u y*W y = 0 := by
    unfold jdens
    split_ifs with hy
    · rw [hW y hy,mul_zero]
    · rw [mul_zero,zero_mul]
  simp only [heq,integral_zero]

theorem raw_iff_row_finite : RawTF072 ↔ RowGoal ∧ FiniteQ := by
  rw [raw_iff_row_jacobi_finite]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,row_jacobi h.1,h.2⟩⟩

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

lemma point_subseq {F : ℕ → X → ℝ} (hb : ∀ n x, |F n x| ≤ 1)
    (he : Equicontinuous F) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ W : X → ℝ, Continuous W ∧
      (∀ x, |W x| ≤ 1) ∧ ∀ x, Tendsto (fun n => F (i n) x) atTop (𝓝 (W x)) := by
  let d := TopologicalSpace.denseSeq X
  let S : Set (ℕ → ℝ) := {v | ∀ k, v k ∈ Icc (-1:ℝ) 1}
  have hs : IsCompact S := isCompact_pi_infinite (fun k => isCompact_Icc)
  let P : ℕ → ℕ → ℝ := fun n k => F n (d k)
  have hp (n : ℕ) : P n ∈ S := fun k => abs_le.mp (hb _ _)
  obtain ⟨w,_,i,hi,hl⟩ := hs.tendsto_subseq hp
  have hq (k : ℕ) : Tendsto (fun n => F (i n) (d k)) atTop (𝓝 (w k)) :=
    tendsto_pi_nhds.mp hl k
  have hC (x : X) : CauchySeq (fun n => F (i n) x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hδ'⟩ := Metric.equicontinuousAt_iff.mp (he x) (ε/3) (by positivity)
    obtain ⟨k,hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x hδ
    have hd (n : ℕ) : dist (F (i n) x) (F (i n) (d k)) < ε/3 := hδ' (d k) ((dist_comm (d k) x).trans_lt hk) (i n)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hq k).cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    calc
      _ ≤ dist (F (i m) x) (F (i m) (d k)) + dist (F (i m) (d k)) (F (i n) x) :=
        dist_triangle _ _ _
      _ ≤ dist (F (i m) x) (F (i m) (d k)) +
        (dist (F (i m) (d k)) (F (i n) (d k)) + dist (F (i n) (d k)) (F (i n) x)) := by
        exact add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε := by
        rw [dist_comm (F (i n) (d k))]
        linarith [hd m,hd n]
  choose W hW using fun x => cauchySeq_tendsto_of_complete (hC x)
  have hc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hδ'⟩ := Metric.equicontinuousAt_iff.mp (he x) (ε/2) (by positivity)
    refine ⟨δ,hδ,fun {y} hy => ?_⟩
    rw [dist_comm]
    exact (le_of_tendsto ((hW x).dist (hW y)) (Eventually.of_forall fun n =>
      (hδ' y hy (i n)).le)).trans_lt (by linarith)
  exact ⟨i,hi,W,hc,fun x => le_of_tendsto (hW x).abs (Eventually.of_forall fun n => hb _ _),hW⟩

lemma point_nonzero {F : ℕ → X → ℝ} {Y : X → ℝ}
    (he : Equicontinuous F) (hy : Tendsto Y (cocompact X) (𝓝 0))
    (hf : ∀ n x, |F n x| ≤ Y x) (hn : ∀ n, ∃ x, 1/2 < |F n x|)
    {W : X → ℝ} (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (W x))) :
    W ≠ 0 := by
  have htail : ∀ᶠ x in cocompact X, Y x < 1/2 :=
    hy.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨S,hS,hout⟩ := mem_cocompact.mp htail
  choose x hx using hn
  have hmem (n : ℕ) : x n ∈ S := by
    by_contra hc
    exact (hx n).not_ge ((hf n _).trans (le_of_lt (hout hc)))
  obtain ⟨z,_,j,hj,hz⟩ := hS.tendsto_subseq hmem
  obtain ⟨δ,hδ,hδ'⟩ := Metric.equicontinuousAt_iff.mp (he z) (1/4) (by norm_num)
  intro hzero
  have hlim := (hl z).abs.comp hj.tendsto_atTop
  rw [hzero,Pi.zero_apply,abs_zero] at hlim
  obtain ⟨n,hn',hδn⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and
    (Metric.tendsto_nhds.mp hz δ hδ)).exists
  have hdist := hδ' _ hδn (j n)
  change |F (j n) z| < 1/4 at hn'
  change dist (F (j n) z) (F (j n) (x (j n))) < 1/4 at hdist
  rw [Real.dist_eq] at hdist
  have hsub := abs_abs_sub_abs_le_abs_sub (F (j n) z) (F (j n) (x (j n)))
  linarith [(abs_lt.mp (hsub.trans_lt hdist)).1,hx (j n)]

end
end Scout072
end

section
namespace Scout072
open MeasureTheory Filter Set TfcTf000
open scoped Topology ENNReal
noncomputable section

def field (f : X → ℝ) (x : X) := ∫ y, k (x-y)*f y

structure Guard (m : X → ℝ) : Prop where
  integ : Integrable m volume
  nn : ∀ x, 0 ≤ m x
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, m x ≤ C
  decay : Tendsto m (cocompact X) (𝓝 0)

def under (m f : X → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ ∀ᵐ y ∂volume, |f y| ≤ m y

lemma Guard.local_bound {m : X → ℝ} (hm : Guard m) (x : X) :
    ∃ R > 0, ∃ b ≥ 0, ∀ᵐ y ∂lebesgue 3, y ∈ Metric.ball x R → ‖m y‖ ≤ b := by
  obtain ⟨C,hC,hb⟩ := hm.bd
  refine ⟨1,zero_lt_one,C,hC,Eventually.of_forall fun y _ => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (hm.nn y)]
  exact hb y

lemma Guard.row {m : X → ℝ} (hm : Guard m) (x : X) :
    Integrable (fun y => k (x-y)*m y) volume :=
  PotentialRegularity.densityPotential_row_integrable (N:=3) (alpha:=1)
    (by decide) (by norm_num) (by norm_num) hm.integ (hm.local_bound x)

lemma Guard.cont {m : X → ℝ} (hm : Guard m) : Continuous (field m) :=
  continuous_iff_continuousAt.mpr fun x =>
    PotentialRegularity.densityPotential_continuousAt (N:=3) (alpha:=1)
      (by decide) (by norm_num) (by norm_num) hm.integ (hm.local_bound x)

lemma Guard.small {m : X → ℝ} (hm : Guard m) : Tendsto (field m) (cocompact X) (𝓝 0) := by
  refine PotentialRegularity.densityPotential_tendsto_zero (N:=3) (alpha:=1)
    (by decide) (by norm_num) (by norm_num) hm.integ ?_
  intro ε hε
  have he := hm.decay.eventually (gt_mem_nhds hε)
  rw [← Metric.cobounded_eq_cocompact] at he
  obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨max 1 R,by positivity,Eventually.of_forall fun y hy => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (hm.nn y)]
  exact (hR (le_trans (le_max_right _ _) hy)).le

lemma km_meas (x : X) : Measurable (fun y => k (x-y)) := by
  simp_rw [kernel_simplify]
  fun_prop

lemma Guard.row_under {m f : X → ℝ} (hm : Guard m) (hf : under m f) (x : X) :
    Integrable (fun y => k (x-y)*f y) volume := by
  apply (hm.row x).mono' ((km_meas x).aestronglyMeasurable.mul hf.1)
  filter_upwards [hf.2] with y hy
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (k_nonneg _)]
  exact mul_le_mul_of_nonneg_left hy (k_nonneg _)

lemma Guard.field_bound {m f : X → ℝ} (hm : Guard m) (hf : under m f) (x : X) :
    |field f x| ≤ field m x := by
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hm.row_under hf x).abs (hm.row x) ?_)
  filter_upwards [hf.2] with y hy
  rw [abs_mul,abs_of_nonneg (k_nonneg _)]
  exact mul_le_mul_of_nonneg_left hy (k_nonneg _)

def osc (m : X → ℝ) (z x : X) := ∫ y, |k (x-y)-k (z-y)| * m y
def loss (m : X → ℝ) (z x y : X) := (|k (x-y)-k (z-y)|-k (x-y))*m y

lemma Guard.osc_row {m : X → ℝ} (hm : Guard m) (z x : X) :
    Integrable (fun y => |k (x-y)-k (z-y)| * m y) volume := by
  refine ((hm.row x).sub (hm.row z)).abs.congr (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.sub_apply]
  rw [← sub_mul,abs_mul,abs_of_nonneg (hm.nn y)]

lemma Guard.loss_row {m : X → ℝ} (hm : Guard m) (z x : X) :
    Integrable (loss m z x) volume := by
  refine ((hm.osc_row z x).sub (hm.row x)).congr (Eventually.of_forall fun y => ?_)
  rw [Pi.sub_apply,loss,sub_mul]

lemma Guard.osc_split {m : X → ℝ} (hm : Guard m) (z x : X) :
    osc m z x = field m x + ∫ y, loss m z x y := by
  rw [osc,field,← integral_add (hm.row x) (hm.loss_row z x)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [loss]
  ring

lemma Guard.osc_small {m : X → ℝ} (hm : Guard m) (z : X) :
    Tendsto (osc m z) (𝓝 z) (𝓝 0) := by
  have hl : Tendsto (fun x => ∫ y, loss m z x y) (𝓝 z) (𝓝 (∫ y, loss m z z y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := loss m z)
      (f := loss m z z) (fun y => k (z-y)*m y)
      (Eventually.of_forall fun x => (hm.loss_row z x).aestronglyMeasurable) ?_ (hm.row z) ?_
    · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
      rw [loss,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hm.nn y)]
      apply mul_le_mul_of_nonneg_right _ (hm.nn y)
      have hb := abs_abs_sub_abs_le_abs_sub (k (x-y) - k (z-y)) (k (x-y))
      rwa [abs_of_nonneg (k_nonneg (x-y)),sub_right_comm,sub_self,zero_sub,
        abs_neg,abs_of_nonneg (k_nonneg (z-y))] at hb
    · filter_upwards [(volume : Measure X).ae_ne z] with y hy
      have hk : ContinuousAt (fun x => k (x-y)) z := by
        simp_rw [kernel_simplify]
        have hn : ‖z-y‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm))
        fun_prop (disch:=assumption)
      exact (((hk.sub continuousAt_const).abs.sub hk).mul continuousAt_const).tendsto
  have ht := (hm.cont.continuousAt (x := z) |>.tendsto).add hl
  rw [← hm.osc_split,show osc m z z=0 by simp [osc]] at ht
  exact ht.congr' (Eventually.of_forall fun x => (hm.osc_split z x).symm)

lemma Guard.field_diff {m f : X → ℝ} (hm : Guard m) (hf : under m f) (z x : X) :
    dist (field f z) (field f x) ≤ osc m z x := by
  rw [dist_comm,Real.dist_eq,field,field,← integral_sub (hm.row_under hf x) (hm.row_under hf z)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((hm.row_under hf x).sub (hm.row_under hf z)).abs (hm.osc_row z x) ?_)
  filter_upwards [hf.2] with y hy
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

lemma Guard.equi {m : X → ℝ} (hm : Guard m) {g : ℕ → X → ℝ} (hg : ∀ n, under m (g n)) :
    Equicontinuous (fun n => field (g n)) := by
  intro z
  refine Metric.equicontinuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp
    ((hm.osc_small z).eventually (gt_mem_nhds hε))
  exact ⟨δ,hδ,fun x hx n => (hm.field_diff (hg n) z x).trans_lt (hδ' hx)⟩

end
end Scout072
end

section
namespace Scout072
open Filter Set
open scoped Topology
noncomputable section

def res (l x : ℝ) := x + x^l
def slopeFactor (l c : ℝ) := 1 + l * c^(l-1)

lemma slopeFactor_ge {l c : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ c) : 1 ≤ slopeFactor l c :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hl) (Real.rpow_nonneg hc _))

lemma secant_lt {l x y : ℝ} (hl : 1 ≤ l) (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Icc x y, res l y - res l x = slopeFactor l c * (y-x) := by
  have hc : ContinuousOn (fun t : ℝ => t^l) (Icc x y) :=
    (Real.continuous_rpow_const (zero_le_one.trans hl)).continuousOn
  obtain ⟨c,hc',hs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^l) (fun t => l*t^(l-1))
    hxy hc (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne'))
  refine ⟨c,⟨hc'.1.le,hc'.2.le⟩,?_⟩
  have he := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hs
  unfold res slopeFactor
  linear_combination -he

lemma secant {l x y : ℝ} (hl : 1 ≤ l) (hx : 0 < x) (hy : 0 < y) :
    ∃ c ∈ Icc (min x y) (max x y), res l x - res l y = slopeFactor l c * (x-y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,he⟩ := secant_lt hl hx h
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨c,hc,by linear_combination -he⟩
  · subst y
    exact ⟨x,by simp,by simp⟩
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact secant_lt hl hy h

lemma response_injective {l x y : ℝ} (hl : 1 ≤ l) (hx : 0 < x) (hy : 0 < y)
    (he : res l x = res l y) : x = y := by
  obtain ⟨c,hc,h⟩ := secant hl hx hy
  have hs := zero_lt_one.trans_le (slopeFactor_ge hl ((lt_min hx hy).trans_le hc.1).le)
  rw [he,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hs.ne')

lemma secant_density {l x y c D : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ c)
    (he : res l x - res l y = slopeFactor l c * (x-y)) :
    (x^3-y^3)/D = (x^2+x*y+y^2) * (slopeFactor l c)⁻¹ *
      ((res l x-res l y)/D) := by
  have hs := (zero_lt_one.trans_le (slopeFactor_ge hl hc)).ne'
  rw [he,mul_div_assoc (slopeFactor l c),← mul_assoc,inv_mul_cancel_right₀ hs]
  ring

lemma secant_bound {l x y D : ℝ} (hl : 1 ≤ l) (hx : 0 < x) (hy : 0 < y)
    (hb : |(res l x - res l y)/D| ≤ 1) :
    |(x^3-y^3)/D| ≤ 2*(x^2+y^2) := by
  obtain ⟨c,hc,he⟩ := secant hl hx hy
  have hc' := ((lt_min hx hy).trans_le hc.1).le
  have hs := slopeFactor_ge hl hc'
  have hsi : (slopeFactor l c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hsp : 0 < slopeFactor l c := zero_lt_one.trans_le hs
  rw [secant_density hl hc' he,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (x^2+x*y+y^2)*(slopeFactor l c)⁻¹)]
  apply (mul_le_of_le_one_right (by positivity) hb).trans
  apply (mul_le_of_le_one_right (by positivity) hsi).trans
  nlinarith [sq_nonneg (x-y)]

lemma slope_subcritical {l c : ℕ → ℝ} {a : ℝ} (hl : Tendsto l atTop atTop)
    (hc : Tendsto c atTop (𝓝 a)) (h0 : 0 < a) (ha : a < 1) :
    Tendsto (fun n => (slopeFactor (l n) (c n))⁻¹) atTop (𝓝 1) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hb0 := h0.trans hb
  have hdec : Tendsto (fun n => l n * b^(l n - 1)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log b)
      (neg_pos.mpr (Real.log_neg hb0 hb'))).comp hl).div_const b
    simpa only [Function.comp_def,Real.rpow_one,neg_neg,Real.rpow_sub_one hb0.ne',
      Real.rpow_def_of_pos hb0,zero_div,mul_div_assoc] using h
  have hd : Tendsto (fun n => l n * (c n)^(l n - 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec ?_ ?_
    · filter_upwards [hl.eventually_ge_atTop 1,hc.eventually (lt_mem_nhds h0)] with n hn hn'
      exact mul_nonneg (zero_le_one.trans hn) (Real.rpow_nonneg hn'.le _)
    · filter_upwards [hl.eventually_ge_atTop 1,hc.eventually (lt_mem_nhds h0),
        hc.eventually (gt_mem_nhds hb)] with n hn hn' hn''
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn'.le hn''.le (sub_nonneg.mpr hn))
        (zero_le_one.trans hn)
  simpa only [slopeFactor,add_zero,inv_one] using (hd.const_add 1).inv₀ (by norm_num)

lemma slope_supercritical {l c : ℕ → ℝ} {a : ℝ} (hl : Tendsto l atTop atTop)
    (hc : Tendsto c atTop (𝓝 1)) (hp : Tendsto (fun n => (c n)^(l n)) atTop (𝓝 a))
    (ha : 0 < a) :
    Tendsto (fun n => (slopeFactor (l n) (c n))⁻¹) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => (c n)^(l n - 1)) atTop (𝓝 a) := by
    have hh := hp.div hc one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one)] with n hn
    exact (Real.rpow_sub_one hn.ne' (l n)).symm
  have ht := tendsto_atTop_add_const_left atTop 1 (hl.atTop_mul_pos ha hd)
  exact ht.inv_tendsto_atTop

end
end Scout072
end

section
namespace Scout072
open Filter Set
open scoped Topology
noncomputable section

lemma squeeze_minmax {x y c : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 a))
    (hc : ∀ n, c n ∈ Icc (min (x n) (y n)) (max (x n) (y n))) :
    Tendsto c atTop (𝓝 a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun n => (hc n).1) (fun n => (hc n).2)
  · simpa only [min_self] using hx.min hy
  · simpa only [max_self] using hx.max hy

lemma squeeze_rpow {x y c l : ℕ → ℝ} (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hl : ∀ n, 1 ≤ l n)
    (hc : ∀ n, c n ∈ Icc (min (x n) (y n)) (max (x n) (y n))) (n : ℕ) :
    c n ^ (l n) ∈ Icc (min (x n ^ l n) (y n ^ l n)) (max (x n ^ l n) (y n ^ l n)) := by
  have hcp := ((lt_min (hx n) (hy n)).trans_le (hc n).1).le
  have hn := zero_le_one.trans (hl n)
  rcases le_total (x n) (y n) with ha|ha
  · have hh := hc n
    rw [min_eq_left ha,max_eq_right ha] at hh
    exact ⟨min_le_of_left_le (Real.rpow_le_rpow (hx n).le hh.1 hn),
      le_max_of_le_right (Real.rpow_le_rpow hcp hh.2 hn)⟩
  · have hh := hc n
    rw [min_eq_right ha,max_eq_left ha] at hh
    exact ⟨min_le_of_right_le (Real.rpow_le_rpow (hy n).le hh.1 hn),
      le_max_of_le_left (Real.rpow_le_rpow hcp hh.2 hn)⟩

theorem density_linear_limit {l x y d : ℕ → ℝ} {V W : ℝ}
    (hl : Tendsto l atTop atTop) (hl' : ∀ n, 1 ≤ l n)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hV : 0 < V) (hV' : V ≠ 1)
    (ha : Tendsto x atTop (𝓝 (min V 1))) (hb : Tendsto y atTop (𝓝 (min V 1)))
    (hX : Tendsto (fun n => res (l n) (x n)) atTop (𝓝 V))
    (hY : Tendsto (fun n => res (l n) (y n)) atTop (𝓝 V))
    (hW : Tendsto (fun n => (res (l n) (x n)-res (l n) (y n))/d n) atTop (𝓝 W)) :
    Tendsto (fun n => (x n^3-y n^3)/d n) atTop (𝓝 ((if V < 1 then 3*V^2 else 0)*W)) := by
  choose c hc hEq using fun n => secant (hl' n) (hx n) (hy n)
  have hc' := squeeze_minmax ha hb hc
  have hp : Tendsto (fun n => c n ^ l n) atTop (𝓝 (V-min V 1)) := by
    have hX' : Tendsto (fun n => x n ^ l n) atTop (𝓝 (V-min V 1)) := by
      simpa only [res,add_sub_cancel_left] using hX.sub ha
    have hY' : Tendsto (fun n => y n ^ l n) atTop (𝓝 (V-min V 1)) := by
      simpa only [res,add_sub_cancel_left] using hY.sub hb
    exact squeeze_minmax hX' hY' (squeeze_rpow hx hy hl' hc)
  have hfac : Tendsto (fun n => (slopeFactor (l n) (c n))⁻¹) atTop
      (𝓝 (if V < 1 then 1 else 0)) := by
    by_cases h : V < 1
    · rw [ite_eq_left h]
      rw [min_eq_left h.le] at hc'
      exact slope_subcritical hl hc' hV h
    · have h' := lt_of_le_of_ne (not_lt.mp h) hV'.symm
      rw [ite_eq_right h]
      rw [min_eq_right h'.le] at hc' hp
      exact slope_supercritical hl hc' hp (sub_pos.mpr h')
  have hprod := ((((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)).mul hfac).mul hW
  have hid : ((min V 1)^2 + min V 1*min V 1 + (min V 1)^2)*(if V < 1 then 1 else 0)
      = if V < 1 then 3*V^2 else 0 := by
    split_ifs with h
    · rw [min_eq_left h.le]
      ring
    · ring
  rw [hid] at hprod
  refine hprod.congr' (Eventually.of_forall fun n => ?_)
  exact (secant_density (D := d n) (hl' n) ((lt_min (hx n) (hy n)).trans_le (hc n).1).le
    (hEq n)).symm

end
end Scout072
end
end

end TF075Prior
