import Conjectures.Tfc.Tf042.Compactness

-- Collision
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open Tf042Selection.Height041
variable {N : ℕ}

structure Collision (m : ℕ → ℝ) (f g : ℕ → Profile N) : Prop where
  approach : Tendsto m atTop (𝓝 2)
  lower : ∀ i, 7/4 < m i
  left : Family m f
  right : Family m g
  distinct : ∀ i, ¬ f i =ᵐ[volume] g i
  pointL : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (bubble N x))
  pointR : ∀ᵐ x, Tendsto (fun i => g i x) atTop (𝓝 (bubble N x))

theorem collisions (hn : 1 ≤ N) (hu : ¬ NearUnique N) :
    ∃ (m : ℕ → ℝ) (f g : ℕ → Profile N), Collision m f g := by
  have hbad : ∀ ε : ℝ, 0 < ε → ε < 1/4 →
      ∃ m : ℝ, 2-ε < m ∧ m < 2 ∧ ∃ f g : Profile N,
        maxer (offset N) m f ∧ maxer (offset N) m g ∧ ¬ f =ᵐ[volume] g := by
    intro ε he he'
    by_contra h
    apply hu
    refine ⟨ε,he,he',?_⟩
    intro m hm hm' f g hf hg hc hd
    have hm0 : 0 < m := by linarith
    have hp : 1 < 2/m := (one_lt_div hm0).mpr hm'
    have hmf := (maxer_iff hn hp (offset N)).mpr ⟨hf,hc⟩
    have hmg := (maxer_iff hn hp (offset N)).mpr ⟨hg,hd⟩
    rw [show 2/(2/m) = m by field_simp] at hmf hmg
    exact by_contra fun hne => h ⟨m,hm,hm',f,g,hmf,hmg,hne⟩
  let ε := fun i : ℕ => min (1/8:ℝ) (1 / ((i:ℝ)+1))
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [min_eq_right (by norm_num : (0:ℝ) ≤ 1/8)] using
      ((tendsto_const_nhds (x:=(1/8:ℝ))).min tendsto_one_div_add_atTop_nhds_zero_nat)
  choose m h1 h2 f g hf hg hne using fun i => hbad (ε i) (by unfold ε; positivity)
    ((min_le_left _ _).trans_lt (by norm_num))
  have hm : Tendsto m atTop (𝓝 2) := by
    have hh := ht.const_sub 2
    rw [sub_zero] at hh
    exact hh.squeeze tendsto_const_nhds (fun i => (h1 i).le) (fun i => (h2 i).le)
  have hlo (i) : 7/4 < m i := by
    have he : ε i ≤ 1/8 := min_le_left _ _
    linarith [h1 i]
  have hl : Family m f := fun i => ⟨by linarith [hlo i],h2 i,hf i⟩
  have hr : Family m g := fun i => ⟨by linarith [hlo i],h2 i,hg i⟩
  have hfs := (endpoint_limit hn m f hm hl).2
  have hgs := (endpoint_limit hn m g hm hr).2
  have htwo : ENNReal.ofReal 2 ≠ 0 := by norm_num
  obtain ⟨s,hs,hfl⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f:=f) (g:=bubble N)
    htwo hfs).exists_seq_tendsto_ae
  obtain ⟨t,hst,hgl⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f:=g ∘ s) (g:=bubble N)
    htwo (hgs.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  let u := s ∘ t
  exact ⟨m ∘ u,f ∘ u,g ∘ u,hm.comp (hs.comp hst).tendsto_atTop,fun i => hlo (u i),
    fun i => hl (u i),fun i => hr (u i),fun i => hne (u i),
    hfl.mono (fun x hx => hx.comp hst.tendsto_atTop),hgl⟩

theorem uniqueness_from_collisions (hn : 1 ≤ N)
    (hc : ∀ (m : ℕ → ℝ) (f g : ℕ → Profile N), ¬ Collision m f g) : NearUnique N := by
  by_contra h
  obtain ⟨m,f,g,hc'⟩ := collisions hn h
  exact hc m f g hc'
end Dot042
end
end

-- Domain
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m p : ℝ} {f g : Profile N}

structure Domain (m : ℝ) (f : Profile N) : Prop where
  lm : MemLp f (ENNReal.ofReal m) (lebesgue N)
  l2 : MemLp f 2 (lebesgue N)
  near : FiniteNearForm f

theorem domain_max (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hf : maxer (offset N) m f) :
    IsGlobalMaximizer N m f ∧ Domain m f := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have h : IsGlobalMaximizer N m f := by
    rw [← show 2/(2/m) = m by field_simp] at hf ⊢
    exact ((maxer_iff hn hp _).mp hf).1
  exact ⟨h,h.1.memLp_m,h.1.memLp_two,h.2.1⟩

theorem Domain.add (hf : Domain m f) (hg : Domain m g) : Domain m (f+g) := by
  refine ⟨hf.lm.add hg.lm,hf.l2.add hg.l2,?_⟩
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have h : Integrable (fun z => 2 * nearIntegrand f z + 2 * nearIntegrand g z) (lebesgue N) :=
    ((show Integrable _ _ from hf.near).const_mul 2).add ((show Integrable _ _ from hg.near).const_mul 2)
  apply h.mono' (hk.mul (continuous_translationError (hf.l2.add hg.l2)).measurable).aestronglyMeasurable
  filter_upwards with z
  unfold nearIntegrand
  rw [Pi.mul_apply,Real.norm_of_nonneg (criticalNearIntegrand_nonneg _ _ _)]
  apply (mul_le_mul_of_nonneg_left (translationError_add_le hf.l2 hg.l2 z) (nearK_nn N z)).trans
  exact le_of_eq (by ring)

theorem Domain.scale (hf : Domain m f) (t : ℝ) : Domain m (fun x => t*f x) := by
  refine ⟨hf.lm.const_mul t,hf.l2.const_mul t,?_⟩
  have h : Integrable (nearIntegrand f) (lebesgue N) := hf.near
  apply (h.const_mul (t^2)).congr
  filter_upwards with z
  change t^2 * (criticalNearKernel N 0 z * translationError f z) =
    criticalNearKernel N 0 z * translationError (P2Mass.amplitude t f) z
  rw [translationError_amplitude]
  ring

theorem Domain.sub (hf : Domain m f) (hg : Domain m g) : Domain m (f-g) := by
  simpa only [neg_one_mul,show (fun x => -g x) = -g from rfl,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sq_int (hf : MemLp f 2 (lebesgue N)) : Integrable (fun x => |f x|^2) (lebesgue N) := by
  simpa only [sq_abs] using hf.integrable_sq

theorem Domain.abs (hf : Domain m f) : Domain m |f| := by
  refine ⟨hf.lm.abs,hf.l2.abs,?_⟩
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have h : Integrable (nearIntegrand f) (lebesgue N) := hf.near
  apply h.mono' (hk.mul (continuous_translationError hf.l2.abs).measurable).aestronglyMeasurable
  filter_upwards with z
  unfold nearIntegrand
  rw [Pi.mul_apply,Real.norm_of_nonneg (criticalNearIntegrand_nonneg _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (nearK_nn N z)
  apply integral_mono (sq_int (hf.l2.abs.sub (memLp_translate hf.l2.abs z)))
    (sq_int (hf.l2.sub (memLp_translate hf.l2 z)))
  exact fun x => pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (f x) (f (x-z))) 2

theorem Domain.raw (hp : 0 < p) (hf : Domain (2/p) f) (hn : NonnegativeAE f)
    (h : 0 < massL2 f) : Raw p f := by
  refine ⟨hn,hf.lm,hf.l2,lt_of_le_of_ne (localLq_nonneg _ _) ?_,h,hf.near⟩
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => rpow_nonneg (abs_nonneg _) _)
    (finite_power_integrable (by positivity : 0 < 2/p) hf.lm)).mp hz.symm
  apply h.ne'
  unfold massL2
  suffices h1 : (fun x => |f x|^2) =ᵐ[lebesgue N] 0 by rw [integral_congr_ae h1]; simp
  filter_upwards [hzero] with x hx
  by_cases hx' : f x = 0
  · simp [hx']
  exact False.elim ((rpow_pos_of_pos (abs_pos.mpr hx') (2/p)).ne' hx)
end Dot042
end
end

-- Signed
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {p : ℝ} {f g : Profile N}

theorem Domain.pair_int (hf : Domain (2/p) f) (hg : Domain (2/p) g)
    {α : ℝ} (ha : 0 < α) (han : α < N)
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible) :
    Integrable (pairIntegrand (rieszKernel N α) f g) (pairs N) := by
  have h := hf.abs.add hg.abs
  have hn : NonnegativeAE (|f|+|g|) :=
    Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hi := partial_density_riesz_pair_integrable hpar hn h.lm h.l2
  have hm : AEMeasurable (pairIntegrand (rieszKernel N α) f g) (pairs N) :=
    ((hf.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      (hg.l2.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with z
  have hk := rieszKernel_nonneg ha han (z.1-z.2)
  simp only [pairIntegrand,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,Pi.add_apply,Pi.abs_apply]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hk)
    (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) (by positivity)

theorem corr_abs (f : Profile N) (z : Space N) : |correlation f z| ≤ correlation |f| z := by
  unfold correlation
  simpa only [abs_mul,Pi.abs_apply] using
    (abs_integral_le_integral_abs (μ:=lebesgue N) (f:=fun x => f x*f (x-z)))

theorem Domain.far_first (hg : Domain (2/p) g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun a : ℝ => farCorrelationIntegral a g)
      (𝓝[>] 0) (𝓝 (farCorrelationIntegral 0 g)) := by
  let a := alphaZeroWindow N p
  have ha : 0 < a := alphaZeroWindow_pos hN hp
  have hpar := zeroParameters_isAdmissible hN hp le_rfl ha le_rfl
  have hi := (pairEnergy_first_order_identity hN ha (alphaZeroWindow_lt_N hN hp)
    hg.l2.abs (hg.abs.pair_int hg.abs ha (alphaZeroWindow_lt_N hN hp) hpar)).1
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact .of_forall fun b => ((criticalFarKernel_measurable N b).mul
      (continuous_correlation hg.l2).measurable).aestronglyMeasurable
  · filter_upwards [hsmall] with b hb
    exact .of_forall fun z => by
      have h := criticalTailKernel_le_fixed (R := 1) hb.le z
      rw [criticalTailKernel_one, criticalTailKernel_one] at h
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h (corr_abs g z) (abs_nonneg _) ((abs_nonneg _).trans h)
  · refine .of_forall fun z => ?_
    have ht : Tendsto (fun b : ℝ => b) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (ht.sub_const (N : ℝ))
      simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hpow.mul_const (correlation g z)
    · simp only [criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds

theorem Domain.pair_limit (hg : Domain (2/p) g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun b : ℝ => (rieszDensityEnergy N b g - massL2 g) / b)
      (𝓝[>] 0) (𝓝 (criticalForm g)) := by
  have hm := kernelMassFactor_first_order hN
  have hc := rieszConstant_div_alpha_tendsto hN
  have hn := finite_near_tendsto hN hg.l2 hg.near
  have hf := hg.far_first hN hp
  have he := ((hm.mul_const (massL2 g)).sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hlim : firstCoefficient N * massL2 g - (1/sphereCoefficient N/2) *
      nearTranslationIntegral 0 g + (1/sphereCoefficient N) * farCorrelationIntegral 0 g =
        criticalForm g := by unfold criticalForm; ring
  rw [hlim] at he
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < alphaZeroWindow N p :=
    (gt_mem_nhds (alphaZeroWindow_pos hN hp)).filter_mono nhdsWithin_le_nhds
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin,hsmall] with b hb hwin
  have hpar := zeroParameters_isAdmissible hN hp le_rfl hb hwin.le
  have hint := hg.pair_int hg hb hpar.alpha_lt_N hpar
  unfold rieszDensityEnergy
  rw [(pairEnergy_first_order_identity hN hb hpar.alpha_lt_N hg.l2 hint).2]
  ring

end Dot042
end
end

-- Parallelogram
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {p m : ℝ} {f g : Profile N}
def slopeQ (α : ℝ) (f : Profile N) := (rieszDensityEnergy N α f - massL2 f) / α

theorem slope_tendsto (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hf : Domain m f) :
    Tendsto (fun α => slopeQ α f) (𝓝[>] 0) (𝓝 (criticalForm f)) := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  rw [← show 2/(2/m) = m by field_simp] at hf
  exact hf.pair_limit hn hp

theorem energy_scale (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hf : Domain m f) (t : ℝ) :
    criticalForm (fun x => t * f x) = t^2 * criticalForm f := by
  apply tendsto_nhds_unique (slope_tendsto hn hm hu (hf.scale t))
  apply ((slope_tendsto hn hm hu hf).const_mul (t^2)).congr
  intro α
  have he : rieszDensityEnergy N α (P2Mass.amplitude t f) = t^2 * rieszDensityEnergy N α f := by
    unfold rieszDensityEnergy pairEnergy
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold pairIntegrand P2Mass.amplitude
    ring
  change _ = (rieszDensityEnergy N α (P2Mass.amplitude t f) - massL2 (P2Mass.amplitude t f)) / α
  rw [he,P2Mass.massL2_amplitude]
  unfold slopeQ
  ring

theorem mass_parallelogram (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    massL2 (f+g) + massL2 (f-g) = 2 * (massL2 f + massL2 g) := by
  unfold massL2
  rw [←integral_add (sq_int (hf.add hg)) (sq_int (hf.sub hg)),
    ←integral_add (sq_int hf) (sq_int hg),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,sq_abs]
  ring

theorem energy_parallelogram (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) :
    criticalForm (f+g) + criticalForm (f-g) = 2 * (criticalForm f + criticalForm g) := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  apply tendsto_nhds_unique ((slope_tendsto hn hm hu (hf.add hg)).add
    (slope_tendsto hn hm hu (hf.sub hg)))
  apply (((slope_tendsto hn hm hu hf).add (slope_tendsto hn hm hu hg)).const_mul 2).congr'
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with α ha hw
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hw.le
  have hi (v : Profile N) (hv : Domain m v) :
      Integrable (pairIntegrand (rieszKernel N α) v v) (pairs N) := by
    rw [←show 2/(2/m) = m by field_simp] at hv
    exact hv.pair_int hv ha hpar.alpha_lt_N hpar
  have he : rieszDensityEnergy N α (f+g) + rieszDensityEnergy N α (f-g) =
      2*(rieszDensityEnergy N α f + rieszDensityEnergy N α g) := by
    unfold rieszDensityEnergy pairEnergy lebesgue
    rw [←integral_add (hi _ (hf.add hg)) (hi _ (hf.sub hg)),
      ←integral_add (hi _ hf) (hi _ hg),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [pairIntegrand,Pi.add_apply,Pi.sub_apply]
    ring
  unfold slopeQ
  rw [←add_div,←add_div,sub_add_sub_comm,sub_add_sub_comm,he,mass_parallelogram hf.l2 hg.l2]
  ring

theorem mass_abs (f : Profile N) : massL2 |f| = massL2 f := by
  simp [massL2]

theorem energy_abs (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hf : Domain m f) :
    criticalForm f ≤ criticalForm |f| := by
  apply le_of_tendsto_of_tendsto (slope_tendsto hn hm hu hf) (slope_tendsto hn hm hu hf.abs)
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with α ha hw
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hw.le
  unfold slopeQ
  rw [mass_abs]
  rw [←show 2/(2/m) = m by field_simp] at hf
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (le_of_lt ha)
  apply integral_mono (hf.pair_int hf ha hpar.alpha_lt_N hpar)
    (hf.abs.pair_int hf.abs ha hpar.alpha_lt_N hpar)
  intro z
  refine (le_abs_self _).trans ?_
  simp [pairIntegrand,abs_mul,abs_of_nonneg (rieszKernel_nonneg (N:=N) (alpha := α) ha hpar.alpha_lt_N (z.1-z.2))]
end Dot042
end
end

-- Gauge
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f g : Profile N}

theorem max_equal (hf : IsGlobalMaximizer N m f) (hg : IsGlobalMaximizer N m g) :
    criticalForm f = criticalForm g := by
  have h := le_antisymm (hg.2.2 f hf.1) (hf.2.2 g hg.1)
  rw [extendedEnergy_eq_coe hf.2.1,extendedEnergy_eq_coe hg.2.1] at h
  exact_mod_cast h

theorem gauge_bound (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : IsGlobalMaximizer N m f) (hg : Domain m g) (hA : 0 < massL2 g) :
    (N:ℝ)*(2-m)*(criticalForm g - massL2 g * criticalForm f) ≤
      2*(localLq m g - massL2 g) + (2-m) * massL2 g * log (massL2 g) := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hd : 0 < 2-m := by linarith
  have he : 2/(2/m) = m := by field_simp
  have hab := hg.abs
  rw [←he] at hab
  have ha : 0 < massL2 |g| := by rwa [mass_abs]
  have hr := hab.raw (zero_lt_one.trans hp) (Eventually.of_forall fun _ => abs_nonneg _) ha
  have hb := hr.mass_pos
  have hf' := hf
  rw [←he] at hf'
  have hh := hr.compare hn hp hf'
  have hq : localLq m |g| = localLq m g := by simp [localLq,absPow]
  rw [he,hq] at hb
  rw [he,hq,mass_abs] at hh
  have hc := log_le_sub_one_of_pos (div_pos hb hA)
  rw [log_div hb.ne' hA.ne'] at hc
  have hc' := mul_le_mul_of_nonneg_left hc hA.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hA.ne',mul_one] at hc'
  have h1 : (N:ℝ)*(2-m)*(criticalForm |g| - massL2 g * criticalForm f) ≤
      massL2 g * (2*log (localLq m g) - m*log (massL2 g)) := by
    rw [show 2/m-1 = (2-m)/m by field_simp] at hh
    field_simp at hh
    linarith
  have h2 := mul_le_mul_of_nonneg_left (energy_abs hn hm hu hg)
    (show 0 ≤ (N:ℝ)*(2-m) by positivity)
  linarith

theorem half_bound (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : IsGlobalMaximizer N m f) (hg : Domain m g)
    (hA : 1/2 ≤ massL2 g) (hA' : massL2 g ≤ 1) :
    (N:ℝ)*(2-m)*(criticalForm g - massL2 g * criticalForm f) ≤
      2*(localLq m g - massL2 g) - (2-m)/2 * (1-massL2 g) := by
  have hp : 0 < massL2 g := by linarith
  refine (gauge_bound hn hm hu hf hg hp).trans ?_
  rw [sub_eq_add_neg]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
    (mul_nonneg (sub_nonneg.mpr hu.le) hp.le)
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hA (sub_nonpos.mpr hA'))
    (sub_nonneg.mpr hu.le)
  linarith
end Dot042
end
end

-- Curvature
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

theorem scalar_curvature {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 < m) (hu : m < 2) :
    m*(m-1)*(a+b)^(m-2)*((a-b)/2)^2 ≤ a^m+b^m-2*((a+b)/2)^m := by
  let s := a+b
  let k := m*(m-1)*s^(m-2)
  let F := fun x : ℝ => x^m - k/2 * x^2
  let D := fun x : ℝ => m*x^(m-1) - k*x
  let E := fun x : ℝ => m*((m-1)*x^(m-1-1)) - k
  have hcont : Continuous F :=
    (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ m))).sub
      (continuous_const.mul (continuous_id.pow 2))
  have hD (x) (_ : x ∈ interior (Icc 0 s)) : HasDerivWithinAt F (D x) (interior (Icc 0 s)) x := by
    apply HasDerivAt.hasDerivWithinAt
    convert (Real.hasDerivAt_rpow_const (Or.inr hm.le)).sub
      (((hasDerivAt_id' x).pow 2).const_mul (k/2)) using 1
    unfold D
    ring
  have hE (x) (hx : x ∈ interior (Icc 0 s)) : HasDerivWithinAt D (E x) (interior (Icc 0 s)) x := by
    rw [interior_Icc] at hx
    apply HasDerivAt.hasDerivWithinAt
    have he :=
      ((Real.hasDerivAt_rpow_const (p:=m-1) (Or.inl hx.1.ne')).const_mul m).sub
        ((hasDerivAt_id' x).const_mul k)
    rw [mul_one] at he
    exact he
  have hcv : ConvexOn ℝ (Icc 0 s) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont.continuousOn hD hE
    intro x hx
    rw [interior_Icc] at hx
    unfold E k
    rw [show m-1-1=m-2 by ring,←mul_assoc]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hx.1 hx.2.le (by linarith))
        (mul_nonneg (by linarith) (by linarith)))
  have hh := hcv.2 (show a ∈ Icc 0 s from ⟨ha,le_add_of_nonneg_right hb⟩)
    (show b ∈ Icc 0 s from ⟨hb,le_add_of_nonneg_left ha⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [F,smul_eq_mul,k,s,show (1:ℝ)/2*a+1/2*b=(a+b)/2 by ring] at hh
  linarith only [hh]

theorem tangent_power {s d m : ℝ} (hs : 0 < s) (hd : 0 < d) (hm : 7/4 ≤ m)
    (hu : m < 2) {K : ℝ} (hk : 0 ≤ K) :
    (2+K*(2-m))*d^m - 2*(2-m)*exp (K+4)*d^(m-1)*s ≤ m*(m-1)*s^(m-2)*d^2 := by
  have hdlt := sub_pos.mpr hu
  have he := exp_pos (K+4)
  have hl := log_le_sub_one_of_pos (div_pos (mul_pos he hs) hd)
  rw [log_div (by positivity) hd.ne',log_mul he.ne' hs.ne',log_exp] at hl
  have hr : 1+(2-m)*(K+4) - (2-m)*(exp (K+4)*s/d) ≤ (s/d)^(m-2) := by
    rw [rpow_def_of_pos (div_pos hs hd),log_div hs.ne' hd.ne']
    apply le_trans _ (add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_left hl hdlt.le]
  have hm1 : 1 ≤ m*(m-1) := by nlinarith
  have hm2 : m*(m-1) ≤ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ m*(m-1))
  have h1 : 2+K*(2-m) - 2*(2-m)*(exp (K+4)*s/d) ≤ m*(m-1)*(s/d)^(m-2) := by
    apply le_trans _ hp
    linarith only [sq_nonneg (m-2),hdlt,
      mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (2-m)*(K+4) by positivity),
      mul_le_mul_of_nonneg_right hm2 (show 0 ≤ (2-m)*(exp (K+4)*s/d) by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hd m).le
  rw [div_rpow hs.le hd.le,rpow_sub hd,rpow_two] at h2
  rw [rpow_sub hd,rpow_one]
  field_simp at h2 ⊢
  linarith only [h2]
end Dot042
end
end

-- Overlap
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042


def overlapCost := (128 * exp 6)^4

theorem separate_cost {d s m : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hm : 7/4 ≤ m) (hu : m < 2) :
    2*exp 6*d^(m-1)*s ≤ d^m + (1/32)*s^m + overlapCost * min (d^m) (s^m) := by
  let A := 128 * exp 6
  have he := exp_pos 6
  have ha : 1 ≤ A := by unfold A; linarith [add_one_le_exp 6]
  have ha0 : 0 < A := zero_lt_one.trans_le ha
  have hm0 : 0 < m-1 := by linarith
  have hdm : d^m = d^(m-1)*d := by rw [← rpow_add_one hd.ne',sub_add_cancel]
  have hsm : s^m = s^(m-1)*s := by rw [← rpow_add_one hs.ne',sub_add_cancel]
  have ho : overlapCost = A^4 := rfl
  have hp := rpow_pos_of_pos hd (m-1)
  have hq := rpow_pos_of_pos hs (m-1)
  rw [ho]
  by_cases h1 : A*s ≤ d
  · have hx : 2*exp 6*s ≤ d := le_trans (mul_le_mul_of_nonneg_right
      (by unfold A; linarith : 2*exp 6 ≤ A) hs.le) h1
    have hlow : 2*exp 6*d^(m-1)*s ≤ d^m := by
      rw [hdm]
      linarith [mul_le_mul_of_nonneg_left hx hp.le]
    exact hlow.trans (by have := rpow_pos_of_pos hd m; have := rpow_pos_of_pos hs m
                         exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  by_cases h2 : A^2*d ≤ s
  · have hx := rpow_le_rpow (by positivity) h2 hm0.le
    rw [mul_rpow (by positivity) hd.le,←rpow_natCast_mul ha0.le] at hx
    have hle : A ≤ A^((2:ℕ)*(m-1)) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ha
        (show (1:ℝ) ≤ ((2:ℕ):ℝ)*(m-1) by norm_num;linarith)
    have hle' := (mul_le_mul_of_nonneg_right hle hp.le).trans hx
    have hlow : 2*exp 6*d^(m-1)*s ≤ (1/32)*s^m := by
      rw [hsm]
      unfold A at hle'
      linarith [mul_le_mul_of_nonneg_right hle' hs.le,mul_pos (mul_pos he hp) hs]
    exact hlow.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  have hlow : 2*exp 6*d^(m-1)*s ≤ A^4 * min (d^m) (s^m) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · rw [hdm]
      have hx : 2*exp 6*A^2 ≤ A^4 := by
        have hA : 2*exp 6 ≤ A := by unfold A; linarith
        exact (mul_le_mul_of_nonneg_right hA (sq_nonneg A)).trans
          (by rw [←pow_succ']; exact pow_le_pow_right₀ ha (by decide))
      have ht : 2*exp 6*s ≤ A^4*d := (mul_le_mul_of_nonneg_left (not_le.mp h2).le
        (show 0 ≤ 2*exp 6 by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx hd.le)
      linarith [mul_le_mul_of_nonneg_right ht hp.le]
    · rw [hsm]
      have hx := rpow_le_rpow hd.le (not_le.mp h1).le hm0.le
      rw [mul_rpow ha0.le hs.le] at hx
      have hle : A^(m-1) ≤ A := by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ha (by linarith : m-1 ≤ 1)
      have ht := hx.trans (mul_le_mul_of_nonneg_right hle hq.le)
      have hA : 2*exp 6 ≤ A := by unfold A; linarith
      have hh := mul_le_mul hA ht hp.le ha0.le
      have hh' : A^2 ≤ A^4 := pow_le_pow_right₀ ha (by decide)
      linarith [mul_le_mul_of_nonneg_right hh hs.le,
        mul_le_mul_of_nonneg_right hh' (mul_pos hq hs).le]
  exact hlow.trans (le_add_of_nonneg_left (by positivity))

theorem scalar_overlap {a b m d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 7/4 ≤ m) (hu : m < 2) (ht : 0 < t) (hd : t*d = (a-b)/2) :
    t^2 * ((2+(2-m))*|d|^m - (2-m)*((1/32)*(a+b)^m +
      overlapCost * min (|d|^m) ((a+b)^m))) ≤ a^m+b^m-2*((a+b)/2)^m := by
  have hcur := scalar_curvature ha hb (by linarith : 1 < m) hu
  apply le_trans _ hcur
  rw [←hd,mul_pow]
  have hp : 0 < 2-m := by linarith
  have hm0 : 0 < m := by linarith
  by_cases h : d = 0
  · simp only [h,abs_zero,zero_rpow hm0.ne',mul_zero,zero_pow (by decide : (2:ℕ)≠0),min_eq_left
      (rpow_nonneg (add_nonneg ha hb) m),add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr (by positivity))
  have hs : 0 < a+b := by
    rcases (add_nonneg ha hb).eq_or_lt with he|he
    · have hne := mul_ne_zero ht.ne' h
      exact False.elim (hne (by linarith))
    · exact he
  have hr := tangent_power hs (abs_pos.mpr h) hm hu (by norm_num : (0:ℝ) ≤ 2)
  rw [sq_abs] at hr
  have hc := mul_le_mul_of_nonneg_left (separate_cost (abs_pos.mpr h) hs hm hu) hp.le
  have hlow : (2+(2-m))*|d|^m - (2-m)*((1/32)*(a+b)^m +
      overlapCost * min (|d|^m) ((a+b)^m)) ≤ m*(m-1)*(a+b)^(m-2)*d^2 := by
    norm_num at hr
    linarith only [hr,hc]
  linarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg t)]
end Dot042
end
end

-- Divide
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m t : ℝ} {f g d : Profile N}

def overlap (m : ℝ) (d s : Profile N) :=
  ∫ x, min (|d x|^m) (|s x|^m)

def mid (f g : Profile N) := fun x => (1/2:ℝ) * (f+g) x

theorem split_bound (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : DensityClass N m f) (hg : DensityClass N m g)
    (hd : Domain m d) (ht : 0 < t) (he : ∀ x, t*d x = (f x-g x)/2) :
    t^2 * ((2+(2-m))*localLq m d - (2-m)*((1/32)*localLq m (f+g) +
      overlapCost * overlap m d (f+g))) ≤ 2-2*localLq m (mid f g) := by
  have hm0 : 0 < m := by linarith
  have h1 := finite_power_integrable hm0 hf.memLp_m
  have h2 := finite_power_integrable hm0 hg.memLp_m
  have h3 := finite_power_integrable hm0 (hf.memLp_m.add hg.memLp_m)
  have h4 := finite_power_integrable hm0 hd.lm
  have h5 : Integrable (absPow m (mid f g)) (lebesgue N) :=
    finite_power_integrable hm0 ((hf.memLp_m.add hg.memLp_m).const_mul (1/2:ℝ))
  have h6 : Integrable (fun x => min (absPow m d x) (absPow m (f+g) x)) (lebesgue N) := h4.inf h3
  have h12 : Integrable (fun x => absPow m f x + absPow m g x) (lebesgue N) := h1.add h2
  let H := fun x => (1/32)*absPow m (f+g) x + overlapCost *
    min (absPow m d x) (absPow m (f+g) x)
  have hi : Integrable H (lebesgue N) := (h3.const_mul _).add (h6.const_mul _)
  let F := fun x => t^2 * ((2+(2-m))*absPow m d x - (2-m)*H x)
  let G := fun x => absPow m f x + absPow m g x - 2*absPow m (mid f g) x
  have hF : Integrable F (lebesgue N) := ((h4.const_mul _).sub (hi.const_mul _)).const_mul _
  have hG : Integrable G (lebesgue N) := (h1.add h2).sub (h5.const_mul _)
  have hfg : F ≤ᵐ[lebesgue N] G := by
    filter_upwards [hf.nonnegative,hg.nonnegative] with x hx hy
    have hz := add_nonneg hx hy
    simp only [F,H,G,absPow,mid,Pi.add_apply,abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg hz,show (1/2:ℝ)*(f x+g x)=(f x+g x)/2 by ring,
      abs_of_nonneg (div_nonneg hz two_pos.le)]
    exact scalar_overlap hx hy hm hu ht (he x)
  have hl := integral_mono_ae hF hG hfg
  unfold G F at hl
  rw [integral_const_mul,integral_sub (h4.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub h12 (h5.const_mul _),
    integral_add h1 h2,integral_const_mul] at hl
  unfold H at hl
  rw [integral_add (h3.const_mul _) (h6.const_mul _),integral_const_mul,integral_const_mul] at hl
  have he1 : (∫ x, absPow m f x ∂lebesgue N) = 1 := hf.moment_m
  have he2 : (∫ x, absPow m g x ∂lebesgue N) = 1 := hg.moment_m
  rw [he1,he2,one_add_one_eq_two] at hl
  exact hl

theorem sum_bound (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : DensityClass N m f) (hg : DensityClass N m g) :
    localLq m (f+g) ≤ 8 := by
  have hm0 : 0 < m := by linarith
  have h1 := finite_power_integrable hm0 hf.memLp_m
  have h2 := finite_power_integrable hm0 hg.memLp_m
  have h3 := finite_power_integrable hm0 (hf.memLp_m.add hg.memLp_m)
  have h : localLq m (f+g) ≤ 4*(localLq m f + localLq m g) := by
    unfold localLq
    rw [←integral_add h1 h2,←integral_const_mul]
    apply integral_mono_ae h3 ((h1.add h2).const_mul 4)
    filter_upwards [hf.nonnegative,hg.nonnegative] with x hx hy
    simp only [absPow,Pi.add_apply,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
    have hle : f x+g x ≤ 2*max (f x) (g x) := by
      linarith [le_max_left (f x) (g x),le_max_right (f x) (g x)]
    refine (rpow_le_rpow (add_nonneg hx hy) hle hm0.le).trans ?_
    rw [mul_rpow (by norm_num) (le_max_of_le_left hx)]
    have h4 : (2:ℝ)^m ≤ 4 := by
      simpa only [rpow_two,show (2:ℝ)^2=4 by norm_num] using
        rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu.le
    apply mul_le_mul h4 _ (rpow_nonneg (le_max_of_le_left hx) _) (by norm_num)
    rcases le_total (f x) (g x) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (rpow_nonneg hx _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (rpow_nonneg hy _)
  rw [hf.moment_m,hg.moment_m] at h
  linarith
end Dot042
end
end

-- OverlapBound
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m t : ℝ} {f g d : Profile N}

theorem cancel_mid {n δ t M D A B S L W : ℝ} (ht : 0 < t) (hs : S ≤ 8)
    (hδ : 0 < δ) (hA : A = 1 - t^2)
    (hhalf : n*δ*(M - t^2 * D - A * M) ≤ 2*(B-A) - δ/2 * (1-A))
    (hsplit : t^2 * ((2+δ)*L - δ*((1/32)*S + W)) ≤ 2-2*B) :
    2*(L-1) - n*δ*(D-M) + δ*(L+1/4) ≤ δ*W := by
  rw [hA] at hhalf
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [hhalf,hsplit,mul_le_mul_of_nonneg_left hs (mul_pos (sq_pos_of_pos ht) hδ).le]

theorem mid_mass (hf : DensityClass N m f) (hg : DensityClass N m g) :
    1/2 ≤ massL2 (mid f g) ∧ massL2 (mid f g) ≤ 1 := by
  have h : massL2 (mid f g) = (1/2:ℝ)^2 * massL2 (f+g) :=
    P2Mass.massL2_amplitude (1/2) (f+g)
  have he : f+P2Mass.amplitude 1 g = f+g := by ext x; simp [P2Mass.amplitude]
  have h1 := massL2_add_amplitude_quadratic hf.memLp_two hg.memLp_two 1
  rw [he,hf.moment_two,hg.moment_two] at h1
  have h2 := mass_parallelogram hf.memLp_two hg.memLp_two
  rw [hf.moment_two,hg.moment_two] at h2
  have hn : 0 ≤ ∫ x, f x*g x ∂lebesgue N := integral_nonneg_of_ae
    ((hf.nonnegative.and hg.nonnegative).mono fun _ hx => mul_nonneg hx.1 hx.2)
  constructor <;> linarith [massL2_nonneg (f-g)]

theorem overlap_lower (hn : 1 ≤ N) (hm : 7/4 ≤ m) (hu : m < 2)
    (hfm : maxer (offset N) m f) (hgm : maxer (offset N) m g)
    (hd : Domain m d) (hdm : massL2 d = 1) (ht : 0 < t) (he : ∀ x, t*d x = (f x-g x)/2) :
    (N:ℝ)*(criticalForm |d| - criticalForm d) + localLq m d + 1/4 ≤
      overlapCost * overlap m d (f+g) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨hf,h1⟩ := domain_max hn hm0 hu hfm
  obtain ⟨hg,h2⟩ := domain_max hn hm0 hu hgm
  have hmid : Domain m (mid f g) := (h1.add h2).scale (1/2)
  have hplus : mid f g = P2Mass.amplitude (1/2) (f+g) := rfl
  have hminus : f-g = P2Mass.amplitude (2*t) d := by
    funext x
    change f x-g x = 2*t*d x
    linarith only [he x]
  have hA : massL2 (mid f g) = 1 - t^2 := by
    rw [hplus,P2Mass.massL2_amplitude]
    have h := mass_parallelogram h1.l2 h2.l2
    rw [hminus,P2Mass.massL2_amplitude,hdm,hf.1.moment_two,hg.1.moment_two] at h
    linarith
  have hE : criticalForm (mid f g) = criticalForm f - t^2 * criticalForm d := by
    have h := energy_parallelogram hn hm0 hu h1 h2
    rw [hminus,←max_equal hf hg] at h
    have hsc : criticalForm (P2Mass.amplitude (2*t) d) = (2*t)^2 * criticalForm d :=
      energy_scale hn hm0 hu hd (2*t)
    have hsm : criticalForm (mid f g) = (1/2:ℝ)^2 * criticalForm (f+g) :=
      energy_scale hn hm0 hu (h1.add h2) (1/2)
    linarith
  have hw := mid_mass hf.1 hg.1
  have hh := half_bound hn hm0 hu hf hmid hw.1 hw.2
  rw [hE] at hh
  have hδ := sub_pos.mpr hu
  have hc := cancel_mid ht (sum_bound hm hu hf.1 hg.1) hδ hA hh (split_bound hm hu hf.1 hg.1 hd ht he)
  have hb := gauge_bound hn hm0 hu hf hd.abs (by rw [mass_abs,hdm]; norm_num)
  rw [mass_abs,hdm,log_one,show localLq m |d| = localLq m d by simp [localLq,absPow]] at hb
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hc,hb]
end Dot042
end
end

-- Weak
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

open Metric
open scoped ENNReal
variable {N : ℕ}
def WeakTo (F : ℕ → Profile N) (f : Profile N) : Prop :=
  ∀ w : Profile N, MemLp w 2 volume →
    Tendsto (fun n => ∫ x, w x * F n x) atTop (𝓝 (∫ x, w x * f x))

theorem l2pair {f g : Profile N} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem l2sq {f : Profile N} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, l2pair]
  simp only [sq]

theorem weak_extract {H : ℕ → Profile N} (hH : ∀ n, MemLp (H n) 2 volume)
    (hB : ∀ n, massL2 (H n) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : Profile N, MemLp h 2 volume ∧ WeakTo (H ∘ φ) h := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let Y := Lp ℝ 2 (volume : Measure (Space N))
  let F := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y ((hH n).toLp _))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ Y) 1 := by
    change (InnerProductSpace.toDual ℝ Y ((hH n).toLp _)) ∈ closedBall _ _
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    have h : ‖(hH n).toLp _‖^2 = 1 := by
      rw [l2sq]
      simpa only [massL2,lebesgue,sq_abs] using hB n
    nlinarith
  obtain ⟨L, _, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ Y 0 1 hF
  let v : Y := (InnerProductSpace.toDual ℝ Y).symm (WeakDual.toStrongDual L)
  have hv : MemLp v 2 volume := Lp.memLp v
  refine ⟨φ,hφ,v,hv,?_⟩
  intro w hw
  have he : L (hw.toLp w) = ∫ x, w x * v x := by
    have heq : InnerProductSpace.toDual ℝ Y v = WeakDual.toStrongDual L :=
      LinearIsometryEquiv.apply_symm_apply _ _
    change WeakDual.toStrongDual L (hw.toLp w) = _
    rw [← heq]
    change inner ℝ v (hw.toLp w) = _
    rw [real_inner_comm,←l2pair hw hv,show hv.toLp v = v from Lp.ext hv.coeFn_toLp]
  rw [←he]
  refine (((WeakDual.eval_continuous (hw.toLp w)).tendsto L).comp ht).congr'
    (.of_forall fun n => ?_)
  change inner ℝ ((hH (φ n)).toLp _) (hw.toLp w) = _
  rw [real_inner_comm, l2pair]
  rfl
end Dot042
end
end

-- Sign
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {δ m : ℝ} {f : Profile N}

theorem cutoff_dom (hδ : 0 < δ) {α : ℝ} (ha : 0 < α) (han : α < N)
    (z : Space N) : (rieszConstant N α * δ^α) * cutoffNearKernel N δ z ≤ rieszKernel N α z := by
  by_cases h : δ < ‖z‖ ∧ ‖z‖ < 1
  · have hz := hδ.trans h.1
    have he : cutoffNearKernel N δ z = ‖z‖^(-(N:ℝ)) := by
      simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,h.1,h.2]
    simp only [he,rieszKernel_eq_norm_rpow han]
    rw [sub_eq_add_neg,rpow_add hz,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hδ.le h.1.le ha.le) (by positivity)) (rieszConstant_pos ha han).le
  · have he : cutoffNearKernel N δ z = 0 := by
      by_cases hz : δ < ‖z‖
      · simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,hz,show ¬ ‖z‖ < 1 from fun hh => h ⟨hz,hh⟩]
      · simp [cutoffNearKernel,hz]
    rw [he,mul_zero]
    exact rieszKernel_nonneg ha han z

theorem pair_sign {K L : Profile N} {r : ℝ}
    (h : ∀ z, r*K z ≤ L z)
    (h1 : Integrable (pairIntegrand K |f| |f|) (pairs N)) (h2 : Integrable (pairIntegrand K f f) (pairs N))
    (h3 : Integrable (pairIntegrand L |f| |f|) (pairs N)) (h4 : Integrable (pairIntegrand L f f) (pairs N)) :
    r*(pairEnergy K |f| |f| - pairEnergy K f f) ≤ pairEnergy L |f| |f| - pairEnergy L f f := by
  unfold pairEnergy lebesgue
  rw [←integral_sub h1 h2,←integral_sub h3 h4,←integral_const_mul]
  apply integral_mono_ae ((h1.sub h2).const_mul _) (h3.sub h4)
  filter_upwards with z
  have hpos : 0 ≤ |f z.1| * |f z.2| - f z.1 * f z.2 := by
    rw [←abs_mul]; exact sub_nonneg.mpr (le_abs_self _)
  simp only [pairIntegrand,Pi.abs_apply,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right (h (z.1-z.2)) hpos]

theorem gap_cutoff (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hδ : 0 < δ) :
    pairEnergy (cutoffNearKernel N δ) |f| |f| - pairEnergy (cutoffNearKernel N δ) f f ≤
      sphereCoefficient N * (criticalForm |f| - criticalForm f) := by
  let K := cutoffNearKernel N δ
  have hc := sphereCoefficient_pos hn
  rw [←div_le_iff₀' hc,div_eq_inv_mul,←one_div]
  have ht : Tendsto (fun α : ℝ => δ^α) (𝓝[>] 0) (𝓝 1) := by
    simpa only [rpow_zero] using
      ((continuousAt_const_rpow (a:=δ) (b:=(0:ℝ)) hδ.ne').tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hlim := ((rieszConstant_div_alpha_tendsto hn).mul ht).mul_const
    (pairEnergy K |f| |f| - pairEnergy K f f)
  rw [mul_one] at hlim
  apply le_of_tendsto_of_tendsto hlim
    ((slope_tendsto hn hm hu hf.abs).sub (slope_tendsto hn hm hu hf))
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hw : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hw] with α ha hw'
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hw'.le
  rw [←show 2/(2/m) = m by field_simp] at hf
  have h := pair_sign (cutoff_dom hδ ha (N:=N) hpar.alpha_lt_N)
    (pairIntegrable_L2_L1 hf.l2.abs (cutoffNearKernel_integrable hδ))
    (pairIntegrable_L2_L1 hf.l2 (cutoffNearKernel_integrable hδ))
    (hf.abs.pair_int hf.abs ha hpar.alpha_lt_N hpar) (hf.pair_int hf ha hpar.alpha_lt_N hpar)
  unfold slopeQ rieszDensityEnergy
  rw [mass_abs,←sub_div,sub_sub_sub_cancel_right]
  simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right h (le_of_lt ha)
end Dot042
end
end

-- WeakPair
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {K f g : Profile N} {F : ℕ → Profile N}
  {S : Set (Space N)}

theorem WeakTo.cut (h : WeakTo F f) (hs : MeasurableSet S) :
    WeakTo (fun n => S.indicator (F n)) (S.indicator f) := by
  intro w hw
  have ht := h _ (hw.indicator hs.nullMeasurableSet)
  have he (v : Profile N) (x : Space N) :
      w x * S.indicator v x = S.indicator w x * v x := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [he]
  exact ht

theorem square_pair_bound (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, f x * g x)^2 ≤ massL2 f * massL2 g := by
  rw [← l2pair hf hg]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp _) (hg.toLp _)) 2
  rw [sq_abs,mul_pow,l2sq,l2sq] at h
  simpa only [massL2,lebesgue,sq_abs] using h

def cv (K f : Profile N) (x : Space N) := ∫ y, K (x-y) * f y

theorem cv_meas (hk : Measurable K) (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (cv K f) volume := by
  have h : AEMeasurable (fun z : Space N × Space N => K (z.1-z.2) * f z.2) (pairs N) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      (hf.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact h.aestronglyMeasurable.integral_prod_right'

theorem cv_bound (hk : MemLp K 2 volume) (hf : MemLp f 2 volume)
    (hm : massL2 f ≤ 1) (x : Space N) : (cv K f x)^2 ≤ massL2 K := by
  have ht := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have h := square_pair_bound (hk.comp_measurePreserving ht) hf
  have he : massL2 (K ∘ fun y => x-y) = massL2 K := by
    unfold massL2 lebesgue
    exact integral_sub_left_eq_self (fun y => |K y|^2) volume x
  rw [he] at h
  exact h.trans (mul_le_of_le_one_right (massL2_nonneg _) hm)

theorem weak_pair_limit (hk : Measurable K) (hi : Integrable K) (hl : MemLp K 2 volume)
    (hs : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hF : ∀ i, MemLp (F i) 2 volume) (hm : ∀ i, massL2 (F i) ≤ 1)
    (hzero : ∀ i x, x ∉ S → F i x = 0)
    (hf : MemLp f 2 volume) (hf0 : ∀ x, x ∉ S → f x = 0) (ht : WeakTo F f) :
    Tendsto (fun i => pairEnergy K (F i) (F i)) atTop (𝓝 (pairEnergy K f f)) := by
  let G := fun v : Profile N => S.indicator (cv K v)
  have hpoint x : Tendsto (fun i => G (F i) x) atTop (𝓝 (G f x)) := by
    by_cases hx : x ∈ S
    · simp only [G,indicator_of_mem hx]
      exact ht _ (hl.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
    · simp [G,hx]
  have hmeas v (hv : MemLp v 2 volume) : AEStronglyMeasurable (G v) volume :=
    (cv_meas hk hv).indicator hs
  let W : Profile N := S.indicator (fun _ => massL2 K)
  have hw : Integrable W := (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  have hdom i x : (G (F i) x)^2 ≤ W x := by
    by_cases hx : x ∈ S
    · simp only [G,W,indicator_of_mem hx]
      exact cv_bound hl (hF i) (hm i) x
    · simp [G,W,hx]
  have hfdom x : (G f x)^2 ≤ W x :=
    le_of_tendsto ((hpoint x).pow 2) (Eventually.of_forall fun i => hdom i x)
  have hL (v : Profile N) (hv : MemLp v 2 volume) (h : ∀ x, (G v x)^2 ≤ W x) :
      MemLp (G v) 2 volume := by
    apply (memLp_two_iff_integrable_sq (hmeas v hv)).mpr
    apply hw.mono' ((hmeas v hv).aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h x)
  have hgf := hL f hf hfdom
  have hg i := hL _ (hF i) (hdom i)
  have hdist : Tendsto (fun i => massL2 (G (F i)-G f)) atTop (𝓝 0) := by
    have hh : (∫ x : Space N, (0:ℝ)) = 0 := integral_zero _ _
    rw [←hh]
    unfold massL2 lebesgue
    refine tendsto_integral_of_dominated_convergence (fun x => 4*W x)
      (fun i => (sq_int ((hg i).sub hgf)).aestronglyMeasurable) (hw.const_mul _) ?_ ?_
    · intro i
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _),sq_abs,Pi.sub_apply]
      nlinarith only [hdom i x,hfdom x,sq_nonneg (G (F i) x + G f x)]
    · filter_upwards with x
      simpa only [Pi.sub_apply,sub_self,abs_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        (((hpoint x).sub_const (G f x)).abs.pow 2)
  have hslope : Tendsto (fun i => ∫ x, (G (F i)-G f) x * F i x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto
      (fun i => -√(massL2 (G (F i)-G f))) atTop (𝓝 0) by simpa using hdist.sqrt.neg)
      (show Tendsto (fun i => √(massL2 (G (F i)-G f))) atTop (𝓝 0) by simpa using hdist.sqrt)
    all_goals
      intro i
      have hh := (square_pair_bound ((hg i).sub hgf) (hF i)).trans
        (mul_le_of_le_one_right (massL2_nonneg _) (hm i))
    · exact neg_le.mp (Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact hh))
    · exact Real.le_sqrt_of_sq_le hh
  have he (v : Profile N) (hv : MemLp v 2 volume) (hz : ∀ x, x ∉ S → v x = 0) :
      pairEnergy K v v = ∫ x, G v x * v x := by
    unfold pairEnergy lebesgue
    rw [integral_prod _ (show Integrable (pairIntegrand K v v) (pairs N) from pairIntegrable_L2_L1 hv hi)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [show G v x = cv K v x from indicator_of_mem hx _,cv,←integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      unfold pairIntegrand
      ring
    · simp [pairIntegrand,hz x hx]
  rw [he f hf hf0]
  have hlim := hslope.add (ht _ hgf)
  rw [zero_add] at hlim
  apply hlim.congr
  intro i
  have ha : Integrable (fun x => (G (F i)-G f) x * F i x) := ((hg i).sub hgf).integrable_mul (hF i)
  have hb : Integrable (fun x => G f x * F i x) := hgf.integrable_mul (hF i)
  rw [he _ (hF i) (hzero i),←integral_add ha hb]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring
end Dot042
end
end

-- Cutoff
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {δ : ℝ} {f : Profile N}

theorem cutoff_meas (N : ℕ) (δ : ℝ) : Measurable (cutoffNearKernel N δ) :=
  ((measurable_norm.pow_const _).indicator measurableSet_ball).indicator
    (measurableSet_lt measurable_const measurable_norm)

theorem cutoff_nn (N : ℕ) (δ : ℝ) (x : Space N) : 0 ≤ cutoffNearKernel N δ x :=
  indicator_nonneg (fun y _ => nearK_nn N y) x

theorem cutoff_L2 (hδ : 0 < δ) : MemLp (cutoffNearKernel N δ) 2 volume := by
  apply (memLp_two_iff_integrable_sq (cutoff_meas N δ).aestronglyMeasurable).mpr
  have hi : Integrable (cutoffNearKernel N δ) := cutoffNearKernel_integrable hδ
  apply (hi.const_mul (δ^(-(N:ℝ)))).mono' ((cutoff_meas _ _).pow_const _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  apply mul_le_mul_of_nonneg_right _ (cutoff_nn N δ x)
  unfold cutoffNearKernel criticalNearKernel
  by_cases h : δ < ‖x‖
  · rw [indicator_of_mem (show x ∈ {z | δ < ‖z‖} from h)]
    by_cases hx : x ∈ Metric.ball (0:Space N) 1
    · rw [indicator_of_mem hx]
      simp only [zero_sub]
      exact rpow_le_rpow_of_nonpos hδ h.le (by simp)
    · rw [indicator_of_notMem hx]
      positivity
  · rw [indicator_of_notMem (show x ∉ {z | δ < ‖z‖} from h)]
    positivity

theorem cutoff_vanish (hn : 1 ≤ N) (hf : MemLp f 2 volume) {B : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → pairEnergy (cutoffNearKernel N δ) f f ≤ B) :
    f =ᵐ[volume] 0 := by
  suffices hz : massL2 f = 0 by
    have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |f x|) (sq_int hf)).mp hz
    filter_upwards [he] with x hx
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp hx)
  by_contra hne
  have ha := lt_of_le_of_ne (massL2_nonneg f) (Ne.symm hne)
  let a := massL2 f / 2
  have ha0 : 0 < a := half_pos ha
  have he : a < correlation f 0 := by rw [correlation_zero]; exact half_lt_self ha
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_correlation hf).continuousAt.eventually (lt_mem_nhds he))
  let r := min (ε/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < r :=
    (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  let C := a+massL2 f
  let T := (B+C*(∫ x, cutoffNearKernel N r x ∂lebesgue N))/(a*sphereCoefficient N)
  have hl := tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-T))
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ',hlog⟩ := (hd.and (hsmall.and hl)).exists
  have hδ1 : δ < 1 := hδ'.trans ((min_le_right _ _).trans_lt (by norm_num))
  have hle : (∫ x, a*cutoffNearKernel N δ x - C*cutoffNearKernel N r x ∂lebesgue N) ≤ B := by
    have hi := pairIntegrable_L2_L1 hf (cutoffNearKernel_integrable hδ)
    have hb := h δ hδ
    rw [pairEnergy_eq_correlation hi] at hb
    refine le_trans (integral_mono_ae
      (((cutoffNearKernel_integrable hδ).const_mul a).sub
        ((cutoffNearKernel_integrable hr).const_mul C)) (weighted_correlation_integrable hi) ?_) hb
    filter_upwards with x
    have h0 := cutoff_nn N δ x
    change a * cutoffNearKernel N δ x - C * cutoffNearKernel N r x ≤ _
    by_cases hx : r < ‖x‖
    · have hx' : cutoffNearKernel N r x = cutoffNearKernel N δ x := by
        simp [cutoffNearKernel,hx,hδ'.trans hx]
      rw [hx']
      have hlow := (abs_le.mp (correlation_abs_le hf x)).1
      unfold C
      linarith only [mul_le_mul_of_nonneg_left hlow h0]
    · by_cases hx' : ‖x‖ < ε
      · have hu : a < correlation f x := hh (by rwa [dist_zero_right])
        have hc : 0 ≤ C := add_nonneg ha0.le ha.le
        linarith only [mul_le_mul_of_nonneg_right hu.le h0,mul_nonneg hc (cutoff_nn N r x)]
      · exact False.elim (hx' (lt_of_le_of_lt (le_of_not_gt hx)
          ((min_le_left _ _).trans_lt (half_lt_self hε))))
  rw [integral_sub ((cutoffNearKernel_integrable hδ).const_mul a)
    ((cutoffNearKernel_integrable hr).const_mul C),integral_const_mul,integral_const_mul,
    cutoffNearKernel_integral hn hδ hδ1,one_div,log_inv] at hle
  have hT : T < -log δ := by linarith
  unfold T at hT
  rw [div_lt_iff₀ (mul_pos ha0 (sphereCoefficient_pos hn))] at hT
  linarith
end Dot042
end
end

-- WeakAbs
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {δ : ℝ} {f v : Profile N} {S : Set (Space N)}

theorem cut_gap (hf : MemLp f 2 volume) (hs : MeasurableSet S) (hδ : 0 < δ) :
    let K := cutoffNearKernel N δ
    pairEnergy K (S.indicator |f|) (S.indicator |f|) - pairEnergy K (S.indicator f) (S.indicator f) ≤
      pairEnergy K |f| |f| - pairEnergy K f f := by
  intro K
  have hi (g : Profile N) (hg : MemLp g 2 volume) :
      Integrable (pairIntegrand K g g) ((lebesgue N).prod (lebesgue N)) :=
    pairIntegrable_L2_L1 hg (cutoffNearKernel_integrable hδ)
  have hi1 := hi _ (hf.abs.indicator hs.nullMeasurableSet)
  have hi2 := hi _ (hf.indicator hs.nullMeasurableSet)
  unfold pairEnergy
  rw [←integral_sub hi1 hi2,←integral_sub (hi _ hf.abs) (hi _ hf)]
  apply integral_mono_ae (hi1.sub hi2) ((hi _ hf.abs).sub (hi _ hf))
  filter_upwards with z
  have h : 0 ≤ |f z.1| * K (z.1-z.2) * |f z.2| - f z.1 * K (z.1-z.2) * f z.2 := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (f z.1*f z.2)) (cutoff_nn N δ (z.1-z.2))
    rw [abs_mul] at hh
    unfold K
    linarith only [hh]
  by_cases hx : z.1 ∈ S <;> by_cases hy : z.2 ∈ S <;>
    simp [pairIntegrand,hx,hy,h]

theorem WeakTo.zero {F : ℕ → Profile N} (h : WeakTo F f) (he : f =ᵐ[volume] 0) :
    WeakTo F 0 := by
  intro w hw
  have eq : (∫ x, w x * (0 : Profile N) x) = ∫ x, w x * f x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [eq]
  exact h w hw

theorem weak_abs_vanish (hn : 1 ≤ N) {m : ℕ → ℝ} {d : ℕ → Profile N}
    (hm : ∀ i, 0 < m i ∧ m i < 2) (hd : ∀ i, Domain (m i) (d i))
    (h1 : ∀ i, massL2 (d i) = 1)
    {B : ℝ} (hb : ∀ i, criticalForm |d i| - criticalForm (d i) ≤ B)
    (hzero : WeakTo d 0) (hv : MemLp v 2 volume) (hw : WeakTo (fun i => |d i|) v) :
    v =ᵐ[volume] 0 := by
  have hz (S : Set (Space N)) (hs : MeasurableSet S) (hf : volume S ≠ ⊤) :
      S.indicator v =ᵐ[volume] 0 := by
    apply cutoff_vanish hn (hv.indicator hs.nullMeasurableSet) (B:=sphereCoefficient N * B)
    intro δ hδ
    let K := cutoffNearKernel N δ
    have ht {F : ℕ → Profile N} {g : Profile N}
        (hF : ∀ i, MemLp (F i) 2 volume) (hM : ∀ i, massL2 (F i) = 1)
        (hg : MemLp g 2 volume) (h : WeakTo F g) :
        Tendsto (fun i => pairEnergy K (S.indicator (F i)) (S.indicator (F i)))
          atTop (𝓝 (pairEnergy K (S.indicator g) (S.indicator g))) :=
      weak_pair_limit (cutoff_meas N δ) (cutoffNearKernel_integrable hδ)
        (cutoff_L2 hδ) hs hf (fun i => (hF i).indicator hs.nullMeasurableSet)
        (fun i => (massL2_indicator_le (hF i) hs).trans_eq (hM i))
        (fun _ _ hx => indicator_of_notMem hx _) (hg.indicator hs.nullMeasurableSet)
        (fun _ hx => indicator_of_notMem hx _) (h.cut hs)
    have hu := ht (fun i => (hd i).l2.abs) (fun i => (mass_abs _).trans (h1 i)) hv hw
    have hl := ht (fun i => (hd i).l2) h1 (MemLp.zero ..) hzero
    have he : pairEnergy K (S.indicator (0 : Profile N)) (S.indicator 0) = 0 := by
      simp [pairEnergy,pairIntegrand]
    have hlim := hu.sub hl
    rw [he,sub_zero] at hlim
    apply le_of_tendsto hlim
    filter_upwards with i
    exact (cut_gap (hd i).l2 hs hδ).trans
      ((gap_cutoff hn (hm i).1 (hm i).2 (hd i) hδ).trans
        (mul_le_mul_of_nonneg_left (hb i) (sphereCoefficient_pos hn).le))
  have hball (n : ℕ) := hz (Metric.ball (0:Space N) n) measurableSet_ball measure_ball_lt_top.ne
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨n,hn'⟩ := exists_nat_gt ‖x‖
  exact (indicator_of_mem (show x ∈ Metric.ball (0:Space N) n by simpa using hn') v).symm.trans (hx n)
end Dot042
end
end

-- Loss
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℝ} {f g d : Profile N}

theorem cap_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) (hu : m ≤ 2) :
    (x+y)^m ≤ 4*(x^m+y^m) := by
  have hle : x+y ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
  refine (rpow_le_rpow (add_nonneg hx hy) hle hm.le).trans ?_
  rw [mul_rpow (by norm_num) (le_max_of_le_left hx)]
  have h4 : (2:ℝ)^m ≤ 4 := by
    simpa only [rpow_two,show (2:ℝ)^2=4 by norm_num] using
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
  apply mul_le_mul h4 _ (rpow_nonneg (le_max_of_le_left hx) _) (by norm_num)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (rpow_nonneg hx _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (rpow_nonneg hy _)

def weightB (b : ℝ) := b^((3:ℝ)/4) + b

theorem clip_bound {a c b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (hm : 7/4 ≤ m) (hu : m < 2) :
    min (y^m) (|a+c|^m) ≤ 32*(weightB b*y + (|a-b|^m + |c-b|^m)) := by
  have hm0 : 0 < m := by linarith
  have hw : b^(m-1) ≤ weightB b := by
    unfold weightB
    rcases le_total b 1 with h|h
    · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge hb h (by linarith)) hb.le
    · exact le_add_of_nonneg_of_le (by positivity)
        ((rpow_le_rpow_of_exponent_le h (by linarith : m-1 ≤ 1)).trans_eq (rpow_one _))
  have hh := mul_le_mul_of_nonneg_right hw hy
  have h1 := rpow_nonneg (abs_nonneg (a-b)) m
  have h2 := rpow_nonneg (abs_nonneg (c-b)) m
  rcases le_total y b with h|h
  · apply (min_le_left _ _).trans
    have hle : y^m ≤ weightB b*y := by
      rcases hy.eq_or_lt with h0|h0
      · rw [←h0,zero_rpow hm0.ne',mul_zero]
      rw [show y^m=y^(m-1)*y by rw [←rpow_add_one h0.ne',sub_add_cancel]]
      exact (mul_le_mul_of_nonneg_right (rpow_le_rpow hy h (by linarith : 0 ≤ m-1)) hy).trans hh
    linarith only [h1,h2,hle,rpow_nonneg hy m]
  · apply (min_le_right _ _).trans
    have hb' : b^m ≤ weightB b*y := by
      rw [show b^m=b^(m-1)*b by rw [←rpow_add_one hb.ne',sub_add_cancel]]
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ b^(m-1))).trans hh
    have hle : |a+c| ≤ (b+b)+(|a-b|+|c-b|) := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (a-b),le_abs_self (c-b),neg_le_abs (a-b),neg_le_abs (c-b)]
    refine (rpow_le_rpow (abs_nonneg _) hle hm0.le).trans ?_
    linarith only [h1,h2,hb',cap_sum hb.le hb.le hm0 hu.le,
      cap_sum (abs_nonneg (a-b)) (abs_nonneg (c-b)) hm0 hu.le,
      cap_sum (add_nonneg hb.le hb.le) (add_nonneg (abs_nonneg (a-b)) (abs_nonneg (c-b))) hm0 hu.le]

theorem weight_mem (hn : 1 ≤ N) : MemLp (fun x => weightB (bubble N x)) 2 volume := by
  have h : MemLp (fun x => bubble N x ^ ((3:ℝ)/4)) 2 volume := by
    apply (memLp_two_iff_integrable_sq ((bubble_meas N).pow_const _).aestronglyMeasurable).mpr
    apply (bubble_power N hn (by norm_num : (1:ℝ) < 3/2)).congr
    filter_upwards with x
    rw [←rpow_mul_natCast (bubble_pos _ _).le]
    norm_num
  exact h.add (bubble_l2 N hn)

theorem clip_integral (hn : 1 ≤ N) (hm : 7/4 ≤ m) (hu : m < 2)
    (hf : DensityClass N m f) (hg : DensityClass N m g) (hd : Domain m d) :
    overlap m d (f+g) ≤ 32*((∫ x, weightB (bubble N x) * |d x|) +
      ((∫ x, |f x-bubble N x|^m) + ∫ x, |g x-bubble N x|^m)) := by
  have hm0 : 0 < m := by linarith
  have hl : MemLp (bubble N) (ENNReal.ofReal m) volume := by
    apply (integrable_norm_rpow_iff (bubble_meas N).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hm0).ne' ENNReal.ofReal_ne_top).mp
    simp_rw [ENNReal.toReal_ofReal hm0.le, Real.norm_of_nonneg (bubble_pos _ _).le]
    exact bubble_power N hn (by linarith)
  have hi (v : Profile N) (hv : DensityClass N m v) :
      Integrable (fun x => |v x-bubble N x|^m) := finite_power_integrable hm0 (hv.memLp_m.sub hl)
  have h1 : Integrable (fun x => weightB (bubble N x) * |d x|) :=
    (weight_mem hn).integrable_mul hd.l2.abs
  have h2 : Integrable (fun x => |f x-bubble N x|^m + |g x-bubble N x|^m) :=
    (hi _ hf).add (hi _ hg)
  rw [←integral_add (hi _ hf) (hi _ hg),←integral_add h1 h2,←integral_const_mul]
  apply integral_mono_ae ((finite_power_integrable hm0 hd.lm).inf
    (finite_power_integrable hm0 (hf.memLp_m.add hg.memLp_m))) ((h1.add h2).const_mul _)
  exact Eventually.of_forall fun x => clip_bound (bubble_pos N x) (abs_nonneg _) hm hu
end Dot042
end
end

-- Tangent
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f g d : ℕ → Profile N}

structure Normalized (m : ℕ → ℝ) (f g d : ℕ → Profile N) : Prop extends Collision m f g where
  dom : ∀ i, Domain (m i) (d i)
  mass : ∀ i, massL2 (d i) = 1
  diff : ∀ i, ∃ t : ℝ, 0 < t ∧ ∀ x, t*d i x = (f i x-g i x)/2

theorem normalize_collision (hn : 1 ≤ N) (hc : Collision m f g) :
    ∃ d, Normalized m f g d := by
  let W := fun i => f i - g i
  have hw (i) : Domain (m i) (W i) := by
    have hm0 : 0 < m i := by linarith [hc.lower i]
    exact (domain_max hn hm0 (hc.left i).2.1 (hc.left i).2.2).2.sub
      (domain_max hn hm0 (hc.right i).2.1 (hc.right i).2.2).2
  have hp i : 0 < massL2 (W i) := by
    refine lt_of_le_of_ne (massL2_nonneg _) ?_
    intro he
    have he' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |W i x|)
      (sq_int (hw i).l2)).mp he.symm
    apply hc.distinct i
    filter_upwards [he'] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hx))
  let r := fun i => √(massL2 (W i))
  have hr i : 0 < r i := sqrt_pos.mpr (hp i)
  let D := fun i => P2Mass.amplitude (r i)⁻¹ (W i)
  refine ⟨D,hc,fun i => (hw i).scale _,?_,?_⟩
  · intro i
    unfold D r
    rw [P2Mass.massL2_amplitude,inv_pow,sq_sqrt (hp i).le,inv_mul_cancel₀ (hp i).ne']
  · intro i
    refine ⟨r i / 2,half_pos (hr i),?_⟩
    intro x
    change r i/2*((r i)⁻¹*(f i x-g i x)) = _
    field_simp [(hr i).ne']

theorem Normalized.comp (h : Normalized m f g d) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Normalized (m ∘ s) (f ∘ s) (g ∘ s) (d ∘ s) :=
  ⟨⟨h.approach.comp hs,fun i => h.lower (s i),fun i => h.left (s i),fun i => h.right (s i),
    fun i => h.distinct (s i),h.pointL.mono (fun _ hx => hx.comp hs),
    h.pointR.mono (fun _ hx => hx.comp hs)⟩,fun i => h.dom (s i),fun i => h.mass (s i),fun i => h.diff (s i)⟩

theorem Normalized.estimates (h : Normalized m f g d) (hn : 1 ≤ N) (i : ℕ) :
    criticalForm |d i| - criticalForm (d i) ≤ 8 * overlapCost ∧
    1/4 ≤ overlapCost * overlap (m i) (d i) (f i+g i) ∧
    localLq (m i) (d i) ≤ 8 * overlapCost := by
  obtain ⟨t,ht,he⟩ := h.diff i
  have hi := h.lower i
  have hm0 : 0 < m i := by linarith
  have hu := (h.left i).2.1
  have hf := (domain_max hn hm0 hu (h.left i).2.2).1.1
  have hg := (domain_max hn hm0 hu (h.right i).2.2).1.1
  have hd := h.dom i
  have hh := overlap_lower hn hi.le hu (h.left i).2.2 (h.right i).2.2 hd (h.mass i) ht he
  have hle : overlap (m i) (d i) (f i+g i) ≤ localLq (m i) (f i+g i) := by
    have h1 := finite_power_integrable hm0 hd.lm
    have h2 := finite_power_integrable hm0 (hf.memLp_m.add hg.memLp_m)
    exact integral_mono (h1.inf h2) h2 (fun _ => min_le_right _ _)
  have hB := mul_le_mul_of_nonneg_left (hle.trans (sum_bound hi.le hu hf hg))
    (show 0 ≤ overlapCost by unfold overlapCost; positivity)
  have hJ := sub_nonneg.mpr (energy_abs hn hm0 hu hd)
  have hJ' := le_mul_of_one_le_left hJ (show (1:ℝ) ≤ N by exact_mod_cast hn)
  have hp := localLq_nonneg (m i) (d i)
  constructor
  · linarith only [hh,hB,hJ',hp]
  constructor <;> linarith only [hh,hB,hJ,hJ',hp]
end Dot042
end
end

-- Nonzero
section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry
noncomputable section
namespace Dot042

variable {N : ℕ} {m : ℕ → ℝ} {f g d : ℕ → Profile N}

theorem Normalized.no_abs_zero (h : Normalized m f g d) (hn : 1 ≤ N)
    (h0 : WeakTo (fun i => |d i|) 0) : False := by
  have h1 := h0 _ (weight_mem hn)
  simp only [Pi.zero_apply,mul_zero,integral_zero,Pi.abs_apply] at h1
  have he (F : ℕ → Profile N) (hF : Family m F) :
      Tendsto (fun i => ∫ x, |F i x-bubble N x|^(m i)) atTop (𝓝 0) :=
    moving_limit hn h.approach (fun i => ⟨(hF i).1,(hF i).2.1.le⟩)
      (fun i => (hF i).2.2.1.2.1) (fun i => (hF i).2.2.1.2.2.1)
      (endpoint_limit hn m F h.approach hF).2
  have hlim := ((h1.add ((he f h.left).add (he g h.right))).const_mul 32).const_mul overlapCost
  simp only [zero_add,mul_zero] at hlim
  have hle : 1/4 ≤ (0:ℝ) := by
    apply ge_of_tendsto hlim
    filter_upwards with i
    have hi := h.lower i
    have hm0 : 0 < m i := by linarith
    have hu := (h.left i).2.1
    have hf := (domain_max hn hm0 hu (h.left i).2.2).1.1
    have hg := (domain_max hn hm0 hu (h.right i).2.2).1.1
    exact (h.estimates hn i).2.1.trans (mul_le_mul_of_nonneg_left
      (clip_integral hn hi.le hu hf hg (h.dom i)) (by unfold overlapCost; positivity))
  norm_num at hle

theorem Normalized.no_zero (h : Normalized m f g d) (hn : 1 ≤ N) (h0 : WeakTo d 0) : False := by
  obtain ⟨s,hs,v,hv,hw⟩ := weak_extract (H:=fun i => |d i|) (fun i => (h.dom i).l2.abs)
    (fun i => (mass_abs _).trans (h.mass i))
  have hc := h.comp hs.tendsto_atTop
  have hzero : WeakTo (d ∘ s) 0 := fun w hW => (h0 w hW).comp hs.tendsto_atTop
  have hveq := weak_abs_vanish hn (m:=m ∘ s) (d:=d ∘ s)
    (fun i => ⟨by linarith [hc.lower i],(hc.left i).2.1⟩) hc.dom hc.mass
    (fun i => (hc.estimates hn i).1) hzero hv hw
  exact hc.no_abs_zero hn (hw.zero hveq)

theorem obstruct (hn : 1 ≤ N) (hu : ¬ NearUnique N) :
    ∃ (m : ℕ → ℝ) (f g d : ℕ → Profile N) (v : Profile N),
      Normalized m f g d ∧ MemLp v 2 volume ∧ WeakTo d v ∧ ¬ v =ᵐ[volume] 0 := by
  obtain ⟨m,f,g,h⟩ := collisions hn hu
  obtain ⟨d,hd⟩ := normalize_collision hn h
  obtain ⟨s,hs,v,hv,hw⟩ := weak_extract (fun i => (hd.dom i).l2) hd.mass
  have hc := hd.comp hs.tendsto_atTop
  exact ⟨_,_,_,_,v,hc,hv,hw,fun he => hc.no_zero hn (hw.zero he)⟩

def LinearRigidity (N : ℕ) : Prop :=
  ∀ {m : ℕ → ℝ} {f g d : ℕ → Profile N} {v : Profile N},
    Normalized m f g d → MemLp v 2 volume → WeakTo d v → v =ᵐ[volume] 0

theorem rigidity_reduction (h : ∀ N, 1 ≤ N → LinearRigidity N) : Frozen042 := by
  apply only_uniqueness
  intro N hn
  by_contra hu
  obtain ⟨_,_,_,_,_,hd,hv,hw,hne⟩ := obstruct hn hu
  exact hne (h N hn hd hv hw)
end Dot042
end
end
