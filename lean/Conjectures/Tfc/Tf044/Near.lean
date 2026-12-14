import Conjectures.Tfc.Tf042.Obstruction
import Conjectures.Tfc.Tf039.AlphaZeroCriticalFatou

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open scoped ENNReal

namespace TF44
variable {N : ℕ} {p : ℝ} {g : Profile N}

-- Signed rows and far convergence adapted from Tf042.Obstruction, without a near-form hypothesis.
private theorem nearPair (hl : MemLp g (ENNReal.ofReal (2/p)) volume)
    (hg : MemLp g 2 volume) {α : ℝ} (ha : 0 < α) (han : α < N)
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible) :
    Integrable (pairIntegrand (rieszKernel N α) g g) (volume.prod volume) := by
  have hi := partial_density_riesz_pair_integrable hpar
    (show NonnegativeAE |g| from Eventually.of_forall fun x => abs_nonneg (g x)) hl.abs hg.abs
  have hm : AEMeasurable (pairIntegrand (rieszKernel N α) g g) (volume.prod volume) :=
    ((hg.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((rieszKernel_measurable N α).comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      (hg.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with z
  simp only [pairIntegrand,Real.norm_eq_abs,abs_mul,Pi.abs_apply,
    abs_of_nonneg (rieszKernel_nonneg ha han (z.1-z.2)),le_refl]

private theorem nearFar (hl : MemLp g (ENNReal.ofReal (2/p)) volume)
    (hg : MemLp g 2 volume) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun a : ℝ => farCorrelationIntegral a g)
      (𝓝[>] 0) (𝓝 (farCorrelationIntegral 0 g)) := by
  let a := alphaZeroWindow N p
  have ha : 0 < a := alphaZeroWindow_pos hN hp
  have hpar := zeroParameters_isAdmissible hN hp le_rfl ha le_rfl
  have hi := (pairEnergy_first_order_identity hN ha (alphaZeroWindow_lt_N hN hp)
    hg.abs (nearPair hl.abs hg.abs ha (alphaZeroWindow_lt_N hN hp) hpar)).1
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact .of_forall fun b => ((criticalFarKernel_measurable N b).mul
      (continuous_correlation hg).measurable).aestronglyMeasurable
  · filter_upwards [hsmall] with b hb
    exact .of_forall fun z => by
      have h := criticalTailKernel_le_fixed (R := 1) hb.le z
      rw [criticalTailKernel_one, criticalTailKernel_one] at h
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h (Dot042.corr_abs g z) (abs_nonneg _) ((abs_nonneg _).trans h)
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

private theorem nearFatou {L : ℝ} (hn : 1 ≤ N) (hh : MemLp g 2 volume)
    (ht : Tendsto (fun a => nearTranslationIntegral a g) (𝓝[>] 0) (𝓝 L)) :
    FiniteNearForm g := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨a,_,ha,ha0⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ)<N by exact_mod_cast hn)
  have ha' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0,Eventually.of_forall fun i => (ha i).1⟩
  let F := fun i z => ENNReal.ofReal (criticalNearKernel N (a i) z*translationError g z)
  have hF (i) : AEMeasurable (F i) volume :=
    (nearTranslation_integrable hn (ha i).1 (ha i).2 hh).aemeasurable.ennreal_ofReal
  have eq : (∫⁻ z, ENNReal.ofReal (nearIntegrand g z)) =
      ∫⁻ z, liminf (fun i => F i z) atTop := by
    apply lintegral_congr_ae
    filter_upwards [(volume : Measure (Space N)).ae_ne 0] with z hz
    exact (ENNReal.tendsto_ofReal
      ((criticalNearKernel_tendsto ha0 hz).mul_const (translationError g z))).liminf_eq.symm
  have ht' : Tendsto (fun i => ∫⁻ z, F i z) atTop (𝓝 (ENNReal.ofReal L)) := by
    apply (ENNReal.tendsto_ofReal (ht.comp ha')).congr
    exact fun i => nearTranslationIntegral_ofReal_eq hn (ha i).1 (ha i).2 hh
  have hmeas : Measurable (nearIntegrand g) :=
    ((measurable_norm.pow_const (0-(N:ℝ))).indicator measurableSet_ball).mul
      (continuous_translationError hh).measurable
  refine ⟨hmeas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg 0 g z)).2 ?_⟩
  change (∫⁻ z, ENNReal.ofReal (nearIntegrand g z)) < ⊤
  rw [eq]
  exact (lintegral_liminf_le' hF).trans_lt (ht'.liminf_eq.trans_lt ENNReal.ofReal_lt_top)

theorem near {m : ℝ} {h : Profile N} {L : ℝ} (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : MemLp h (ENNReal.ofReal m) volume) (hh : MemLp h 2 volume)
    (ht : Tendsto (fun a => (pairEnergy (rieszKernel N a) h h-massL2 h)/a)
      (𝓝[>] 0) (𝓝 L)) : FiniteNearForm h ∧ criticalForm h = L := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  rw [← show 2/(2/m) = m by field_simp] at hf
  have hc := rieszConstant_div_alpha_tendsto hn
  have hr := nearFar hf hh hn hp
  have hv := ((((kernelMassFactor_first_order hn).mul_const (massL2 h)).add
    (hc.mul hr)).sub ht).div (hc.div_const 2)
    (show 1/sphereCoefficient N/2 ≠ 0 by have := sphereCoefficient_pos hn; positivity)
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  have hnear : FiniteNearForm h := by
    apply nearFatou hn hh (hv.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,hsmall] with a ha hw
    have ha' : 0 < a := ha
    have hpar := zeroParameters_isAdmissible hn hp le_rfl ha' hw.le
    have hN : a < (N:ℝ) := hpar.alpha_lt_N
    have hpos := rieszConstant_pos ha' hN
    have hi := nearPair hf hh ha' hN hpar
    simp only [Pi.div_apply]
    rw [(pairEnergy_first_order_identity hn ha' hN hh hi).2]
    field_simp
    ring
  exact ⟨hnear,tendsto_nhds_unique
    (Dot042.Domain.pair_limit (g:=h) (p:=2/m) ⟨hf,hh,hnear⟩ hn hp) ht⟩

end TF44
