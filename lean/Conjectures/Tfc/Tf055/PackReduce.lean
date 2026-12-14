import Conjectures.Tfc.Tf051.Bounds
import Conjectures.Tfc.Tf039.CriticalProfileSchwarz
import Conjectures.Tfc.Tf039.CriticalProfileTranslationLoss
import Mathlib
import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Conjectures.Tfc.Tf039.CriticalProfileFiniteAlpha
import Conjectures.Tfc.Tf055.Prior45LiftPairEvent
import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf055.PackEntropyCluster
import Conjectures.Tfc.Tf055.PackEntropyChart

-- Conjectures.Tfc.Tf055.Equimeasurable
section UnitConjecturesTfcTf055Equimeasurable
open TfcTf000 Tf051Proof OriginalRearrangement MeasureTheory Set
namespace TF55

variable {N : ℕ} {f g : Profile N}

/-- Zero level sets need not have finite measure. Cut away a positive interval
before comparing the distributions, and then exhaust the positive half-line. -/
theorem map_pos_eq (ef : IsSymmetricDecreasingRearrangement f g) :
    ((lebesgue N).map g).restrict (Ioi 0) = ((lebesgue N).map f).restrict (Ioi 0) := by
  let μ := (lebesgue N).map g
  let ν := (lebesgue N).map f
  have he (r : ℝ) (hr : 0 < r) : μ (Ioi r) = ν (Ioi r) := by
    unfold μ ν
    rw [Measure.map_apply_of_aemeasurable ef.target_measurable measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable ef.source_measurable measurableSet_Ioi]
    exact ef.superlevel_measure r hr
  have hU : Ioi (0:ℝ) = ⋃ n : ℕ, Ioi (1/((n:ℝ)+1)) := by
    ext x
    simp only [mem_iUnion,mem_Ioi]
    exact ⟨exists_nat_one_div_lt, fun ⟨n,hn⟩ => lt_trans (by positivity) hn⟩
  rw [hU,Measure.restrict_iUnion_congr]
  intro n
  let a := 1/((n:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hf : ν (Ioi a) ≠ ⊤ := by
    unfold ν
    rw [Measure.map_apply_of_aemeasurable ef.source_measurable measurableSet_Ioi]
    exact (ef.source_positive_superlevels_finite a ha).ne
  have : IsFiniteMeasure (μ.restrict (Ioi a)) :=
    isFiniteMeasure_restrict.mpr ((he a ha).trans_ne hf)
  have : IsFiniteMeasure (ν.restrict (Ioi a)) := isFiniteMeasure_restrict.mpr hf
  apply Measure.ext_of_Iic (μ.restrict (Ioi a)) (ν.restrict (Ioi a))
  intro r
  rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),Measure.restrict_apply_univ,
    Measure.restrict_apply_univ,Measure.restrict_apply measurableSet_Ioi,
    Measure.restrict_apply measurableSet_Ioi,Ioi_inter_Ioi,he a ha,he _ (ha.trans_le (le_max_right r a))]

private lemma ent_meas : Measurable ((Ioi (0:ℝ)).indicator ent) :=
  ((measurable_id.pow_const (2:ℕ)).mul Real.measurable_log).indicator measurableSet_Ioi

private lemma ent_ae (hn : NonnegativeAE f) :
    ((Ioi (0:ℝ)).indicator ent) ∘ f =ᵐ[lebesgue N] fun x=>ent (f x) := by
  filter_upwards [hn] with x hx
  rcases hx.eq_or_lt with h|h
  · simp [← h, ent]
  exact indicator_of_mem (mem_Ioi.mpr h) _

theorem entropy_eq (ef : IsSymmetricDecreasingRearrangement f g) : entropy g = entropy f := by
  change (∫ x, ent (g x) ∂lebesgue N) = ∫ x, ent (f x) ∂lebesgue N
  rw [←integral_congr_ae (ent_ae (.of_forall ef.target_nonnegative)),
    ←integral_congr_ae (ent_ae ef.source_nonnegative)]
  unfold Function.comp
  rw [←integral_map ef.target_measurable ent_meas.aestronglyMeasurable,
    ←integral_map ef.source_measurable ent_meas.aestronglyMeasurable,
    integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi,map_pos_eq ef]

theorem properRearr {t : ℝ} (ef : IsSymmetricDecreasingRearrangement f g) (hp : Proper t f) :
    Proper t g := by
  intro ht
  have hi := (hp ht).congr (ent_ae ef.source_nonnegative).symm
  have hj := (integrable_map_measure ent_meas.aestronglyMeasurable ef.source_measurable).mpr hi
  rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, ← map_pos_eq ef] at hj
  apply Integrable.congr _ (ent_ae (.of_forall ef.target_nonnegative))
  exact (integrable_map_measure ent_meas.aestronglyMeasurable ef.target_measurable).mp
    ((integrable_indicator_iff measurableSet_Ioi).mpr hj)

theorem entropyRearr {N : ℕ} (_hn : 1 ≤ N) {t : ℝ} (_ht : 0 < t) {f g : Profile N}
    (_hf : MemLp f 2 (lebesgue N)) (_hg : MemLp g 2 (lebesgue N))
    (ef : IsSymmetricDecreasingRearrangement f g) (hp : Proper t f) :
    Proper t g ∧ entropy g = entropy f := ⟨properRearr ef hp,entropy_eq ef⟩

end TF55
end UnitConjecturesTfcTf055Equimeasurable

-- Conjectures.Tfc.Tf055.HardyPair
section UnitConjecturesTfcTf055HardyPair
open MeasureTheory Set Filter TfcTf000 TfcTf000.CriticalProfile TfcTf000.OriginalRearrangement
open scoped ENNReal
namespace TF55
variable {N : ℕ} {f f' g g' : Profile N}

-- Layer cake first against the density f, then on the superlevels of g.
private theorem pairLayer (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (fp : NonnegativeAE f) (gp : NonnegativeAE g) :
    ENNReal.ofReal (l2Pairing f g) =
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ s in Ioi (0:ℝ), lebesgue N ({x | s < f x} ∩ {x | t < g x}) := by
  let : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let μ := lebesgue N
  let ν := μ.withDensity (fun x=>ENNReal.ofReal (f x))
  have fm := hf.aestronglyMeasurable.aemeasurable
  have gm := hg.aestronglyMeasurable.aemeasurable
  have ac : ν ≪ lebesgue N := withDensity_absolutelyContinuous _ _
  have ig : Integrable (fun x=>f x*g x) (lebesgue N) := hf.integrable_mul hg
  have hn : 0 ≤ᵐ[lebesgue N] (fun x=>f x*g x) := by
    filter_upwards [fp,gp] with x hx hy using mul_nonneg hx hy
  rw [l2Pairing,ofReal_integral_eq_lintegral_ofReal ig hn]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ fm.ennreal_ofReal gm.ennreal_ofReal]
      refine lintegral_congr_ae ?_
      filter_upwards [fp] with x hx
      exact ENNReal.ofReal_mul hx
    _ = ∫⁻ t in Ioi (0:ℝ), ν {x | t < g x} :=
      lintegral_eq_lintegral_meas_lt ν (ac.ae_le gp) (gm.mono_ac ac)
    _ = _ := by
      refine lintegral_congr fun t => ?_
      unfold ν μ
      rw [withDensity_apply',lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_ae fp) fm.restrict]
      refine lintegral_congr fun s => ?_
      exact Measure.restrict_apply₀' (nullMeasurableSet_lt aemeasurable_const gm)

private theorem compareLayers (hn : 1 ≤ N)
    (ef : IsSymmetricDecreasingRearrangement f f')
    (eg : IsSymmetricDecreasingRearrangement g g')
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    lebesgue N ({x | s < f x} ∩ {x | t < g x}) ≤
      lebesgue N ({x | s < f' x} ∩ {x | t < g' x}) := by
  obtain ⟨F,hF,_,eF⟩ := ef.target_radial
  obtain ⟨G,hG,_,eG⟩ := eg.target_radial
  have eq := radial_superlevels_comparable (u:=fun x=>f' x-s) (v:=fun x=>g' x-t)
    (f:=fun r=>F r-s) (g:=fun r=>G r-t) hn
    (fun _ ha _ hb h => sub_le_sub (hF ha hb h) le_rfl)
    (fun _ ha _ hb h => sub_le_sub (hG ha hb h) le_rfl)
    (fun x hx=>by rw [eF x hx]) (fun x hx=>by rw [eG x hx]) 0
  simp only [sub_pos] at eq
  rcases eq with h|h
  · apply le_trans (measure_mono (inter_subset_left : {x | s < f x} ∩ {x | t < g x} ⊆ _))
    rw [← ef.superlevel_measure s hs]
    apply measure_mono_ae
    filter_upwards [h] with x hx using fun h' => ⟨h',hx h'⟩
  apply le_trans (measure_mono (inter_subset_right : {x | s < f x} ∩ {x | t < g x} ⊆ _))
  rw [← eg.superlevel_measure t ht]
  apply measure_mono_ae
  filter_upwards [h] with x hx using fun h' => ⟨hx h',h'⟩

theorem hardyPair (hn : 1 ≤ N)
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (ef : IsSymmetricDecreasingRearrangement f f')
    (eg : IsSymmetricDecreasingRearrangement g g') :
    l2Pairing f g ≤ l2Pairing f' g' := by
  have pos : 0 ≤ l2Pairing f' g' :=
    integral_nonneg fun x=>mul_nonneg (ef.target_nonnegative x) (eg.target_nonnegative x)
  have hf' : MemLp f' 2 (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using ef.memLp two_pos (by simpa only [ENNReal.ofReal_ofNat])
  have hg' : MemLp g' 2 (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using eg.memLp two_pos (by simpa only [ENNReal.ofReal_ofNat])
  rw [← ENNReal.ofReal_le_ofReal_iff pos,pairLayer hf hg ef.source_nonnegative eg.source_nonnegative,
    pairLayer hf' hg' (.of_forall ef.target_nonnegative) (.of_forall eg.target_nonnegative)]
  refine lintegral_mono_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  refine lintegral_mono_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  exact compareLayers hn ef eg hs ht
end TF55
end UnitConjecturesTfcTf055HardyPair

-- Conjectures.Tfc.Tf055.Near
section UnitConjecturesTfcTf055Near
-- Adapted from Tf045.LiftCompact and Tf039.CriticalProfileMovingNear, using a fixed finite-near
-- comparison profile in place of the ball and no ground-state hypothesis.
open MeasureTheory Filter Topology Set TfcTf000 AlphaZero CriticalProfile
namespace TF55
private theorem nearCompare {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {f : Profile N} (hf : DensityClass N (2/p) f) (hne : FiniteNearForm f) :
    ∃ C : ℝ, ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), ∀ rho : Profile N,
      DensityClass N (2/p) rho → rieszDensityEnergy N alpha f ≤ rieszDensityEnergy N alpha rho →
        AlphaZero.nearTranslationIntegral alpha rho ≤ C := by
  let S := AlphaZero.sphereCoefficient N
  let a := AlphaZero.alphaZeroWindow N p
  let c0 := 1 / (2 * S)
  let lower := c0 / 2
  let upper := 1 / S + 1
  let B := |AlphaZero.criticalTailCost N p a 1| + 1
  let L := AlphaZero.criticalForm f - 1
  let A := AlphaZero.firstCoefficient N + 1
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  have ha : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have hc0 : 0 < c0 := one_div_pos.mpr (mul_pos two_pos hS)
  have hlower : 0 < lower := half_pos hc0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef := AlphaZero.rieszConstant_div_alpha_tendsto hN
  have hnearcoef : Tendsto (fun alpha : ℝ => rieszConstant N alpha / (2 * alpha))
      (𝓝[>] (0 : ℝ)) (𝓝 c0) := by
    convert hcoef.div_const 2 using 1
    · funext alpha
      ring
    · dsimp only [c0, S]
      ring
  have hnearSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      lower < rieszConstant N alpha / (2 * alpha) :=
    hnearcoef.eventually (lt_mem_nhds (half_lt_self hc0))
  have hfarSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), rieszConstant N alpha / alpha < upper :=
    hcoef.eventually (gt_mem_nhds (lt_add_one (1 / S)))
  have hmassSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha < A :=
    (AlphaZero.kernelMassFactor_first_order hN).eventually
      (gt_mem_nhds (lt_add_one (AlphaZero.firstCoefficient N)))
  have hballSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      L < (AlphaZero.pairEnergy (rieszKernel N alpha) f
        f - 1) / alpha :=
    (full_class_pairEnergy_first_order_tendsto hN hp hf hne).eventually
      (lt_mem_nhds (sub_lt_self (AlphaZero.criticalForm f) zero_lt_one))
  have hwindow : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), alpha < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine ⟨(A + upper * B - L) / lower, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hwindow, hnearSmall, hfarSmall,
    hmassSmall, hballSmall] with alpha halpha hwindow hnearSmall hfarSmall hmassSmall hballSmall
  intro rho hclass hcompare
  have hparams := zeroParameters_isAdmissible hN hp (le_refl (2*p)) halpha hwindow.le
  have hDlower : L < (pairEnergy (rieszKernel N alpha) rho rho - 1) / alpha :=
    hballSmall.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hcompare 1) halpha.le)
  have hidentity := (pairEnergy_first_order_identity hN halpha hparams.alpha_lt_N
    hclass.memLp_two (hclass.riesz_pair_integrable hparams)).2
  rw [hclass.moment_two,mul_one] at hidentity
  have hfarAbs := (full_class_far_tail_bound hN hp hclass ha
    (AlphaZero.alphaZeroWindow_lt_N hN hp) (AlphaZero.alphaZeroWindow_lt_critical hN hp)
    hwindow.le (le_rfl : (1 : ℝ) ≤ 1)).2
  rw [criticalTailKernel_one] at hfarAbs
  have hfar : AlphaZero.farCorrelationIntegral alpha rho ≤ B :=
    (le_abs_self _).trans (hfarAbs.trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have hcoefPos : 0 < rieszConstant N alpha / alpha :=
    div_pos (rieszConstant_pos halpha hparams.alpha_lt_N) halpha
  have hfarProduct : (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho ≤
      upper * B :=
    (mul_le_mul_of_nonneg_left hfar hcoefPos.le).trans
      (mul_le_mul_of_nonneg_right hfarSmall.le hB)
  have hnear0 := AlphaZero.nearTranslationIntegral_nonneg alpha rho
  have hnearProduct : lower * AlphaZero.nearTranslationIntegral alpha rho ≤
      (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho :=
    mul_le_mul_of_nonneg_right hnearSmall.le hnear0
  apply (le_div_iff₀ hlower).2
  linarith


theorem nearRearr {N : ℕ} (hn : 2 ≤ N) {p : ℝ} (hp : 1 < p) (_hu : p < 2)
    {f g : Profile N} (hf : DensityClass N (2/p) f) (hg : DensityClass N (2/p) g)
    (hne : FiniteNearForm f)
    (he : ∀ α : ℝ, 0 < α → α < (N:ℝ) → α < (N:ℝ)*(p-1) →
      rieszDensityEnergy N α f ≤ rieszDensityEnergy N α g) :
    FiniteNearForm g ∧ criticalForm f ≤ criticalForm g := by
  have hN : 1 ≤ N := by omega
  obtain ⟨a,_,ha,ha0⟩ := exists_seq_strictAnti_tendsto' (alphaZeroWindow_pos hN hp)
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0,Eventually.of_forall fun i => (ha i).1⟩
  have h1 (i) := (ha i).2.trans (alphaZeroWindow_lt_N hN hp)
  have h2 (i) := (ha i).2.trans (alphaZeroWindow_lt_critical hN hp)
  have hle (i) := he _ (ha i).1 (h1 i) (h2 i)
  obtain ⟨C,hC⟩ := nearCompare hN hp hf hne
  have hb : ∀ᶠ i in atTop, nearTranslationIntegral (a i) g ≤ C := by
    filter_upwards [ht.eventually hC] with i hi using hi g hg (hle i)
  have hext : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun _ : ℕ => exteriorL2Error δ g g) atTop (𝓝 0) := by
    intro δ _
    simp [exteriorL2Error, massL2]
  have hfg := (unit_density_no_concentration (f:=fun _ => g) hN ha0
    (fun i => (ha i).1) h1 (fun _ => hg.memLp_two) (fun _ => hg.moment_two)
    hg.memLp_two hg.moment_two.le hext hb).2.2.1
  refine ⟨hfg,le_of_tendsto_of_tendsto'
    ((full_class_pairEnergy_first_order_tendsto hN hp hf hne).comp ht)
    ((full_class_pairEnergy_first_order_tendsto hN hp hg hfg).comp ht) ?_⟩
  exact fun i => div_le_div_of_nonneg_right (sub_le_sub_right (hle i) 1) (ha i).1.le

end TF55
end UnitConjecturesTfcTf055Near

-- Conjectures.Tfc.Tf055.RecenterEnergy
section UnitConjecturesTfcTf055RecenterEnergy
-- Adapted from Goldbach Proofs Tf039.CriticalProfileCenteredSequence
-- (Apache-2.0), keeping the trials inside an open pairing constraint.
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF55
open TF45
private theorem rearrTrial {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {f rho : Profile N} (hf : DensityClass N (2/p) f)
    (hr : CenteredRadial f) (ef : OriginalRearrangement.IsSymmetricDecreasingRearrangement rho f)
    (hrho : DensityClass N (2 / p) rho) {b : ℝ} (hb : b < l2Pairing rho rho)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ tau : Profile N, DensityClass N (2 / p) tau ∧ CenteredRadial tau ∧ b < l2Pairing tau f ∧
      rieszDensityEnergy N alpha rho - epsilon < rieszDensityEnergy N alpha tau := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 0 < 2 / p := div_pos two_pos hp0
  have hErho := hrho.rieszDensityEnergy_pos hN hp ha haN hac
  obtain ⟨g, hgLip, hgB, hgR, hgAm, hgMass, hgEnergy,hgPair⟩ :=
    pairTrial hN hrho.memLp_two hp ha haN hac hrho
  have hgMem (j : ℕ) (e : ENNReal) : MemLp (g j) e (lebesgue N) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact compact_test_memLp hK.continuous (hgR j) e
  let r : ℕ → Profile N := fun j => OriginalRearrangement.schwarzRearrangement (N := N) (g j)
  have hrepr (j : ℕ) : OriginalRearrangement.IsSymmetricDecreasingRearrangement (g j) (r j) :=
    schwarzRearrangement_spec_of_nonnegative_memLp_two hN (hgMem j 2)
      (Eventually.of_forall fun x => (hgB j x).1)
  have hrM (j : ℕ) : MemLp (r j) (ENNReal.ofReal (2 / p)) (lebesgue N) :=
    (hrepr j).memLp hm (hgMem j _)
  have hrTwo (j : ℕ) : MemLp (r j) 2 (lebesgue N) := by
    have h := (hrepr j).memLp (by norm_num : (0 : ℝ) < 2)
      (hgMem j (ENNReal.ofReal (2 : ℝ)))
    simpa only [ENNReal.ofReal_ofNat] using h
  have hAm (j : ℕ) : localLq (2 / p) (r j) = localLq (2 / p) (g j) :=
    (hrepr j).localLq_eq hm (hgMem j _)
  have hMass (j : ℕ) : massL2 (r j) = massL2 (g j) := by
    have h := (hrepr j).localLq_eq (by norm_num : (0 : ℝ) < 2)
      (hgMem j (ENNReal.ofReal (2 : ℝ)))
    simpa only [localLq, absPow, Real.rpow_two, massL2] using h
  have hComparison (j : ℕ) : rieszDensityEnergy N alpha (g j) ≤ rieszDensityEnergy N alpha (r j) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact (compact_test_schwarz_riesz_data hN ha haN
      (by positivity : 0 ≤ (j : ℝ) + 3) hK (hgB j) (hgR j)).2
  let denominator : ℕ → ℝ := fun j =>
    AlphaZero.criticalTrialDenominator N p (localLq (2 / p) (g j)) (massL2 (g j)) alpha
  have hdenominator : Tendsto denominator atTop (𝓝 (1 : ℝ)) := by
    have hA := hgAm.rpow_const (p := p * alpha / ((N : ℝ) * (p - 1))) (Or.inl one_ne_zero)
    have hB := hgMass.rpow_const (p := 1 - alpha / ((N : ℝ) * (p - 1))) (Or.inl one_ne_zero)
    simpa only [denominator, AlphaZero.criticalTrialDenominator, Real.one_rpow, one_mul] using hA.mul hB
  have hquotient : Tendsto (fun j => rieszDensityEnergy N alpha (g j) / denominator j)
      atTop (𝓝 (rieszDensityEnergy N alpha rho)) := by
    convert hgEnergy.div hdenominator one_ne_zero using 1
    simp only [div_one]
  have hpositive : ∀ᶠ j in atTop, 0 < rieszDensityEnergy N alpha (g j) :=
    hgEnergy.eventually (lt_mem_nhds hErho)
  have hclose : ∀ᶠ j in atTop, rieszDensityEnergy N alpha rho - epsilon <
      rieszDensityEnergy N alpha (g j) / denominator j :=
    hquotient.eventually (lt_mem_nhds (sub_lt_self _ hepsilon))
  obtain ⟨B,hbB,hBg⟩ := exists_between hb
  have hrA : Tendsto (fun j => localLq (2/p) (r j)) atTop (𝓝 1) :=
    hgAm.congr (fun j => (hAm j).symm)
  have hrB : Tendsto (fun j => massL2 (r j)) atTop (𝓝 1) :=
    hgMass.congr (fun j => (hMass j).symm)
  have hpairs : ∀ᶠ j in atTop, NonnegativeAE (r j) ∧ MemLp (r j) 2 (lebesgue N) ∧
      B ≤ l2Pairing (r j) f := by
    filter_upwards [hgPair.eventually (lt_mem_nhds hBg)] with j hj
    exact ⟨Eventually.of_forall (hrepr j).target_nonnegative,hrTwo j,
      hj.le.trans (hardyPair hN (hgMem j 2) hrho.memLp_two (hrepr j) ef)⟩
  have hpair := gaugeEventual hN hp hf hr hbB (a:=fun _ => alpha) hrA hrB hpairs
  obtain ⟨j, hjPositive, hjClose,hjP⟩ := (hpositive.and (hclose.and hpair)).exists
  have hrPositive : 0 < rieszDensityEnergy N alpha (r j) := hjPositive.trans_le (hComparison j)
  have hrNN : NonnegativeAE (r j) := Eventually.of_forall (hrepr j).target_nonnegative
  obtain ⟨hA, hB, hclass, henergy⟩ :=
    densityGauge_data hN hp ha haN hac hrNN (hrM j) (hrTwo j) hrPositive
  have hradial := densityGauge_centered_of_rearrangement hN hp ha haN hac
    (hrepr j) (hrM j) (hrTwo j) hrPositive
  have hdenEq : AlphaZero.criticalTrialDenominator N p
      (localLq (2 / p) (r j)) (massL2 (r j)) alpha = denominator j := by
    rw [hAm j, hMass j]
  have hdenPos := AlphaZero.criticalTrialDenominator_pos N p hA hB alpha
  rw [hdenEq] at hdenPos
  refine ⟨densityGauge p alpha (r j), hclass, hradial, hjP, ?_⟩
  rw [henergy, hdenEq]
  exact hjClose.trans_le (div_le_div_of_nonneg_right (hComparison j) hdenPos.le)


private theorem exteriorSmall {N : ℕ} {f g : Profile N} (hf : MemLp f 2 (lebesgue N))
    (hg : MemLp g 2 (lebesgue N)) (δ : ℝ) : exteriorL2Error δ f g ≤ massL2 (f-g) := by
  have hi := (hf.sub hg).integrable_sq
  simp only [exteriorL2Error,massL2,sq_abs]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi ?_
  filter_upwards with x
  by_cases hx : x ∈ exteriorSet N δ
  · simp only [indicator_of_mem hx,Pi.sub_apply,le_refl]
  · simp only [indicator_of_notMem hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _

theorem rearrEnergy {N : ℕ} (hn : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {f g : Profile N} (hf : DensityClass N (2/p) f) (hg : DensityClass N (2/p) g)
    (hr : CenteredRadial g) (ef : OriginalRearrangement.IsSymmetricDecreasingRearrangement f g)
    (α : ℝ) (ha : 0 < α) (han : α < (N:ℝ)) (hac : α < (N:ℝ)*(p-1)) :
    rieszDensityEnergy N α f ≤ rieszDensityEnergy N α g := by
  have hff : l2Pairing f f = 1 := by
    simpa only [l2Pairing,massL2,pow_two,abs_mul_abs_self] using hf.moment_two
  let ε (i : ℕ) := 1/((i:ℝ)+1)
  have ep (i) : 0 < ε i := by unfold ε; positivity
  have et : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb (i : ℕ) : 1-ε i < l2Pairing f f := hff.symm ▸ sub_lt_self (1:ℝ) (ep i)
  choose v hv _hr hvp hve using fun i => rearrTrial hn hp ha han hac hg hr ef hf (hb i) (ep i)
  have ht : Tendsto (fun i => 2*ε i) atTop (𝓝 0) := by simpa using et.const_mul 2
  have ext (δ : ℝ) (_ : 0 < δ) :
      Tendsto (fun i => exteriorL2Error δ (v i) g) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun i => ?_) ht
    apply (exteriorSmall (hv i).memLp_two hg.memLp_two δ).trans
    rw [liftSub hg.memLp_two (hv i).memLp_two,(hv i).moment_two,hg.moment_two]
    linarith only [hvp i]
  have ht' := full_class_fixed_alpha_energy_tendsto_of_exterior hn hp ha han hac hv
    hg.nonnegative hg.memLp_m hg.memLp_two hg.moment_two.le ext
  have hlim := et.const_sub (rieszDensityEnergy N α f)
  rw [sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hlim ht' (.of_forall fun i => (hve i).le)

end TF55
end
end UnitConjecturesTfcTf055RecenterEnergy

-- Conjectures.Tfc.Tf055.Recenter
section UnitConjecturesTfcTf055Recenter
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
namespace TF55

theorem recenter {N : ℕ} (hn : 2 ≤ N) {p t : ℝ} (hp : 1 < p) (hu : p < 2)
    (ht : 0 < t) {f : Profile N} (hf : Base p f) (hm : localLq (2/p) f = 1)
    (pr : Proper t f) (hw : Winner p t f) :
    ∃ g : Profile N, Champion p t g ∧ entropy g = entropy f := by
  have hN : 1 ≤ N := by omega
  have hc : DensityClass N (2/p) f := ⟨hf.nn,hf.lm,hf.l2,hm,hf.unit⟩
  let g := OriginalRearrangement.schwarzRearrangement (N := N) f
  have hg : DensityClass N (2/p) g := hc.schwarzRearrangement hN (div_pos two_pos (zero_lt_one.trans hp))
  have hr : CenteredRadial g := hc.schwarzRearrangement_centered hN
  have ef : OriginalRearrangement.IsSymmetricDecreasingRearrangement f g :=
    schwarzRearrangement_spec_of_nonnegative_memLp_two hN hf.l2 hf.nn
  obtain ⟨pg,he⟩ := entropyRearr hN ht hf.l2 hg.memLp_two ef pr
  obtain ⟨hnear,hform⟩ := nearRearr hn hp hu hc hg hf.near (rearrEnergy hN hp hc hg hr ef)
  have hb : Base p g := ⟨hg.nonnegative,hg.memLp_m,hg.memLp_two,hg.moment_two,hnear⟩
  have hJ : J t f ≤ J t g := by rw [J,J,he]; exact sub_le_sub hform le_rfl
  have hwin : Winner p t g := fun v hv hv' => (hw v hv hv').trans hJ
  exact ⟨g,⟨hb,hg.moment_m,pg,optimizer_centered hn hp ht.le hb hg.moment_m pg hr hwin,hwin⟩,he⟩

end TF55
end UnitConjecturesTfcTf055Recenter

-- Conjectures.Tfc.Tf055.Reduce
section UnitConjecturesTfcTf055Reduce
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f g h R : Profile N}

def IntervalWinners (p t : ℝ) (f : Profile N) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∃ u : Profile N, Base p u ∧ localLq (2/p) u = 1 ∧
    Proper t u ∧ J t u = J t f ∧ entropy u = entropy f + s

theorem step_of_interval (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (h : IntervalWinners p t f) :
    ∃ g : Profile N, Cluster p t g ∧ entropy f < entropy g := by
  apply entropyCluster hn hp hu ht
  filter_upwards [h] with s hs
  obtain ⟨u,hb,hm,pr,hj,he⟩ := hs
  have hw : Winner p t u := fun v hv hv' => (hf.win v hv hv').trans_eq hj.symm
  obtain ⟨g,hg,he'⟩ := recenter hn hp hu ht hb hm pr hw
  exact ⟨g,hg,he'.trans he⟩

theorem reduce (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (alt : ∀ g : Profile N, Champion p t g → ChartUnique p t g ∨ IntervalWinners p t g)
    (hf : Champion p t f) : ChartUnique p t f := by
  have step (g : Profile N) (hg : Cluster p t g) :
      ∃ u : Profile N, Cluster p t u ∧ entropy g < entropy u := by
    rcases alt g hg.1 with hi|hb
    · exact (isolated_no_cluster ht hi hg).elim
    exact step_of_interval hn hp hu ht hg.1 hb
  rcases alt f hf with hi|hb
  · exact hi
  obtain ⟨g,hg,_⟩ := step_of_interval hn hp hu ht hf hb
  exact (noFlat hn hp hu ht step hg).elim

end TF55
end
end UnitConjecturesTfcTf055Reduce
