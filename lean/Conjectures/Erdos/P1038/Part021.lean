import Conjectures.Erdos.P1038.Part021L

section
open scoped ENNReal Real BoundedContinuousFunction
open MeasureTheory Set Filter
namespace Erdos1038
noncomputable section
local instance factOneNeTop : Fact ((1 : ℝ≥0∞) ≠ ∞) :=
  ⟨ENNReal.one_ne_top⟩
def logKernel (t x : ℝ) : ℝ := Real.log |x - t|
theorem integrableOn_logKernel_Icc {a b t : ℝ} (hab : a ≤ b) :
    IntegrableOn (logKernel t) (Icc a b) volume := by
  have hlog : IntervalIntegrable Real.log volume (a - t) (b - t) :=
    intervalIntegral.intervalIntegrable_log'
  have htranslate := hlog.comp_sub_right t
  have hinterval : IntervalIntegrable (logKernel t) volume a b := by
    change IntervalIntegrable (fun x ↦ Real.log |x - t|) volume a b
    simpa only [Real.log_abs, sub_add_cancel] using! htranslate
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hinterval
def logKernelLp (a b t : ℝ) (hab : a ≤ b) :
    Lp ℝ 1 (volume.restrict (Icc a b)) :=
  (memLp_one_iff_integrable.mpr (integrableOn_logKernel_Icc hab)).toLp
    (logKernel t)
theorem logKernelLp_coeFn {a b t : ℝ} (hab : a ≤ b) :
    logKernelLp a b t hab =ᵐ[volume.restrict (Icc a b)] logKernel t :=
  MemLp.coeFn_toLp _
def truncatedLog (R : ℝ) : ℝ → ℝ :=
  (Icc (-R) R).indicator (logKernel 0)
theorem integrable_truncatedLog {R : ℝ} (hR : 0 ≤ R) :
    Integrable (truncatedLog R) volume := by
  have h := integrableOn_logKernel_Icc (t := 0) (a := -R) (b := R) (by linarith)
  have hi := h.integrable_indicator measurableSet_Icc
  simpa only [truncatedLog] using! hi
def truncatedLogLp (R : ℝ) (hR : 0 ≤ R) : Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.mpr (integrable_truncatedLog hR)).toLp
    (truncatedLog R)
theorem truncatedLogLp_coeFn {R : ℝ} (hR : 0 ≤ R) :
    truncatedLogLp R hR =ᵐ[volume] truncatedLog R :=
  MemLp.coeFn_toLp _
def translatedTruncatedLogLp (R : ℝ) (hR : 0 ≤ R) (t : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  DomAddAct.mk (-t) +ᵥ truncatedLogLp R hR
theorem continuous_translatedTruncatedLogLp {R : ℝ} (hR : 0 ≤ R) :
    Continuous (translatedTruncatedLogLp R hR) := by
  unfold translatedTruncatedLogLp
  exact continuous_vadd.comp
    ((DomAddAct.continuous_mk.comp continuous_neg).prodMk continuous_const)
def restrictedTranslatedLogLp (a b R : ℝ) (hR : 0 ≤ R) (t : ℝ) :
    Lp ℝ 1 (volume.restrict (Icc a b)) :=
  LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Icc a b)
    (translatedTruncatedLogLp R hR t)
theorem continuous_restrictedTranslatedLogLp {a b R : ℝ} (hR : 0 ≤ R) :
    Continuous (restrictedTranslatedLogLp a b R hR) :=
  (LpToLpRestrictCLM ℝ ℝ ℝ volume 1 (Icc a b)).continuous.comp
    (continuous_translatedTruncatedLogLp hR)
theorem translatedTruncatedLogLp_coeFn {R t : ℝ} (hR : 0 ≤ R) :
    translatedTruncatedLogLp R hR t =ᵐ[volume]
      fun x ↦ truncatedLog R (x - t) := by
  have haction :=
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-t)) (truncatedLogLp R hR)
  have hbase :=
    (measurePreserving_vadd (-t) (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (truncatedLogLp_coeFn hR)
  filter_upwards [haction, hbase] with x hxaction hxbase
  calc
    translatedTruncatedLogLp R hR t x = truncatedLogLp R hR (-t + x) := by
      simpa only [translatedTruncatedLogLp, Equiv.symm_apply_apply, vadd_eq_add]
        using! hxaction
    _ = truncatedLog R (-t + x) := hxbase
    _ = truncatedLog R (x - t) := by rw [neg_add_eq_sub]
theorem restrictedTranslatedLogLp_coeFn {a b R t : ℝ} (hR : 0 ≤ R) :
    restrictedTranslatedLogLp a b R hR t =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ truncatedLog R (x - t) := by
  exact (LpToLpRestrictCLM_coeFn ℝ (Icc a b)
    (translatedTruncatedLogLp R hR t)).trans
      (ae_restrict_of_ae (translatedTruncatedLogLp_coeFn hR))
theorem truncatedLog_sub_eq_logKernel {R t x : ℝ}
    (hxt : x - t ∈ Icc (-R) R) :
    truncatedLog R (x - t) = logKernel t x := by
  rw [truncatedLog, indicator_of_mem hxt]
  simp only [logKernel, sub_zero]
theorem restrictedTranslatedLogLp_eq_logKernelLp
    {a b R t : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hbound : ∀ x ∈ Icc a b, x - t ∈ Icc (-R) R) :
    restrictedTranslatedLogLp a b R hR t = logKernelLp a b t hab := by
  rw [Lp.ext_iff]
  filter_upwards [restrictedTranslatedLogLp_coeFn hR,
    logKernelLp_coeFn hab, ae_restrict_mem measurableSet_Icc]
      with x htrunc hkernel hx
  calc
    restrictedTranslatedLogLp a b R hR t x = truncatedLog R (x - t) := htrunc
    _ = logKernel t x := truncatedLog_sub_eq_logKernel (hbound x hx)
    _ = logKernelLp a b t hab x := hkernel.symm
def localLogRadius (a b t₀ : ℝ) : ℝ :=
  |a| + |b| + |t₀| + 1
theorem localLogRadius_nonneg (a b t₀ : ℝ) :
    0 ≤ localLogRadius a b t₀ := by
  simp only [localLogRadius]
  positivity
theorem sub_mem_Icc_localLogRadius {a b t₀ t x : ℝ}
    (hx : x ∈ Icc a b) (ht : t ∈ Ioo (t₀ - 1) (t₀ + 1)) :
    x - t ∈ Icc (-localLogRadius a b t₀) (localLogRadius a b t₀) := by
  rw [localLogRadius]
  constructor
  · have ha : -|a| ≤ a := neg_abs_le a
    have ht₀ : t₀ ≤ |t₀| := le_abs_self t₀
    have hb : 0 ≤ |b| := abs_nonneg b
    linarith [hx.1, ht.2]
  · have hb : b ≤ |b| := le_abs_self b
    have ht₀ : -|t₀| ≤ t₀ := neg_abs_le t₀
    have ha : 0 ≤ |a| := abs_nonneg a
    linarith [hx.2, ht.1]
theorem continuous_logKernelLp {a b : ℝ} (hab : a ≤ b) :
    Continuous fun t ↦ logKernelLp a b t hab := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R := localLogRadius a b t₀
  have hR : 0 ≤ R := localLogRadius_nonneg a b t₀
  have hcont : ContinuousAt (restrictedTranslatedLogLp a b R hR) t₀ :=
    (continuous_restrictedTranslatedLogLp hR).continuousAt
  apply hcont.congr
  filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ zero_lt_one)
    (lt_add_of_pos_right t₀ zero_lt_one)] with t ht
  exact restrictedTranslatedLogLp_eq_logKernelLp hab hR fun x hx ↦ by
    exact sub_mem_Icc_localLogRadius hx ht
section FiniteRank
variable {X E ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]
theorem tendsto_integral_finset_smul_of_tendsto_probabilityMeasure
    {L : Filter ι} {P : ι → ProbabilityMeasure X} {P₀ : ProbabilityMeasure X}
    (hP : Tendsto P L (nhds P₀)) (s : Finset κ)
    (c : κ → (X →ᵇ ℝ)) (v : κ → E) :
    Tendsto
      (fun n ↦ ∫ x, ∑ i ∈ s, c i x • v i ∂(P n : Measure X)) L
      (nhds (∫ x, ∑ i ∈ s, c i x • v i ∂(P₀ : Measure X))) := by
  have hintegral (Q : ProbabilityMeasure X) :
      (∫ x, ∑ i ∈ s, c i x • v i ∂(Q : Measure X)) =
        ∑ i ∈ s, (∫ x, c i x ∂(Q : Measure X)) • v i := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      exact integral_smul_const (fun x ↦ c i x) (v i)
    · intro i hi
      exact ((c i).integrable (Q : Measure X)).smul_const (v i)
  simp_rw [hintegral]
  exact tendsto_finsetSum s fun i hi ↦
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP (c i)).smul_const (v i)
def HasFiniteRankApproximation (K : X →ᵇ E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (c : Fin m → (X →ᵇ ℝ)) (v : Fin m → E),
      ∀ x, ‖K x - ∑ i, c i x • v i‖ ≤ ε
theorem tendsto_integral_bcf_of_hasFiniteRankApproximation
    [SecondCountableTopology E]
    {L : Filter ι} {P : ι → ProbabilityMeasure X} {P₀ : ProbabilityMeasure X}
    (hP : Tendsto P L (nhds P₀)) (K : X →ᵇ E)
    (hK : HasFiniteRankApproximation K) :
    Tendsto (fun n ↦ ∫ x, K x ∂(P n : Measure X)) L
      (nhds (∫ x, K x ∂(P₀ : Measure X))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, c, v, happ⟩ := hK (ε / 3) (by linarith)
  let F : X → E := fun x ↦ ∑ i, c i x • v i
  have hKint (Q : ProbabilityMeasure X) : Integrable K (Q : Measure X) := by
    refine ⟨K.continuous.aestronglyMeasurable, (hasFiniteIntegral_def _ _).mp ?_⟩
    calc
      ∫⁻ x, ‖K x‖₊ ∂(Q : Measure X) ≤
          ‖K‖₊ * ((Q : Measure X) univ) := K.lintegral_nnnorm_le (Q : Measure X)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hFint (Q : ProbabilityMeasure X) : Integrable F (Q : Measure X) := by
    dsimp only [F]
    apply integrable_finsetSum
    intro i hi
    exact ((c i).integrable (Q : Measure X)).smul_const (v i)
  have herror (Q : ProbabilityMeasure X) :
      dist (∫ x, K x ∂(Q : Measure X)) (∫ x, F x ∂(Q : Measure X)) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hKint Q) (hFint Q)]
    calc
      ‖∫ x, K x - F x ∂(Q : Measure X)‖ ≤
          (ε / 3) * (Q : Measure X).real univ :=
        norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun x ↦ by simpa only [F] using! happ x)
      _ = ε / 3 := by simp
  have hfin := tendsto_integral_finset_smul_of_tendsto_probabilityMeasure
    hP (Finset.univ : Finset (Fin m)) c v
  have hfin' :
      Tendsto (fun n ↦ ∫ x, F x ∂(P n : Measure X)) L
        (nhds (∫ x, F x ∂(P₀ : Measure X))) := by
    simpa only [F, Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using! hfin
  filter_upwards [(Metric.tendsto_nhds.mp hfin') (ε / 3) (by linarith)] with n hn
  calc
    dist (∫ x, K x ∂(P n : Measure X)) (∫ x, K x ∂(P₀ : Measure X)) ≤
        dist (∫ x, K x ∂(P n : Measure X)) (∫ x, F x ∂(P n : Measure X)) +
          dist (∫ x, F x ∂(P n : Measure X)) (∫ x, K x ∂(P₀ : Measure X)) :=
      dist_triangle _ _ _
    _ ≤ dist (∫ x, K x ∂(P n : Measure X)) (∫ x, F x ∂(P n : Measure X)) +
          (dist (∫ x, F x ∂(P n : Measure X)) (∫ x, F x ∂(P₀ : Measure X)) +
            dist (∫ x, F x ∂(P₀ : Measure X)) (∫ x, K x ∂(P₀ : Measure X))) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by
      have hleft := herror (P n)
      have hright := herror P₀
      have hright' :
          dist (∫ x, F x ∂(P₀ : Measure X)) (∫ x, K x ∂(P₀ : Measure X)) ≤
            ε / 3 := by
        simpa only [dist_comm] using! hright
      linarith
end FiniteRank
section CompactFiniteRank
variable {Y F : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFiniteRankApproximation_of_compact (K : Y →ᵇ F) :
    HasFiniteRankApproximation K := by
  intro ε hε
  let U : Y → Set Y := fun y ↦ {x | ‖K x - K y‖ < ε}
  have hUopen (y : Y) : IsOpen (U y) := by
    exact isOpen_lt
      (continuous_norm.comp (K.continuous.sub continuous_const)) continuous_const
  have hUcover : (univ : Set Y) ⊆ ⋃ y, U y := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨x, ?_⟩
    simp only [U, mem_ofPred_eq, sub_self, norm_zero, hε]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hUcover
  let I := {y : Y // y ∈ t}
  let V : I → Set Y := fun y ↦ U y.1
  have hVopen (i : I) : IsOpen (V i) := hUopen i.1
  have hVcover : (univ : Set Y) ⊆ ⋃ i, V i := by
    intro x hx
    have hxt := ht hx
    simp only [mem_iUnion] at hxt ⊢
    obtain ⟨y, hy⟩ := hxt
    obtain ⟨hyt, hxy⟩ := hy
    exact ⟨⟨y, hyt⟩, hxy⟩
  obtain ⟨ρ, hρ⟩ :=
    PartitionOfUnity.exists_isSubordinate isClosed_univ V hVopen hVcover
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,
    fun j ↦ BoundedContinuousFunction.mkOfCompact (ρ (e j)),
    fun j ↦ K (e j).1, ?_⟩
  intro x
  have hsumI : ∑ i : I, ρ i x = 1 := by
    have h := ρ.sum_eq_one (show x ∈ (univ : Set Y) by simp)
    rw [finsum_eq_sum (fun i : I ↦ ρ i x)
      (Finite.subset finite_univ (subset_univ (Function.support fun i : I ↦ ρ i x)))] at h
    rwa [Fintype.sum_subset (by simp)] at h
  have hsume : ∑ j : Fin (Fintype.card I), ρ (e j) x = 1 := by
    exact (e.sum_comp (fun i : I ↦ ρ i x)).trans hsumI
  have hrearrange :
      K x - ∑ j : Fin (Fintype.card I), ρ (e j) x • K (e j).1 =
        ∑ j : Fin (Fintype.card I), ρ (e j) x • (K x - K (e j).1) := by
    calc
      K x - ∑ j : Fin (Fintype.card I), ρ (e j) x • K (e j).1 =
          (1 : ℝ) • K x - ∑ j : Fin (Fintype.card I), ρ (e j) x • K (e j).1 := by
        rw [one_smul]
      _ = (∑ j : Fin (Fintype.card I), ρ (e j) x) • K x -
          ∑ j : Fin (Fintype.card I), ρ (e j) x • K (e j).1 := by rw [hsume]
      _ = (∑ j : Fin (Fintype.card I), ρ (e j) x • K x) -
          ∑ j : Fin (Fintype.card I), ρ (e j) x • K (e j).1 := by
        rw [Finset.sum_smul]
      _ = ∑ j : Fin (Fintype.card I),
          (ρ (e j) x • K x - ρ (e j) x • K (e j).1) := by
        rw [Finset.sum_sub_distrib]
      _ = _ := by simp only [smul_sub]
  change ‖K x - ∑ j : Fin (Fintype.card I), ρ (e j) x • K (e j).1‖ ≤ ε
  rw [hrearrange]
  calc
    ‖∑ j : Fin (Fintype.card I), ρ (e j) x • (K x - K (e j).1)‖ ≤
        ∑ j : Fin (Fintype.card I), ‖ρ (e j) x • (K x - K (e j).1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin (Fintype.card I), ρ (e j) x * ε := by
      apply Finset.sum_le_sum
      intro j hj
      have hnonneg : 0 ≤ ρ (e j) x := ρ.nonneg (e j) x
      by_cases hz : ρ (e j) x = 0
      · simp [hz]
      · have hxsupport : x ∈ Function.support (ρ (e j)) := by
          change ρ (e j) x ≠ 0
          exact hz
        have hxU : x ∈ U (e j).1 :=
          hρ (e j) (subset_closure hxsupport)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_left (le_of_lt hxU) hnonneg
    _ = ε := by
      rw [← Finset.sum_mul, hsume, one_mul]
theorem tendsto_integral_bcf_of_tendsto_probabilityMeasure_compact
    [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace F]
    [SecondCountableTopology F]
    {J : Type*} {L : Filter J} {P : J → ProbabilityMeasure Y}
    {P₀ : ProbabilityMeasure Y} (hP : Tendsto P L (nhds P₀))
    (K : Y →ᵇ F) :
    Tendsto (fun n ↦ ∫ y, K y ∂(P n : Measure Y)) L
      (nhds (∫ y, K y ∂(P₀ : Measure Y))) :=
  tendsto_integral_bcf_of_hasFiniteRankApproximation hP K
    (hasFiniteRankApproximation_of_compact K)
end CompactFiniteRank
abbrev RootInterval := Set.Icc (-1 : ℝ) 1
def logKernelRootIntervalBCF (a b : ℝ) (hab : a ≤ b) :
    RootInterval →ᵇ Lp ℝ 1 (volume.restrict (Icc a b)) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ logKernelLp a b t.1 hab,
      (continuous_logKernelLp hab).comp continuous_subtype_val⟩
theorem logKernelRootIntervalBCF_apply {a b : ℝ} (hab : a ≤ b)
    (t : RootInterval) :
    logKernelRootIntervalBCF a b hab t = logKernelLp a b t.1 hab :=
  rfl
theorem tendsto_integral_logKernelLp_of_tendsto_rootInterval
    {J : Type*} {L : Filter J} {P : J → ProbabilityMeasure RootInterval}
    {P₀ : ProbabilityMeasure RootInterval} (hP : Tendsto P L (nhds P₀))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun n ↦ ∫ t, logKernelLp a b t.1 hab ∂(P n : Measure RootInterval)) L
      (nhds (∫ t, logKernelLp a b t.1 hab ∂(P₀ : Measure RootInterval))) := by
  simpa only [logKernelRootIntervalBCF_apply] using!
    (tendsto_integral_bcf_of_tendsto_probabilityMeasure_compact hP
      (logKernelRootIntervalBCF a b hab))
def IsRootIntervalSupported (P : ProbabilityMeasure ℝ) : Prop :=
  (P : Measure ℝ) RootInterval = 1
def probabilityMeasureToRootInterval (P : ProbabilityMeasure ℝ)
    (hP : IsRootIntervalSupported P) : ProbabilityMeasure RootInterval := by
  refine ⟨Measure.comap ((↑) : RootInterval → ℝ) (P : Measure ℝ), ?_⟩
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).isProbabilityMeasure_comap
  have hmem : ∀ᵐ x ∂(P : Measure ℝ), x ∈ RootInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hP
  filter_upwards [hmem] with x hx
  exact ⟨⟨x, hx⟩, rfl⟩
theorem toFiniteMeasure_probabilityMeasureToRootInterval
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) :
    (probabilityMeasureToRootInterval P hP).toFiniteMeasure =
      P.toFiniteMeasure.comap ((↑) : RootInterval → ℝ) := by
  rfl
theorem probabilityMeasure_toFinite_mem_comap_support
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) :
    P.toFiniteMeasure ∈
      {Q : FiniteMeasure ℝ |
        Q (range ((↑) : RootInterval → ℝ))ᶜ = 0} := by
  change P.toFiniteMeasure (range ((↑) : RootInterval → ℝ))ᶜ = 0
  rw [FiniteMeasure.null_iff_toMeasure_null]
  change (P : Measure ℝ) (range ((↑) : RootInterval → ℝ))ᶜ = 0
  have hcompl : (P : Measure ℝ) RootIntervalᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).2 hP
  simpa only [Subtype.range_val] using! hcompl
theorem tendsto_probabilityMeasure_toRootInterval
    {J : Type*} {L : Filter J} {P : J → ProbabilityMeasure ℝ}
    {P₀ : ProbabilityMeasure ℝ} (hP : Tendsto P L (nhds P₀))
    (hs : ∀ n, IsRootIntervalSupported (P n))
    (hs₀ : IsRootIntervalSupported P₀) :
    Tendsto (fun n ↦ probabilityMeasureToRootInterval (P n) (hs n)) L
      (nhds (probabilityMeasureToRootInterval P₀ hs₀)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro f
  let proj : C(ℝ, RootInterval) :=
    ⟨projIcc (-1 : ℝ) 1 (by norm_num), continuous_projIcc⟩
  let F : ℝ →ᵇ ℝ := f.compContinuous proj
  have hF :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) F
  have hintegral (Q : ProbabilityMeasure ℝ)
      (hQ : IsRootIntervalSupported Q) :
      (∫ t, f t ∂(probabilityMeasureToRootInterval Q hQ :
        Measure RootInterval)) = ∫ x, F x ∂(Q : Measure ℝ) := by
    change (∫ t : RootInterval, f t ∂(Measure.comap
      ((↑) : RootInterval → ℝ) (Q : Measure ℝ))) = ∫ x, F x ∂(Q : Measure ℝ)
    have hfun : (fun t : RootInterval ↦ f t) =
        fun t : RootInterval ↦ F (t : ℝ) := by
      funext t
      simp only [F, proj, BoundedContinuousFunction.compContinuous_apply]
      simp [projIcc, t.2.1, t.2.2]
    rw [hfun, integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ F x)]
    have hmem : ∀ᵐ x ∂(Q : Measure ℝ), x ∈ RootInterval :=
      (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hQ
    rw [Measure.restrict_eq_self_of_ae_mem hmem]
  simpa only [hintegral] using! hF
def logarithmicPotentialLp (a b : ℝ) (hab : a ≤ b)
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P) :
    Lp ℝ 1 (volume.restrict (Icc a b)) :=
  ∫ t, logKernelLp a b t.1 hab ∂(probabilityMeasureToRootInterval P hP :
    Measure RootInterval)
theorem logarithmicPotentialLp_eq_integral
    {a b : ℝ} (hab : a ≤ b) (P : ProbabilityMeasure ℝ)
    (hP : IsRootIntervalSupported P) :
    logarithmicPotentialLp a b hab P hP =
      ∫ t : ℝ, logKernelLp a b t hab ∂(P : Measure ℝ) := by
  rw [logarithmicPotentialLp]
  change (∫ t : RootInterval, logKernelLp a b t.1 hab ∂(Measure.comap
    ((↑) : RootInterval → ℝ) (P : Measure ℝ))) =
      ∫ t : ℝ, logKernelLp a b t hab ∂(P : Measure ℝ)
  rw [integral_subtype_comap measurableSet_Icc
    (fun t : ℝ ↦ logKernelLp a b t hab)]
  have hmem : ∀ᵐ t ∂(P : Measure ℝ), t ∈ RootInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hP
  rw [Measure.restrict_eq_self_of_ae_mem hmem]
theorem tendsto_logarithmicPotentialLp_of_weak
    {J : Type*} {L : Filter J} {P : J → ProbabilityMeasure ℝ}
    {P₀ : ProbabilityMeasure ℝ} (hP : Tendsto P L (nhds P₀))
    (hs : ∀ n, IsRootIntervalSupported (P n))
    (hs₀ : IsRootIntervalSupported P₀) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n ↦ logarithmicPotentialLp a b hab (P n) (hs n)) L
      (nhds (logarithmicPotentialLp a b hab P₀ hs₀)) := by
  exact tendsto_integral_logKernelLp_of_tendsto_rootInterval
    (tendsto_probabilityMeasure_toRootInterval hP hs hs₀) hab
theorem tendsto_integral_logKernelLp_of_weak_of_supported
    {J : Type*} {L : Filter J} {P : J → ProbabilityMeasure ℝ}
    {P₀ : ProbabilityMeasure ℝ} (hP : Tendsto P L (nhds P₀))
    (hs : ∀ n, IsRootIntervalSupported (P n))
    (hs₀ : IsRootIntervalSupported P₀) {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun n ↦ ∫ t : ℝ, logKernelLp a b t hab ∂(P n : Measure ℝ)) L
      (nhds (∫ t : ℝ, logKernelLp a b t hab ∂(P₀ : Measure ℝ))) := by
  simpa only [logarithmicPotentialLp_eq_integral] using!
    (tendsto_logarithmicPotentialLp_of_weak hP hs hs₀ hab)
theorem tendsto_norm_logarithmicPotentialLp_sub_of_weak
    {J : Type*} {L : Filter J} {P : J → ProbabilityMeasure ℝ}
    {P₀ : ProbabilityMeasure ℝ} (hP : Tendsto P L (nhds P₀))
    (hs : ∀ n, IsRootIntervalSupported (P n))
    (hs₀ : IsRootIntervalSupported P₀) {a b : ℝ} (hab : a ≤ b) :
    Tendsto
      (fun n ↦ ‖logarithmicPotentialLp a b hab (P n) (hs n) -
        logarithmicPotentialLp a b hab P₀ hs₀‖) L (nhds 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_logarithmicPotentialLp_of_weak hP hs hs₀ hab)
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Set
namespace Erdos1038
noncomputable section
def taoIntervalTrialMeasure (A a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal A • volume.restrict (Icc a b)
def taoCaseTwoTrialMeasure : Measure ℝ :=
  Measure.dirac 0 +
    taoIntervalTrialMeasure taoCaseTwoA taoCaseTwoLeftEndpoint taoUpperEdge
def taoCaseThreeTrialMeasure : Measure ℝ :=
  Measure.dirac 0 +
    taoIntervalTrialMeasure taoCaseThreeA taoCaseThreeLeftA taoUpperEdge +
    taoIntervalTrialMeasure taoCaseThreeB taoCaseThreeLeftB taoUpperEdge +
    ENNReal.ofReal taoCaseThreeC • Measure.dirac taoUpperEdge
instance instIsFiniteMeasureTaoIntervalTrialMeasure (A a b : ℝ) :
    IsFiniteMeasure (taoIntervalTrialMeasure A a b) :=
  (volume.restrict (Icc a b)).smul_finite (by simp)
instance instIsFiniteMeasureTaoCaseTwoTrialMeasure :
    IsFiniteMeasure taoCaseTwoTrialMeasure := by
  unfold taoCaseTwoTrialMeasure
  infer_instance
instance instIsFiniteMeasureTaoCaseThreeTrialMeasure :
    IsFiniteMeasure taoCaseThreeTrialMeasure := by
  letI : IsFiniteMeasure
      (ENNReal.ofReal taoCaseThreeC • Measure.dirac taoUpperEdge) :=
    (Measure.dirac taoUpperEdge).smul_finite (by simp)
  unfold taoCaseThreeTrialMeasure
  infer_instance
theorem taoIntervalTrialMeasure_singleton (A a b s : ℝ) :
    taoIntervalTrialMeasure A a b {s} = 0 := by
  simp [taoIntervalTrialMeasure]
theorem taoCaseTwoTrialMeasure_singleton {s : ℝ} (hs : s ≠ 0) :
    taoCaseTwoTrialMeasure {s} = 0 := by
  simp [taoCaseTwoTrialMeasure, hs, taoIntervalTrialMeasure]
theorem taoCaseThreeTrialMeasure_singleton {s : ℝ}
    (hs0 : s ≠ 0) (hsM : s ≠ taoUpperEdge) :
    taoCaseThreeTrialMeasure {s} = 0 := by
  simp [taoCaseThreeTrialMeasure, hs0, hsM,
    taoIntervalTrialMeasure]
theorem ae_taoIntervalTrialMeasure_mem (A a b : ℝ) :
    ∀ᵐ s ∂taoIntervalTrialMeasure A a b, s ∈ Icc a b := by
  exact Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_Icc) _
theorem ae_taoCaseTwoTrialMeasure_mem :
    ∀ᵐ s ∂taoCaseTwoTrialMeasure,
      s = 0 ∨ s ∈ Icc taoCaseTwoLeftEndpoint taoUpperEdge := by
  rw [taoCaseTwoTrialMeasure, ae_add_measure_iff]
  constructor
  · simp
  · exact (ae_taoIntervalTrialMeasure_mem taoCaseTwoA
      taoCaseTwoLeftEndpoint taoUpperEdge).mono
        (fun s hs ↦ Or.inr hs)
theorem ae_taoCaseThreeTrialMeasure_mem :
    ∀ᵐ s ∂taoCaseThreeTrialMeasure,
      s = 0 ∨ s ∈ Icc taoCaseThreeLeftA taoUpperEdge := by
  rw [taoCaseThreeTrialMeasure, ae_add_measure_iff,
    ae_add_measure_iff, ae_add_measure_iff]
  constructor
  · constructor
    · constructor
      · simp
      · exact (ae_taoIntervalTrialMeasure_mem taoCaseThreeA
          taoCaseThreeLeftA taoUpperEdge).mono
            (fun s hs ↦ Or.inr hs)
    · exact (ae_taoIntervalTrialMeasure_mem taoCaseThreeB
        taoCaseThreeLeftB taoUpperEdge).mono (fun s hs ↦
          Or.inr ⟨by
            norm_num [taoCaseThreeLeftA, taoCaseThreeLeftB] at hs ⊢
            linarith, hs.2⟩)
  · apply Measure.ae_smul_measure
    refine (ae_dirac_iff (by measurability)).2 ?_
    refine Or.inr ⟨?_, le_rfl⟩
    unfold taoCaseThreeLeftA taoUpperEdge
    nlinarith [seven_fifths_lt_sqrt_two]
theorem integrable_log_sub_taoIntervalTrialMeasure
    {A a b r : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (taoIntervalTrialMeasure A a b) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (volume.restrict (Icc a b)) := by
    simpa only [logKernel] using!
      (integrableOn_logKernel_Icc (t := r) hab)
  exact hbase.smul_measure (by simp)
theorem integrable_log_t_sub_taoIntervalTrialMeasure
    {A a b t : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (taoIntervalTrialMeasure A a b) := by
  refine (integrable_log_sub_taoIntervalTrialMeasure
    (A := A) (r := t) hab).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]
theorem taoTrialMeasurePotential_dirac (a t : ℝ) :
    taoTrialMeasurePotential (Measure.dirac a) t =
      -Real.log |t - a| := by
  simp [taoTrialMeasurePotential]
theorem taoTrialMeasurePotential_interval
    {A a b t : ℝ} (hA : 0 ≤ A) (hab : a ≤ b) :
    taoTrialMeasurePotential (taoIntervalTrialMeasure A a b) t =
      A * (∫ s in a..b, -Real.log |t - s|) := by
  unfold taoTrialMeasurePotential taoIntervalTrialMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA]
  have hset :
      (∫ s, Real.log |t - s| ∂volume.restrict (Icc a b)) =
        ∫ s in a..b, Real.log |t - s| := by
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  rw [hset, intervalIntegral.integral_neg]
  simp only [smul_eq_mul]
  ring
theorem taoTrialMeasurePotential_add
    {nu mu : Measure ℝ} {t : ℝ}
    (hnu : Integrable (fun x : ℝ ↦ Real.log |t - x|) nu)
    (hmu : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu) :
    taoTrialMeasurePotential (nu + mu) t =
      taoTrialMeasurePotential nu t + taoTrialMeasurePotential mu t := by
  unfold taoTrialMeasurePotential
  rw [integral_add_measure hnu hmu]
  ring
theorem taoCaseTwoA_nonnegative : 0 ≤ taoCaseTwoA := by
  norm_num [taoCaseTwoA]
theorem taoCaseThreeA_nonnegative : 0 ≤ taoCaseThreeA := by
  norm_num [taoCaseThreeA]
theorem taoCaseThreeB_nonnegative : 0 ≤ taoCaseThreeB := by
  norm_num [taoCaseThreeB]
theorem taoCaseThreeC_nonnegative : 0 ≤ taoCaseThreeC := by
  norm_num [taoCaseThreeC]
theorem tao_case_three_leftA_le_upperEdge :
    taoCaseThreeLeftA ≤ taoUpperEdge := by
  unfold taoCaseThreeLeftA taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem tao_case_three_leftB_le_upperEdge :
    taoCaseThreeLeftB ≤ taoUpperEdge := by
  unfold taoCaseThreeLeftB taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem integrable_log_t_sub_taoCaseTwoTrialMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      taoCaseTwoTrialMeasure := by
  unfold taoCaseTwoTrialMeasure
  apply Integrable.add_measure
  · apply integrable_dirac
    finiteness
  · exact integrable_log_t_sub_taoIntervalTrialMeasure
      tao_case_two_leftEndpoint_le_upperEdge
theorem integrable_log_sub_taoCaseTwoTrialMeasure (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      taoCaseTwoTrialMeasure := by
  refine (integrable_log_t_sub_taoCaseTwoTrialMeasure r).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]
theorem integrable_log_t_sub_taoCaseThreeTrialMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      taoCaseThreeTrialMeasure := by
  unfold taoCaseThreeTrialMeasure
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · apply Integrable.add_measure
      · apply integrable_dirac
        finiteness
      · exact integrable_log_t_sub_taoIntervalTrialMeasure
          tao_case_three_leftA_le_upperEdge
    · exact integrable_log_t_sub_taoIntervalTrialMeasure
        tao_case_three_leftB_le_upperEdge
  · exact (integrable_dirac (by finiteness)).smul_measure (by simp)
theorem integrable_log_sub_taoCaseThreeTrialMeasure (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      taoCaseThreeTrialMeasure := by
  refine (integrable_log_t_sub_taoCaseThreeTrialMeasure r).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]
theorem taoCaseTwoTrialMeasure_potential {t : ℝ} (ht : 0 < t) :
    taoTrialMeasurePotential taoCaseTwoTrialMeasure t =
      taoCaseTwoPotential t := by
  have hdirac : Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hinterval := integrable_log_t_sub_taoIntervalTrialMeasure
    (A := taoCaseTwoA) (t := t) tao_case_two_leftEndpoint_le_upperEdge
  rw [taoCaseTwoTrialMeasure,
    taoTrialMeasurePotential_add hdirac hinterval,
    taoTrialMeasurePotential_dirac,
    taoTrialMeasurePotential_interval taoCaseTwoA_nonnegative
      tao_case_two_leftEndpoint_le_upperEdge]
  rw [sub_zero, abs_of_pos ht]
  rw [intervalDensityPotential_eq_primitive]
  rfl
theorem taoCaseThreeTrialMeasure_potential {t : ℝ} (ht : 0 < t) :
    taoTrialMeasurePotential taoCaseThreeTrialMeasure t =
      taoCaseThreePotential t := by
  let mu0 : Measure ℝ := Measure.dirac 0
  let muA : Measure ℝ :=
    taoIntervalTrialMeasure taoCaseThreeA taoCaseThreeLeftA taoUpperEdge
  let muB : Measure ℝ :=
    taoIntervalTrialMeasure taoCaseThreeB taoCaseThreeLeftB taoUpperEdge
  let muC : Measure ℝ :=
    ENNReal.ofReal taoCaseThreeC • Measure.dirac taoUpperEdge
  have h0 : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu0 := by
    dsimp only [mu0]
    exact integrable_dirac (by finiteness)
  have hA : Integrable (fun x : ℝ ↦ Real.log |t - x|) muA := by
    dsimp only [muA]
    exact integrable_log_t_sub_taoIntervalTrialMeasure
      tao_case_three_leftA_le_upperEdge
  have hB : Integrable (fun x : ℝ ↦ Real.log |t - x|) muB := by
    dsimp only [muB]
    exact integrable_log_t_sub_taoIntervalTrialMeasure
      tao_case_three_leftB_le_upperEdge
  have hC : Integrable (fun x : ℝ ↦ Real.log |t - x|) muC := by
    dsimp only [muC]
    exact (integrable_dirac (by finiteness)).smul_measure (by simp)
  have hCpot : taoTrialMeasurePotential muC t =
      -taoCaseThreeC * Real.log |t - taoUpperEdge| := by
    dsimp only [muC]
    unfold taoTrialMeasurePotential
    rw [integral_smul_measure, ENNReal.toReal_ofReal
      taoCaseThreeC_nonnegative, integral_dirac]
    simp only [smul_eq_mul]
    ring
  change taoTrialMeasurePotential (((mu0 + muA) + muB) + muC) t = _
  rw [taoTrialMeasurePotential_add ((h0.add_measure hA).add_measure hB) hC,
    taoTrialMeasurePotential_add (h0.add_measure hA) hB,
    taoTrialMeasurePotential_add h0 hA,
    show taoTrialMeasurePotential mu0 t = -Real.log |t| by
      dsimp only [mu0]
      rw [taoTrialMeasurePotential_dirac, sub_zero],
    show taoTrialMeasurePotential muA t =
        taoCaseThreeA *
          (∫ s in taoCaseThreeLeftA..taoUpperEdge,
            -Real.log |t - s|) by
      dsimp only [muA]
      exact taoTrialMeasurePotential_interval taoCaseThreeA_nonnegative
        tao_case_three_leftA_le_upperEdge,
    show taoTrialMeasurePotential muB t =
        taoCaseThreeB *
          (∫ s in taoCaseThreeLeftB..taoUpperEdge,
            -Real.log |t - s|) by
      dsimp only [muB]
      exact taoTrialMeasurePotential_interval taoCaseThreeB_nonnegative
        tao_case_three_leftB_le_upperEdge,
    hCpot]
  rw [abs_of_pos ht, intervalDensityPotential_eq_primitive,
    intervalDensityPotential_eq_primitive, abs_sub_comm]
  unfold taoCaseThreePotential
  ring
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Set
namespace Erdos1038
noncomputable section
def taoCaseOneTrialMeasure (C : ℝ) : Measure ℝ :=
  Measure.dirac 0 + ENNReal.ofReal C • Measure.dirac taoUpperEdge
instance instIsFiniteMeasureTaoCaseOneTrialMeasure (C : ℝ) :
    IsFiniteMeasure (taoCaseOneTrialMeasure C) := by
  letI : IsFiniteMeasure
      (ENNReal.ofReal C • Measure.dirac taoUpperEdge) :=
    (Measure.dirac taoUpperEdge).smul_finite (by simp)
  unfold taoCaseOneTrialMeasure
  infer_instance
theorem integrable_taoCaseOneTrialMeasure (C : ℝ) (g : ℝ → ℝ) :
    Integrable g (taoCaseOneTrialMeasure C) := by
  unfold taoCaseOneTrialMeasure
  apply Integrable.add_measure
  · exact integrable_dirac (by finiteness)
  · exact (integrable_dirac (by finiteness)).smul_measure (by simp)
theorem taoCaseOneTrialMeasure_potential
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (htM : t < taoUpperEdge) :
    taoTrialMeasurePotential (taoCaseOneTrialMeasure C) t =
      taoTwoAtomTrialPotential taoUpperEdge C t := by
  have hzero : Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hedge : Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (ENNReal.ofReal C • Measure.dirac taoUpperEdge) :=
    (integrable_dirac (by finiteness)).smul_measure (by simp)
  rw [taoCaseOneTrialMeasure,
    taoTrialMeasurePotential_add hzero hedge]
  unfold taoTrialMeasurePotential
  rw [integral_dirac, integral_smul_measure,
    ENNReal.toReal_ofReal hC, integral_dirac]
  simp only [smul_eq_mul, sub_zero]
  rw [abs_of_pos ht, abs_of_nonpos (sub_nonpos.mpr htM.le)]
  have hneg : -(t - taoUpperEdge) = taoUpperEdge - t := by ring
  rw [hneg]
  unfold taoTwoAtomTrialPotential
  ring
theorem ae_taoCaseOneTrialMeasure_mem (C : ℝ) :
    ∀ᵐ s ∂taoCaseOneTrialMeasure C,
      s = 0 ∨ s = taoUpperEdge := by
  rw [taoCaseOneTrialMeasure, ae_add_measure_iff]
  constructor
  · simp
  · apply Measure.ae_smul_measure
    simp
theorem taoCaseOneTrialMeasure_singleton
    {C s : ℝ} (hs0 : s ≠ 0) (hsM : s ≠ taoUpperEdge) :
    taoCaseOneTrialMeasure C {s} = 0 := by
  simp [taoCaseOneTrialMeasure, hs0, hsM]
theorem taoCaseOneTrialMeasure_singleton_on_rootInterval
    {C t0 s : ℝ} (ht0Lower : Real.sqrt 2 < t0)
    (ht0Upper : t0 < taoCaseOneCeiling)
    (hs : s ∈ Icc (t0 - 1) (t0 + 1)) :
    taoCaseOneTrialMeasure C {s} = 0 := by
  rcases tao_case_one_interval_geometry ht0Lower ht0Upper with
    ⟨hleftPos, _, hrightM, _, _, _⟩
  apply taoCaseOneTrialMeasure_singleton
  · exact ne_of_gt (hleftPos.trans_le hs.1)
  · exact ne_of_lt (hs.2.trans_lt hrightM)
end
end Erdos1038
end
section
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
theorem false_of_tao_case_one_quantile
    (Q : QuantileData) (f : Polynomial ℝ) (hf : IsAdmissible f)
    (hfar : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hcenterUpper : taoNormalizedCenter f hf < taoCaseOneCeiling)
    (hQleft : Q.left = taoNormalizedSourceLeft f hf)
    (hQupper : Q.upper = taoUpperEdge)
    (hF : Q.F = volumeCumulative (taoNormalizedRightTarget f hf) Q.left) :
    False := by
  let t0 := taoNormalizedCenter f hf
  have ht0Lower : Real.sqrt 2 < t0 := by
    exact taoNormalizedCenter_gt_sqrt_two hf hfar
  have ht0Upper : t0 < taoCaseOneCeiling := hcenterUpper
  obtain ⟨C, hC, htrialScalar⟩ :=
    exists_tao_case_one_twoAtomTrial_checked ht0Lower ht0Upper
  have hQleftCenter : Q.left = t0 - 1 := by
    simpa [t0, taoNormalizedSourceLeft] using! hQleft
  have hzeroLeft : 0 < Q.left := by
    rw [hQleft]
    exact taoNormalizedSourceLeft_pos hf hfar
  have hcenteredZero :
      Q.centeredRearrangement t0 0 =
        closedUnitSublevelLeft f hf := by
    rw [QuantileData.centeredRearrangement,
      Q.rearrangement_of_lt_left hzeroLeft]
    dsimp [t0, taoNormalizedCenter]
    ring
  have hsupport : ∀ᵐ s ∂taoCaseOneTrialMeasure C,
      (s < Q.left ∧
          Q.centeredRearrangement t0 s ∈ closedUnitSublevelSet f) ∨
        s ∈ Ioc Q.left Q.upper := by
    filter_upwards [ae_taoCaseOneTrialMeasure_mem C] with s hs
    rcases hs with rfl | rfl
    · left
      refine ⟨hzeroLeft, ?_⟩
      rw [hcenteredZero]
      exact (closedUnitSublevelLeft_isLeast hf).1
    · right
      rw [hQleft, hQupper]
      exact ⟨taoNormalizedSourceLeft_lt_upperEdge hf, le_rfl⟩
  have hbasicSupport : ∀ᵐ s ∂taoCaseOneTrialMeasure C,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact Or.inl hsFixed.1
    · exact Or.inr ⟨hsInterval.1.le, hsInterval.2⟩
  have hsingleton : ∀ s ∈ Icc (t0 - 1) (t0 + 1),
      taoCaseOneTrialMeasure C {s} = 0 := by
    intro s hs
    exact taoCaseOneTrialMeasure_singleton_on_rootInterval
      ht0Lower ht0Upper hs
  have htargetMem : ∀ᵐ s ∂taoCaseOneTrialMeasure C,
      Q.centeredRearrangement t0 s ∈ closedUnitSublevelSet f := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact hsFixed.2
    · have hnormalized :=
        Q.rearrangement_mem_of_volumeCumulative_of_isClosed
          (taoNormalizedRightTarget f hf) hF
          (isClosed_taoNormalizedRightTarget hf) hsInterval
      have htarget := hnormalized.1
      change Q.rearrangement s + closedUnitSublevelLeft f hf ∈
        closedUnitSublevelSet f at htarget
      change Q.rearrangement s - t0 ∈ closedUnitSublevelSet f
      simpa [t0, taoNormalizedCenter, sub_eq_add_neg] using! htarget
  have hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |Q.extendedInverseCoordinate (t + t0) - s|)
        (taoCaseOneTrialMeasure C) := by
    intro t _
    exact integrable_taoCaseOneTrialMeasure C _
  have htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |t - Q.centeredRearrangement t0 s|)
        (taoCaseOneTrialMeasure C) := by
    intro t ht
    have htLeft : Q.left ≤ t + t0 := by
      rw [hQleftCenter]
      linarith [ht.1]
    have hs0Mem :=
      Q.extendedInverseCoordinate_mem_centeredRootInterval
        t0 hQleftCenter ht
    exact Q.integrable_log_sub_centeredRearrangement
      (taoCaseOneTrialMeasure C) f hf t0 ht htLeft hbasicSupport
      (hsingleton _ hs0Mem) (hsource t ht) htargetMem
  have htrial : ∀ s ∈ Icc (t0 - 1) (t0 + 1),
      taoTrialMeasurePotential (taoCaseOneTrialMeasure C) s < 0 := by
    intro s hs
    have hs' : s ∈ Icc (t0 - 1) (t0 + 1) := by
      exact hs
    rcases tao_case_one_interval_geometry ht0Lower ht0Upper with
      ⟨hleftPos, _, hrightM, _, _, _⟩
    rw [taoCaseOneTrialMeasure_potential hC
      (hleftPos.trans_le hs'.1) (hs'.2.trans_lt hrightM)]
    exact htrialScalar s hs'
  apply Q.false_of_normalizedCenteredQuantile_pushforward
    f hf (taoCaseOneTrialMeasure C) hQleft hF
  · simpa [t0] using! hsupport
  · simpa [t0] using! hsingleton
  · simpa [t0] using! hsource
  · simpa [t0] using! htarget
  · simpa [t0] using! htrial
theorem false_of_taoCaseOne_normalizedCenter
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hfarLeft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f)
    (hcaseOne : taoNormalizedCenter f hf < taoCaseOneCeiling) :
    False := by
  obtain ⟨Q, hQleft, hQupper, hQF, _⟩ :=
    exists_closedTarget_quantileData_of_le hf hfarLeft hvolume
  have hQF' : Q.F =
      volumeCumulative (taoNormalizedRightTarget f hf) Q.left := by
    rw [hQleft]
    exact hQF
  exact false_of_tao_case_one_quantile Q f hf hfarLeft hcaseOne
    hQleft hQupper hQF'
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace RatInterval
def abs? (I : RatInterval) : Option RatInterval :=
  if 0 ≤ I.lo then some I
  else if I.hi ≤ 0 then some (neg I)
  else none
theorem abs_contains {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : abs? I = some J) :
    J.Contains |x| := by
  by_cases hlo : 0 ≤ I.lo
  · rw [abs?, if_pos hlo] at h
    cases h
    have hloReal : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    rw [abs_of_nonneg (hloReal.trans hx.1)]
    exact hx
  · rw [abs?, if_neg hlo] at h
    by_cases hhi : I.hi ≤ 0
    · rw [if_pos hhi] at h
      cases h
      have hhiReal : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      rw [abs_of_nonpos (hx.2.trans hhiReal)]
      exact neg_contains hx
    · simp only [if_neg hhi, reduceCtorEq] at h
end RatInterval
def evalTaoLogPrimitiveInterval
    (precision : Nat) (X : RatInterval) : Option RatInterval := do
  let AX ← RatInterval.abs? X
  let LX ← RatInterval.logDyadic? precision AX
  pure (RatInterval.sub X (RatInterval.mul X LX))
theorem evalTaoLogPrimitiveInterval_contains
    {precision : Nat} {X R : RatInterval} {x : ℝ}
    (hX : X.Contains x)
    (hEval : evalTaoLogPrimitiveInterval precision X = some R) :
    R.Contains (taoLogPrimitive x) := by
  cases hAX : RatInterval.abs? X with
  | none => simp [evalTaoLogPrimitiveInterval, hAX] at hEval
  | some AX =>
      cases hLX : RatInterval.logDyadic? precision AX with
      | none => simp [evalTaoLogPrimitiveInterval, hAX, hLX] at hEval
      | some LX =>
          simp [evalTaoLogPrimitiveInterval, hAX, hLX] at hEval
          subst R
          have hAbs := RatInterval.abs_contains hX hAX
          have hLog := RatInterval.logDyadic_contains hAbs hLX
          have hMul := RatInterval.mul_contains hX hLog
          simpa only [taoLogPrimitive] using!
            RatInterval.sub_contains hX hMul
def evalTaoCaseTwoPotentialInterval
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let logT ← RatInterval.logDyadic? precision T
  let FM ← evalTaoLogPrimitiveInterval precision (RatInterval.sub M T)
  let Fa ← evalTaoLogPrimitiveInterval precision
    (RatInterval.sub (RatInterval.point (1134371 / 500000)) T)
  pure (RatInterval.add (RatInterval.neg logT)
    (RatInterval.mul (RatInterval.point (7233 / 10000))
      (RatInterval.sub FM Fa)))
theorem evalTaoCaseTwoPotentialInterval_contains
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : evalTaoCaseTwoPotentialInterval precision T = some R) :
    R.Contains (taoCaseTwoPotential t) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseTwoPotentialInterval, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hlogT : RatInterval.logDyadic? precision T with
      | none =>
          simp [evalTaoCaseTwoPotentialInterval, hS, hlogT] at hEval
      | some logT =>
          cases hFM : evalTaoLogPrimitiveInterval precision
              (RatInterval.sub M T) with
          | none =>
              simp [evalTaoCaseTwoPotentialInterval, hS, hlogT,
                M, hFM] at hEval
          | some FM =>
              let XA := RatInterval.sub
                (RatInterval.point (1134371 / 500000)) T
              cases hFa : evalTaoLogPrimitiveInterval precision XA with
              | none =>
                  simp [evalTaoCaseTwoPotentialInterval, hS, hlogT,
                    XA, hFa] at hEval
              | some Fa =>
                  simp [evalTaoCaseTwoPotentialInterval, hS, hlogT,
                    M, hFM, XA, hFa] at hEval
                  subst R
                  have hTwo := RatInterval.point_contains (2 : Rat)
                  have hSContains := RatInterval.fastSqrt_contains
                    (RatInterval.point_contains (2 : Rat)) hS
                  have hM : M.Contains taoUpperEdge := by
                    simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                      RatInterval.mul_contains hTwo hSContains
                  have hMT := RatInterval.sub_contains hM hT
                  have hFMContains := evalTaoLogPrimitiveInterval_contains
                    hMT hFM
                  have hARat := RatInterval.point_contains
                    (1134371 / 500000 : Rat)
                  have hAReal :
                      (RatInterval.point (1134371 / 500000)).Contains
                        taoCaseTwoLeftEndpoint := by
                    simpa only [taoCaseTwoLeftEndpoint, Rat.cast_div,
                      Rat.cast_ofNat] using! hARat
                  have hXA := RatInterval.sub_contains hAReal hT
                  have hFaContains := evalTaoLogPrimitiveInterval_contains
                    hXA hFa
                  have hlogContains := RatInterval.logDyadic_contains hT hlogT
                  have hWeightRat := RatInterval.point_contains
                    (7233 / 10000 : Rat)
                  have hWeight :
                      (RatInterval.point (7233 / 10000)).Contains
                        taoCaseTwoA := by
                    simpa only [taoCaseTwoA, Rat.cast_div,
                      Rat.cast_ofNat] using! hWeightRat
                  have hValue := RatInterval.add_contains
                    (RatInterval.neg_contains hlogContains)
                    (RatInterval.mul_contains hWeight
                      (RatInterval.sub_contains hFMContains hFaContains))
                  simpa only [taoCaseTwoPotential] using! hValue
def evalTaoCaseTwoDerivativeInterval
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let invT ← RatInterval.inv? T
  let absM ← RatInterval.abs? (RatInterval.sub M T)
  let logM ← RatInterval.logDyadic? precision absM
  let absA ← RatInterval.abs?
    (RatInterval.sub (RatInterval.point (1134371 / 500000)) T)
  let logA ← RatInterval.logDyadic? precision absA
  pure (RatInterval.add (RatInterval.neg invT)
    (RatInterval.mul (RatInterval.point (7233 / 10000))
      (RatInterval.sub logM logA)))
theorem evalTaoCaseTwoDerivativeInterval_contains
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : evalTaoCaseTwoDerivativeInterval precision T = some R) :
    R.Contains (taoCaseTwoPotentialDerivative t) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseTwoDerivativeInterval, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hInvT : RatInterval.inv? T with
      | none =>
          simp [evalTaoCaseTwoDerivativeInterval, hS, hInvT] at hEval
      | some invT =>
          cases hAbsM : RatInterval.abs? (RatInterval.sub M T) with
          | none =>
              simp [evalTaoCaseTwoDerivativeInterval, hS, hInvT,
                M, hAbsM] at hEval
          | some absM =>
              cases hLogM : RatInterval.logDyadic? precision absM with
              | none =>
                  simp [evalTaoCaseTwoDerivativeInterval, hS, hInvT,
                    M, hAbsM, hLogM] at hEval
              | some logM =>
                  let XA := RatInterval.sub
                    (RatInterval.point (1134371 / 500000)) T
                  cases hAbsA : RatInterval.abs? XA with
                  | none =>
                      simp [evalTaoCaseTwoDerivativeInterval, hS, hInvT,
                        XA, hAbsA] at hEval
                  | some absA =>
                      cases hLogA : RatInterval.logDyadic? precision absA with
                      | none =>
                          simp [evalTaoCaseTwoDerivativeInterval, hS,
                            hInvT, XA, hAbsA,
                            hLogA] at hEval
                      | some logA =>
                          simp [evalTaoCaseTwoDerivativeInterval, hS,
                            hInvT, M, hAbsM, hLogM, XA, hAbsA,
                            hLogA] at hEval
                          subst R
                          have hTwo := RatInterval.point_contains (2 : Rat)
                          have hSContains := RatInterval.fastSqrt_contains
                            (RatInterval.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              RatInterval.mul_contains hTwo hSContains
                          have hMT := RatInterval.sub_contains hM hT
                          have hAbsMContains :=
                            RatInterval.abs_contains hMT hAbsM
                          have hLogMContains := RatInterval.logDyadic_contains
                            hAbsMContains hLogM
                          have hARat := RatInterval.point_contains
                            (1134371 / 500000 : Rat)
                          have hAReal :
                              (RatInterval.point (1134371 / 500000)).Contains
                                taoCaseTwoLeftEndpoint := by
                            simpa only [taoCaseTwoLeftEndpoint, Rat.cast_div,
                              Rat.cast_ofNat] using! hARat
                          have hXA := RatInterval.sub_contains hAReal hT
                          have hAbsAContains :=
                            RatInterval.abs_contains hXA hAbsA
                          have hLogAContains := RatInterval.logDyadic_contains
                            hAbsAContains hLogA
                          have hInvContains :=
                            RatInterval.inv_contains hT hInvT
                          have hWeightRat := RatInterval.point_contains
                            (7233 / 10000 : Rat)
                          have hWeight :
                              (RatInterval.point (7233 / 10000)).Contains
                                taoCaseTwoA := by
                            simpa only [taoCaseTwoA, Rat.cast_div,
                              Rat.cast_ofNat] using! hWeightRat
                          have hValue := RatInterval.add_contains
                            (RatInterval.neg_contains hInvContains)
                            (RatInterval.mul_contains hWeight
                              (RatInterval.sub_contains hLogMContains
                                hLogAContains))
                          simpa only [taoCaseTwoPotentialDerivative,
                            neg_div, one_div, one_mul] using! hValue
theorem taoCaseTwoPotential_neg_of_interval_certificate
    {precision : Nat} {T : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hcert : ∃ R, evalTaoCaseTwoPotentialInterval precision T = some R ∧
      R.hi < 0) :
    taoCaseTwoPotential t < 0 := by
  obtain ⟨R, hEval, hhi⟩ := hcert
  have hContains := evalTaoCaseTwoPotentialInterval_contains hT hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
def evalTaoCaseTwoLeftTangentInterval
    (precision : Nat) (q : Rat) : Option RatInterval := do
  let P ← evalTaoCaseTwoPotentialInterval precision (RatInterval.point q)
  let D ← evalTaoCaseTwoDerivativeInterval precision (RatInterval.point q)
  pure (RatInterval.add P
    (RatInterval.mul D
      (RatInterval.point ((1134371 / 500000) - q))))
theorem evalTaoCaseTwoLeftTangentInterval_contains
    {precision : Nat} {q : Rat} {R : RatInterval}
    (hEval : evalTaoCaseTwoLeftTangentInterval precision q = some R) :
    R.Contains
      (taoCaseTwoPotential (q : ℝ) +
        taoCaseTwoPotentialDerivative (q : ℝ) *
          (taoCaseTwoLeftEndpoint - (q : ℝ))) := by
  cases hP : evalTaoCaseTwoPotentialInterval precision
      (RatInterval.point q) with
  | none => simp [evalTaoCaseTwoLeftTangentInterval, hP] at hEval
  | some P =>
      cases hD : evalTaoCaseTwoDerivativeInterval precision
          (RatInterval.point q) with
      | none =>
          simp [evalTaoCaseTwoLeftTangentInterval, hP, hD] at hEval
      | some D =>
          simp [evalTaoCaseTwoLeftTangentInterval, hP, hD] at hEval
          subst R
          have hQ := RatInterval.point_contains q
          have hPContains := evalTaoCaseTwoPotentialInterval_contains hQ hP
          have hDContains := evalTaoCaseTwoDerivativeInterval_contains hQ hD
          have hDeltaRat := RatInterval.point_contains
            ((1134371 / 500000 : Rat) - q)
          have hDelta :
              (RatInterval.point ((1134371 / 500000) - q)).Contains
                (taoCaseTwoLeftEndpoint - (q : ℝ)) := by
            simpa only [taoCaseTwoLeftEndpoint, Rat.cast_sub,
              Rat.cast_div, Rat.cast_ofNat] using! hDeltaRat
          exact RatInterval.add_contains hPContains
            (RatInterval.mul_contains hDContains hDelta)
def evalTaoCaseTwoPotentialAtLeftEndpoint
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let A0 := RatInterval.point (1134371 / 500000)
  let logA ← RatInterval.logDyadic? precision A0
  let FM ← evalTaoLogPrimitiveInterval precision (RatInterval.sub M A0)
  pure (RatInterval.add (RatInterval.neg logA)
    (RatInterval.mul (RatInterval.point (7233 / 10000)) FM))
theorem evalTaoCaseTwoPotentialAtLeftEndpoint_contains
    {precision : Nat} {R : RatInterval}
    (hEval : evalTaoCaseTwoPotentialAtLeftEndpoint precision = some R) :
    R.Contains (taoCaseTwoPotential taoCaseTwoLeftEndpoint) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseTwoPotentialAtLeftEndpoint, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      let A0 := RatInterval.point (1134371 / 500000)
      cases hlogA : RatInterval.logDyadic? precision A0 with
      | none =>
          simp [evalTaoCaseTwoPotentialAtLeftEndpoint, hS, A0,
            hlogA] at hEval
      | some logA =>
          cases hFM : evalTaoLogPrimitiveInterval precision
              (RatInterval.sub M A0) with
          | none =>
              simp [evalTaoCaseTwoPotentialAtLeftEndpoint, hS, M,
                A0, hlogA, hFM] at hEval
          | some FM =>
              simp [evalTaoCaseTwoPotentialAtLeftEndpoint, hS, M,
                A0, hlogA, hFM] at hEval
              subst R
              have hSContains := RatInterval.fastSqrt_contains
                (RatInterval.point_contains (2 : Rat)) hS
              have hM : M.Contains taoUpperEdge := by
                simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                  RatInterval.mul_contains
                    (RatInterval.point_contains (2 : Rat)) hSContains
              have hARat := RatInterval.point_contains
                (1134371 / 500000 : Rat)
              have hA : A0.Contains taoCaseTwoLeftEndpoint := by
                simpa only [A0, taoCaseTwoLeftEndpoint, Rat.cast_div,
                  Rat.cast_ofNat] using! hARat
              have hlogContains := RatInterval.logDyadic_contains hA hlogA
              have hFMContains := evalTaoLogPrimitiveInterval_contains
                (RatInterval.sub_contains hM hA) hFM
              have hWeightRat := RatInterval.point_contains
                (7233 / 10000 : Rat)
              have hWeight :
                  (RatInterval.point (7233 / 10000)).Contains
                    taoCaseTwoA := by
                simpa only [taoCaseTwoA, Rat.cast_div,
                  Rat.cast_ofNat] using! hWeightRat
              have hValue := RatInterval.add_contains
                (RatInterval.neg_contains hlogContains)
                (RatInterval.mul_contains hWeight hFMContains)
              have hzero :
                  taoLogPrimitive
                    (taoCaseTwoLeftEndpoint - taoCaseTwoLeftEndpoint) = 0 := by
                rw [sub_self, taoLogPrimitive_zero]
              simpa only [taoCaseTwoPotential, hzero, sub_zero] using! hValue
def evalTaoCaseTwoPotentialAtUpperEdge
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let logM ← RatInterval.logDyadic? precision M
  let Fa ← evalTaoLogPrimitiveInterval precision
    (RatInterval.sub (RatInterval.point (1134371 / 500000)) M)
  pure (RatInterval.sub (RatInterval.neg logM)
    (RatInterval.mul (RatInterval.point (7233 / 10000)) Fa))
theorem evalTaoCaseTwoPotentialAtUpperEdge_contains
    {precision : Nat} {R : RatInterval}
    (hEval : evalTaoCaseTwoPotentialAtUpperEdge precision = some R) :
    R.Contains (taoCaseTwoPotential taoUpperEdge) := by
  cases hS : RatInterval.fastSqrt? precision (RatInterval.point 2) with
  | none => simp [evalTaoCaseTwoPotentialAtUpperEdge, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hlogM : RatInterval.logDyadic? precision M with
      | none =>
          simp [evalTaoCaseTwoPotentialAtUpperEdge, hS, M,
            hlogM] at hEval
      | some logM =>
          let XA := RatInterval.sub
            (RatInterval.point (1134371 / 500000)) M
          cases hFa : evalTaoLogPrimitiveInterval precision XA with
          | none =>
              simp [evalTaoCaseTwoPotentialAtUpperEdge, hS, M,
                hlogM, XA, hFa] at hEval
          | some Fa =>
              simp [evalTaoCaseTwoPotentialAtUpperEdge, hS, M,
                hlogM, XA, hFa] at hEval
              subst R
              have hSContains := RatInterval.fastSqrt_contains
                (RatInterval.point_contains (2 : Rat)) hS
              have hM : M.Contains taoUpperEdge := by
                simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                  RatInterval.mul_contains
                    (RatInterval.point_contains (2 : Rat)) hSContains
              have hlogContains := RatInterval.logDyadic_contains hM hlogM
              have hARat := RatInterval.point_contains
                (1134371 / 500000 : Rat)
              have hA :
                  (RatInterval.point (1134371 / 500000)).Contains
                    taoCaseTwoLeftEndpoint := by
                simpa only [taoCaseTwoLeftEndpoint, Rat.cast_div,
                  Rat.cast_ofNat] using! hARat
              have hFaContains := evalTaoLogPrimitiveInterval_contains
                (RatInterval.sub_contains hA hM) hFa
              have hWeightRat := RatInterval.point_contains
                (7233 / 10000 : Rat)
              have hWeight :
                  (RatInterval.point (7233 / 10000)).Contains
                    taoCaseTwoA := by
                simpa only [taoCaseTwoA, Rat.cast_div,
                  Rat.cast_ofNat] using! hWeightRat
              have hValue := RatInterval.sub_contains
                (RatInterval.neg_contains hlogContains)
                (RatInterval.mul_contains hWeight hFaContains)
              have hzero : taoLogPrimitive (taoUpperEdge - taoUpperEdge) = 0 := by
                rw [sub_self, taoLogPrimitive_zero]
              convert! hValue using 1
              unfold taoCaseTwoPotential
              rw [hzero]
              ring
def evalTaoCaseThreePotentialInterval
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let logT ← RatInterval.logDyadic? precision T
  let FM ← evalTaoLogPrimitiveInterval precision (RatInterval.sub M T)
  let Fa ← evalTaoLogPrimitiveInterval precision
    (RatInterval.sub (RatInterval.point (163 / 100)) T)
  let Fb ← evalTaoLogPrimitiveInterval precision
    (RatInterval.sub (RatInterval.point (1919 / 1000)) T)
  let absM ← RatInterval.abs? (RatInterval.sub M T)
  let logM ← RatInterval.logDyadic? precision absM
  pure (RatInterval.sub
    (RatInterval.add
      (RatInterval.add (RatInterval.neg logT)
        (RatInterval.mul (RatInterval.point (192829 / 1000000))
          (RatInterval.sub FM Fa)))
      (RatInterval.mul (RatInterval.point (28 / 125))
        (RatInterval.sub FM Fb)))
    (RatInterval.mul (RatInterval.point (31 / 200)) logM))
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
set_option maxRecDepth 100000 in
def taoCaseTwoTangentPointRat : Rat := 618079 / 250000
set_option maxRecDepth 100000 in
theorem taoCaseTwoTangentPoint_eq :
    (taoCaseTwoTangentPointRat : ℝ) = (2472316 / 1000000 : ℝ) := by
  norm_num [taoCaseTwoTangentPointRat]
set_option maxRecDepth 100000 in
theorem taoCaseTwo_floor_certificate :
    ∃ R, evalTaoCaseTwoPotentialInterval 50
        (RatInterval.point (7987 / 10000)) = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseTwo_leftEndpoint_certificate :
    ∃ R, evalTaoCaseTwoPotentialAtLeftEndpoint 50 = some R ∧
      R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseTwo_upperEdge_certificate :
    ∃ R, evalTaoCaseTwoPotentialAtUpperEdge 50 = some R ∧
      R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseTwo_tangent_derivative_certificate :
    ∃ R, evalTaoCaseTwoDerivativeInterval 50
        (RatInterval.point taoCaseTwoTangentPointRat) = some R ∧
      R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseTwo_left_tangent_certificate :
    ∃ R, evalTaoCaseTwoLeftTangentInterval 50
        taoCaseTwoTangentPointRat = some R ∧ R.hi < 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_floor_neg :
    taoCaseTwoPotential taoCaseTwoFloor < 0 := by
  have hPoint := RatInterval.point_contains (7987 / 10000 : Rat)
  have hContains :
      (RatInterval.point (7987 / 10000)).Contains taoCaseTwoFloor := by
    simpa only [taoCaseTwoFloor, Rat.cast_div, Rat.cast_ofNat] using! hPoint
  exact taoCaseTwoPotential_neg_of_interval_certificate
    hContains taoCaseTwo_floor_certificate
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_leftEndpoint_neg :
    taoCaseTwoPotential taoCaseTwoLeftEndpoint < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_leftEndpoint_certificate
  have hContains := evalTaoCaseTwoPotentialAtLeftEndpoint_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_upperEdge_neg :
    taoCaseTwoPotential taoUpperEdge < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_upperEdge_certificate
  have hContains := evalTaoCaseTwoPotentialAtUpperEdge_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotentialDerivative_tangentPoint_neg :
    taoCaseTwoPotentialDerivative (taoCaseTwoTangentPointRat : ℝ) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_tangent_derivative_certificate
  have hContains := evalTaoCaseTwoDerivativeInterval_contains
    (RatInterval.point_contains taoCaseTwoTangentPointRat) hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_leftTangent_neg :
    taoCaseTwoPotential (taoCaseTwoTangentPointRat : ℝ) +
        taoCaseTwoPotentialDerivative (taoCaseTwoTangentPointRat : ℝ) *
          (taoCaseTwoLeftEndpoint - (taoCaseTwoTangentPointRat : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_left_tangent_certificate
  have hContains := evalTaoCaseTwoLeftTangentInterval_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal
set_option maxRecDepth 100000 in
theorem ConcaveOn.le_tangent_of_hasDerivAt
    {S : Set ℝ} {f : ℝ → ℝ} {q x d : ℝ}
    (hconc : ConcaveOn ℝ S f) (hq : q ∈ S) (hx : x ∈ S)
    (hderiv : HasDerivAt f d q) :
    f x ≤ f q + d * (x - q) := by
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hs := hconc.deriv_le_slope hx hq hxq hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hqsub : 0 < q - x := sub_pos.mpr hxq
    have hne : q - x ≠ 0 := hqsub.ne'
    have hslope : (q - x) * slope f x q = f q - f x := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hqsub.le
    rw [hslope] at hmul
    nlinarith
  · simp
  · have hs := hconc.slope_le_deriv hq hx hqx hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hxsub : 0 < x - q := sub_pos.mpr hqx
    have hne : x - q ≠ 0 := hxsub.ne'
    have hslope : (x - q) * slope f q x = f x - f q := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hxsub.le
    rw [hslope] at hmul
    nlinarith
set_option maxRecDepth 100000 in
theorem tao_case_two_tangentPoint_mem_middle :
    (taoCaseTwoTangentPointRat : ℝ) ∈
      Ioo taoCaseTwoLeftEndpoint taoUpperEdge := by
  constructor
  · norm_num [taoCaseTwoTangentPointRat, taoCaseTwoLeftEndpoint]
  · rw [taoCaseTwoTangentPoint_eq]
    unfold taoUpperEdge
    nlinarith [seven_fifths_lt_sqrt_two]
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_neg_on_middle :
    ∀ t ∈ Icc taoCaseTwoLeftEndpoint taoUpperEdge,
      taoCaseTwoPotential t < 0 := by
  intro t ht
  let q : ℝ := taoCaseTwoTangentPointRat
  have hq : q ∈ Icc taoCaseTwoLeftEndpoint taoUpperEdge :=
    ⟨tao_case_two_tangentPoint_mem_middle.1.le,
      tao_case_two_tangentPoint_mem_middle.2.le⟩
  have hqPos : 0 < q := by
    exact (show 0 < taoCaseTwoLeftEndpoint by
      norm_num [taoCaseTwoLeftEndpoint]).trans
        tao_case_two_tangentPoint_mem_middle.1
  have hMne : taoUpperEdge - q ≠ 0 :=
    (sub_pos.mpr tao_case_two_tangentPoint_mem_middle.2).ne'
  have hane : taoCaseTwoLeftEndpoint - q ≠ 0 :=
    (sub_neg.mpr tao_case_two_tangentPoint_mem_middle.1).ne
  have hderiv : HasDerivAt taoCaseTwoPotential
      (taoCaseTwoPotentialDerivative q) q :=
    hasDerivAt_taoCaseTwoPotential hqPos.ne' hMne hane
  have htangent := ConcaveOn.le_tangent_of_hasDerivAt
    taoCaseTwoPotential_concaveOn_middle hq ht hderiv
  have hDneg : taoCaseTwoPotentialDerivative q < 0 := by
    simpa only [q] using! taoCaseTwoPotentialDerivative_tangentPoint_neg
  have hleftTangent :
      taoCaseTwoPotential q + taoCaseTwoPotentialDerivative q *
          (taoCaseTwoLeftEndpoint - q) < 0 := by
    simpa only [q] using! taoCaseTwoPotential_leftTangent_neg
  by_cases htq : t ≤ q
  · have hdelta : taoCaseTwoLeftEndpoint - q ≤ t - q := by
      linarith [ht.1]
    have hmul := mul_le_mul_of_nonpos_left hdelta hDneg.le
    exact htangent.trans_lt (by linarith)
  · have hqt : q < t := lt_of_not_ge htq
    have hmul : taoCaseTwoPotentialDerivative q * (t - q) < 0 :=
      mul_neg_of_neg_of_pos hDneg (sub_pos.mpr hqt)
    have hqNeg : taoCaseTwoPotential q < 0 := by
      have hleftDelta : taoCaseTwoLeftEndpoint - q < 0 :=
        sub_neg.mpr tao_case_two_tangentPoint_mem_middle.1
      have hleftProduct :
          0 < taoCaseTwoPotentialDerivative q *
            (taoCaseTwoLeftEndpoint - q) :=
        mul_pos_of_neg_of_neg hDneg hleftDelta
      linarith
    exact htangent.trans_lt (by linarith)
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_neg_on_compact :
    ∀ t ∈ Icc taoCaseTwoFloor (taoUpperEdge + 1),
      taoCaseTwoPotential t < 0 := by
  intro t ht
  by_cases hta : t ≤ taoCaseTwoLeftEndpoint
  · have hle := taoCaseTwoPotential_convexOn_left.le_max_of_mem_Icc
      ⟨le_rfl, tao_case_two_floor_lt_leftEndpoint.le⟩
      ⟨tao_case_two_floor_lt_leftEndpoint.le, le_rfl⟩
      ⟨ht.1, hta⟩
    exact hle.trans_lt (max_lt taoCaseTwoPotential_floor_neg
      taoCaseTwoPotential_leftEndpoint_neg)
  · have hat : taoCaseTwoLeftEndpoint < t := lt_of_not_ge hta
    by_cases htM : t ≤ taoUpperEdge
    · exact taoCaseTwoPotential_neg_on_middle t ⟨hat.le, htM⟩
    · have hMt : taoUpperEdge < t := lt_of_not_ge htM
      have hle := taoCaseTwoPotential_convexOn_right.le_max_of_mem_Icc
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        ⟨hMt.le, ht.2⟩
      have hrightNeg : taoCaseTwoPotential (taoUpperEdge + 1) < 0 :=
        taoCaseTwoPotential_neg_of_upperEdge_add_one_le le_rfl
      exact hle.trans_lt (max_lt taoCaseTwoPotential_upperEdge_neg hrightNeg)
set_option maxRecDepth 100000 in
theorem taoCaseTwoPotential_neg_of_floor_le :
    ∀ t, taoCaseTwoFloor ≤ t → taoCaseTwoPotential t < 0 :=
  tao_case_two_of_compact_certificate taoCaseTwoPotential_neg_on_compact
set_option maxRecDepth 100000 in
theorem tao_case_two_trial_potential_neg
    {t0 : ℝ} (ht0 : taoCaseTwoCenterFloor ≤ t0) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      taoPointIntervalTrialPotential taoCaseTwoA
        taoCaseTwoLeftEndpoint taoUpperEdge t < 0 :=
  tao_case_two_reduction taoCaseTwoPotential_neg_of_floor_le ht0
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
theorem taoCaseTwoTrialMeasure_potential_neg
    {t0 : ℝ} (ht0 : taoCaseTwoCenterFloor ≤ t0) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      taoTrialMeasurePotential taoCaseTwoTrialMeasure t < 0 := by
  intro t ht
  have hfloor := tao_case_two_center_interval_mem_floor ht0 ht
  have htPos : 0 < t := by
    unfold taoCaseTwoFloor at hfloor
    norm_num at hfloor ⊢
    linarith
  rw [taoCaseTwoTrialMeasure_potential htPos]
  exact taoCaseTwoPotential_neg_of_floor_le t hfloor
theorem ae_taoCaseTwoTrialMeasure_source_support
    {t0 : ℝ} (ht0Upper : t0 ≤ taoUpperEdge) :
    ∀ᵐ s ∂taoCaseTwoTrialMeasure,
      s = 0 ∨ s ∈ Ioc (t0 - 1) taoUpperEdge := by
  filter_upwards [ae_taoCaseTwoTrialMeasure_mem] with s hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, hs.2⟩
    have hgap : taoUpperEdge < taoCaseTwoLeftEndpoint + 1 := by
      linarith [tao_case_two_upperEdge_sub_leftEndpoint_lt_one]
    linarith [hs.1, ht0Upper, hgap]
theorem ae_taoCaseTwoTrialMeasure_good_zero_or_source
    {E : Set ℝ} {t0 : ℝ} (hzero : 0 ∈ E)
    (ht0Lower : taoCaseTwoCenterFloor ≤ t0)
    (ht0Upper : t0 ≤ taoUpperEdge) :
    ∀ᵐ s ∂taoCaseTwoTrialMeasure,
      (s < t0 - 1 ∧ s ∈ E) ∨
        s ∈ Ioc (t0 - 1) taoUpperEdge := by
  filter_upwards [ae_taoCaseTwoTrialMeasure_source_support
    ht0Upper] with s hs
  rcases hs with rfl | hs
  · left
    constructor
    · unfold taoCaseTwoCenterFloor at ht0Lower
      norm_num at ht0Lower ⊢
      linarith
    · exact hzero
  · exact Or.inr hs
theorem taoCaseTwoTrialMeasure_singleton_of_mem_source
    {t0 s : ℝ} (ht0 : taoCaseTwoCenterFloor ≤ t0)
    (hs : s ∈ Ico (t0 - 1) taoUpperEdge) :
    taoCaseTwoTrialMeasure {s} = 0 := by
  apply taoCaseTwoTrialMeasure_singleton
  have hleftPos : 0 < t0 - 1 := by
    unfold taoCaseTwoCenterFloor at ht0
    norm_num at ht0 ⊢
    linarith
  exact ne_of_gt (hleftPos.trans_le hs.1)
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
theorem false_of_taoCaseTwo_normalizedCenter
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hfarLeft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f)
    (hcaseTwo : taoCaseTwoCenterFloor ≤ taoNormalizedCenter f hf) :
    False := by
  let t0 := taoNormalizedCenter f hf
  obtain ⟨Q, hQleft, hQupper, hQF, _⟩ :=
    exists_closedTarget_quantileData_of_le hf hfarLeft hvolume
  have hQleftCenter : Q.left = t0 - 1 := by
    simpa [t0, taoNormalizedSourceLeft] using! hQleft
  have hQF' : Q.F =
      volumeCumulative (taoNormalizedRightTarget f hf) Q.left := by
    rw [hQleft]
    exact hQF
  have ht0Upper : t0 ≤ taoUpperEdge := by
    have hleftMem := (closedUnitSublevelLeft_isLeast hf).1
    have hleftLower :=
      (closedUnitSublevelSet_subset_Icc hf hleftMem).1
    have ht0Two : t0 ≤ 2 := by
      dsimp [t0, taoNormalizedCenter]
      linarith
    have htwoUpper : (2 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [one_lt_sqrt_two]
    exact ht0Two.trans htwoUpper.le
  have hleftPositive : 0 < t0 - 1 := by
    simpa [t0, taoNormalizedSourceLeft] using!
      taoNormalizedSourceLeft_pos hf hfarLeft
  have hzeroQleft : 0 < Q.left := by
    rw [hQleftCenter]
    exact hleftPositive
  have hcenteredZero :
      Q.centeredRearrangement t0 0 =
        closedUnitSublevelLeft f hf := by
    rw [QuantileData.centeredRearrangement,
      Q.rearrangement_of_lt_left hzeroQleft]
    dsimp [t0, taoNormalizedCenter]
    ring
  have hsupport : ∀ᵐ s ∂taoCaseTwoTrialMeasure,
      (s < Q.left ∧
          Q.centeredRearrangement t0 s ∈ closedUnitSublevelSet f) ∨
        s ∈ Ioc Q.left Q.upper := by
    filter_upwards [ae_taoCaseTwoTrialMeasure_source_support
      ht0Upper] with s hs
    rcases hs with rfl | hsInterval
    · left
      refine ⟨hzeroQleft, ?_⟩
      rw [hcenteredZero]
      exact (closedUnitSublevelLeft_isLeast hf).1
    · right
      rw [hQleftCenter, hQupper]
      exact hsInterval
  have hbasicSupport : ∀ᵐ s ∂taoCaseTwoTrialMeasure,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact Or.inl hsFixed.1
    · exact Or.inr ⟨hsInterval.1.le, hsInterval.2⟩
  have hsingleton : ∀ s ∈ Icc (t0 - 1) (t0 + 1),
      taoCaseTwoTrialMeasure {s} = 0 := by
    intro s hs
    apply taoCaseTwoTrialMeasure_singleton
    exact ne_of_gt (hleftPositive.trans_le hs.1)
  have htargetMem : ∀ᵐ s ∂taoCaseTwoTrialMeasure,
      Q.centeredRearrangement t0 s ∈ closedUnitSublevelSet f := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact hsFixed.2
    · have hnormalized :=
        Q.rearrangement_mem_of_volumeCumulative_of_isClosed
          (taoNormalizedRightTarget f hf) hQF'
          (isClosed_taoNormalizedRightTarget hf) hsInterval
      have htarget := hnormalized.1
      change Q.rearrangement s + closedUnitSublevelLeft f hf ∈
        closedUnitSublevelSet f at htarget
      change Q.rearrangement s - t0 ∈ closedUnitSublevelSet f
      simpa [t0, taoNormalizedCenter, sub_eq_add_neg] using! htarget
  have hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |Q.extendedInverseCoordinate (t + t0) - s|)
        taoCaseTwoTrialMeasure := by
    intro t _
    exact integrable_log_t_sub_taoCaseTwoTrialMeasure
      (Q.extendedInverseCoordinate (t + t0))
  have htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |t - Q.centeredRearrangement t0 s|)
        taoCaseTwoTrialMeasure := by
    intro t ht
    have htLeft : Q.left ≤ t + t0 := by
      rw [hQleftCenter]
      linarith [ht.1]
    have hs0Mem :=
      Q.extendedInverseCoordinate_mem_centeredRootInterval
        t0 hQleftCenter ht
    exact Q.integrable_log_sub_centeredRearrangement
      taoCaseTwoTrialMeasure f hf t0 ht htLeft hbasicSupport
      (hsingleton _ hs0Mem) (hsource t ht) htargetMem
  apply Q.false_of_normalizedCenteredQuantile_pushforward
    f hf taoCaseTwoTrialMeasure hQleft hQF'
  · simpa [t0] using! hsupport
  · simpa [t0] using! hsingleton
  · simpa [t0] using! hsource
  · simpa [t0] using! htarget
  · simpa [t0] using!
      (taoCaseTwoTrialMeasure_potential_neg hcaseTwo)
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def taoCaseThreePotentialSecondDerivative (t : ℝ) : ℝ :=
  1 / t ^ 2 +
    taoCaseThreeA *
      (-1 / (taoUpperEdge - t) +
        1 / (taoCaseThreeLeftA - t)) +
    taoCaseThreeB *
      (-1 / (taoUpperEdge - t) +
        1 / (taoCaseThreeLeftB - t)) +
    taoCaseThreeC / (taoUpperEdge - t) ^ 2
theorem hasDerivAt_taoCaseThreePotentialDerivative {t : ℝ}
    (ht : t ≠ 0) (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseThreeLeftA - t ≠ 0)
    (hb : taoCaseThreeLeftB - t ≠ 0) :
    HasDerivAt taoCaseThreePotentialDerivative
      (taoCaseThreePotentialSecondDerivative t) t := by
  have hrecip : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / t ^ 2) t := by
    convert! (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht using 1
    simp only [id_eq]
    field_simp [ht]
    ring
  have hA := ((hasDerivAt_log_abs_const_sub hM).sub
    (hasDerivAt_log_abs_const_sub ha)).const_mul taoCaseThreeA
  have hB := ((hasDerivAt_log_abs_const_sub hM).sub
    (hasDerivAt_log_abs_const_sub hb)).const_mul taoCaseThreeB
  have hC : HasDerivAt
      (fun x : ℝ ↦ taoCaseThreeC / (taoUpperEdge - x))
      (taoCaseThreeC / (taoUpperEdge - t) ^ 2) t := by
    have hden : HasDerivAt (fun x : ℝ ↦ taoUpperEdge - x) (-1) t := by
      convert! (hasDerivAt_const t taoUpperEdge).sub (hasDerivAt_id t) using 1
      ring
    convert! (hasDerivAt_const t taoCaseThreeC).div hden hM using 1
    field_simp [hM]
    ring
  convert! (((hrecip.add hA).add hB).add hC) using 1
  unfold taoCaseThreePotentialSecondDerivative
  ring
theorem hasDerivAt_deriv_taoCaseThreePotential {t : ℝ}
    (ht : t ≠ 0) (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseThreeLeftA - t ≠ 0)
    (hb : taoCaseThreeLeftB - t ≠ 0) :
    HasDerivAt (deriv taoCaseThreePotential)
      (taoCaseThreePotentialSecondDerivative t) t := by
  have htM : t ≠ taoUpperEdge := (sub_ne_zero.mp hM).symm
  have hta : t ≠ taoCaseThreeLeftA := (sub_ne_zero.mp ha).symm
  have htb : t ≠ taoCaseThreeLeftB := (sub_ne_zero.mp hb).symm
  have heq : Filter.EventuallyEq (nhds t)
      (deriv taoCaseThreePotential) taoCaseThreePotentialDerivative := by
    filter_upwards [eventually_ne_nhds ht, eventually_ne_nhds htM,
      eventually_ne_nhds hta, eventually_ne_nhds htb] with y hy0 hyM hya hyb
    exact (hasDerivAt_taoCaseThreePotential hy0
      (sub_ne_zero.mpr hyM.symm) (sub_ne_zero.mpr hya.symm)
      (sub_ne_zero.mpr hyb.symm)).deriv
  exact (hasDerivAt_taoCaseThreePotentialDerivative ht hM ha hb).congr_of_eventuallyEq
    heq
theorem deriv2_taoCaseThreePotential {t : ℝ}
    (ht : t ≠ 0) (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseThreeLeftA - t ≠ 0)
    (hb : taoCaseThreeLeftB - t ≠ 0) :
    deriv^[2] taoCaseThreePotential t =
      taoCaseThreePotentialSecondDerivative t := by
  rw [show deriv^[2] taoCaseThreePotential t =
      deriv (deriv taoCaseThreePotential) t by rfl]
  exact (hasDerivAt_deriv_taoCaseThreePotential ht hM ha hb).deriv
theorem tao_case_three_inputFloor_pos :
    0 < taoCaseThreeInputFloor := by
  norm_num [taoCaseThreeInputFloor]
theorem tao_case_three_inputFloor_lt_leftA :
    taoCaseThreeInputFloor < taoCaseThreeLeftA := by
  norm_num [taoCaseThreeInputFloor, taoCaseThreeLeftA]
theorem tao_case_three_leftA_lt_leftB :
    taoCaseThreeLeftA < taoCaseThreeLeftB := by
  norm_num [taoCaseThreeLeftA, taoCaseThreeLeftB]
theorem tao_case_three_leftA_lt_upperEdge :
    taoCaseThreeLeftA < taoUpperEdge := by
  unfold taoCaseThreeLeftA taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem tao_case_three_leftB_lt_upperEdge :
    taoCaseThreeLeftB < taoUpperEdge := by
  unfold taoCaseThreeLeftB taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem tao_case_three_leftB_lt_transitionLow :
    taoCaseThreeLeftB < (253 / 100 : ℝ) := by
  norm_num [taoCaseThreeLeftB]
theorem tao_case_three_transitionHigh_lt_inputCeiling :
    (51 / 20 : ℝ) < taoCaseThreeInputCeiling := by
  norm_num [taoCaseThreeInputCeiling]
theorem taoCaseThreePotentialSecondDerivative_pos_of_left
    {t : ℝ} (ht : t ∈ Ioo taoCaseThreeInputFloor taoCaseThreeLeftA) :
    0 < taoCaseThreePotentialSecondDerivative t := by
  have htPos : 0 < t := tao_case_three_inputFloor_pos.trans ht.1
  have haPos : 0 < taoCaseThreeLeftA - t := sub_pos.mpr ht.2
  have hbPos : 0 < taoCaseThreeLeftB - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)
  have hAinv : 0 < -1 / (taoUpperEdge - t) +
      1 / (taoCaseThreeLeftA - t) := by
    have hden : taoCaseThreeLeftA - t < taoUpperEdge - t := by
      linarith [tao_case_three_leftA_lt_upperEdge]
    have := one_div_lt_one_div_of_lt haPos hden
    rw [neg_div]
    linarith
  have hBinv : 0 < -1 / (taoUpperEdge - t) +
      1 / (taoCaseThreeLeftB - t) := by
    have hden : taoCaseThreeLeftB - t < taoUpperEdge - t := by
      linarith [tao_case_three_leftB_lt_upperEdge]
    have := one_div_lt_one_div_of_lt hbPos hden
    rw [neg_div]
    linarith
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hA : 0 < taoCaseThreeA *
      (-1 / (taoUpperEdge - t) +
        1 / (taoCaseThreeLeftA - t)) :=
    mul_pos (by norm_num [taoCaseThreeA]) hAinv
  have hB : 0 < taoCaseThreeB *
      (-1 / (taoUpperEdge - t) +
        1 / (taoCaseThreeLeftB - t)) :=
    mul_pos (by norm_num [taoCaseThreeB]) hBinv
  have hC : 0 < taoCaseThreeC / (taoUpperEdge - t) ^ 2 :=
    div_pos (by norm_num [taoCaseThreeC]) (sq_pos_of_pos hMPos)
  unfold taoCaseThreePotentialSecondDerivative
  linarith
theorem taoCaseThreePotential_convexOn_left :
    ConvexOn ℝ (Icc taoCaseThreeInputFloor taoCaseThreeLeftA)
      taoCaseThreePotential := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦
      ⟨ht.1, ht.2.trans (by
        norm_num [taoCaseThreeLeftA, taoCaseThreeInputCeiling])⟩
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseThreePotential
      (tao_case_three_inputFloor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)).ne'
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseThreePotential
      (tao_case_three_inputFloor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)).ne'
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseThreePotential
      (tao_case_three_inputFloor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)).ne']
    exact (taoCaseThreePotentialSecondDerivative_pos_of_left ht).le
theorem taoCaseThreePotentialDerivative_pos_of_middle
    {t : ℝ} (ht : t ∈ Ioo taoCaseThreeLeftA taoCaseThreeLeftB) :
    0 < taoCaseThreePotentialDerivative t := by
  have haPos : 0 < taoCaseThreeLeftA := by
    norm_num [taoCaseThreeLeftA]
  have htPos : 0 < t := haPos.trans ht.1
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_leftB_lt_upperEdge)
  have htaPos : 0 < t - taoCaseThreeLeftA := sub_pos.mpr ht.1
  have hbtPos : 0 < taoCaseThreeLeftB - t := sub_pos.mpr ht.2
  have hthreshold :
      4 * taoCaseThreeLeftB - 3 * taoCaseThreeLeftA < taoUpperEdge := by
    unfold taoCaseThreeLeftA taoCaseThreeLeftB taoUpperEdge
    nlinarith [seven_fifths_lt_sqrt_two]
  have hratioA : (3 : ℝ) <
      (taoUpperEdge - t) / (t - taoCaseThreeLeftA) := by
    rw [lt_div_iff₀ htaPos]
    nlinarith [ht.2, hthreshold]
  have hratioB : (4 : ℝ) <
      (taoUpperEdge - t) / (taoCaseThreeLeftB - t) := by
    rw [lt_div_iff₀ hbtPos]
    nlinarith [ht.1, hthreshold]
  have hlogThree : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    have hbound := logLowerRat_le_log
      (n := 3) (r := (4 : Rat)) (by norm_num)
    have hrat : (4 / 3 : ℝ) <
        ((logLowerRat 3 4 : Rat) : ℝ) := by
      norm_num [logLowerRat, logAtanhParameterRat, atanhLowerRat]
    exact hrat.trans_le hbound
  have hlogA : (1 : ℝ) <
      Real.log |taoUpperEdge - t| -
        Real.log |taoCaseThreeLeftA - t| := by
    rw [abs_of_pos hMPos,
      abs_of_neg (sub_neg.mpr ht.1)]
    rw [show -(taoCaseThreeLeftA - t) =
      t - taoCaseThreeLeftA by ring]
    rw [← Real.log_div hMPos.ne' htaPos.ne']
    exact hlogThree.trans
      (Real.log_lt_log (by norm_num) hratioA)
  have hlogB : (4 / 3 : ℝ) <
      Real.log |taoUpperEdge - t| -
        Real.log |taoCaseThreeLeftB - t| := by
    rw [abs_of_pos hMPos, abs_of_pos hbtPos]
    rw [← Real.log_div hMPos.ne' hbtPos.ne']
    exact hlogFour.trans
      (Real.log_lt_log (by norm_num) hratioB)
  have hrecip :
      -1 / taoCaseThreeLeftA < -1 / t := by
    have hinv := one_div_lt_one_div_of_lt haPos ht.1
    simpa only [neg_div] using! neg_lt_neg hinv
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by
    norm_num
  have hMUpper : taoUpperEdge < (283 / 100 : ℝ) := by
    unfold taoUpperEdge
    have hsqrtNonneg := Real.sqrt_nonneg 2
    nlinarith
  have hC : (1 / 8 : ℝ) <
      taoCaseThreeC / (taoUpperEdge - t) := by
    rw [lt_div_iff₀ hMPos]
    have htLower : (163 / 100 : ℝ) < t := by
      simpa only [taoCaseThreeLeftA] using! ht.1
    norm_num only [taoCaseThreeC]
    nlinarith [htLower, hMUpper]
  have hApos : 0 < taoCaseThreeA := by
    norm_num [taoCaseThreeA]
  have hBpos : 0 < taoCaseThreeB := by
    norm_num [taoCaseThreeB]
  have hscaledA := mul_lt_mul_of_pos_left hlogA hApos
  have hscaledB := mul_lt_mul_of_pos_left hlogB hBpos
  have hbase : 0 <
      -1 / taoCaseThreeLeftA + taoCaseThreeA * 1 +
        taoCaseThreeB * (4 / 3) + (1 / 8 : ℝ) := by
    norm_num [taoCaseThreeLeftA, taoCaseThreeA, taoCaseThreeB]
  unfold taoCaseThreePotentialDerivative
  nlinarith
theorem taoCaseThreePotential_strictMonoOn_middle :
    StrictMonoOn taoCaseThreePotential
      (Icc taoCaseThreeLeftA taoCaseThreeLeftB) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦ by
      constructor
      · exact (by
          norm_num [taoCaseThreeInputFloor, taoCaseThreeLeftA] at ht ⊢
          linarith [ht.1])
      · exact (by
          norm_num [taoCaseThreeInputCeiling, taoCaseThreeLeftB] at ht ⊢
          linarith [ht.2])
  · rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_taoCaseThreePotential
      (by
        have : 0 < taoCaseThreeLeftA := by
          norm_num [taoCaseThreeLeftA]
        exact (this.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans tao_case_three_leftB_lt_upperEdge)).ne'
      (sub_neg.mpr ht.1).ne
      (sub_pos.mpr ht.2).ne').deriv]
    exact taoCaseThreePotentialDerivative_pos_of_middle ht
private theorem taoCaseThreePotentialSecondDerivative_eq_right
    {t : ℝ} :
    taoCaseThreePotentialSecondDerivative t =
      1 / t ^ 2 -
        (taoCaseThreeA + taoCaseThreeB) / (taoUpperEdge - t) -
        taoCaseThreeA / (t - taoCaseThreeLeftA) -
        taoCaseThreeB / (t - taoCaseThreeLeftB) +
        taoCaseThreeC / (taoUpperEdge - t) ^ 2 := by
  rw [taoCaseThreePotentialSecondDerivative,
    show taoCaseThreeLeftA - t =
      -(t - taoCaseThreeLeftA) by ring,
    show taoCaseThreeLeftB - t =
      -(t - taoCaseThreeLeftB) by ring,
    one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div]
  ring
theorem taoCaseThreePotentialSecondDerivative_neg_of_right_low
    {t : ℝ} (htLower : taoCaseThreeLeftB < t)
    (htUpper : t ≤ (11 / 5 : ℝ)) :
    taoCaseThreePotentialSecondDerivative t < 0 := by
  have htPos : 0 < t := by
    have : 0 < taoCaseThreeLeftB := by
      norm_num [taoCaseThreeLeftB]
    exact this.trans htLower
  have htaPos : 0 < t - taoCaseThreeLeftA :=
    sub_pos.mpr (tao_case_three_leftA_lt_leftB.trans htLower)
  have htbPos : 0 < t - taoCaseThreeLeftB := sub_pos.mpr htLower
  have hMPos : 0 < taoUpperEdge - t := by
    have hM : (14 / 5 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [seven_fifths_lt_sqrt_two]
    linarith
  rw [taoCaseThreePotentialSecondDerivative_eq_right]
  have htBound : (19 / 10 : ℝ) < t := by
    norm_num [taoCaseThreeLeftB] at htLower ⊢
    linarith
  have htSq : (10 / 3 : ℝ) < t ^ 2 := by
    nlinarith
  have hfirst : 1 / t ^ 2 < (3 / 10 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10 / 3) htSq
    norm_num at h ⊢
    exact h
  have hu : (3 / 5 : ℝ) < taoUpperEdge - t := by
    have hM : (14 / 5 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [seven_fifths_lt_sqrt_two]
    linarith
  have huSq : (9 / 25 : ℝ) < (taoUpperEdge - t) ^ 2 := by
    nlinarith
  have hC : taoCaseThreeC / (taoUpperEdge - t) ^ 2 <
      (13 / 30 : ℝ) := by
    rw [div_lt_iff₀ (sq_pos_of_pos hMPos)]
    unfold taoCaseThreeC
    nlinarith
  have htaUpper : t - taoCaseThreeLeftA ≤ (57 / 100 : ℝ) := by
    unfold taoCaseThreeLeftA
    linarith
  have htbUpper : t - taoCaseThreeLeftB ≤ (281 / 1000 : ℝ) := by
    unfold taoCaseThreeLeftB
    linarith
  have hA : -taoCaseThreeA / (t - taoCaseThreeLeftA) ≤
      -taoCaseThreeA / (57 / 100 : ℝ) := by
    have hinv := one_div_le_one_div_of_le htaPos htaUpper
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ taoCaseThreeA by norm_num [taoCaseThreeA])
    convert! neg_le_neg hmul using 1 <;> ring
  have hB : -taoCaseThreeB / (t - taoCaseThreeLeftB) ≤
      -taoCaseThreeB / (281 / 1000 : ℝ) := by
    have hinv := one_div_le_one_div_of_le htbPos htbUpper
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ taoCaseThreeB by norm_num [taoCaseThreeB])
    convert! neg_le_neg hmul using 1 <;> ring
  have hshared :
      -(taoCaseThreeA + taoCaseThreeB) / (taoUpperEdge - t) < 0 := by
    exact div_neg_of_neg_of_pos (by
      norm_num [taoCaseThreeA, taoCaseThreeB]) hMPos
  have hbase :
      (3 / 10 : ℝ) + 13 / 30 -
        taoCaseThreeA / (57 / 100) -
        taoCaseThreeB / (281 / 1000) < 0 := by
    norm_num [taoCaseThreeA, taoCaseThreeB]
  ring_nf at hfirst hC hA hB hshared hbase ⊢
  linarith
theorem taoCaseThreePotentialSecondDerivative_neg_of_right_high
    {t : ℝ} (htLower : (11 / 5 : ℝ) ≤ t)
    (htUpper : t < (253 / 100 : ℝ)) :
    taoCaseThreePotentialSecondDerivative t < 0 := by
  have htPos : 0 < t := by linarith
  have htaPos : 0 < t - taoCaseThreeLeftA := by
    norm_num [taoCaseThreeLeftA] at htLower ⊢
    linarith
  have htbPos : 0 < t - taoCaseThreeLeftB := by
    norm_num [taoCaseThreeLeftB] at htLower ⊢
    linarith
  have hMPos : 0 < taoUpperEdge - t := by
    have hM : (14 / 5 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [seven_fifths_lt_sqrt_two]
    linarith
  rw [taoCaseThreePotentialSecondDerivative_eq_right]
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtLower : (707 / 500 : ℝ) < Real.sqrt 2 := by
    nlinarith
  have hu : (149 / 500 : ℝ) < taoUpperEdge - t := by
    unfold taoUpperEdge
    linarith
  have huSq : (149 / 500 : ℝ) ^ 2 <
      (taoUpperEdge - t) ^ 2 := by
    nlinarith
  let K : ℝ := taoCaseThreeA + taoCaseThreeB
  have hKpos : 0 < K := by
    dsimp only [K]
    norm_num [taoCaseThreeA, taoCaseThreeB]
  have hquadBase : taoCaseThreeC <
      (7 / 20 : ℝ) * (149 / 500) ^ 2 +
        K * (149 / 500) := by
    dsimp only [K]
    norm_num [taoCaseThreeA, taoCaseThreeB, taoCaseThreeC]
  have hquad : taoCaseThreeC <
      (7 / 20 : ℝ) * (taoUpperEdge - t) ^ 2 +
        K * (taoUpperEdge - t) := by
    have hscaledSq := mul_lt_mul_of_pos_left huSq
      (by norm_num : (0 : ℝ) < 7 / 20)
    have hscaled := mul_lt_mul_of_pos_left hu hKpos
    linarith
  have hcombined :
      taoCaseThreeC / (taoUpperEdge - t) ^ 2 -
          K / (taoUpperEdge - t) < (7 / 20 : ℝ) := by
    rw [show taoCaseThreeC / (taoUpperEdge - t) ^ 2 -
        K / (taoUpperEdge - t) =
      (taoCaseThreeC - K * (taoUpperEdge - t)) /
        (taoUpperEdge - t) ^ 2 by
          field_simp [hMPos.ne']]
    rw [div_lt_iff₀ (sq_pos_of_pos hMPos)]
    linarith
  have htSq : (121 / 25 : ℝ) ≤ t ^ 2 := by
    nlinarith
  have hfirst : 1 / t ^ 2 ≤ (25 / 121 : ℝ) := by
    have h := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 121 / 25) htSq
    norm_num at h ⊢
    exact h
  have htaUpper : t - taoCaseThreeLeftA < (9 / 10 : ℝ) := by
    unfold taoCaseThreeLeftA
    linarith
  have htbUpper : t - taoCaseThreeLeftB < (611 / 1000 : ℝ) := by
    unfold taoCaseThreeLeftB
    linarith
  have hA : -taoCaseThreeA / (t - taoCaseThreeLeftA) <
      -taoCaseThreeA / (9 / 10 : ℝ) := by
    have hinv := one_div_lt_one_div_of_lt htaPos htaUpper
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < taoCaseThreeA by norm_num [taoCaseThreeA])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hB : -taoCaseThreeB / (t - taoCaseThreeLeftB) <
      -taoCaseThreeB / (611 / 1000 : ℝ) := by
    have hinv := one_div_lt_one_div_of_lt htbPos htbUpper
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < taoCaseThreeB by norm_num [taoCaseThreeB])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hbase : (25 / 121 : ℝ) + 7 / 20 -
      taoCaseThreeA / (9 / 10) -
      taoCaseThreeB / (611 / 1000) < 0 := by
    norm_num [taoCaseThreeA, taoCaseThreeB]
  dsimp only [K] at hcombined
  ring_nf at hcombined hfirst hA hB hbase ⊢
  linarith
theorem taoCaseThreePotentialSecondDerivative_neg_of_right
    {t : ℝ} (ht : t ∈ Ioo taoCaseThreeLeftB (253 / 100 : ℝ)) :
    taoCaseThreePotentialSecondDerivative t < 0 := by
  by_cases hsplit : t ≤ (11 / 5 : ℝ)
  · exact taoCaseThreePotentialSecondDerivative_neg_of_right_low
      ht.1 hsplit
  · exact taoCaseThreePotentialSecondDerivative_neg_of_right_high
      (le_of_not_ge hsplit) ht.2
theorem taoCaseThreePotential_concaveOn_right :
    ConcaveOn ℝ (Icc taoCaseThreeLeftB (253 / 100 : ℝ))
      taoCaseThreePotential := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦ by
      constructor
      · have hfloor : taoCaseThreeInputFloor < taoCaseThreeLeftB := by
          norm_num [taoCaseThreeInputFloor, taoCaseThreeLeftB]
        exact hfloor.le.trans ht.1
      · have hceiling : (253 / 100 : ℝ) < taoCaseThreeInputCeiling := by
          norm_num [taoCaseThreeInputCeiling]
        exact ht.2.trans hceiling.le
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [seven_fifths_lt_sqrt_two]
    exact (hasDerivAt_taoCaseThreePotential
      (by
        have h : 0 < taoCaseThreeLeftB := by
          norm_num [taoCaseThreeLeftB]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (tao_case_three_leftA_lt_leftB.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [seven_fifths_lt_sqrt_two]
    exact (hasDerivAt_deriv_taoCaseThreePotential
      (by
        have h : 0 < taoCaseThreeLeftB := by
          norm_num [taoCaseThreeLeftB]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (tao_case_three_leftA_lt_leftB.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [seven_fifths_lt_sqrt_two]
    rw [deriv2_taoCaseThreePotential
      (by
        have h : 0 < taoCaseThreeLeftB := by
          norm_num [taoCaseThreeLeftB]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (tao_case_three_leftA_lt_leftB.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne]
    exact (taoCaseThreePotentialSecondDerivative_neg_of_right ht).le
theorem taoCaseThreePotentialSecondDerivative_pos_of_upper
    {t : ℝ} (ht : t ∈ Ioo (51 / 20 : ℝ)
      taoCaseThreeInputCeiling) :
    0 < taoCaseThreePotentialSecondDerivative t := by
  have htPos : 0 < t :=
    (by norm_num : (0 : ℝ) < 51 / 20).trans ht.1
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_inputCeiling_lt_upperEdge)
  have htaPos : 0 < t - taoCaseThreeLeftA := by
    norm_num [taoCaseThreeLeftA] at ht ⊢
    linarith [ht.1]
  have htbPos : 0 < t - taoCaseThreeLeftB := by
    norm_num [taoCaseThreeLeftB] at ht ⊢
    linarith [ht.1]
  rw [taoCaseThreePotentialSecondDerivative_eq_right]
  let K : ℝ := taoCaseThreeA + taoCaseThreeB
  let U : ℝ := 6961 / 25000
  have hKpos : 0 < K := by
    dsimp only [K]
    norm_num [taoCaseThreeA, taoCaseThreeB]
  have hUpos : 0 < U := by
    dsimp only [U]
    norm_num
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtUpper : Real.sqrt 2 < (70711 / 50000 : ℝ) := by
    nlinarith
  have huUpper : taoUpperEdge - t < U := by
    dsimp only [U]
    unfold taoUpperEdge
    linarith [ht.1, hsqrtUpper]
  have huSq : (taoUpperEdge - t) ^ 2 < U ^ 2 := by
    nlinarith
  have hnumU : 0 < taoCaseThreeC - K * U := by
    dsimp only [K, U]
    norm_num [taoCaseThreeA, taoCaseThreeB, taoCaseThreeC]
  have hnum : taoCaseThreeC - K * U <
      taoCaseThreeC - K * (taoUpperEdge - t) := by
    nlinarith
  have hinvSq : 1 / U ^ 2 < 1 / (taoUpperEdge - t) ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hMPos) huSq
  have hcombined :
      taoCaseThreeC / U ^ 2 - K / U <
        taoCaseThreeC / (taoUpperEdge - t) ^ 2 -
          K / (taoUpperEdge - t) := by
    rw [show taoCaseThreeC / U ^ 2 - K / U =
        (taoCaseThreeC - K * U) / U ^ 2 by
          field_simp [hUpos.ne']
      , show taoCaseThreeC / (taoUpperEdge - t) ^ 2 -
          K / (taoUpperEdge - t) =
        (taoCaseThreeC - K * (taoUpperEdge - t)) /
          (taoUpperEdge - t) ^ 2 by
          field_simp [hMPos.ne']]
    have hfirstStep :
        (taoCaseThreeC - K * U) / U ^ 2 <
          (taoCaseThreeC - K * U) /
            (taoUpperEdge - t) ^ 2 := by
      simpa only [div_eq_mul_inv, one_mul] using!
        mul_lt_mul_of_pos_left hinvSq hnumU
    have hsecondStep :
        (taoCaseThreeC - K * U) /
            (taoUpperEdge - t) ^ 2 <
          (taoCaseThreeC - K * (taoUpperEdge - t)) /
            (taoUpperEdge - t) ^ 2 := by
      exact div_lt_div_of_pos_right hnum
        (sq_pos_of_pos hMPos)
    exact hfirstStep.trans hsecondStep
  have htSq : t ^ 2 < 8 := by
    have hMPos' : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    have htM : t < taoUpperEdge :=
      ht.2.trans tao_case_three_inputCeiling_lt_upperEdge
    have hMsq : taoUpperEdge ^ 2 = 8 := by
      unfold taoUpperEdge
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  have hfirst : (1 / 8 : ℝ) < 1 / t ^ 2 := by
    have h := one_div_lt_one_div_of_lt (sq_pos_of_pos htPos) htSq
    norm_num at h ⊢
    exact h
  have htaLower : (51 / 20 : ℝ) - taoCaseThreeLeftA <
      t - taoCaseThreeLeftA := by linarith [ht.1]
  have htbLower : (51 / 20 : ℝ) - taoCaseThreeLeftB <
      t - taoCaseThreeLeftB := by linarith [ht.1]
  have hA : -taoCaseThreeA /
        ((51 / 20 : ℝ) - taoCaseThreeLeftA) <
      -taoCaseThreeA / (t - taoCaseThreeLeftA) := by
    have hinv := one_div_lt_one_div_of_lt (by
      norm_num [taoCaseThreeLeftA]) htaLower
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < taoCaseThreeA by norm_num [taoCaseThreeA])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hB : -taoCaseThreeB /
        ((51 / 20 : ℝ) - taoCaseThreeLeftB) <
      -taoCaseThreeB / (t - taoCaseThreeLeftB) := by
    have hinv := one_div_lt_one_div_of_lt (by
      norm_num [taoCaseThreeLeftB]) htbLower
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < taoCaseThreeB by norm_num [taoCaseThreeB])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hbase : 0 < (1 / 8 : ℝ) -
      taoCaseThreeA / ((51 / 20 : ℝ) - taoCaseThreeLeftA) -
      taoCaseThreeB / ((51 / 20 : ℝ) - taoCaseThreeLeftB) +
      (taoCaseThreeC / U ^ 2 - K / U) := by
    dsimp only [K, U]
    norm_num [taoCaseThreeA, taoCaseThreeB, taoCaseThreeC,
      taoCaseThreeLeftA, taoCaseThreeLeftB]
  dsimp only [K] at hcombined ⊢
  ring_nf at hcombined hfirst hA hB hbase ⊢
  linarith
theorem taoCaseThreePotential_convexOn_upper :
    ConvexOn ℝ (Icc (51 / 20 : ℝ) taoCaseThreeInputCeiling)
      taoCaseThreePotential := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦
      ⟨(by
        have h : taoCaseThreeInputFloor ≤ (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeInputFloor]
        exact h.trans ht.1), ht.2⟩
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseThreePotential
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        tao_case_three_inputCeiling_lt_upperEdge)).ne'
      (sub_neg.mpr (by
        have h : taoCaseThreeLeftA < (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeLeftA]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : taoCaseThreeLeftB < (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeLeftB]
        exact h.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseThreePotential
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        tao_case_three_inputCeiling_lt_upperEdge)).ne'
      (sub_neg.mpr (by
        have h : taoCaseThreeLeftA < (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeLeftA]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : taoCaseThreeLeftB < (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeLeftB]
        exact h.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseThreePotential
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        tao_case_three_inputCeiling_lt_upperEdge)).ne'
      (sub_neg.mpr (by
        have h : taoCaseThreeLeftA < (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeLeftA]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : taoCaseThreeLeftB < (51 / 20 : ℝ) := by
          norm_num [taoCaseThreeLeftB]
        exact h.trans ht.1)).ne]
    exact (taoCaseThreePotentialSecondDerivative_pos_of_upper ht).le
end
end Erdos1038
end
