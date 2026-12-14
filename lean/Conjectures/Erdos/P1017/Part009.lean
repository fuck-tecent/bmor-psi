import Conjectures.Erdos.P1017.Part008
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.ProbabilityMassFunction.Constructions

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- ZeroClassTuran
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def cliquePresence {n : ℕ} (c : CliquePair n → CappedColor) : ℝ :=
  ∏ e, CappedColor.adjacency (c e)
theorem continuous_cliquePresence (n : ℕ) :
    Continuous (cliquePresence : (CliquePair n → CappedColor) → ℝ) := by
  unfold cliquePresence
  unfold CappedColor.adjacency
  fun_prop
theorem cliquePresence_nonneg {n : ℕ} (c : CliquePair n → CappedColor) :
    0 ≤ cliquePresence c := by
  exact Finset.prod_nonneg (fun e _ => (CappedColor.adjacency_mem (c e)).1)
theorem ae_sampled_zero_subcliques (W : Model Ω μ) (k n : ℕ)
    (hzero : (∫ c, cliquePresence c
      ∂(sampledColorLaw W (k + 1) : Measure (CliquePair (k + 1) → CappedColor))) = 0) :
    ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      ∀ e : Fin (k + 1) ↪o Fin n,
        cliquePresence (fun p => c (pairEmbedding e p)) = 0 := by
  have hbase : ∀ᵐ c ∂(sampledColorLaw W (k + 1) :
      Measure (CliquePair (k + 1) → CappedColor)), cliquePresence c = 0 := by
    exact (integral_eq_zero_iff_of_nonneg cliquePresence_nonneg
      ((continuous_cliquePresence (k + 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hzero
  apply ae_all_iff.mpr
  intro e
  have hrestr : Continuous (fun c : CliquePair n → CappedColor =>
      fun p : CliquePair (k + 1) => c (pairEmbedding e p)) :=
    continuous_pi (fun p => continuous_apply (pairEmbedding e p))
  have hmeas : MeasurableSet {c : CliquePair n → CappedColor |
      cliquePresence (fun p => c (pairEmbedding e p)) = 0} :=
    measurableSet_eq_fun ((continuous_cliquePresence (k + 1)).comp hrestr).measurable
      measurable_const
  apply Measure.ae_comp_of_ae_ae hmeas
  have hlatent := Measure.ae_ae_of_ae_comp
    (κ := cliqueKernel W (k + 1)) (μ := Measure.pi (fun _ : Fin (k + 1) => μ)) hbase
  have hsel := (FiniteArity.measurePreserving_subtuple μ e.toEmbedding).quasiMeasurePreserving.ae
    hlatent
  filter_upwards [hsel] with x hx
  exact (measurePreserving_cliqueRestriction W x e).quasiMeasurePreserving.ae hx
theorem ae_sampled_cliqueFree (W : Model Ω μ) (k n : ℕ)
    (hzero : (∫ c, cliquePresence c
      ∂(sampledColorLaw W (k + 1) : Measure (CliquePair (k + 1) → CappedColor))) = 0) :
    ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      (configurationGraph c).CliqueFree (k + 1) := by
  classical
  filter_upwards [ae_sampled_zero_subcliques W k n hzero] with c hc
  intro S hS
  let e : Fin (k + 1) ↪o Fin n := S.orderEmbOfFin hS.2
  have hpair (p : CliquePair (k + 1)) :
      CappedColor.adjacency (c (pairEmbedding e p)) = 1 := by
    have h := hS.1 (S.orderEmbOfFin_mem hS.2 p.val.1)
      (S.orderEmbOfFin_mem hS.2 p.val.2) (e.strictMono p.property).ne
    change CappedColor.adjacency (pairColor c (e p.val.1) (e p.val.2)) = 1 at h
    rwa [pairColor_lt _ _ _ (e.strictMono p.property)] at h
  have hone : cliquePresence (fun p => c (pairEmbedding e p)) = 1 := by
    simp [cliquePresence, hpair]
  exact one_ne_zero (hone.symm.trans (hc e))
theorem sampleDensity_le_turan {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (c : CliquePair n → CappedColor)
    (hfree : (configurationGraph c).CliqueFree (k + 1)) :
    sampleDensity c ≤ (1 - 1 / (k : ℝ)) / 2 := by
  classical
  have he : (configurationGraph c).edgeSet.ncard =
      (configurationGraph c).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hcount : (configurationGraph c).edgeSet.ncard ≤
      SimpleGraph.turanNumber n k := by
    rw [he]
    simpa using hfree.card_edgeFinset_le
  have hnat : 2 * k * (configurationGraph c).edgeSet.ncard ≤
      (k - 1) * n ^ 2 :=
    (Nat.mul_le_mul_left (2 * k) hcount).trans SimpleGraph.mul_turanNumber_le
  have hreal : (2 : ℝ) * k * (configurationGraph c).edgeSet.ncard ≤
      ((k : ℝ) - 1) * (n : ℝ) ^ 2 := by
    have hcast : ((2 * k * (configurationGraph c).edgeSet.ncard : ℕ) : ℝ) ≤
        (((k - 1) * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub hk,
      Nat.cast_succ, Nat.cast_zero, zero_add] using hcast
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sampleDensity, configuration_adjacency_sum]
  rw [div_le_iff₀ (sq_pos_of_pos hnreal)]
  have hden : (1 - 1 / (k : ℝ)) / 2 * (n : ℝ) ^ 2 =
      ((k : ℝ) - 1) * (n : ℝ) ^ 2 / (2 * k) := by
    field_simp
  rw [hden]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).2
  nlinarith [hreal]
theorem sampled_density_le_turan (W : Model Ω μ) (k n : ℕ)
    (hk : 0 < k) (hn : 0 < n)
    (hzero : (∫ c, cliquePresence c
      ∂(sampledColorLaw W (k + 1) : Measure (CliquePair (k + 1) → CappedColor))) = 0) :
    (1 - 1 / (n : ℝ)) * density W ≤ (1 - 1 / (k : ℝ)) / 2 := by
  let A : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleDensity, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  have hA : Integrable A (sampledColorLaw W n : Measure _) :=
    Integrable.of_bound A.continuous.aestronglyMeasurable ‖A‖
      (Filter.Eventually.of_forall fun c => A.norm_coe_le_norm c)
  have hsample : ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      A c ≤ (1 - 1 / (k : ℝ)) / 2 := by
    filter_upwards [ae_sampled_cliqueFree W k n hzero] with c hc
    exact sampleDensity_le_turan hn hk c hc
  have h := integral_mono_ae hA (integrable_const _) hsample
  change (∫ c, sampleDensity c ∂(sampledColorLaw W n :
    Measure (CliquePair n → CappedColor))) ≤ _ at h
  rw [integral_sampleDensity W n hn] at h
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
theorem density_le_turan_of_zero_clique (W : Model Ω μ) (k : ℕ) (hk : 0 < k)
    (hzero : (∫ c, cliquePresence c
      ∂(sampledColorLaw W (k + 1) : Measure (CliquePair (k + 1) → CappedColor))) = 0) :
    2 * density W ≤ 1 - 1 / (k : ℝ) := by
  have hlim : Filter.Tendsto (fun n : ℕ =>
      (1 - 1 / ((n + 1 : ℕ) : ℝ)) * density W) Filter.atTop
      (nhds (density W)) := by
    have hzero' : Filter.Tendsto (fun n : ℕ =>
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hone : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    simpa only [sub_zero, one_mul] using (hone.sub hzero').mul_const (density W)
  have hbound : density W ≤ (1 - 1 / (k : ℝ)) / 2 :=
    le_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
      sampled_density_le_turan W k (n + 1) hk (Nat.succ_pos n) hzero)
  linarith
end Erdos1017.CappedModel
end
end
-- ZeroClassRestriction
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem conditioned_probability (s : Set Ω) (hpos : 0 < μ s) :
    IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
  cond_isProbabilityMeasure hpos.ne'
def conditionOn (W : Model Ω μ) (s : Set Ω) (hpos : 0 < μ s) :
    Model Ω (ProbabilityTheory.cond μ s) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    cond_isProbabilityMeasure hpos.ne'
  exact W.changeMeasure cond_absolutelyContinuous
@[simp] theorem conditionOn_kernel (W : Model Ω μ) (s : Set Ω) (hpos : 0 < μ s)
    (p : Ω × Ω) : (conditionOn W s hpos).kernel p = W.kernel p := rfl
@[simp] theorem conditionOn_moment (W : Model Ω μ) (s : Set Ω) (hpos : 0 < μ s)
    (f : CappedColor → ℝ) (p : Ω × Ω) :
    (conditionOn W s hpos).moment f p = W.moment f p := rfl
theorem feasible_conditionOn (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (s : Set Ω) (hpos : 0 < μ s) : Feasible r (conditionOn W s hpos) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    cond_isProbabilityMeasure hpos.ne'
  exact feasible_changeMeasure W cond_absolutelyContinuous hW
theorem fullFeasible_conditionOn (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (s : Set Ω) (hpos : 0 < μ s) : ∀ r, Feasible r (conditionOn W s hpos) :=
  fun r => feasible_conditionOn W (hW r) s hpos
omit [IsProbabilityMeasure μ] in
theorem ae_mem_conditioned (s : Set Ω) (hs : MeasurableSet s) :
    ∀ᵐ x ∂ProbabilityTheory.cond μ s, x ∈ s := by
  have hac : ProbabilityTheory.cond μ s ≪ μ.restrict s :=
    Measure.smul_absolutelyContinuous
  exact hac.ae_le (ae_restrict_mem hs)
omit [IsProbabilityMeasure μ] in
theorem ae_feature_eq_conditioned {H : Type*} [MeasurableSpace H]
    [MeasurableSingletonClass H] (F : Ω → H) (hF : Measurable F) (v : H) :
    ∀ᵐ x ∂ProbabilityTheory.cond μ {x | F x = v}, F x = v :=
  ae_mem_conditioned {x | F x = v} (hF (measurableSet_singleton v))
theorem ae_zero_conditioned_featureFiber {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (F : Ω → H) (hF : Measurable F) (v : H)
    (hpos : 0 < μ {x | F x = v}) (K : Ω → Ω → ℝ) (R : ℝ) (hv : ‖v‖ = R)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      K p.1 p.2 = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2) :
    ∀ᵐ p ∂(ProbabilityTheory.cond μ {x | F x = v}).prod
      (ProbabilityTheory.cond μ {x | F x = v}), K p.1 p.2 = 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ {x | F x = v}) :=
    conditioned_probability _ hpos
  have hclass := ae_feature_eq_conditioned (μ := μ) F hF v
  have hac : ProbabilityTheory.cond μ {x | F x = v} ≪ μ :=
    cond_absolutelyContinuous
  have hz := (hac.prod hac).ae_le hzero
  filter_upwards [hz, Measure.quasiMeasurePreserving_fst.ae hclass,
    Measure.quasiMeasurePreserving_snd.ae hclass] with p hp hx hy
  apply hp.mpr
  exact ⟨by simpa only [hx] using hv, hx.trans hy.symm⟩
theorem integral_conditioned_prod (s : Set Ω) (f : Ω × Ω → ℝ) :
    (∫ p, f p ∂(ProbabilityTheory.cond μ s).prod (ProbabilityTheory.cond μ s)) =
      (∫ p in s ×ˢ s, f p ∂μ.prod μ) / (μ.real s) ^ 2 := by
  rw [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, smul_eq_mul, Measure.real]
  ring
theorem density_conditionOn (W : Model Ω μ) (s : Set Ω) (hpos : 0 < μ s) :
    density (conditionOn W s hpos) =
      (∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ) /
        (2 * (μ.real s) ^ 2) := by
  unfold density
  rw [show (conditionOn W s hpos).moment CappedColor.adjacency =
    W.moment CappedColor.adjacency from rfl, integral_conditioned_prod]
  ring
theorem objective_conditionOn (W : Model Ω μ) (s : Set Ω) (hpos : 0 < μ s) :
    objective (conditionOn W s hpos) =
      (∫ p in s ×ˢ s, W.moment CappedColor.charge p ∂μ.prod μ) /
        (2 * (μ.real s) ^ 2) := by
  unfold objective
  rw [show (conditionOn W s hpos).moment CappedColor.charge =
    W.moment CappedColor.charge from rfl, integral_conditioned_prod]
  ring
end Erdos1017.CappedModel
end
end
-- ZeroClassInternalTuran
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def restrictedCliquePresence (W : Model Ω μ) (s : Set Ω) (m : ℕ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin m => s),
    ∫ c, cliquePresence c ∂cliqueLaw W x ∂Measure.pi (fun _ : Fin m => μ)
theorem integral_conditionOn_cliquePresence_eq_zero (W : Model Ω μ)
    (s : Set Ω) (hpos : 0 < μ s)
    [IsProbabilityMeasure (ProbabilityTheory.cond μ s)] (m : ℕ)
    (hzero : restrictedCliquePresence W s m = 0) :
    (∫ c, cliquePresence c ∂(sampledColorLaw (conditionOn W s hpos) m :
      Measure (CliquePair m → CappedColor))) = 0 := by
  let F : C(CliquePair m → CappedColor, ℝ) :=
    ⟨cliquePresence, continuous_cliquePresence m⟩
  let inner : (Fin m → Ω) → ℝ := fun x => ∫ c, F c ∂cliqueLaw W x
  have hsm : StronglyMeasurable inner := by
    change StronglyMeasurable (fun x => ∫ c, F c ∂cliqueKernel W m x)
    exact F.continuous.stronglyMeasurable.integral_kernel
  have hbound : ∀ x, ‖inner x‖ ≤ ‖F‖ := by
    intro x
    have h := norm_integral_le_of_norm_le_const
      (μ := cliqueLaw W x) (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
    simpa using h
  have hint : Integrable inner (Measure.pi (fun _ : Fin m => μ.restrict s)) :=
    Integrable.of_bound hsm.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall hbound)
  have hnonneg : ∀ x, 0 ≤ inner x :=
    fun x => integral_nonneg (fun c => cliquePresence_nonneg c)
  have hraw : (∫ x, inner x ∂Measure.pi (fun _ : Fin m => μ.restrict s)) = 0 := by
    rw [← Measure.restrict_pi_pi]
    exact hzero
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin m => μ.restrict s), inner x = 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hraw
  have hac : ProbabilityTheory.cond μ s ≪ μ.restrict s :=
    Measure.smul_absolutelyContinuous
  have hcond := (DecoratedKernel.pi_absolutelyContinuous hac m).ae_le hae
  have hcondint : (∫ x, inner x
      ∂Measure.pi (fun _ : Fin m => ProbabilityTheory.cond μ s)) = 0 :=
    integral_eq_zero_of_ae hcond
  change (∫ c, F c ∂(sampledColorLaw (conditionOn W s hpos) m :
    Measure (CliquePair m → CappedColor))) = 0
  rw [integral_sampledColorLaw]
  change (∫ x, inner x
    ∂Measure.pi (fun _ : Fin m => ProbabilityTheory.cond μ s)) = 0
  exact hcondint
theorem internal_density_le_turan_of_zero_restricted_clique (W : Model Ω μ)
    (s : Set Ω) (hpos : 0 < μ s) (k : ℕ) (hk : 0 < k)
    (hzero : restrictedCliquePresence W s (k + 1) = 0) :
    (∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ) /
      (μ.real s) ^ 2 ≤ 1 - 1 / (k : ℝ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    cond_isProbabilityMeasure hpos.ne'
  have htest := integral_conditionOn_cliquePresence_eq_zero W s hpos (k + 1) hzero
  have ht := density_le_turan_of_zero_clique (conditionOn W s hpos) k hk htest
  calc
    _ = 2 * density (conditionOn W s hpos) := by
      rw [density_conditionOn]
      ring
    _ ≤ _ := ht
end Erdos1017.CappedModel
end
end
-- MultipartiteDensityRealization
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteDensityRealization
def partMassPath {k : ℕ} (i₀ : Fin k) (t : ℝ) (i : Fin k) : ℝ :=
  (if i = i₀ then 1 - t else 0) + t / k
theorem partMassPath_sum {k : ℕ} (hk : 0 < k) (i₀ : Fin k) (t : ℝ) :
    ∑ i, partMassPath i₀ t i = 1 := by
  have hkreal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [partMassPath, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring
theorem partMassPath_nonneg {k : ℕ} (hk : 0 < k) (i₀ : Fin k)
    {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin k) : 0 ≤ partMassPath i₀ t i := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hi : i = i₀
  · simp only [partMassPath, hi, ↓reduceIte]
    exact add_nonneg (sub_nonneg.mpr ht.2) (div_nonneg ht.1 hkreal.le)
  · simp only [partMassPath, hi, ↓reduceIte, zero_add]
    exact div_nonneg ht.1 hkreal.le
theorem partMassPath_pos {k : ℕ} (hk : 0 < k) (i₀ : Fin k)
    {t : ℝ} (ht : t ∈ Icc 0 1) (ht0 : 0 < t) (i : Fin k) :
    0 < partMassPath i₀ t i := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hi : i = i₀
  · simp only [partMassPath, hi, ↓reduceIte]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (div_pos ht0 hkreal)
  · simp only [partMassPath, hi, ↓reduceIte, zero_add]
    exact div_pos ht0 hkreal
theorem partMassPath_square_zero {k : ℕ} (i₀ : Fin k) :
    (∑ i, partMassPath i₀ 0 i ^ 2) = 1 := by
  simp [partMassPath]
theorem partMassPath_square_one {k : ℕ} (hk : 0 < k) (i₀ : Fin k) :
    (∑ i, partMassPath i₀ 1 i ^ 2) = 1 / (k : ℝ) := by
  have hkreal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [partMassPath, sub_self, ite_self, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem partMassPath_square_continuous {k : ℕ} (i₀ : Fin k) :
    Continuous (fun t : ℝ => ∑ i, partMassPath i₀ t i ^ 2) := by
  have hi (i : Fin k) : Continuous (fun t : ℝ => partMassPath i₀ t i) := by
    by_cases h : i = i₀
    · simp [partMassPath, h]
      fun_prop
    · simp [partMassPath, h]
      fun_prop
  exact continuous_finsetSum _ (fun i _ => (hi i).pow 2)
theorem exists_part_masses (k : ℕ) (hk : 0 < k) (q : ℝ)
    (hq0 : 0 ≤ q) (hqk : q ≤ 1 - 1 / (k : ℝ)) :
    ∃ a : Fin k → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∑ i, (a i) ^ 2) = 1 - q ∧ (0 < q → ∀ i, 0 < a i) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let f : ℝ → ℝ := fun t => ∑ i, partMassPath i₀ t i ^ 2
  have hf : Continuous f := partMassPath_square_continuous i₀
  have htarget : 1 - q ∈ Icc (f 1) (f 0) := by
    rw [show f 1 = 1 / (k : ℝ) from partMassPath_square_one hk i₀,
      show f 0 = 1 from partMassPath_square_zero i₀]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn htarget
  refine ⟨partMassPath i₀ t, partMassPath_nonneg hk i₀ ht,
    partMassPath_sum hk i₀ t, hft, ?_⟩
  intro hq i
  have ht0 : 0 < t := by
    by_contra hn
    have htz : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    dsimp [f] at hft
    rw [htz, partMassPath_square_zero] at hft
    linarith
  exact partMassPath_pos hk i₀ ht ht0 i
def labelLaw {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = 1) : Measure (Fin k) :=
  (PMF.ofFintype (fun i => ENNReal.ofReal (a i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), hsum]
    norm_num)).toMeasure
instance labelLaw_probability {k : ℕ} (a : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    IsProbabilityMeasure (labelLaw a ha hsum) := by
  unfold labelLaw
  infer_instance
theorem labelLaw_singleton {k : ℕ} (a : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (i : Fin k) :
    labelLaw a ha hsum {i} = ENNReal.ofReal (a i) := by
  simp [labelLaw]
theorem labelTuple_singleton {k j : ℕ} (a : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (b : Fin j → Fin k) :
    Measure.pi (fun _ : Fin j => labelLaw a ha hsum) {b} =
      ∏ i, ENNReal.ofReal (a (b i)) := by
  rw [Measure.pi_singleton]
  simp only [labelLaw_singleton]
theorem labelTuple_singleton_pos {k j : ℕ} (a : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (b : Fin j → Fin k)
    (hb : ∀ i, 0 < a (b i)) :
    0 < Measure.pi (fun _ : Fin j => labelLaw a ha hsum) {b} := by
  rw [labelTuple_singleton]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (ENNReal.ofReal_pos.mpr (hb i)).ne'
end Erdos1017.MultipartiteDensityRealization
namespace Erdos1017.CappedModel
theorem exists_part_masses_of_restricted_clique_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Model Ω μ) (s : Set Ω) (hpos : 0 < μ s)
    (k : ℕ) (hk : 0 < k)
    (hzero : restrictedCliquePresence W s (k + 1) = 0) :
    ∃ a : Fin k → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∑ i, (a i) ^ 2) = 1 - 2 * density (conditionOn W s hpos) ∧
      (0 < density (conditionOn W s hpos) → ∀ i, 0 < a i) := by
  let q := 2 * density (conditionOn W s hpos)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    rw [density_conditionOn]
    apply mul_nonneg (by norm_num)
    apply div_nonneg
    · apply integral_nonneg
      intro p
      exact (W.moment_mem_Icc CappedColor.continuous_adjacency.stronglyMeasurable
        CappedColor.adjacency_mem p).1
    · positivity
  have hqk : q ≤ 1 - 1 / (k : ℝ) := by
    have h := internal_density_le_turan_of_zero_restricted_clique W s hpos k hk hzero
    have heq : q = (∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ) /
        (μ.real s) ^ 2 := by
      dsimp [q]
      rw [density_conditionOn]
      ring
    rw [heq]
    exact h
  obtain ⟨a, ha, hsum, hsquare, hposparts⟩ :=
    MultipartiteDensityRealization.exists_part_masses k hk q hq0 hqk
  exact ⟨a, ha, hsum, hsquare, fun hd => hposparts (by dsimp [q]; linarith)⟩
end Erdos1017.CappedModel
end
end
-- AtomlessClassLabels
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem measureReal_class_label_of_conditional_map {k : ℕ}
    (s : Set Ω) (hs : MeasurableSet s) (ρ : Measure (Fin k))
    (L : Ω → Fin k) (hL : MeasurePreserving L (ProbabilityTheory.cond μ s) ρ) (i : Fin k) :
    μ.real (s ∩ L ⁻¹' {i}) = μ.real s * ρ.real {i} := by
  have hpre := hL.measure_preimage (measurableSet_singleton i).nullMeasurableSet
  have hmass := ProbabilityTheory.cond_mul_eq_inter hs (L ⁻¹' {i}) μ
  rw [hpre] at hmass
  have hreal := congrArg ENNReal.toReal hmass
  change (ρ {i} * μ s).toReal = μ.real (s ∩ L ⁻¹' {i}) at hreal
  rw [ENNReal.toReal_mul] at hreal
  exact hreal.symm.trans (mul_comm _ _)
variable [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem exists_atomless_class_labels {k : ℕ}
    (s : Set Ω) (hs : MeasurableSet s) (hpos : 0 < μ s) (hk : 0 < k)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ] :
    ∃ L : Ω → Fin k, MeasurePreserving L (ProbabilityTheory.cond μ s) ρ ∧
      ∀ i : Fin k, μ.real (s ∩ L ⁻¹' {i}) = μ.real s * ρ.real {i} := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) := cond_isProbabilityMeasure hpos.ne'
  have hac : ProbabilityTheory.cond μ s ≪ μ := cond_absolutelyContinuous
  have : NullSingletonClass (ProbabilityTheory.cond μ s) :=
    ⟨fun x => hac (measure_singleton x)⟩
  obtain ⟨h, hh⟩ := exists_measurePreserving (μ := ProbabilityTheory.cond μ s)
    (ν := (volume : Measure unitInterval))
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨T, hT, hmap⟩ := Measure.exists_measurable_map_eq ρ
  have hT : MeasurePreserving T (volume : Measure unitInterval) ρ := ⟨hT, hmap⟩
  have hL := hT.comp hh
  exact ⟨T ∘ h, hL, fun i => measureReal_class_label_of_conditional_map s hs ρ _ hL i⟩
theorem exists_atomless_class_labels_of_masses {k : ℕ}
    (s : Set Ω) (hs : MeasurableSet s) (hpos : 0 < μ s) (hk : 0 < k)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    ∃ L : Ω → Fin k,
      MeasurePreserving L (ProbabilityTheory.cond μ s)
        (MultipartiteDensityRealization.labelLaw a ha hsum) ∧
      ∀ i : Fin k, μ.real (s ∩ L ⁻¹' {i}) = μ.real s * a i := by
  obtain ⟨L, hL, hmass⟩ := exists_atomless_class_labels s hs hpos hk
    (MultipartiteDensityRealization.labelLaw a ha hsum)
  refine ⟨L, hL, fun i => ?_⟩
  simpa only [Measure.real, MultipartiteDensityRealization.labelLaw_singleton,
    ENNReal.toReal_ofReal (ha i)] using hmass i
end Erdos1017.CappedModel
end
end
-- ZeroClassPatternSupport
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem integral_colorViolation_of_deterministic_charge
    (ρ : ι → Measure CappedColor) [∀ i, IsProbabilityMeasure (ρ i)]
    (z : ι → ℝ)
    (hdet : ∀ i, ∀ᵐ c ∂ρ i,
      CappedColor.charge c = z i * CappedColor.adjacency c) :
    (∫ c, colorViolation c ∂Measure.pi ρ) =
      max ((∑ i, z i) - 1) 0 *
        ∏ i, ∫ c, CappedColor.adjacency c ∂ρ i := by
  have hae : ∀ᵐ c ∂Measure.pi ρ,
      ∀ i, CappedColor.charge (c i) = z i * CappedColor.adjacency (c i) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval ρ i).quasiMeasurePreserving.ae (hdet i)
  calc
    (∫ c, colorViolation c ∂Measure.pi ρ) =
        ∫ c, max ((∑ i, z i) - 1) 0 *
          ∏ i, CappedColor.adjacency (c i) ∂Measure.pi ρ := by
      exact integral_congr_ae (hae.mono fun c hc =>
        (deterministic_color_expressions c z hc).2)
    _ = _ := by rw [integral_const_mul, integral_fintype_prod_eq_prod]
theorem ae_zero_right_of_positive_factor {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ξ : Measure X) (η : Measure Y) [SFinite ξ] [SFinite η]
    (f : X → ℝ) (g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hpos : 0 < ∫ x, f x ∂ξ)
    (hzero : ∀ᵐ p ∂ξ.prod η, f p.1 * g p.2 = 0) :
    ∀ᵐ y ∂η, g y = 0 := by
  have hmeas : MeasurableSet {p : X × Y | f p.1 * g p.2 = 0} :=
    measurableSet_eq_fun ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
      measurable_const
  have hsection := (Measure.ae_ae_comm hmeas).mp (Measure.ae_ae_of_ae_prod hzero)
  filter_upwards [hsection] with y hy
  by_contra hgy
  have hfzero : ∀ᵐ x ∂ξ, f x = 0 :=
    hy.mono (fun x hx => (mul_eq_zero.mp hx).resolve_right hgy)
  have hint : (∫ x, f x ∂ξ) = 0 := integral_eq_zero_of_ae hfzero
  linarith
end Erdos1017.CappedModel
end
end
-- ZeroClassCliqueOrders
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem restrictedCliquePresence_nonneg (W : Model Ω μ) (s : Set Ω) (n : ℕ) :
    0 ≤ restrictedCliquePresence W s n := by
  exact integral_nonneg (fun _ => integral_nonneg cliquePresence_nonneg)
theorem restrictedCliquePresence_eq_zero_iff (W : Model Ω μ)
    (s : Set Ω) (hpos : 0 < μ s)
    [IsProbabilityMeasure (ProbabilityTheory.cond μ s)] (n : ℕ) :
    restrictedCliquePresence W s n = 0 ↔
      (∫ c, cliquePresence c ∂(sampledColorLaw (conditionOn W s hpos) n :
        Measure (CliquePair n → CappedColor))) = 0 := by
  refine ⟨integral_conditionOn_cliquePresence_eq_zero W s hpos n, ?_⟩
  intro hzero
  let F : C(CliquePair n → CappedColor, ℝ) :=
    ⟨cliquePresence, continuous_cliquePresence n⟩
  let inner : (Fin n → Ω) → ℝ := fun x => ∫ c, F c ∂cliqueLaw W x
  have hsm : StronglyMeasurable inner := by
    change StronglyMeasurable (fun x => ∫ c, F c ∂cliqueKernel W n x)
    exact F.continuous.stronglyMeasurable.integral_kernel
  have hbound : ∀ x, ‖inner x‖ ≤ ‖F‖ := by
    intro x
    have h := norm_integral_le_of_norm_le_const
      (μ := cliqueLaw W x) (Filter.Eventually.of_forall fun c => F.norm_coe_le_norm c)
    simpa using h
  have hint : Integrable inner
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.cond μ s)) :=
    Integrable.of_bound hsm.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall hbound)
  have hnonneg : ∀ x, 0 ≤ inner x :=
    fun _ => integral_nonneg cliquePresence_nonneg
  have hnorm : (∫ x, inner x
      ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.cond μ s)) = 0 := by
    change (∫ c, F c ∂(sampledColorLaw (conditionOn W s hpos) n :
      Measure (CliquePair n → CappedColor))) = 0 at hzero
    rw [integral_sampledColorLaw] at hzero
    exact hzero
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hnorm
  have hac : μ.restrict s ≪ ProbabilityTheory.cond μ s := by
    rw [ProbabilityTheory.cond]
    exact Measure.absolutelyContinuous_smul (by simp [measure_ne_top])
  have hraw := (DecoratedKernel.pi_absolutelyContinuous hac n).ae_le hae
  unfold restrictedCliquePresence
  rw [Measure.restrict_pi_pi]
  exact integral_eq_zero_of_ae hraw
theorem integral_cliquePresence_eq_zero_of_lower (W : Model Ω μ)
    (j n : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hzero : (∫ c, cliquePresence c ∂(sampledColorLaw W j :
      Measure (CliquePair j → CappedColor))) = 0) :
    (∫ c, cliquePresence c ∂(sampledColorLaw W n :
      Measure (CliquePair n → CappedColor))) = 0 := by
  classical
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hae := ae_sampled_zero_subcliques W i n hzero
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with c hc
  let e : Fin (i + 1) ↪o Fin n := Fin.castLEOrderEmb hjn
  have hsub := hc e
  unfold cliquePresence at hsub ⊢
  obtain ⟨p, _, hp⟩ := Finset.prod_eq_zero_iff.mp hsub
  exact Finset.prod_eq_zero (Finset.mem_univ (pairEmbedding e p)) hp
theorem restrictedCliquePresence_pos_of_le (W : Model Ω μ)
    (s : Set Ω) (hpos : 0 < μ s) (j n : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hn : 0 < restrictedCliquePresence W s n) :
    0 < restrictedCliquePresence W s j := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    conditioned_probability s hpos
  by_contra hjpos
  have hjzero : restrictedCliquePresence W s j = 0 :=
    le_antisymm (le_of_not_gt hjpos) (restrictedCliquePresence_nonneg W s j)
  have hzero := integral_cliquePresence_eq_zero_of_lower
    (conditionOn W s hpos) j n hj hjn
    ((restrictedCliquePresence_eq_zero_iff W s hpos j).mp hjzero)
  have hnzero := (restrictedCliquePresence_eq_zero_iff W s hpos n).mpr hzero
  linarith
theorem restrictedCliquePresence_one_pos (W : Model Ω μ)
    (s : Set Ω) (hpos : 0 < μ s) : 0 < restrictedCliquePresence W s 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    conditioned_probability s hpos
  have : IsEmpty (CliquePair 1) := ⟨fun p => by
    have hi := p.val.1.isLt
    have hj := p.val.2.isLt
    have hij := p.property
    omega⟩
  by_contra hnot
  have hzero : restrictedCliquePresence W s 1 = 0 :=
    le_antisymm (le_of_not_gt hnot) (restrictedCliquePresence_nonneg W s 1)
  have hnorm := (restrictedCliquePresence_eq_zero_iff W s hpos 1).mp hzero
  simp [cliquePresence] at hnorm
theorem restrictedCliquePresence_order_dichotomy (W : Model Ω μ)
    (s : Set Ω) (hpos : 0 < μ s) :
    (∀ n, 1 ≤ n → 0 < restrictedCliquePresence W s n) ∨
      ∃ k, 1 ≤ k ∧ 0 < restrictedCliquePresence W s k ∧
        restrictedCliquePresence W s (k + 1) = 0 := by
  classical
  by_cases hzero : ∃ n, 1 ≤ n ∧ restrictedCliquePresence W s n = 0
  · let N := Nat.find hzero
    have hN : 1 ≤ N ∧ restrictedCliquePresence W s N = 0 := Nat.find_spec hzero
    have hNtwo : 2 ≤ N := by
      have hone := restrictedCliquePresence_one_pos W s hpos
      by_contra hnot
      have heq : N = 1 := by omega
      rw [heq] at hN
      linarith [hN.2]
    let k := N - 1
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkpos : 0 < restrictedCliquePresence W s k := by
      by_contra hnot
      have hkzero : restrictedCliquePresence W s k = 0 :=
        le_antisymm (le_of_not_gt hnot) (restrictedCliquePresence_nonneg W s k)
      have hmin : N ≤ k := Nat.find_min' hzero ⟨hk, hkzero⟩
      dsimp [k] at hmin
      omega
    refine Or.inr ⟨k, hk, hkpos, ?_⟩
    have hnext : k + 1 = N := by dsimp [k]; omega
    rw [hnext]
    exact hN.2
  · refine Or.inl ?_
    intro n hn
    by_contra hnot
    exact hzero ⟨n, hn,
      le_antisymm (le_of_not_gt hnot) (restrictedCliquePresence_nonneg W s n)⟩
end Erdos1017.CappedModel
end
end
-- ZeroClassCoordinateTransfer
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem restrictedCliquePresence_eq_integral_prod_moment (W : Model Ω μ)
    (s : Set Ω) (j : ℕ) :
    restrictedCliquePresence W s j =
      ∫ x : Fin j → Ω,
        ∏ e : CliquePair j,
          W.moment CappedColor.adjacency (x e.val.1, x e.val.2)
        ∂Measure.pi (fun _ : Fin j => μ.restrict s) := by
  unfold restrictedCliquePresence
  rw [Measure.restrict_pi_pi]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ c, ∏ e : CliquePair j, CappedColor.adjacency (c e)
    ∂Measure.pi (fun e : CliquePair j => W.kernel (x e.val.1, x e.val.2))) = _
  rw [integral_fintype_prod_eq_prod]
  rfl
private theorem pi_fintype_independent {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ρ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (ρ i)] (F₁ F₂ : Fintype ι) :
    @Measure.pi ι α F₁ (fun _ => inferInstance) ρ =
      @Measure.pi ι α F₂ (fun _ => inferInstance) ρ := by
  apply @Measure.pi_eq ι α F₁ (fun _ => inferInstance) ρ _ _
  intro s hs
  rw [@Measure.pi_pi ι α F₂ (fun _ => inferInstance) ρ _ s]
  have huniv : (@Finset.univ ι F₁) = (@Finset.univ ι F₂) := by
    ext i
    simp
  exact congrArg (fun t : Finset ι => t.prod (fun i => ρ i (s i))) huniv.symm
def patternSet {n : ℕ} (s : Set Ω) (S : Finset (Fin n)) : Set (Fin n → Ω) :=
  Set.univ.pi (fun i : Fin n => if i ∈ S then s else sᶜ)
theorem measurePreserving_patternSplit {n : ℕ} (s : Set Ω) (S : Finset (Fin n)) :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Ω) (fun i => i ∈ S))
      ((Measure.pi (fun _ : Fin n => μ)).restrict (patternSet s S))
      ((Measure.pi (fun _ : {i : Fin n // i ∈ S} => μ.restrict s)).prod
        (Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict sᶜ))) := by
  rw [patternSet, Measure.restrict_pi_pi]
  have h := measurePreserving_piEquivPiSubtypeProd
    (fun i : Fin n => μ.restrict (if i ∈ S then s else sᶜ)) (fun i => i ∈ S)
  have hint : (fun i : {i : Fin n // i ∈ S} =>
      μ.restrict (if (i : Fin n) ∈ S then s else sᶜ)) =
      (fun _ : {i : Fin n // i ∈ S} => μ.restrict s) := by
    funext i
    simp [i.property]
  have hext : (fun i : {i : Fin n // i ∉ S} =>
      μ.restrict (if (i : Fin n) ∈ S then s else sᶜ)) =
      (fun _ : {i : Fin n // i ∉ S} => μ.restrict sᶜ) := by
    funext i
    simp [i.property]
  rw [hint, hext] at h
  have hpi := pi_fintype_independent
    (fun _ : {i : Fin n // i ∈ S} => μ.restrict s)
    (Subtype.fintype (fun i : Fin n => i ∈ S)) (Finset.Subtype.fintype S)
  rw [hpi] at h
  simpa using h
theorem integral_internal_product_eq_restrictedCliquePresence {n : ℕ}
    (W : Model Ω μ) (s : Set Ω) (S : Finset (Fin n)) :
    let e : Fin S.card ≃ {i : Fin n // i ∈ S} := (S.orderIsoOfFin rfl).toEquiv
    (∫ z : ({i : Fin n // i ∈ S} → Ω),
      ∏ p : CliquePair S.card,
        W.moment CappedColor.adjacency (z (e p.val.1), z (e p.val.2))
      ∂Measure.pi (fun _ : {i : Fin n // i ∈ S} => μ.restrict s)) =
      restrictedCliquePresence W s S.card := by
  classical
  let e : Fin S.card ≃ {i : Fin n // i ∈ S} := (S.orderIsoOfFin rfl).toEquiv
  rw [restrictedCliquePresence_eq_integral_prod_moment]
  dsimp only
  rw [← (measurePreserving_piCongrLeft
    (fun _ : {i : Fin n // i ∈ S} => μ.restrict s) e).integral_comp']
  change (∫ x : Fin S.card → Ω,
    ∏ p : CliquePair S.card,
      W.moment CappedColor.adjacency
        ((MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ S} => Ω) e) x (e p.val.1),
          (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ S} => Ω) e) x (e p.val.2))
      ∂Measure.pi (fun _ : Fin S.card => μ.restrict s)) = _
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]
end Erdos1017.CappedModel
end
end
-- ZeroClassReplacementTests
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open scoped Classical in
def zeroClassReplacementColor {k : ℕ} (s : Set Ω) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (z : ((Ω × Fin k) × (Ω × Fin k)) × CappedColor) : CappedColor :=
  if z.1.1.1 ∈ s ∧ z.1.2.1 ∈ s then
    if z.1.1.2 = z.1.2.2 then CappedColor.absent else CappedColor.present m hm
  else z.2
theorem measurable_zeroClassReplacementColor {k : ℕ} (s : Set Ω) (hs : MeasurableSet s)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) :
    Measurable (zeroClassReplacementColor (k := k) s m hm) := by
  classical
  unfold zeroClassReplacementColor
  have hfirst : Measurable (fun z : ((Ω × Fin k) × (Ω × Fin k)) × CappedColor =>
      z.1.1.1) := by fun_prop
  have hsecond : Measurable (fun z : ((Ω × Fin k) × (Ω × Fin k)) × CappedColor =>
      z.1.2.1) := by fun_prop
  have hlabel1 : Measurable (fun z : ((Ω × Fin k) × (Ω × Fin k)) × CappedColor =>
      z.1.1.2) := by fun_prop
  have hlabel2 : Measurable (fun z : ((Ω × Fin k) × (Ω × Fin k)) × CappedColor =>
      z.1.2.2) := by fun_prop
  exact (measurable_const.ite (measurableSet_eq_fun hlabel1 hlabel2) measurable_const).ite
    ((hs.preimage hfirst).inter (hs.preimage hsecond)) measurable_snd
omit [MeasurableSpace Ω] in
theorem zeroClassReplacementColor_symm {k : ℕ} (s : Set Ω) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (p : (Ω × Fin k) × (Ω × Fin k)) (c : CappedColor) :
    zeroClassReplacementColor s m hm (p.swap, c) =
      zeroClassReplacementColor s m hm (p, c) := by
  classical
  by_cases hclass : p.1.1 ∈ s ∧ p.2.1 ∈ s
  · simp [zeroClassReplacementColor, hclass, eq_comm]
  · have hswap : ¬(p.2.1 ∈ s ∧ p.1.1 ∈ s) := by simpa [and_comm] using hclass
    simp [zeroClassReplacementColor, hclass, hswap]
def replaceZeroClass {k : ℕ} (W : Model Ω μ) (s : Set Ω) (hs : MeasurableSet s)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ] : Model (Ω × Fin k) (μ.prod ρ) := by
  let U : Model (Ω × Fin k) (μ.prod ρ) :=
    W.pullback Prod.fst measurePreserving_fst
  exact U.edit (zeroClassReplacementColor s m hm)
    (measurable_zeroClassReplacementColor s hs m hm)
    (Filter.Eventually.of_forall fun p c => zeroClassReplacementColor_symm s m hm p c)
open scoped Classical in
theorem replaceZeroClass_kernel {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (p : (Ω × Fin k) × (Ω × Fin k)) :
    (replaceZeroClass W s hs m hm ρ).kernel p =
      if p.1.1 ∈ s ∧ p.2.1 ∈ s then
        Measure.dirac (if p.1.2 = p.2.2 then CappedColor.absent else CappedColor.present m hm)
      else W.kernel (p.1.1, p.2.1) := by
  classical
  change (W.pullback Prod.fst (measurePreserving_fst (μ := μ) (ν := ρ))).editKernel
    (zeroClassReplacementColor s m hm) p = _
  rw [DecoratedKernel.editKernel_apply _ _ (measurable_zeroClassReplacementColor s hs m hm)]
  rw [DecoratedKernel.pullback_kernel]
  by_cases hclass : p.1.1 ∈ s ∧ p.2.1 ∈ s
  · by_cases hlabel : p.1.2 = p.2.2
    · simp [zeroClassReplacementColor, hclass, hlabel, Measure.map_const]
    · simp [zeroClassReplacementColor, hclass, hlabel, Measure.map_const]
  · simp [zeroClassReplacementColor, hclass]
open scoped Classical in
theorem replaceZeroClass_moment {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (f : CappedColor → ℝ) (p : (Ω × Fin k) × (Ω × Fin k)) :
    (replaceZeroClass W s hs m hm ρ).moment f p =
      if p.1.1 ∈ s ∧ p.2.1 ∈ s then
        f (if p.1.2 = p.2.2 then CappedColor.absent else CappedColor.present m hm)
      else W.moment f (p.1.1, p.2.1) := by
  rw [DecoratedKernel.moment, replaceZeroClass_kernel]
  by_cases hclass : p.1.1 ∈ s ∧ p.2.1 ∈ s
  · simp [hclass]
  · simp [hclass, DecoratedKernel.moment]
open scoped Classical in
def replacementPresence {k : ℕ} (W : Model Ω μ) (s : Set Ω)
    (p : (Ω × Fin k) × (Ω × Fin k)) : ℝ :=
  if p.1.1 ∈ s ∧ p.2.1 ∈ s then
    if p.1.2 = p.2.2 then 0 else 1
  else W.moment CappedColor.adjacency (p.1.1, p.2.1)
open scoped Classical in
def replacementChargeCoefficient {k : ℕ} (W : Model Ω μ) (s : Set Ω)
    (m : ℝ) (p : (Ω × Fin k) × (Ω × Fin k)) : ℝ :=
  if p.1.1 ∈ s ∧ p.2.1 ∈ s then m
  else shiftedMoment W m (p.1.1, p.2.1) + m
omit [IsProbabilityMeasure μ] in
theorem measurable_replacementPresence {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) :
    Measurable (replacementPresence (k := k) W s) := by
  classical
  have hA : Measurable (W.moment CappedColor.adjacency) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
  have hfirst : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) => p.1.1) := by
    fun_prop
  have hsecond : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) => p.2.1) := by
    fun_prop
  have hlabel1 : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) => p.1.2) := by
    fun_prop
  have hlabel2 : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) => p.2.2) := by
    fun_prop
  have hclass : MeasurableSet {p : (Ω × Fin k) × (Ω × Fin k) |
      p.1.1 ∈ s ∧ p.2.1 ∈ s} :=
    (hs.preimage hfirst).inter (hs.preimage hsecond)
  have hlabels : MeasurableSet {p : (Ω × Fin k) × (Ω × Fin k) |
      p.1.2 = p.2.2} := measurableSet_eq_fun hlabel1 hlabel2
  have houter : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) =>
      W.moment CappedColor.adjacency (p.1.1, p.2.1)) := by
    change Measurable (W.moment CappedColor.adjacency ∘
      fun p : (Ω × Fin k) × (Ω × Fin k) => (p.1.1, p.2.1))
    exact hA.comp (hfirst.prodMk hsecond)
  unfold replacementPresence
  exact (measurable_const.ite hlabels measurable_const).ite hclass houter
omit [IsProbabilityMeasure μ] in
theorem measurable_replacementChargeCoefficient {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) :
    Measurable (replacementChargeCoefficient (k := k) W s m) := by
  classical
  have hM : Measurable (shiftedMoment W m) :=
    (W.stronglyMeasurable_moment
      (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
  have hfirst : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) => p.1.1) := by
    fun_prop
  have hsecond : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) => p.2.1) := by
    fun_prop
  have hclass : MeasurableSet {p : (Ω × Fin k) × (Ω × Fin k) |
      p.1.1 ∈ s ∧ p.2.1 ∈ s} :=
    (hs.preimage hfirst).inter (hs.preimage hsecond)
  have houter : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) =>
      shiftedMoment W m (p.1.1, p.2.1) + m) := by
    have hp : Measurable (fun p : (Ω × Fin k) × (Ω × Fin k) =>
        shiftedMoment W m (p.1.1, p.2.1)) := by
      change Measurable (shiftedMoment W m ∘
        fun p : (Ω × Fin k) × (Ω × Fin k) => (p.1.1, p.2.1))
      exact hM.comp (hfirst.prodMk hsecond)
    exact hp.add measurable_const
  unfold replacementChargeCoefficient
  exact measurable_const.ite hclass houter
omit [IsProbabilityMeasure μ] in
theorem measurable_replacementScalar_sep {n k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) :
    Measurable (fun z : (Fin n → Ω) × (Fin n → Fin k) =>
      max ((∑ e : CliquePair n,
        replacementChargeCoefficient W s m
          ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2))) - 1) 0 *
        ∏ e : CliquePair n,
          replacementPresence W s
            ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2))) := by
  classical
  have hpair (e : CliquePair n) :
      Measurable (fun z : (Fin n → Ω) × (Fin n → Fin k) =>
        ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2))) := by
    fun_prop
  have hsum : Measurable (fun z : (Fin n → Ω) × (Fin n → Fin k) =>
      ∑ e : CliquePair n,
        replacementChargeCoefficient W s m
          ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2))) := by
    apply Finset.measurable_sum
    intro e _
    change Measurable (replacementChargeCoefficient W s m ∘
      fun z : (Fin n → Ω) × (Fin n → Fin k) =>
        ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2)))
    exact (measurable_replacementChargeCoefficient W s hs m).comp (hpair e)
  have hprod : Measurable (fun z : (Fin n → Ω) × (Fin n → Fin k) =>
      ∏ e : CliquePair n,
        replacementPresence W s
          ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2))) := by
    apply Finset.measurable_prod
    intro e _
    change Measurable (replacementPresence W s ∘
      fun z : (Fin n → Ω) × (Fin n → Fin k) =>
        ((z.1 e.val.1, z.2 e.val.1), (z.1 e.val.2, z.2 e.val.2)))
    exact (measurable_replacementPresence W s hs).comp (hpair e)
  exact ((hsum.sub measurable_const).max measurable_const).mul hprod
open scoped Classical in
theorem replacementPresence_eq_moment {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (p : (Ω × Fin k) × (Ω × Fin k)) :
    replacementPresence W s p =
      (replaceZeroClass W s hs m hm ρ).moment CappedColor.adjacency p := by
  rw [replacementPresence, replaceZeroClass_moment]
  by_cases hclass : p.1.1 ∈ s ∧ p.2.1 ∈ s
  · by_cases hlabel : p.1.2 = p.2.2
    · simp [hclass, hlabel]
    · simp [hclass, hlabel, CappedColor.present, CappedColor.adjacency]
  · simp [hclass]
omit [IsProbabilityMeasure μ] in
theorem charge_eq_multiplier_of_zero_shifted (W : Model Ω μ) (m : ℝ) (p : Ω × Ω)
    (hzero : shiftedMoment W m p = 0)
    (hdet : ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ c ∂W.kernel p,
      CappedColor.charge c = m * CappedColor.adjacency c := by
  filter_upwards [hdet] with c hc
  rw [shiftedColor, hzero] at hc
  linarith
omit [IsProbabilityMeasure μ] in
theorem cross_color_of_positive_shifted (W : Model Ω μ) (m : ℝ) (p : Ω × Ω)
    (hpositive : 0 < shiftedMoment W m p)
    (hcomp : (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ c ∂W.kernel p,
      CappedColor.adjacency c = 1 ∧
        CappedColor.charge c = shiftedMoment W m p + m := by
  have hAone : W.moment CappedColor.adjacency p = 1 := by
    nlinarith
  filter_upwards [ae_adjacency_one_of_moment_one W p hAone, hdet] with c ha hc
  refine ⟨ha, ?_⟩
  rw [shiftedColor, ha] at hc
  linarith
omit [IsProbabilityMeasure μ] in
theorem charge_eq_shifted_plus_multiplier (W : Model Ω μ) (m : ℝ) (p : Ω × Ω)
    (hcomp : (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ c ∂W.kernel p,
      CappedColor.charge c =
        (shiftedMoment W m p + m) * CappedColor.adjacency c := by
  by_cases hz : shiftedMoment W m p = 0
  · simpa only [hz, zero_add] using charge_eq_multiplier_of_zero_shifted W m p hz hdet
  · have hAone : W.moment CappedColor.adjacency p = 1 := by
      have h := (mul_eq_zero.mp hcomp).resolve_right hz
      linarith
    filter_upwards [hdet, ae_adjacency_one_of_moment_one W p hAone] with c hc ha
    rw [shiftedColor, ha] at hc
    rw [ha]
    linarith
open scoped Classical in
theorem replacement_charge_deterministic {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (p : (Ω × Fin k) × (Ω × Fin k))
    (hcomp : (1 - W.moment CappedColor.adjacency (p.1.1, p.2.1)) *
      shiftedMoment W m (p.1.1, p.2.1) = 0)
    (hdet : ∀ᵐ c ∂W.kernel (p.1.1, p.2.1),
      shiftedColor m c = shiftedMoment W m (p.1.1, p.2.1)) :
    ∀ᵐ c ∂(replaceZeroClass W s hs m hm ρ).kernel p,
      CappedColor.charge c =
        replacementChargeCoefficient W s m p * CappedColor.adjacency c := by
  rw [replaceZeroClass_kernel]
  by_cases hclass : p.1.1 ∈ s ∧ p.2.1 ∈ s
  · by_cases hlabel : p.1.2 = p.2.2
    · simp [hclass, hlabel, replacementChargeCoefficient]
    · simp [hclass, hlabel, replacementChargeCoefficient,
        CappedColor.present, CappedColor.charge, CappedColor.adjacency]
  · simpa only [hclass, ↓reduceIte, replacementChargeCoefficient] using
      charge_eq_shifted_plus_multiplier W m (p.1.1, p.2.1) hcomp hdet
theorem ae_integral_cliqueLaw_violation_eq (W : Model Ω μ) (m : ℝ) (n : ℕ)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      (∫ c, violation c ∂cliqueLaw W x) =
        max ((∑ e : CliquePair n,
          (shiftedMoment W m (x e.val.1, x e.val.2) + m)) - 1) 0 *
          ∏ e : CliquePair n,
            W.moment CappedColor.adjacency (x e.val.1, x e.val.2) := by
  have hp : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ e : CliquePair n,
        (1 - W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) *
          shiftedMoment W m (x e.val.1, x e.val.2) = 0 ∧
        (∀ᵐ c ∂W.kernel (x e.val.1, x e.val.2),
          shiftedColor m c = shiftedMoment W m (x e.val.1, x e.val.2)) := by
    apply ae_all_iff.mpr
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ)
      e.val.1 e.val.2 e.property.ne).quasiMeasurePreserving.ae (hcomp.and hdet)
  filter_upwards [hp] with x hx
  change (∫ c, colorViolation c ∂Measure.pi
      (fun e : CliquePair n => W.kernel (x e.val.1, x e.val.2))) = _
  rw [integral_colorViolation_of_deterministic_charge
    (fun e : CliquePair n => W.kernel (x e.val.1, x e.val.2))
    (fun e => shiftedMoment W m (x e.val.1, x e.val.2) + m)
    (fun e => charge_eq_shifted_plus_multiplier W m _ (hx e).1 (hx e).2)]
  rfl
theorem ae_shifted_clique_test_zero (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (m : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      max ((∑ e : CliquePair n,
        (shiftedMoment W m (x e.val.1, x e.val.2) + m)) - 1) 0 *
        ∏ e : CliquePair n,
          W.moment CappedColor.adjacency (x e.val.1, x e.val.2) = 0 := by
  filter_upwards [ae_integral_cliqueLaw_violation_eq W m n hcomp hdet,
    hW n n hn le_rfl] with x hformula htest
  have hzero : (∫ c, violation c ∂cliqueLaw W x) = 0 :=
    integral_eq_zero_of_ae htest
  exact hformula.symm.trans hzero
theorem ae_integral_replace_violation_eq {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ] (n : ℕ)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ.prod ρ),
      (∫ c, violation c ∂cliqueLaw (replaceZeroClass W s hs m hm ρ) z) =
        max ((∑ e : CliquePair n,
          replacementChargeCoefficient W s m (z e.val.1, z e.val.2)) - 1) 0 *
          ∏ e : CliquePair n,
            replacementPresence W s (z e.val.1, z e.val.2) := by
  let V := replaceZeroClass W s hs m hm ρ
  have hfst : MeasurePreserving (fun z : Ω × Fin k => z.1) (μ.prod ρ) μ :=
    measurePreserving_fst
  have hpairs := (hfst.prod hfst).quasiMeasurePreserving.ae (hcomp.and hdet)
  have htuple : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ.prod ρ),
      ∀ e : CliquePair n,
        (1 - W.moment CappedColor.adjacency ((z e.val.1).1, (z e.val.2).1)) *
          shiftedMoment W m ((z e.val.1).1, (z e.val.2).1) = 0 ∧
        (∀ᵐ c ∂W.kernel ((z e.val.1).1, (z e.val.2).1),
          shiftedColor m c = shiftedMoment W m ((z e.val.1).1, (z e.val.2).1)) := by
    apply ae_all_iff.mpr
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ.prod ρ)
      e.val.1 e.val.2 e.property.ne).quasiMeasurePreserving.ae hpairs
  filter_upwards [htuple] with z hz
  change (∫ c, colorViolation c ∂Measure.pi
    (fun e : CliquePair n => V.kernel (z e.val.1, z e.val.2))) = _
  rw [integral_colorViolation_of_deterministic_charge
    (fun e : CliquePair n => V.kernel (z e.val.1, z e.val.2))
    (fun e => replacementChargeCoefficient W s m (z e.val.1, z e.val.2))
    (fun e => replacement_charge_deterministic W s hs m hm ρ _ (hz e).1 (hz e).2)]
  change max ((∑ e : CliquePair n,
      replacementChargeCoefficient W s m (z e.val.1, z e.val.2)) - 1) 0 *
      (∏ e : CliquePair n,
        (replaceZeroClass W s hs m hm ρ).moment CappedColor.adjacency
          (z e.val.1, z e.val.2)) = _
  simp_rw [← replacementPresence_eq_moment W s hs m hm ρ]
theorem ae_charge_eq_multiplier_conditioned_featureFiber {H : Type*}
    [NormedAddCommGroup H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (W : Model Ω μ) (F : Ω → H) (hF : Measurable F) (v : H)
    (hpos : 0 < μ {x | F x = v}) (m R : ℝ) (hv : ‖v‖ = R)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ p ∂(ProbabilityTheory.cond μ {x | F x = v}).prod
      (ProbabilityTheory.cond μ {x | F x = v}),
      ∀ᵐ c ∂(conditionOn W {x | F x = v} hpos).kernel p,
        CappedColor.charge c = m * CappedColor.adjacency c := by
  have hz := ae_zero_conditioned_featureFiber F hF v hpos
    (fun x y => shiftedMoment W m (x, y)) R hv hzero
  have hac : ProbabilityTheory.cond μ {x | F x = v} ≪ μ :=
    cond_absolutelyContinuous
  have hd := (hac.prod hac).ae_le hdet
  filter_upwards [hz, hd] with p hp hdp
  exact charge_eq_multiplier_of_zero_shifted W m p hp hdp
theorem ae_cross_color_constant_on_featureFiber {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (W : Model Ω μ) (F : Ω → H) (hF : Measurable F) (v : H)
    (m ν R : ℝ)
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ p ∂(ProbabilityTheory.cond μ {x | F x = v}).prod
      (μ.restrict {x | F x ≠ v}),
      ∀ᵐ c ∂W.kernel p,
        CappedColor.adjacency c = 1 ∧
          CappedColor.charge c = ν - ⟪v, F p.2⟫ + m := by
  let s : Set Ω := {x | F x = v}
  have hs : MeasurableSet s := hF (measurableSet_singleton v)
  have hcond : ProbabilityTheory.cond μ s ≪ μ := cond_absolutelyContinuous
  have hrest : μ.restrict sᶜ ≪ μ := Measure.absolutelyContinuous_restrict
  have hbase := (hcond.prod hrest).ae_le
    (Filter.Eventually.and (Filter.Eventually.and (Filter.Eventually.and hrep hzero) hnonneg)
      (Filter.Eventually.and hcomp hdet))
  have hx := (Measure.quasiMeasurePreserving_fst
    (μ := ProbabilityTheory.cond μ s) (ν := μ.restrict sᶜ)).ae
    (ae_feature_eq_conditioned (μ := μ) F hF v)
  have hy := (Measure.quasiMeasurePreserving_snd
    (μ := ProbabilityTheory.cond μ s) (ν := μ.restrict sᶜ)).ae
    (ae_restrict_mem hs.compl)
  filter_upwards [hbase, hx, hy] with p hp hxp hyp
  obtain ⟨⟨⟨hrep', hzero'⟩, hnonneg'⟩, hcomp', hdet'⟩ := hp
  have hneq : shiftedMoment W m p ≠ 0 := by
    intro hz
    have heq := (hzero'.mp hz).2
    exact hyp (show p.2 ∈ s from heq.symm.trans hxp)
  have hpositive : 0 < shiftedMoment W m p := lt_of_le_of_ne hnonneg' (Ne.symm hneq)
  filter_upwards [cross_color_of_positive_shifted W m p hpositive hcomp' hdet']
    with c hc
  refine ⟨hc.1, ?_⟩
  rw [hrep', hxp] at hc
  exact hc.2
open scoped Classical in
def patternFeature {H : Type*} {n : ℕ} (F : Ω → H) (v : H)
    (S : Finset (Fin n)) (x : Fin n → Ω) (i : Fin n) : H :=
  if i ∈ S then v else F (x i)
open scoped Classical in
def patternOutsideScalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (W : Model Ω μ) (F : Ω → H) (v : H) (ν m : ℝ)
    (S : Finset (Fin n)) (x : Fin n → Ω) : ℝ :=
  max ((∑ e : CliquePair n,
      (ν - ⟪patternFeature F v S x e.val.1,
        patternFeature F v S x e.val.2⟫ + m)) - 1) 0 *
    ∏ e : CliquePair n,
      if e.val.1 ∈ S ∨ e.val.2 ∈ S then 1
      else W.moment CappedColor.adjacency (x e.val.1, x e.val.2)
open scoped Classical in
def patternInternalPresence {n : ℕ} (W : Model Ω μ)
    (S : Finset (Fin n)) (x : Fin n → Ω) : ℝ :=
  ∏ e : CliquePair n,
    if e.val.1 ∈ S ∧ e.val.2 ∈ S then
      W.moment CappedColor.adjacency (x e.val.1, x e.val.2)
    else 1
omit [IsProbabilityMeasure μ] in
theorem patternOutsideScalar_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (W : Model Ω μ)
    (F : Ω → H) (v : H) (ν m : ℝ) (S : Finset (Fin n))
    (x y : Fin n → Ω) (hxy : ∀ i ∉ S, x i = y i) :
    patternOutsideScalar W F v ν m S x =
      patternOutsideScalar W F v ν m S y := by
  classical
  have hF (i : Fin n) :
      patternFeature F v S x i = patternFeature F v S y i := by
    by_cases hi : i ∈ S
    · simp [patternFeature, hi]
    · simp [patternFeature, hi, hxy i hi]
  have hsum :
      (∑ e : CliquePair n,
        (ν - ⟪patternFeature F v S x e.val.1,
          patternFeature F v S x e.val.2⟫ + m)) =
      ∑ e : CliquePair n,
        (ν - ⟪patternFeature F v S y e.val.1,
          patternFeature F v S y e.val.2⟫ + m) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [hF e.val.1, hF e.val.2]
  have hprod :
      (∏ e : CliquePair n,
        if e.val.1 ∈ S ∨ e.val.2 ∈ S then 1
        else W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) =
      ∏ e : CliquePair n,
        if e.val.1 ∈ S ∨ e.val.2 ∈ S then 1
        else W.moment CappedColor.adjacency (y e.val.1, y e.val.2) := by
    apply Finset.prod_congr rfl
    intro e _
    by_cases heither : e.val.1 ∈ S ∨ e.val.2 ∈ S
    · simp [heither]
    · have hi : e.val.1 ∉ S := fun h => heither (Or.inl h)
      have hj : e.val.2 ∉ S := fun h => heither (Or.inr h)
      simp [heither, hxy _ hi, hxy _ hj]
  simp only [patternOutsideScalar, hsum, hprod]
open scoped Classical in
def patternFill {n : ℕ} (x₀ : Ω) (S : Finset (Fin n))
    (y : {i : Fin n // i ∉ S} → Ω) (i : Fin n) : Ω :=
  if hi : i ∈ S then x₀ else y ⟨i, hi⟩
omit [IsProbabilityMeasure μ] in
theorem patternInternalPresence_eq_ordered {n : ℕ} (W : Model Ω μ)
    (S : Finset (Fin n)) (x : Fin n → Ω) :
    let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
    patternInternalPresence W S x =
      ∏ p : CliquePair S.card,
        W.moment CappedColor.adjacency (x (e p.val.1), x (e p.val.2)) := by
  classical
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  change patternInternalPresence W S x =
    ∏ p : CliquePair S.card,
      W.moment CappedColor.adjacency (x (e p.val.1), x (e p.val.2))
  rw [patternInternalPresence, ← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun p _ => pairEmbedding e p) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S.orderEmbOfFin_mem rfl p.val.1, S.orderEmbOfFin_mem rfl p.val.2⟩
  · intro p _ q _ hpq
    exact (pairEmbedding e).injective hpq
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    let es : Fin S.card ≃o {i : Fin n // i ∈ S} := S.orderIsoOfFin rfl
    let i : Fin S.card := es.symm ⟨p.val.1, hp'.1⟩
    let j : Fin S.card := es.symm ⟨p.val.2, hp'.2⟩
    have hij : i < j := es.symm.strictMono p.property
    let q : CliquePair S.card := ⟨(i, j), hij⟩
    refine ⟨q, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change e i = p.val.1
      change ((S.orderIsoOfFin rfl) i : Fin n) = p.val.1
      rw [show (S.orderIsoOfFin rfl) i = ⟨p.val.1, hp'.1⟩ from
        (S.orderIsoOfFin rfl).apply_symm_apply _]
    · change e j = p.val.2
      change ((S.orderIsoOfFin rfl) j : Fin n) = p.val.2
      rw [show (S.orderIsoOfFin rfl) j = ⟨p.val.2, hp'.2⟩ from
        (S.orderIsoOfFin rfl).apply_symm_apply _]
  · intro p _
    rfl
omit [IsProbabilityMeasure μ] in
theorem measurable_patternOutsideScalar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [OpensMeasurableSpace H] [SecondCountableTopology H]
    {n : ℕ} (W : Model Ω μ) (F : Ω → H) (hF : Measurable F)
    (v : H) (ν m : ℝ) (S : Finset (Fin n)) :
    Measurable (patternOutsideScalar W F v ν m S) := by
  classical
  have hA : Measurable (W.moment CappedColor.adjacency) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
  have hfeature (i : Fin n) :
      Measurable (fun x : Fin n → Ω => patternFeature F v S x i) := by
    by_cases hi : i ∈ S
    · simp [patternFeature, hi]
    · simp only [patternFeature, hi, ↓reduceIte]
      change Measurable (F ∘ fun x : Fin n → Ω => x i)
      exact hF.comp (measurable_pi_apply i)
  unfold patternOutsideScalar
  have hsum : Measurable (fun x : Fin n → Ω =>
      ∑ e : CliquePair n,
        (ν - ⟪patternFeature F v S x e.val.1,
          patternFeature F v S x e.val.2⟫ + m)) := by
    apply Finset.measurable_sum
    intro e _
    have hinner : Measurable (fun x : Fin n → Ω =>
        ⟪patternFeature F v S x e.val.1,
          patternFeature F v S x e.val.2⟫) :=
      continuous_inner.measurable.comp
        ((hfeature e.val.1).prodMk (hfeature e.val.2))
    exact (measurable_const.sub hinner).add measurable_const
  have hprod : Measurable (fun x : Fin n → Ω =>
      ∏ e : CliquePair n,
        if e.val.1 ∈ S ∨ e.val.2 ∈ S then 1
        else W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) := by
    apply Finset.measurable_prod
    intro e _
    by_cases heither : e.val.1 ∈ S ∨ e.val.2 ∈ S
    · simp [heither]
    · simp only [heither, ↓reduceIte]
      change Measurable (W.moment CappedColor.adjacency ∘
        fun x : Fin n → Ω => (x e.val.1, x e.val.2))
      exact hA.comp (by fun_prop)
  exact ((hsum.sub measurable_const).max measurable_const).mul hprod
omit [IsProbabilityMeasure μ] in
theorem measurable_patternFill {n : ℕ} (x₀ : Ω) (S : Finset (Fin n)) :
    Measurable (patternFill x₀ S) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simp [patternFill, hi]
  · simpa [patternFill, hi] using
      (measurable_pi_apply (⟨i, hi⟩ : {i : Fin n // i ∉ S}))
omit [IsProbabilityMeasure μ] in
theorem old_scalar_eq_pattern_factors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (W : Model Ω μ)
    (F : Ω → H) (v : H) (ν m : ℝ) (S : Finset (Fin n)) (x : Fin n → Ω)
    (hclass : ∀ i ∈ S, F (x i) = v)
    (hrep : ∀ e : CliquePair n,
      shiftedMoment W m (x e.val.1, x e.val.2) =
        ν - ⟪F (x e.val.1), F (x e.val.2)⟫)
    (hcross : ∀ e : CliquePair n,
      e.val.1 ∈ S ∨ e.val.2 ∈ S →
      ¬(e.val.1 ∈ S ∧ e.val.2 ∈ S) →
      W.moment CappedColor.adjacency (x e.val.1, x e.val.2) = 1) :
    max ((∑ e : CliquePair n,
      (shiftedMoment W m (x e.val.1, x e.val.2) + m)) - 1) 0 *
      ∏ e : CliquePair n,
        W.moment CappedColor.adjacency (x e.val.1, x e.val.2) =
      patternInternalPresence W S x * patternOutsideScalar W F v ν m S x := by
  classical
  have hF (i : Fin n) : patternFeature F v S x i = F (x i) := by
    by_cases hi : i ∈ S
    · simp [patternFeature, hi, hclass i hi]
    · simp [patternFeature, hi]
  have hsum :
      (∑ e : CliquePair n,
        (shiftedMoment W m (x e.val.1, x e.val.2) + m)) =
      ∑ e : CliquePair n,
        (ν - ⟪patternFeature F v S x e.val.1,
          patternFeature F v S x e.val.2⟫ + m) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [hrep e, hF e.val.1, hF e.val.2]
  have hprod :
      (∏ e : CliquePair n,
        W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) =
      patternInternalPresence W S x *
        ∏ e : CliquePair n,
          if e.val.1 ∈ S ∨ e.val.2 ∈ S then 1
          else W.moment CappedColor.adjacency (x e.val.1, x e.val.2) := by
    rw [patternInternalPresence, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases hboth : e.val.1 ∈ S ∧ e.val.2 ∈ S
    · simp [hboth]
    · by_cases heither : e.val.1 ∈ S ∨ e.val.2 ∈ S
      · simp [hboth, heither, hcross e heither hboth]
      · simp [hboth, heither]
  rw [hsum, hprod]
  unfold patternOutsideScalar
  ring
omit [IsProbabilityMeasure μ] in
theorem replace_scalar_eq_pattern_outside {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n k : ℕ} (W : Model Ω μ)
    (F : Ω → H) (v : H) (ν m : ℝ) (s : Set Ω) (S : Finset (Fin n))
    (x : Fin n → Ω) (b : Fin n → Fin k)
    (hpattern : ∀ i : Fin n, i ∈ S ↔ x i ∈ s)
    (hclass : ∀ i ∈ S, F (x i) = v)
    (hvv : ν - ⟪v, v⟫ = 0)
    (hrep : ∀ e : CliquePair n,
      shiftedMoment W m (x e.val.1, x e.val.2) =
        ν - ⟪F (x e.val.1), F (x e.val.2)⟫)
    (hcross : ∀ e : CliquePair n,
      e.val.1 ∈ S ∨ e.val.2 ∈ S →
      ¬(e.val.1 ∈ S ∧ e.val.2 ∈ S) →
      W.moment CappedColor.adjacency (x e.val.1, x e.val.2) = 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≠ b j) :
    max ((∑ e : CliquePair n,
      replacementChargeCoefficient W s m ((x e.val.1, b e.val.1),
        (x e.val.2, b e.val.2))) - 1) 0 *
      ∏ e : CliquePair n,
        replacementPresence W s ((x e.val.1, b e.val.1),
          (x e.val.2, b e.val.2)) =
      patternOutsideScalar W F v ν m S x := by
  classical
  have hvv' : ν - ‖v‖ ^ 2 = 0 := by simpa [real_inner_self_eq_norm_sq] using hvv
  have hF (i : Fin n) : patternFeature F v S x i = F (x i) := by
    by_cases hi : i ∈ S
    · simp [patternFeature, hi, hclass i hi]
    · simp [patternFeature, hi]
  have hsum :
      (∑ e : CliquePair n,
        replacementChargeCoefficient W s m ((x e.val.1, b e.val.1),
          (x e.val.2, b e.val.2))) =
      ∑ e : CliquePair n,
        (ν - ⟪patternFeature F v S x e.val.1,
          patternFeature F v S x e.val.2⟫ + m) := by
    apply Finset.sum_congr rfl
    intro e _
    have hmem : (x e.val.1 ∈ s ∧ x e.val.2 ∈ s) ↔
        (e.val.1 ∈ S ∧ e.val.2 ∈ S) := by simp [← hpattern]
    by_cases hboth : e.val.1 ∈ S ∧ e.val.2 ∈ S
    · have hclassPair : x e.val.1 ∈ s ∧ x e.val.2 ∈ s := hmem.mpr hboth
      simp [replacementChargeCoefficient, hclassPair, patternFeature,
        hboth.1, hboth.2, hvv']
    · have hnot : ¬(x e.val.1 ∈ s ∧ x e.val.2 ∈ s) := by simpa [hmem] using hboth
      simp [replacementChargeCoefficient, hnot, hrep e, hF]
  have hprod :
      (∏ e : CliquePair n,
        replacementPresence W s ((x e.val.1, b e.val.1),
          (x e.val.2, b e.val.2))) =
      ∏ e : CliquePair n,
        if e.val.1 ∈ S ∨ e.val.2 ∈ S then 1
        else W.moment CappedColor.adjacency (x e.val.1, x e.val.2) := by
    apply Finset.prod_congr rfl
    intro e _
    have hmem : (x e.val.1 ∈ s ∧ x e.val.2 ∈ s) ↔
        (e.val.1 ∈ S ∧ e.val.2 ∈ S) := by simp [← hpattern]
    by_cases hboth : e.val.1 ∈ S ∧ e.val.2 ∈ S
    · have hclassPair : x e.val.1 ∈ s ∧ x e.val.2 ∈ s := hmem.mpr hboth
      have hne : b e.val.1 ≠ b e.val.2 :=
        hinj _ hboth.1 _ hboth.2 e.property.ne
      simp [replacementPresence, hclassPair, hne, hboth.1, hboth.2]
    · have hnot : ¬(x e.val.1 ∈ s ∧ x e.val.2 ∈ s) := by simpa [hmem] using hboth
      by_cases heither : e.val.1 ∈ S ∨ e.val.2 ∈ S
      · simp [replacementPresence, hnot, heither, hcross e heither hboth]
      · simp [replacementPresence, hnot, heither]
  rw [hsum, hprod]
  rfl
omit [IsProbabilityMeasure μ] in
theorem pattern_structural {H : Type*} [NormedAddCommGroup H]
    {n : ℕ} (W : Model Ω μ) (F : Ω → H) (v : H) (m R : ℝ)
    (s : Set Ω) (S : Finset (Fin n)) (x : Fin n → Ω)
    (hpattern : ∀ i : Fin n, i ∈ S ↔ x i ∈ s)
    (hs : s = {y | F y = v})
    (hzero : ∀ e : CliquePair n,
      shiftedMoment W m (x e.val.1, x e.val.2) = 0 ↔
        ‖F (x e.val.1)‖ = R ∧ F (x e.val.1) = F (x e.val.2))
    (hnonneg : ∀ e : CliquePair n,
      0 ≤ shiftedMoment W m (x e.val.1, x e.val.2))
    (hcomp : ∀ e : CliquePair n,
      (1 - W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) *
        shiftedMoment W m (x e.val.1, x e.val.2) = 0) :
    (∀ i ∈ S, F (x i) = v) ∧
      ∀ e : CliquePair n,
        e.val.1 ∈ S ∨ e.val.2 ∈ S →
        ¬(e.val.1 ∈ S ∧ e.val.2 ∈ S) →
        W.moment CappedColor.adjacency (x e.val.1, x e.val.2) = 1 := by
  constructor
  · intro i hi
    simpa [hs] using (hpattern i).mp hi
  intro e heither hnotboth
  have hdiff : F (x e.val.1) ≠ F (x e.val.2) := by
    rcases heither with hi | hj
    · have hj : e.val.2 ∉ S := by
        intro hj
        exact hnotboth ⟨hi, hj⟩
      have hfirst : F (x e.val.1) = v := by
        simpa [hs] using (hpattern e.val.1).mp hi
      have hsecond : F (x e.val.2) ≠ v := by
        intro h
        exact hj ((hpattern e.val.2).mpr (by simpa [hs] using h))
      exact hfirst ▸ Ne.symm hsecond
    · have hi : e.val.1 ∉ S := by
        intro hi
        exact hnotboth ⟨hi, hj⟩
      have hfirst : F (x e.val.1) ≠ v := by
        intro h
        exact hi ((hpattern e.val.1).mpr (by simpa [hs] using h))
      have hsecond : F (x e.val.2) = v := by
        simpa [hs] using (hpattern e.val.2).mp hj
      exact hsecond ▸ hfirst
  have hMne : shiftedMoment W m (x e.val.1, x e.val.2) ≠ 0 := by
    intro hM
    exact hdiff ((hzero e).mp hM).2
  have hMpos : 0 < shiftedMoment W m (x e.val.1, x e.val.2) :=
    lt_of_le_of_ne (hnonneg e) (Ne.symm hMne)
  nlinarith [hcomp e]
theorem ae_pattern_structural {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {n : ℕ} (W : Model Ω μ) (F : Ω → H) (hF : Measurable F)
    (v : H) (m R : ℝ) (S : Finset (Fin n))
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)).restrict
      (patternSet {y | F y = v} S),
      (∀ i : Fin n, i ∈ S ↔ F (x i) = v) ∧
      (∀ i ∈ S, F (x i) = v) ∧
      ∀ e : CliquePair n,
        e.val.1 ∈ S ∨ e.val.2 ∈ S →
        ¬(e.val.1 ∈ S ∧ e.val.2 ∈ S) →
        W.moment CappedColor.adjacency (x e.val.1, x e.val.2) = 1 := by
  classical
  let s : Set Ω := {y | F y = v}
  have hs : MeasurableSet s := hF (measurableSet_singleton v)
  have hpatternMeas : MeasurableSet (patternSet s S) := by
    unfold patternSet
    exact MeasurableSet.pi countable_univ (fun i _ => by
      split_ifs <;> [exact hs; exact hs.compl])
  have hpair : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ e : CliquePair n,
        (shiftedMoment W m (x e.val.1, x e.val.2) = 0 ↔
          ‖F (x e.val.1)‖ = R ∧ F (x e.val.1) = F (x e.val.2)) ∧
        0 ≤ shiftedMoment W m (x e.val.1, x e.val.2) ∧
        (1 - W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) *
          shiftedMoment W m (x e.val.1, x e.val.2) = 0 := by
    apply ae_all_iff.mpr
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ)
      e.val.1 e.val.2 e.property.ne).quasiMeasurePreserving.ae
        (hzero.and (hnonneg.and hcomp))
  filter_upwards [ae_restrict_of_ae hpair, ae_restrict_mem hpatternMeas]
    with x hx hpat
  have hpattern : ∀ i : Fin n, i ∈ S ↔ x i ∈ s := by
    intro i
    have hi := Set.mem_pi.mp hpat i (Set.mem_univ i)
    by_cases his : i ∈ S <;> simp [his] at hi ⊢
    · exact hi
    · exact hi
  have hstruct := pattern_structural W F v m R s S x hpattern rfl
    (fun e => (hx e).1) (fun e => (hx e).2.1) (fun e => (hx e).2.2)
  exact ⟨fun i => by simpa [s] using hpattern i, hstruct.1, hstruct.2⟩
theorem ae_old_pattern_product_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {n : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m R : ℝ)
    (S : Finset (Fin n)) (hn : 2 ≤ n)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)).restrict
      (patternSet {y | F y = v} S),
      patternInternalPresence W S x *
        patternOutsideScalar W F v ν m S x = 0 := by
  have hrepTuple : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ e : CliquePair n,
        shiftedMoment W m (x e.val.1, x e.val.2) =
          ν - ⟪F (x e.val.1), F (x e.val.2)⟫ := by
    apply ae_all_iff.mpr
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ)
      e.val.1 e.val.2 e.property.ne).quasiMeasurePreserving.ae hrep
  filter_upwards [ae_restrict_of_ae (ae_shifted_clique_test_zero W hW m n hn hcomp hdet),
    ae_restrict_of_ae hrepTuple,
    ae_pattern_structural W F hF v m R S hzero hnonneg hcomp]
    with x htest hrepX hstruct
  rw [← old_scalar_eq_pattern_factors W F v ν m S x hstruct.2.1 hrepX
    hstruct.2.2]
  exact htest
theorem ae_pattern_outside_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {n : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m R : ℝ)
    (S : Finset (Fin n)) (hn : 2 ≤ n) (x₀ : Ω)
    (hpositive : 0 < restrictedCliquePresence W {y | F y = v} S.card)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ y ∂Measure.pi (fun _ : {i : Fin n // i ∉ S} =>
      μ.restrict {z | F z ≠ v}),
      patternOutsideScalar W F v ν m S (patternFill x₀ S y) = 0 := by
  classical
  let s : Set Ω := {y | F y = v}
  let ξ := Measure.pi (fun _ : {i : Fin n // i ∈ S} => μ.restrict s)
  let η := Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict sᶜ)
  let e : (Fin n → Ω) ≃ᵐ
      ({i : Fin n // i ∈ S} → Ω) × ({i : Fin n // i ∉ S} → Ω) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Ω) (fun i => i ∈ S)
  let oe : Fin S.card ≃ {i : Fin n // i ∈ S} := (S.orderIsoOfFin rfl).toEquiv
  let f : ({i : Fin n // i ∈ S} → Ω) → ℝ := fun z =>
    ∏ p : CliquePair S.card,
      W.moment CappedColor.adjacency (z (oe p.val.1), z (oe p.val.2))
  let g : ({i : Fin n // i ∉ S} → Ω) → ℝ := fun y =>
    patternOutsideScalar W F v ν m S (patternFill x₀ S y)
  have hf : Measurable f := by
    have hA : Measurable (W.moment CappedColor.adjacency) :=
      (W.stronglyMeasurable_moment
        CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
    apply Finset.measurable_prod
    intro p _
    change Measurable (W.moment CappedColor.adjacency ∘
      fun z : ({i : Fin n // i ∈ S} → Ω) =>
        (z (oe p.val.1), z (oe p.val.2)))
    exact hA.comp (by fun_prop)
  have hg : Measurable g :=
    (measurable_patternOutsideScalar W F hF v ν m S).comp
      (measurable_patternFill x₀ S)
  have hfpos : 0 < ∫ z, f z ∂ξ := by
    change 0 < ∫ z : ({i : Fin n // i ∈ S} → Ω),
      ∏ p : CliquePair S.card,
        W.moment CappedColor.adjacency (z (oe p.val.1), z (oe p.val.2)) ∂ξ
    rw [integral_internal_product_eq_restrictedCliquePresence W s S]
    exact hpositive
  have hsplit : MeasurePreserving e.symm (ξ.prod η)
      ((Measure.pi (fun _ : Fin n => μ)).restrict (patternSet s S)) :=
    (measurePreserving_patternSplit (μ := μ) s S).symm
  have hprod := hsplit.quasiMeasurePreserving.ae
    (ae_old_pattern_product_zero W hW F hF v ν m R S hn
      hrep hzero hnonneg hcomp hdet)
  have hfactor (z : ({i : Fin n // i ∈ S} → Ω) ×
      ({i : Fin n // i ∉ S} → Ω)) :
      patternInternalPresence W S (e.symm z) *
        patternOutsideScalar W F v ν m S (e.symm z) = f z.1 * g z.2 := by
    have heval (i : Fin S.card) :
        (e.symm z) (S.orderEmbOfFin rfl i) = z.1 (oe i) := by
      have hmem : S.orderEmbOfFin rfl i ∈ S := S.orderEmbOfFin_mem rfl i
      have hindex :
          (⟨S.orderEmbOfFin rfl i, hmem⟩ : {i : Fin n // i ∈ S}) = oe i := by
        apply Subtype.ext
        exact (S.coe_orderIsoOfFin_apply rfl i).symm
      change (if h : S.orderEmbOfFin rfl i ∈ S then z.1 ⟨_, h⟩
        else z.2 ⟨_, h⟩) = z.1 (oe i)
      simp [hmem, hindex]
    have hi : patternInternalPresence W S (e.symm z) = f z.1 := by
      rw [patternInternalPresence_eq_ordered]
      apply Finset.prod_congr rfl
      intro p _
      rw [heval p.val.1, heval p.val.2]
    have ho : patternOutsideScalar W F v ν m S (e.symm z) = g z.2 := by
      apply patternOutsideScalar_congr W F v ν m S
      intro i hi
      simp [e, patternFill, hi]
    rw [hi, ho]
  have hzeroProd : ∀ᵐ z ∂ξ.prod η, f z.1 * g z.2 = 0 := by
    filter_upwards [hprod] with z hz
    rw [← hfactor z]
    exact hz
  exact ae_zero_right_of_positive_factor ξ η f g hf hg hfpos hzeroProd
omit [IsProbabilityMeasure μ] in
theorem replacement_product_zero_of_label_collision {n k : ℕ}
    (W : Model Ω μ) (s : Set Ω) (S : Finset (Fin n))
    (x : Fin n → Ω) (b : Fin n → Fin k)
    (hpattern : ∀ i : Fin n, i ∈ S ↔ x i ∈ s)
    (hcollision : ¬∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≠ b j) :
    (∏ e : CliquePair n,
      replacementPresence W s ((x e.val.1, b e.val.1),
        (x e.val.2, b e.val.2))) = 0 := by
  classical
  push Not at hcollision
  obtain ⟨i, hi, j, hj, hij, hb⟩ := hcollision
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · let e : CliquePair n := ⟨(i, j), hlt⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [replacementPresence, (hpattern i).mp hi, (hpattern j).mp hj, hb, e]
  · let e : CliquePair n := ⟨(j, i), hlt⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [replacementPresence, (hpattern j).mp hj, (hpattern i).mp hi, hb.symm, e]
theorem ae_replace_pattern_scalar_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {n k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (S : Finset (Fin n)) (b : Fin n → Fin k) (hn : 2 ≤ n)
    (hsupport : ∀ j ≤ k, 0 < restrictedCliquePresence W {y | F y = v} j)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)).restrict
      (patternSet {y | F y = v} S),
      max ((∑ e : CliquePair n,
        replacementChargeCoefficient W {y | F y = v} m
          ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2))) - 1) 0 *
        ∏ e : CliquePair n,
          replacementPresence W {y | F y = v}
            ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2)) = 0 := by
  classical
  let s : Set Ω := {y | F y = v}
  have hvv : ν - ⟪v, v⟫ = 0 := by
    rw [real_inner_self_eq_norm_sq, hv, Real.sq_sqrt hν]
    ring
  have hrepTuple : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ e : CliquePair n,
        shiftedMoment W m (x e.val.1, x e.val.2) =
          ν - ⟪F (x e.val.1), F (x e.val.2)⟫ := by
    apply ae_all_iff.mpr
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ)
      e.val.1 e.val.2 e.property.ne).quasiMeasurePreserving.ae hrep
  have hstruct := ae_pattern_structural W F hF v m (Real.sqrt ν) S
    hzero hnonneg hcomp
  by_cases hinj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≠ b j
  · have hcard : S.card ≤ k := by
      have hinj' : Function.Injective (fun i : S => b i.val) := by
        intro i j hij
        apply Subtype.ext
        by_contra hne
        exact (hinj i.val i.property j.val j.property hne) hij
      simpa using Fintype.card_le_of_injective _ hinj'
    let x₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure μ)
    have hη := ae_pattern_outside_zero W hW F hF v ν m (Real.sqrt ν)
      S hn x₀ (hsupport S.card hcard) hrep hzero hnonneg hcomp hdet
    let ξ := Measure.pi (fun _ : {i : Fin n // i ∈ S} => μ.restrict s)
    let η := Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict sᶜ)
    let e : (Fin n → Ω) ≃ᵐ
        ({i : Fin n // i ∈ S} → Ω) × ({i : Fin n // i ∉ S} → Ω) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Ω) (fun i => i ∈ S)
    have hηprod : ∀ᵐ z ∂ξ.prod η,
        patternOutsideScalar W F v ν m S (patternFill x₀ S z.2) = 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := ξ) (ν := η)).ae hη
    have hηold := (measurePreserving_patternSplit (μ := μ) s S).quasiMeasurePreserving.ae
      hηprod
    filter_upwards [hηold, ae_restrict_of_ae hrepTuple, hstruct]
      with x hg hrepX hsX
    have houtside : patternOutsideScalar W F v ν m S x = 0 := by
      have hcongr := patternOutsideScalar_congr W F v ν m S x
        (patternFill x₀ S (e x).2) (by
          intro i hi
          simp [e, patternFill, hi])
      exact hcongr.trans hg
    rw [replace_scalar_eq_pattern_outside W F v ν m s S x b hsX.1
      hsX.2.1 hvv hrepX hsX.2.2 hinj]
    exact houtside
  · filter_upwards [ae_restrict_mem (show MeasurableSet (patternSet s S) by
      unfold patternSet
      exact MeasurableSet.pi countable_univ (fun i _ => by
        split_ifs <;> [exact hF (measurableSet_singleton v);
          exact (hF (measurableSet_singleton v)).compl]))]
      with x hx
    have hpattern : ∀ i : Fin n, i ∈ S ↔ x i ∈ s := by
      intro i
      have hi := Set.mem_pi.mp hx i (Set.mem_univ i)
      by_cases his : i ∈ S <;> simp [his] at hi ⊢
      · exact hi
      · exact hi
    have hprod := replacement_product_zero_of_label_collision W s S x b hpattern hinj
    rw [hprod, mul_zero]
theorem ae_replace_scalar_zero_fixed_labels {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {n k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (b : Fin n → Fin k) (hn : 2 ≤ n)
    (hsupport : ∀ j ≤ k, 0 < restrictedCliquePresence W {y | F y = v} j)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      max ((∑ e : CliquePair n,
        replacementChargeCoefficient W {y | F y = v} m
          ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2))) - 1) 0 *
        ∏ e : CliquePair n,
          replacementPresence W {y | F y = v}
            ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2)) = 0 := by
  classical
  let s : Set Ω := {y | F y = v}
  have hcover : (⋃ S : Finset (Fin n), patternSet s S) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Finset.univ.filter (fun i => x i ∈ s), ?_⟩
    rw [patternSet, Set.mem_pi]
    intro i _
    by_cases hi : x i ∈ s <;> simp [hi]
  have hpattern : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)).restrict
      (⋃ S : Finset (Fin n), patternSet s S),
      max ((∑ e : CliquePair n,
        replacementChargeCoefficient W s m
          ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2))) - 1) 0 *
        ∏ e : CliquePair n,
          replacementPresence W s
            ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2)) = 0 := by
    rw [ae_restrict_iUnion_iff]
    intro S
    exact ae_replace_pattern_scalar_zero W hW F hF v ν m hν hv S b hn
      hsupport hrep hzero hnonneg hcomp hdet
  simpa only [hcover, Measure.restrict_univ] using hpattern
theorem ae_replace_scalar_zero_all_labels {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {n k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hn : 2 ≤ n)
    (hsupport : ∀ j ≤ k, 0 < restrictedCliquePresence W {y | F y = v} j)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ b : Fin n → Fin k,
        max ((∑ e : CliquePair n,
          replacementChargeCoefficient W {y | F y = v} m
            ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2))) - 1) 0 *
          ∏ e : CliquePair n,
            replacementPresence W {y | F y = v}
              ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2)) = 0 := by
  apply ae_all_iff.mpr
  intro b
  exact ae_replace_scalar_zero_fixed_labels W hW F hF v ν m hν hv b hn
    hsupport hrep hzero hnonneg hcomp hdet
theorem ae_replace_scalar_zero_augmented {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {n k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (hn : 2 ≤ n)
    (hsupport : ∀ j ≤ k, 0 < restrictedCliquePresence W {y | F y = v} j)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ.prod ρ),
      max ((∑ e : CliquePair n,
        replacementChargeCoefficient W {y | F y = v} m
          (z e.val.1, z e.val.2)) - 1) 0 *
        ∏ e : CliquePair n,
          replacementPresence W {y | F y = v}
            (z e.val.1, z e.val.2) = 0 := by
  classical
  let s : Set Ω := {y | F y = v}
  have hs : MeasurableSet s := hF (measurableSet_singleton v)
  let P : (Fin n → Ω) → (Fin n → Fin k) → Prop := fun x b =>
    max ((∑ e : CliquePair n,
      replacementChargeCoefficient W s m
        ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2))) - 1) 0 *
      ∏ e : CliquePair n,
        replacementPresence W s
          ((x e.val.1, b e.val.1), (x e.val.2, b e.val.2)) = 0
  have hP : MeasurableSet {z : (Fin n → Ω) × (Fin n → Fin k) | P z.1 z.2} := by
    exact measurableSet_eq_fun (measurable_replacementScalar_sep W s hs m)
      measurable_const
  have hlabels : ∀ᵐ b ∂Measure.pi (fun _ : Fin n => ρ),
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), P x b :=
    Filter.Eventually.of_forall fun b =>
      ae_replace_scalar_zero_fixed_labels W hW F hF v ν m hν hv b hn
        hsupport hrep hzero hnonneg hcomp hdet
  have hprod : ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => μ)).prod
      (Measure.pi (fun _ : Fin n => ρ)), P z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae hP).mpr ((Measure.ae_ae_comm hP).mpr hlabels)
  have hmap := (measurePreserving_arrowProdEquivProdArrow Ω (Fin k) (Fin n)
    (fun _ => μ) (fun _ => ρ)).quasiMeasurePreserving.ae hprod
  filter_upwards [hmap] with z hz
  exact hz
theorem restrictedCliquePresence_zero (W : Model Ω μ) (s : Set Ω) :
    restrictedCliquePresence W s 0 = 1 := by
  have hset : Set.univ.pi (fun _ : Fin 0 => s) = Set.univ := by
    ext x
    simp [Set.mem_pi]
  simp [restrictedCliquePresence, cliquePresence, cliqueLaw, hset]
theorem fullFeasible_replaceZeroClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (hsupport : ∀ j ≤ k, 0 < restrictedCliquePresence W {y | F y = v} j)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ r, Feasible r (replaceZeroClass W {y | F y = v}
      (hF (measurableSet_singleton v)) m hm ρ) := by
  let s : Set Ω := {y | F y = v}
  have hs : MeasurableSet s := hF (measurableSet_singleton v)
  intro r n hn _
  filter_upwards [ae_integral_replace_violation_eq W s hs m hm ρ n hcomp hdet,
    ae_replace_scalar_zero_augmented W hW F hF v ν m hν hv ρ hn
      hsupport hrep hzero hnonneg hcomp hdet]
    with z hformula hscalar
  have hintegral : (∫ c, violation c ∂cliqueLaw
      (replaceZeroClass W s hs m hm ρ) z) = 0 := hformula.trans hscalar
  have hint : Integrable (violation : (CliquePair n → CappedColor) → ℝ)
      (cliqueLaw (replaceZeroClass W s hs m hm ρ) z) := by
    apply integrableOn_univ.mp
    exact (continuous_violation n).continuousOn.integrableOn_compact isCompact_univ
  exact (integral_eq_zero_iff_of_nonneg (fun c => violation_nonneg c)
    hint).mp hintegral
theorem fullFeasible_replaceZeroClass_of_positive_clique {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hpos : 0 < μ {y | F y = v})
    (hclique : 0 < restrictedCliquePresence W {y | F y = v} k)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (ρ : Measure (Fin k)) [IsProbabilityMeasure ρ]
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ r, Feasible r (replaceZeroClass W {y | F y = v}
      (hF (measurableSet_singleton v)) m hm ρ) := by
  have hsupport : ∀ j ≤ k,
      0 < restrictedCliquePresence W {y | F y = v} j := by
    intro j hjk
    by_cases hj : j = 0
    · subst j
      rw [restrictedCliquePresence_zero]
      norm_num
    · exact restrictedCliquePresence_pos_of_le W {y | F y = v} hpos j k
        (Nat.one_le_iff_ne_zero.mpr hj) hjk hclique
  exact fullFeasible_replaceZeroClass W hW F hF v ν m hν hv hm ρ hsupport
    hrep hzero hnonneg hcomp hdet
end Erdos1017.CappedModel
end
end
-- ZeroClassMeasurablePatch
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open scoped Classical in
def zeroClassPatchColor {k : ℕ} (s : Set Ω) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k)
    (z : (Ω × Ω) × CappedColor) : CappedColor :=
  if z.1.1 ∈ s ∧ z.1.2 ∈ s then
    if L z.1.1 = L z.1.2 then CappedColor.absent else CappedColor.present m hm
  else z.2
theorem measurable_zeroClassPatchColor {k : ℕ} (s : Set Ω)
    (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L) :
    Measurable (zeroClassPatchColor s m hm L) := by
  classical
  unfold zeroClassPatchColor
  have hfirst : Measurable (fun z : (Ω × Ω) × CappedColor => z.1.1) := by
    fun_prop
  have hsecond : Measurable (fun z : (Ω × Ω) × CappedColor => z.1.2) := by
    fun_prop
  exact (measurable_const.ite
    (measurableSet_eq_fun (hL.comp hfirst) (hL.comp hsecond)) measurable_const).ite
      ((hs.preimage hfirst).inter (hs.preimage hsecond)) measurable_snd
omit [MeasurableSpace Ω] in
theorem zeroClassPatchColor_symm {k : ℕ} (s : Set Ω) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k)
    (p : Ω × Ω) (c : CappedColor) :
    zeroClassPatchColor s m hm L (p.swap, c) =
      zeroClassPatchColor s m hm L (p, c) := by
  classical
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · simp [zeroClassPatchColor, hclass, eq_comm]
  · have hswap : ¬(p.2 ∈ s ∧ p.1 ∈ s) := by simpa [and_comm] using hclass
    simp [zeroClassPatchColor, hclass, hswap]
def patchZeroClass {k : ℕ} (W : Model Ω μ) (s : Set Ω)
    (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L) : Model Ω μ :=
  W.edit (zeroClassPatchColor s m hm L)
    (measurable_zeroClassPatchColor s hs m hm L hL)
    (Filter.Eventually.of_forall fun p c => zeroClassPatchColor_symm s m hm L p c)
open scoped Classical in
omit [IsProbabilityMeasure μ] in
theorem patchZeroClass_kernel {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (p : Ω × Ω) :
    (patchZeroClass W s hs m hm L hL).kernel p =
      if p.1 ∈ s ∧ p.2 ∈ s then
        Measure.dirac (if L p.1 = L p.2 then CappedColor.absent
          else CappedColor.present m hm)
      else W.kernel p := by
  classical
  change W.editKernel (zeroClassPatchColor s m hm L) p = _
  rw [DecoratedKernel.editKernel_apply _ _
    (measurable_zeroClassPatchColor s hs m hm L hL)]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · by_cases hlabel : L p.1 = L p.2
    · simp [zeroClassPatchColor, hclass, hlabel, Measure.map_const]
    · simp [zeroClassPatchColor, hclass, hlabel, Measure.map_const]
  · simp [zeroClassPatchColor, hclass]
open scoped Classical in
omit [IsProbabilityMeasure μ] in
theorem patchZeroClass_moment {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (f : CappedColor → ℝ) (p : Ω × Ω) :
    (patchZeroClass W s hs m hm L hL).moment f p =
      if p.1 ∈ s ∧ p.2 ∈ s then
        f (if L p.1 = L p.2 then CappedColor.absent else CappedColor.present m hm)
      else W.moment f p := by
  rw [DecoratedKernel.moment, patchZeroClass_kernel]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · simp [hclass]
  · simp [hclass, DecoratedKernel.moment]
open scoped Classical in
omit [IsProbabilityMeasure μ] in
theorem replacementPresence_eq_patchMoment {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (p : Ω × Ω) :
    replacementPresence W s ((p.1, L p.1), (p.2, L p.2)) =
      (patchZeroClass W s hs m hm L hL).moment CappedColor.adjacency p := by
  rw [replacementPresence, patchZeroClass_moment]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · by_cases hlabel : L p.1 = L p.2
    · simp [hclass, hlabel]
    · simp [hclass, hlabel, CappedColor.present, CappedColor.adjacency]
  · simp [hclass]
open scoped Classical in
omit [IsProbabilityMeasure μ] in
theorem patch_charge_deterministic {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (p : Ω × Ω)
    (hcomp : (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ c ∂(patchZeroClass W s hs m hm L hL).kernel p,
      CappedColor.charge c =
        replacementChargeCoefficient W s m ((p.1, L p.1), (p.2, L p.2)) *
          CappedColor.adjacency c := by
  rw [patchZeroClass_kernel]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · by_cases hlabel : L p.1 = L p.2
    · simp [hclass, hlabel, replacementChargeCoefficient]
    · simp [hclass, hlabel, replacementChargeCoefficient,
        CappedColor.present, CappedColor.charge, CappedColor.adjacency]
  · simpa only [hclass, ↓reduceIte, replacementChargeCoefficient] using
      charge_eq_shifted_plus_multiplier W m p hcomp hdet
theorem ae_integral_patch_violation_eq {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (n : ℕ)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      (∫ c, violation c ∂cliqueLaw (patchZeroClass W s hs m hm L hL) x) =
        max ((∑ e : CliquePair n,
          replacementChargeCoefficient W s m
            ((x e.val.1, L (x e.val.1)),
              (x e.val.2, L (x e.val.2)))) - 1) 0 *
          ∏ e : CliquePair n,
            replacementPresence W s
              ((x e.val.1, L (x e.val.1)),
                (x e.val.2, L (x e.val.2))) := by
  let V := patchZeroClass W s hs m hm L hL
  have hp : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ e : CliquePair n,
        (1 - W.moment CappedColor.adjacency (x e.val.1, x e.val.2)) *
          shiftedMoment W m (x e.val.1, x e.val.2) = 0 ∧
        (∀ᵐ c ∂W.kernel (x e.val.1, x e.val.2),
          shiftedColor m c = shiftedMoment W m (x e.val.1, x e.val.2)) := by
    apply ae_all_iff.mpr
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ)
      e.val.1 e.val.2 e.property.ne).quasiMeasurePreserving.ae (hcomp.and hdet)
  filter_upwards [hp] with x hx
  change (∫ c, colorViolation c ∂Measure.pi
    (fun e : CliquePair n => V.kernel (x e.val.1, x e.val.2))) = _
  rw [integral_colorViolation_of_deterministic_charge
    (fun e : CliquePair n => V.kernel (x e.val.1, x e.val.2))
    (fun e => replacementChargeCoefficient W s m
      ((x e.val.1, L (x e.val.1)), (x e.val.2, L (x e.val.2))))
    (fun e => patch_charge_deterministic W s hs m hm L hL _ (hx e).1 (hx e).2)]
  change max ((∑ e : CliquePair n,
      replacementChargeCoefficient W s m
        ((x e.val.1, L (x e.val.1)), (x e.val.2, L (x e.val.2)))) - 1) 0 *
      ∏ e : CliquePair n,
        (patchZeroClass W s hs m hm L hL).moment CappedColor.adjacency
          (x e.val.1, x e.val.2) = _
  simp_rw [← replacementPresence_eq_patchMoment W s hs m hm L hL]
theorem fullFeasible_patchZeroClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L)
    (hsupport : ∀ j ≤ k, 0 < restrictedCliquePresence W {y | F y = v} j)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ r, Feasible r (patchZeroClass W {y | F y = v}
      (hF (measurableSet_singleton v)) m hm L hL) := by
  let s : Set Ω := {y | F y = v}
  have hs : MeasurableSet s := hF (measurableSet_singleton v)
  intro r n hn _
  filter_upwards [ae_integral_patch_violation_eq W s hs m hm L hL n hcomp hdet,
    ae_replace_scalar_zero_all_labels W hW F hF v ν m hν hv hn
      hsupport hrep hzero hnonneg hcomp hdet]
    with x hformula hscalar
  have hintegral : (∫ c, violation c ∂cliqueLaw
      (patchZeroClass W s hs m hm L hL) x) = 0 :=
    hformula.trans (hscalar (fun i => L (x i)))
  have hint : Integrable (violation : (CliquePair n → CappedColor) → ℝ)
      (cliqueLaw (patchZeroClass W s hs m hm L hL) x) := by
    apply integrableOn_univ.mp
    exact (continuous_violation n).continuousOn.integrableOn_compact isCompact_univ
  exact (integral_eq_zero_iff_of_nonneg (fun c => violation_nonneg c) hint).mp hintegral
theorem fullFeasible_patchZeroClass_of_positive_clique {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [BorelSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {k : ℕ} (W : Model Ω μ) (hW : ∀ r, Feasible r W)
    (F : Ω → H) (hF : Measurable F) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hpos : 0 < μ {y | F y = v})
    (hclique : 0 < restrictedCliquePresence W {y | F y = v} k)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ r, Feasible r (patchZeroClass W {y | F y = v}
      (hF (measurableSet_singleton v)) m hm L hL) := by
  have hsupport : ∀ j ≤ k,
      0 < restrictedCliquePresence W {y | F y = v} j := by
    intro j hjk
    by_cases hj : j = 0
    · subst j
      rw [restrictedCliquePresence_zero]
      norm_num
    · exact restrictedCliquePresence_pos_of_le W {y | F y = v} hpos j k
        (Nat.one_le_iff_ne_zero.mpr hj) hjk hclique
  exact fullFeasible_patchZeroClass W hW F hF v ν m hν hv hm L hL hsupport
    hrep hzero hnonneg hcomp hdet
end Erdos1017.CappedModel
end
end
-- ZeroClassPatchMoments
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def patchLabelMass {k : ℕ} (s : Set Ω) (L : Ω → Fin k) (i : Fin k) : ℝ :=
  μ.real (s ∩ L ⁻¹' {i})
theorem patch_same_label_mass {k : ℕ} (s : Set Ω) (hs : MeasurableSet s)
    (L : Ω → Fin k) (hL : Measurable L) :
    (μ.prod μ).real {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 = L p.2} =
      ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2 := by
  classical
  let cell : Fin k → Set Ω := fun i => s ∩ L ⁻¹' {i}
  have hcell (i : Fin k) : MeasurableSet (cell i) :=
    hs.inter (hL (measurableSet_singleton i))
  have hset : {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 = L p.2} =
      ⋃ i : Fin k, (cell i) ×ˢ (cell i) := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_inter_iff,
      mem_preimage, mem_singleton_iff, cell]
    constructor
    · rintro ⟨hp1, hp2, heq⟩
      exact ⟨L p.1, ⟨hp1, rfl⟩, ⟨hp2, heq.symm⟩⟩
    · rintro ⟨i, ⟨hp1, hi⟩, ⟨hp2, hj⟩⟩
      exact ⟨hp1, hp2, hi.trans hj.symm⟩
  have hd : Pairwise (fun i j : Fin k =>
      Disjoint ((cell i) ×ˢ (cell i)) ((cell j) ×ˢ (cell j))) := by
    intro i j hij
    rw [disjoint_left]
    intro p hi hj
    exact hij (hi.1.2.symm.trans hj.1.2)
  rw [hset, measureReal_iUnion_fintype hd (fun i => (hcell i).prod (hcell i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [measureReal_prod_prod]
  simp only [patchLabelMass, cell, pow_two]
theorem patch_distinct_label_mass {k : ℕ} (s : Set Ω) (hs : MeasurableSet s)
    (L : Ω → Fin k) (hL : Measurable L) :
    (μ.prod μ).real {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 ≠ L p.2} =
      (μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2 := by
  let t : Set (Ω × Ω) := {p | L p.1 = L p.2}
  have ht : MeasurableSet t :=
    measurableSet_eq_fun (hL.comp measurable_fst) (hL.comp measurable_snd)
  have hsplit := measureReal_inter_add_sdiff (μ := μ.prod μ) (s := s ×ˢ s) ht
  have hsame : (s ×ˢ s) ∩ t =
      {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 = L p.2} := by
    ext p
    simp [t, and_assoc]
  have hdiff : (s ×ˢ s) \ t =
      {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 ≠ L p.2} := by
    ext p
    simp [t, and_assoc]
  rw [hsame, hdiff, patch_same_label_mass s hs L hL,
    measureReal_prod_prod] at hsplit
  nlinarith
theorem integral_patch_internal_color {k : ℕ} (s : Set Ω)
    (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L) (f : CappedColor → ℝ) :
    (∫ p in s ×ˢ s,
      f (if L p.1 = L p.2 then CappedColor.absent else CappedColor.present m hm)
        ∂μ.prod μ) =
      f CappedColor.absent * (∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) +
        f (CappedColor.present m hm) *
          ((μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) := by
  classical
  let t : Set (Ω × Ω) := {p | L p.1 = L p.2}
  have ht : MeasurableSet t :=
    measurableSet_eq_fun (hL.comp measurable_fst) (hL.comp measurable_snd)
  have hsame : ((μ.prod μ).restrict (s ×ˢ s)).real t =
      ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2 := by
    rw [measureReal_restrict_apply ht]
    have heq : t ∩ (s ×ˢ s) =
        {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 = L p.2} := by
      ext p
      simp [t, and_comm, and_left_comm]
    rw [heq, patch_same_label_mass s hs L hL]
  have hdiff : ((μ.prod μ).restrict (s ×ˢ s)).real tᶜ =
      (μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2 := by
    rw [measureReal_restrict_apply ht.compl]
    have heq : tᶜ ∩ (s ×ˢ s) =
        {p : Ω × Ω | p.1 ∈ s ∧ p.2 ∈ s ∧ L p.1 ≠ L p.2} := by
      ext p
      simp [t, and_comm, and_left_comm]
    rw [heq, patch_distinct_label_mass s hs L hL]
  calc
    (∫ p in s ×ˢ s,
      f (if L p.1 = L p.2 then CappedColor.absent else CappedColor.present m hm)
        ∂μ.prod μ) =
        ∫ p, t.piecewise (fun _ => f CappedColor.absent)
          (fun _ => f (CappedColor.present m hm)) p
          ∂(μ.prod μ).restrict (s ×ˢ s) := by
            apply integral_congr_ae
            filter_upwards with p
            by_cases h : L p.1 = L p.2 <;> simp [Set.piecewise, t, h]
    _ = _ := by
      rw [integral_piecewise ht
        (integrable_const (f CappedColor.absent)).integrableOn
        (integrable_const (f (CappedColor.present m hm))).integrableOn]
      simp only [setIntegral_const, smul_eq_mul, hsame, hdiff]
      ring
theorem integral_moment_patchZeroClass {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L) (f : C(CappedColor, ℝ)) :
    (∫ p, (patchZeroClass W s hs m hm L hL).moment f p ∂μ.prod μ) =
      (∫ p, W.moment f p ∂μ.prod μ) +
        f CappedColor.absent * (∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) +
        f (CappedColor.present m hm) *
          ((μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) -
        ∫ p in s ×ˢ s, W.moment f p ∂μ.prod μ := by
  classical
  let g : Ω × Ω → ℝ := W.moment f
  let internal : Ω × Ω → ℝ := fun p =>
    f (if L p.1 = L p.2 then CappedColor.absent else CappedColor.present m hm)
  have hlabel : MeasurableSet {p : Ω × Ω | L p.1 = L p.2} :=
    measurableSet_eq_fun (hL.comp measurable_fst) (hL.comp measurable_snd)
  have hism : StronglyMeasurable internal := by
    have hc : Measurable (fun p : Ω × Ω =>
        if L p.1 = L p.2 then CappedColor.absent else CappedColor.present m hm) :=
      measurable_const.ite hlabel measurable_const
    exact (f.continuous.measurable.comp hc).stronglyMeasurable
  have hibound (p : Ω × Ω) : ‖internal p‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hii : Integrable internal (μ.prod μ) :=
    Integrable.of_bound hism.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall hibound)
  have hgsm : StronglyMeasurable g :=
    W.stronglyMeasurable_moment f.continuous.stronglyMeasurable
  have hgbound (p : Ω × Ω) : ‖g p‖ ≤ ‖f‖ := by
    change ‖∫ c, f c ∂W.kernel p‖ ≤ ‖f‖
    have h := norm_integral_le_of_norm_le_const
      (μ := W.kernel p)
      (Filter.Eventually.of_forall fun c => f.norm_coe_le_norm c)
    simpa using h
  have hgi : Integrable g (μ.prod μ) :=
    Integrable.of_bound hgsm.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall hgbound)
  have hadd := integral_add_compl (hs.prod hs) hgi
  calc
    (∫ p, (patchZeroClass W s hs m hm L hL).moment f p ∂μ.prod μ) =
        ∫ p, (s ×ˢ s).piecewise internal g p ∂μ.prod μ := by
          apply integral_congr_ae
          filter_upwards with p
          rw [patchZeroClass_moment]
          rfl
    _ = (∫ p in s ×ˢ s, internal p ∂μ.prod μ) +
        ∫ p in (s ×ˢ s)ᶜ, g p ∂μ.prod μ :=
      integral_piecewise (hs.prod hs) hii.integrableOn hgi.integrableOn
    _ = _ := by
      rw [integral_patch_internal_color s hs m hm L hL f]
      change _ = (∫ p, g p ∂μ.prod μ) + _ + _ - ∫ p in s ×ˢ s, g p ∂μ.prod μ
      linarith
theorem density_patchZeroClass {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L) :
    density (patchZeroClass W s hs m hm L hL) = density W +
      ((μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) / 2 -
        (∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ) / 2 := by
  have h := integral_moment_patchZeroClass W s hs m hm L hL
    ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩
  change (∫ p, (patchZeroClass W s hs m hm L hL).moment CappedColor.adjacency p
      ∂μ.prod μ) =
    (∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ) +
      0 * (∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) +
      1 * ((μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) -
      ∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ at h
  unfold density
  rw [h]
  ring
theorem objective_patchZeroClass {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L) :
    objective (patchZeroClass W s hs m hm L hL) = objective W +
      m * ((μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) / 2 -
        (∫ p in s ×ˢ s, W.moment CappedColor.charge p ∂μ.prod μ) / 2 := by
  have h := integral_moment_patchZeroClass W s hs m hm L hL
    ⟨CappedColor.charge, CappedColor.continuous_charge⟩
  change (∫ p, (patchZeroClass W s hs m hm L hL).moment CappedColor.charge p
      ∂μ.prod μ) =
    (∫ p, W.moment CappedColor.charge p ∂μ.prod μ) +
      0 * (∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) +
      m * ((μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) -
      ∫ p in s ×ˢ s, W.moment CappedColor.charge p ∂μ.prod μ at h
  unfold objective
  rw [h]
  ring
theorem density_objective_patchZeroClass_eq {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L)
    (hmatch : (μ.real s) ^ 2 -
      ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2 =
        ∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ)
    (hcharge : ∀ᵐ p ∂(μ.prod μ).restrict (s ×ˢ s),
      W.moment CappedColor.charge p = m * W.moment CappedColor.adjacency p) :
    density (patchZeroClass W s hs m hm L hL) = density W ∧
      objective (patchZeroClass W s hs m hm L hL) = objective W := by
  have hchargeIntegral : (∫ p in s ×ˢ s, W.moment CappedColor.charge p ∂μ.prod μ) =
      m * ∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae hcharge
  constructor
  · rw [density_patchZeroClass, hmatch]
    ring
  · rw [objective_patchZeroClass, hchargeIntegral, hmatch]
    ring
end Erdos1017.CappedModel
end
end
-- ZeroClassPatchStructure
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem ae_shiftedMoment_zero_on_featureFiber {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Model Ω μ) (F : Ω → H) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫) :
    ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ {x | F x = v} ∧ p.2 ∈ {x | F x = v} →
        shiftedMoment W m p = 0 := by
  filter_upwards [hrep] with p hp hclass
  rw [hp, hclass.1, hclass.2, real_inner_self_eq_norm_sq, hv,
    Real.sq_sqrt hν]
  ring
omit [IsProbabilityMeasure μ] in
theorem shiftedMoment_patchZeroClass_ae_eq {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ s ∧ p.2 ∈ s → shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ,
      shiftedMoment (patchZeroClass W s hs m hm L hL) m p =
        shiftedMoment W m p := by
  filter_upwards [hzero] with p hp
  change (patchZeroClass W s hs m hm L hL).moment (shiftedColor m) p = _
  rw [patchZeroClass_moment]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · rw [ite_eq_left hclass, hp hclass]
    by_cases hlabel : L p.1 = L p.2
    · simp [hlabel, shiftedColor]
    · simp [hlabel, shiftedColor, CappedColor.present,
        CappedColor.charge, CappedColor.adjacency]
  · simp [hclass, shiftedMoment]
omit [IsProbabilityMeasure μ] in
theorem patchZeroClass_preserves_shifted_geometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (W : Model Ω μ) (F : Ω → H) (v : H) (ν m : ℝ)
    (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (hs : MeasurableSet {x | F x = v})
    (hrep : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    (∀ᵐ p ∂μ.prod μ,
      shiftedMoment (patchZeroClass W {x | F x = v} hs m hm L hL) m p =
        ν - ⟪F p.1, F p.2⟫) ∧
    (∀ᵐ p ∂μ.prod μ,
      shiftedMoment (patchZeroClass W {x | F x = v} hs m hm L hL) m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2) ∧
    (∀ᵐ p ∂μ.prod μ,
      0 ≤ shiftedMoment (patchZeroClass W {x | F x = v} hs m hm L hL) m p) := by
  have heq := shiftedMoment_patchZeroClass_ae_eq W {x | F x = v} hs m hm L hL
    (ae_shiftedMoment_zero_on_featureFiber W F v ν m hν hv hrep)
  constructor
  · filter_upwards [heq, hrep] with p hp hrepP
    exact hp.trans hrepP
  constructor
  · filter_upwards [heq, hzero] with p hp hzeroP
    rw [hp]
    exact hzeroP
  · filter_upwards [heq, hnonneg] with p hp hnonnegP
    rw [hp]
    exact hnonnegP
omit [IsProbabilityMeasure μ] in
theorem patchZeroClass_complementary {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ,
      (1 - (patchZeroClass W s hs m hm L hL).moment
        CappedColor.adjacency p) *
          shiftedMoment (patchZeroClass W s hs m hm L hL) m p = 0 := by
  classical
  filter_upwards [hcomp] with p hp
  rw [patchZeroClass_moment]
  change (1 - (if p.1 ∈ s ∧ p.2 ∈ s then
      CappedColor.adjacency (if L p.1 = L p.2 then CappedColor.absent
        else CappedColor.present m hm)
      else W.moment CappedColor.adjacency p)) *
    (patchZeroClass W s hs m hm L hL).moment (shiftedColor m) p = 0
  rw [patchZeroClass_moment]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · by_cases hlabel : L p.1 = L p.2
    · simp [hclass, hlabel, shiftedColor]
    · simp [hclass, hlabel, shiftedColor, CappedColor.present,
        CappedColor.charge, CappedColor.adjacency]
  · simpa [hclass, shiftedMoment] using hp
omit [IsProbabilityMeasure μ] in
theorem patchZeroClass_shifted_deterministic {k : ℕ} (W : Model Ω μ)
    (s : Set Ω) (hs : MeasurableSet s) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (L : Ω → Fin k) (hL : Measurable L)
    (hdet : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂(patchZeroClass W s hs m hm L hL).kernel p,
        shiftedColor m c = shiftedMoment (patchZeroClass W s hs m hm L hL) m p := by
  filter_upwards [hdet] with p hp
  rw [patchZeroClass_kernel]
  by_cases hclass : p.1 ∈ s ∧ p.2 ∈ s
  · rw [ite_eq_left hclass]
    change ∀ᵐ c ∂Measure.dirac (if L p.1 = L p.2 then CappedColor.absent
      else CappedColor.present m hm),
        shiftedColor m c = (patchZeroClass W s hs m hm L hL).moment (shiftedColor m) p
    rw [patchZeroClass_moment, ite_eq_left hclass]
    simp
  · rw [ite_eq_right hclass]
    change ∀ᵐ c ∂W.kernel p,
      shiftedColor m c = (patchZeroClass W s hs m hm L hL).moment (shiftedColor m) p
    rw [patchZeroClass_moment, ite_eq_right hclass]
    exact hp
omit [IsProbabilityMeasure μ] in
theorem restrictedCliquePresence_patchZeroClass_eq_of_disjoint {k : ℕ}
    (W : Model Ω μ) (s : Set Ω) (hs : MeasurableSet s)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (L : Ω → Fin k) (hL : Measurable L)
    (t : Set Ω) (ht : MeasurableSet t) (hdisj : Disjoint s t) (j : ℕ) :
    restrictedCliquePresence (patchZeroClass W s hs m hm L hL) t j =
      restrictedCliquePresence W t j := by
  have hno {x : Ω} (hx : x ∈ t) : x ∉ s := by
    intro hxs
    exact (Set.disjoint_left.mp hdisj hxs hx)
  have hpi : MeasurableSet (Set.univ.pi (fun _ : Fin j => t)) :=
    MeasurableSet.pi countable_univ (fun _ _ => ht)
  have hLaw (x : Fin j → Ω) (hx : x ∈ Set.univ.pi (fun _ : Fin j => t)) :
      cliqueLaw (patchZeroClass W s hs m hm L hL) x = cliqueLaw W x := by
    unfold cliqueLaw DecoratedKernel.sampleLaw
    congr 1
    funext e
    rw [patchZeroClass_kernel]
    have hxt : x e.val.1 ∈ t := Set.mem_pi.mp hx _ (Set.mem_univ _)
    simp [hno hxt]
  unfold restrictedCliquePresence
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hpi] with x hx
  rw [hLaw x hx]
end Erdos1017.CappedModel
end
end
-- AtomlessZeroClassPatch
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem exists_atomless_zeroClass_patch_of_density_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [MeasurableSingletonClass H] [BorelSpace H]
    [OpensMeasurableSpace H] [SecondCountableTopology H]
    (W : Model Ω μ) (hW : FullFeasible W) (F : Ω → H) (hF : Measurable F)
    (v : H) (ν m : ℝ) (hν : 0 ≤ ν) (hv : ‖v‖ = Real.sqrt ν)
    (hm : m ∈ Icc (-3 : ℝ) 1) (k : ℕ) (hk : 0 < k)
    (hpos : 0 < μ {x | F x = v})
    (hclique : 0 < restrictedCliquePresence W {x | F x = v} k)
    (hbound : (∫ p in {x | F x = v} ×ˢ {x | F x = v},
      W.moment CappedColor.adjacency p ∂μ.prod μ) /
      (μ.real {x | F x = v}) ^ 2 ≤ 1 - 1 / (k : ℝ))
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∃ (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
      (L : Ω → Fin k) (hL : Measurable L),
      MeasurePreserving L (ProbabilityTheory.cond μ {x | F x = v})
        (MultipartiteDensityRealization.labelLaw a ha hsum) ∧
      (∀ i, patchLabelMass (μ := μ) {x | F x = v} L i = μ.real {x | F x = v} * a i) ∧
      ((μ.real {x | F x = v}) ^ 2 -
        ∑ i, (patchLabelMass (μ := μ) {x | F x = v} L i) ^ 2 =
          ∫ p in {x | F x = v} ×ˢ {x | F x = v}, W.moment CappedColor.adjacency p ∂μ.prod μ) ∧
      FullFeasible (patchZeroClass W {x | F x = v} (hF (measurableSet_singleton v)) m hm L hL) ∧
      density (patchZeroClass W {x | F x = v} (hF (measurableSet_singleton v)) m hm L hL) = density W ∧
      objective (patchZeroClass W {x | F x = v} (hF (measurableSet_singleton v)) m hm L hL) = objective W := by
  let s : Set Ω := {x | F x = v}
  have hs : MeasurableSet s := hF (measurableSet_singleton v)
  let A := ∫ p in s ×ˢ s, W.moment CappedColor.adjacency p ∂μ.prod μ
  let q := A / (μ.real s) ^ 2
  have hmass : 0 < μ.real s := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ s)
  have hden : (μ.real s) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hmass)
  have hq0 : 0 ≤ q := by
    dsimp [q, A]
    apply div_nonneg
    · exact integral_nonneg (fun p => (adjacency_moment_mem W p).1)
    · exact sq_nonneg _
  obtain ⟨a, ha, hsum, hsquare, _⟩ :=
    MultipartiteDensityRealization.exists_part_masses k hk q hq0 hbound
  obtain ⟨L, hLmap, hlabelmass⟩ := exists_atomless_class_labels_of_masses s hs hpos hk a ha hsum
  have hL : Measurable L := hLmap.measurable
  have hlabelmass (i : Fin k) : patchLabelMass (μ := μ) s L i = μ.real s * a i := hlabelmass i
  have hsumsq : (∑ i, (patchLabelMass (μ := μ) s L i) ^ 2) =
      (μ.real s) ^ 2 * ∑ i, (a i) ^ 2 := by
    simp_rw [hlabelmass, mul_pow]
    rw [Finset.mul_sum]
  have hAeq : A = (μ.real s) ^ 2 * q := by
    dsimp [q]
    exact (div_mul_cancel₀ A hden).symm.trans (mul_comm _ _)
  have hmatch : (μ.real s) ^ 2 - ∑ i, (patchLabelMass (μ := μ) s L i) ^ 2 = A := by
    rw [hsumsq, hsquare]
    nlinarith [hAeq]
  have hzeroClass := ae_shiftedMoment_zero_on_featureFiber W F v ν m hν hv hrep
  have hcharge : ∀ᵐ p ∂(μ.prod μ).restrict (s ×ˢ s),
      W.moment CappedColor.charge p = m * W.moment CappedColor.adjacency p := by
    filter_upwards [ae_restrict_mem (hs.prod hs), ae_restrict_of_ae hzeroClass] with p hp hz
    have hM : shiftedMoment W m p = 0 := hz hp
    rw [shiftedMoment_eq] at hM
    linarith
  have hfull := fullFeasible_patchZeroClass_of_positive_clique W hW F hF v ν m hν hv hpos hclique
    hm L hL hrep hzero hnonneg hcomp hdet
  have hmean := density_objective_patchZeroClass_eq W s hs m hm L hL hmatch hcharge
  exact ⟨a, ha, hsum, L, hL, hLmap, hlabelmass, hmatch, hfull, hmean.1, hmean.2⟩
end Erdos1017.CappedModel
end
end
