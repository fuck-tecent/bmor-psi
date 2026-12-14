import Conjectures.Erdos.P1017.Part031

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MultipartiteHeadPrice
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Classical
namespace Erdos1017.MultipartiteHeadPrice
open PhysicalPrimal PhysicalCliqueRepresentative
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
abbrev headLaw (μ : Measure Ω) (I : Set Ω) : Measure Ω := cellLaw μ I
def normalizedRemainder (μ : Measure Ω) (I J : Set Ω) (t : ℝ) : Measure Ω :=
  (ENNReal.ofReal t)⁻¹ • μ.restrict (I ∪ J)ᶜ
def headPrice (W : CappedModel.Model Ω μ) (I J : Set Ω) : ℝ :=
  ∫ p, CappedModel.chargeKernel W p.1 p.2 ∂(headLaw μ I).prod (headLaw μ J)
theorem measure_eq_of_real_mass {I : Set Ω} {t : ℝ} (hI : μ.real I = t) :
    μ I = ENNReal.ofReal t := by
  rw [← hI, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ I)]
theorem normalized_vertices {I J : Set Ω} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hdis : Disjoint I J) {t : ℝ} (hmI : μ.real I = t) (hmJ : μ.real J = t) :
    headLaw μ I + headLaw μ J + normalizedRemainder μ I J t = (ENNReal.ofReal t)⁻¹ • μ := by
  rw [headLaw, headLaw, cellLaw, cellLaw, measure_eq_of_real_mass hmI, measure_eq_of_real_mass hmJ,
    normalizedRemainder, ← smul_add, ← smul_add, ← Measure.restrict_union hdis hJ,
    Measure.restrict_add_restrict_compl (hI.union hJ)]
theorem remainder_mass {I J : Set Ω} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hdis : Disjoint I J) {t : ℝ} (hmI : μ.real I = t) (hmJ : μ.real J = t) :
    μ.real (I ∪ J)ᶜ = 1 - 2 * t := by
  have h := measureReal_add_measureReal_compl (μ := μ) (hI.union hJ)
  rw [measureReal_union hdis hJ, hmI, hmJ, probReal_univ] at h
  linarith
theorem normalizedRemainder_finite (I J : Set Ω) {t : ℝ} (ht : 0 < t) :
    IsFiniteMeasure (normalizedRemainder μ I J t) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')
theorem normalizedRemainder_mass {I J : Set Ω} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hdis : Disjoint I J) {t : ℝ} (ht : 0 < t) (hmI : μ.real I = t) (hmJ : μ.real J = t) :
    (normalizedRemainder μ I J t).real univ = (1 - 2 * t) / t := by
  simp only [normalizedRemainder, measureReal_def, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le]
  rw [show (μ (I ∪ J)ᶜ).toReal = 1 - 2 * t from remainder_mass hI hJ hdis hmI hmJ]
  ring
theorem normalizedRemainder_mass_le_one {I J : Set Ω} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hdis : Disjoint I J) {t : ℝ} (ht : 1 / 3 < t) (hmI : μ.real I = t) (hmJ : μ.real J = t) :
    normalizedRemainder μ I J t univ ≤ 1 := by
  have htpos : 0 < t := by linarith
  have := normalizedRemainder_finite (μ := μ) I J htpos
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mp
  change (normalizedRemainder μ I J t).real univ ≤ 1
  rw [normalizedRemainder_mass hI hJ hdis htpos hmI hmJ]
  exact (div_le_one htpos).mpr (by linarith)
omit [IsProbabilityMeasure μ] in
theorem normalizedRemainder_absolutelyContinuous (I J : Set Ω) (t : ℝ) :
    normalizedRemainder μ I J t ≪ μ := Measure.absolutelyContinuous_restrict.smul_left _
omit [IsProbabilityMeasure μ] in
theorem ae_mem_headLaw {I : Set Ω} (hI : MeasurableSet I) : ∀ᵐ x ∂headLaw μ I, x ∈ I :=
  Measure.ae_smul_measure (ae_restrict_mem hI) _
omit [IsProbabilityMeasure μ] in
theorem ae_mem_normalizedRemainder (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) (t : ℝ) :
    ∀ᵐ x ∂normalizedRemainder μ I J t, x ∈ (I ∪ J)ᶜ :=
  Measure.ae_smul_measure (ae_restrict_mem (hI.union hJ).compl) _
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem physicalCharge_eq_tupleCharge {n : ℕ} (Y : Ω → Ω → ℝ) (v : Fin n → Ω) :
    charge (Function.uncurry Y) v = FiniteArity.tupleCharge Y v := by
  classical
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then Y (v i) (v j) else 0) =
      ∑ ij : PairIndex n, Y (v ij.val.1) (v ij.val.2) := by
    rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
      if ij.1 ≠ ij.2 then Y (v ij.1) (v ij.2) else 0), ← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
      (fun ij => Y (v ij.1) (v ij.2))
  simp only [ne_eq, ite_not] at hsum
  unfold charge FiniteArity.tupleCharge FiniteArity.pairCharge
    FiniteArity.crossSum
  exact congrArg (fun x : ℝ => x / 2) hsum.symm
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem scalar_objective_le_head_price
    (G : Ω × Ω → Bool) (hG : Measurable G) (hGsym : ∀ p, G p.swap = G p)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (hYsym : ∀ p, Y p.swap = Y p)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ p, |Y p| ≤ b) (hupper : ∀ p, Y p ≤ 1)
    (hzero : ∀ p, G p = false → Y p = 0)
    (htests : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Clique G v → charge Y v ≤ 1)
    {I J : Set Ω} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hdis : Disjoint I J)
    {t : ℝ} (ht : 1 / 3 < t) (hmI : μ.real I = t) (hmJ : μ.real J = t)
    (hrowI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → (G p = true ↔ p.2 ∉ I))
    (hrowJ : ∀ᵐ p ∂μ.prod μ, p.1 ∈ J → (G p = true ↔ p.2 ∉ J)) :
    (∫ p, Y p ∂μ.prod μ) / 2 ≤
      t ^ 2 - t * (3 * t - 1) * (1 - ∫ p, Y p ∂(headLaw μ I).prod (headLaw μ J)) := by
  classical
  have htpos : 0 < t := by linarith
  have hI0 : μ I ≠ 0 := by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmI
    linarith
  have hJ0 : μ J ≠ 0 := by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmJ
    linarith
  let σ₁ := headLaw μ I
  let σ₂ := headLaw μ J
  let η := normalizedRemainder μ I J t
  let E : Set (Ω × Ω) := {p | G p = true}
  let c := (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t)⁻¹
  have : IsProbabilityMeasure σ₁ := cellLaw_probability μ I hI0
  have : IsProbabilityMeasure σ₂ := cellLaw_probability μ J hJ0
  have : IsFiniteMeasure η := normalizedRemainder_finite I J htpos
  have hη : η univ ≤ 1 := normalizedRemainder_mass_le_one hI hJ hdis ht hmI hmJ
  have hσ₁ : σ₁ ≪ μ := cellLaw_absolutelyContinuous μ I
  have hσ₂ : σ₂ ≪ μ := cellLaw_absolutelyContinuous μ J
  have hηac : η ≪ μ := normalizedRemainder_absolutelyContinuous I J t
  have hE : MeasurableSet E := hG (measurableSet_singleton true)
  have hEsym : Prod.swap ⁻¹' E = E := by
    ext p
    change G p.swap = true ↔ G p = true
    rw [hGsym]
  have rowI (τ : Measure Ω) [IsFiniteMeasure τ] (hτ : τ ≪ μ) :
      ∀ᵐ p ∂σ₁.prod τ, G p = true ↔ p.2 ∉ I := by
    filter_upwards [(hσ₁.prod hτ).ae_le hrowI,
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_headLaw hI)] with p hp hi
    exact hp hi
  have rowJ (τ : Measure Ω) [IsFiniteMeasure τ] (hτ : τ ≪ μ) :
      ∀ᵐ p ∂σ₂.prod τ, G p = true ↔ p.2 ∉ J := by
    filter_upwards [(hσ₂.prod hτ).ae_le hrowJ,
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_headLaw hJ)] with p hp hj
    exact hp hj
  have h₁₁ : ∀ᵐ p ∂σ₁.prod σ₁, p ∉ E := by
    filter_upwards [rowI σ₁ hσ₁, Measure.quasiMeasurePreserving_snd.ae (ae_mem_headLaw hI)]
      with p hp hi
    exact fun he => (hp.mp he) hi
  have h₂₂ : ∀ᵐ p ∂σ₂.prod σ₂, p ∉ E := by
    filter_upwards [rowJ σ₂ hσ₂, Measure.quasiMeasurePreserving_snd.ae (ae_mem_headLaw hJ)]
      with p hp hj
    exact fun he => (hp.mp he) hj
  have h₁₂ : ∀ᵐ p ∂σ₁.prod σ₂, p ∈ E := by
    filter_upwards [rowI σ₂ hσ₂, Measure.quasiMeasurePreserving_snd.ae (ae_mem_headLaw hJ)]
      with p hp hj
    exact hp.mpr (fun hi => disjoint_left.mp hdis hi hj)
  have h₁R : ∀ᵐ p ∂σ₁.prod η, p ∈ E := by
    filter_upwards [rowI η hηac,
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_normalizedRemainder I J hI hJ t)] with p hp hr
    exact hp.mpr (fun hi => hr (Or.inl hi))
  have h₂R : ∀ᵐ p ∂σ₂.prod η, p ∈ E := by
    filter_upwards [rowJ η hηac,
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_normalizedRemainder I J hI hJ t)] with p hp hr
    exact hp.mpr (fun hj => hr (Or.inr hj))
  let ρ := TwoCenterPhysicalSlack.laws σ₁ σ₂ η E
  have hfeas := TwoCenterPhysicalSlack.laws_feasible σ₁ σ₂ η hη E hE hEsym h₁₁ h₂₂ h₁₂ h₁R h₂R
  have hvertices : σ₁ + σ₂ + η = (ENNReal.ofReal t)⁻¹ • μ :=
    normalized_vertices hI hJ hdis hmI hmJ
  have hbalance : occupation ρ = c • graphDemand μ E := by
    rw [hfeas.2.2.2, hvertices, graphDemand, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.restrict_smul, Measure.restrict_smul, smul_smul]
    rfl
  have hc : c ≠ ⊤ := by
    exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr htpos).ne')
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr htpos).ne')
  have hdemandAC : c • graphDemand μ E ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict.smul_left c
  have hlicensed (n : ℕ) : ∀ᵐ v ∂ρ n, charge Y v ≤ 1 := by
    have hpairs (i j : Fin n) (hij : i ≠ j) :
        (ρ n).map (fun v => (v i, v j)) ≪ μ.prod μ := by
      apply Measure.AbsolutelyContinuous.trans _ hdemandAC
      apply Measure.absolutelyContinuous_of_le
      rw [← hbalance]
      exact (pair_le_orderOccupation n (ρ n) ⟨(i, j), hij⟩).trans
        (Measure.le_sum (fun n => orderOccupation n (ρ n)) n)
    filter_upwards [hfeas.2.2.1 n,
      ae_charge_le_of_pair_marginals μ hG hY b hb hbound htests (ρ n) hpairs] with v hv ht
    exact ht hv
  have hi (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable Y ν := by
    exact Integrable.of_bound hY.aestronglyMeasurable b
      (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hbound p))
  have hD : TwoCenterPhysicalSlack.demand σ₁ σ₂ η E = c • graphDemand μ E :=
    (TwoCenterPhysicalSlack.laws_occupation σ₁ σ₂ η hη E hE hEsym).symm.trans hbalance
  have : IsFiniteMeasure (TwoCenterPhysicalSlack.demand σ₁ σ₂ η E) := by
    unfold TwoCenterPhysicalSlack.demand
    infer_instance
  have hbare := TwoCenterPhysicalSlack.objective_le_bare_slack σ₁ σ₂ η hη E hE hEsym Y
    (hi _) (hi _) (hi _) hlicensed
  have hYedges : (∫ p, Y p ∂graphDemand μ E) = ∫ p, Y p ∂μ.prod μ := by
    rw [graphDemand, ← integral_indicator hE]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by
      by_cases hg : G p = true
      · exact indicator_of_mem (show p ∈ E from hg) _
      · have hz := hzero p (Bool.eq_false_iff.mpr hg)
        simp only [indicator_of_notMem (show p ∉ E from hg), hz])
  have hpairMean : TwoCenterPhysicalSlack.headPairMean σ₁ σ₂ Y = ∫ p, Y p ∂σ₁.prod σ₂ := by
    have hs : (∫ p, Y p ∂σ₂.prod σ₁) = ∫ p, Y p ∂σ₁.prod σ₂ := by
      simpa only [hYsym] using (integral_prod_swap (μ := σ₁) (ν := σ₂) Y)
    rw [TwoCenterPhysicalSlack.headPairMean, hs]
    ring
  have hcval : c.toReal = 1 / t ^ 2 := by
    simp only [c, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal htpos.le]
    ring
  rw [hD, integral_smul_measure, hcval, smul_eq_mul, hYedges, hpairMean] at hbare
  have hscaled := mul_le_mul_of_nonneg_left hbare (sq_nonneg t)
  have hid : t ^ 2 * (1 / t ^ 2 * (∫ p, Y p ∂μ.prod μ) / 2) = (∫ p, Y p ∂μ.prod μ) / 2 := by
    field_simp
  rw [hid] at hscaled
  have hT : (∫ p, Y p ∂σ₁.prod σ₂) ≤ 1 := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using
      integral_mono_ae (hi (σ₁.prod σ₂)) (integrable_const (1 : ℝ)) (Eventually.of_forall hupper)
  have hp0 := mul_le_mul_of_nonneg_left (TwoCenterPhysicalSlack.bareProbability_lower_bound η E) (sq_nonneg t)
  have hcoefficient : t ^ 2 * (1 - η.real univ) = t * (3 * t - 1) := by
    rw [normalizedRemainder_mass hI hJ hdis htpos hmI hmJ]
    field_simp
    ring
  rw [hcoefficient] at hp0
  have himprove := mul_le_mul_of_nonneg_right hp0 (sub_nonneg.mpr hT)
  nlinarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem headPrice_le_one (W : CappedModel.Model Ω μ) (I J : Set Ω)
    (hI : μ I ≠ 0) (hJ : μ J ≠ 0) : headPrice W I J ≤ 1 := by
  have : IsProbabilityMeasure (headLaw μ I) := cellLaw_probability μ I hI
  have : IsProbabilityMeasure (headLaw μ J) := cellLaw_probability μ J hJ
  have hac := (cellLaw_absolutelyContinuous μ I).prod (cellLaw_absolutelyContinuous μ J)
  have hmeas : StronglyMeasurable (fun p : Ω × Ω => CappedModel.chargeKernel W p.1 p.2) :=
    W.stronglyMeasurable_moment CappedColor.continuous_charge.measurable.stronglyMeasurable
  have hi : Integrable (fun p : Ω × Ω => CappedModel.chargeKernel W p.1 p.2)
      ((headLaw μ I).prod (headLaw μ J)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 3 (hac.ae_le (CappedModel.chargeKernel_bound W))
  have hu : ∀ᵐ p ∂(headLaw μ I).prod (headLaw μ J), CappedModel.chargeKernel W p.1 p.2 ≤ 1 :=
    Eventually.of_forall (fun p => (CappedModel.charge_moment_le_adjacency W p).trans
      (CappedModel.adjacency_moment_mem W p).2)
  simpa only [headPrice, integral_const, probReal_univ, smul_eq_mul, mul_one] using
    integral_mono_ae hi (integrable_const (1 : ℝ)) hu
section Multipartite
variable {ι : Type*} [Countable ι]
local instance headPriceOptionMeasurable : MeasurableSpace (Option ι) := ⊤
def partitionAdj (q : Ω → Option ι) (p : Ω × Ω) : Bool :=
  decide (q p.1 ≠ q p.2 ∨ q p.1 = none)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] in
theorem measurable_partitionAdj (q : Ω → Option ι) (hq : Measurable q) : Measurable (partitionAdj q) :=
  (measurable_of_countable (fun p : Option ι × Option ι => decide (p.1 ≠ p.2 ∨ p.1 = none))).comp
    ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd))
omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω] [Countable ι] in
theorem partitionAdj_symm (q : Ω → Option ι) (x y : Ω) : partitionAdj q (x, y) = partitionAdj q (y, x) := by
  by_cases he : q x = q y
  · simp only [partitionAdj, he, ne_eq, not_true_eq_false, false_or]
  · simp only [partitionAdj, he, Ne.symm he, ne_eq, not_false_eq_true, true_or, decide_true]
omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω] [Countable ι] in
theorem partitionAdj_head_row (q : Ω → Option ι) (i : ι) (p : Ω × Ω)
    (hi : p.1 ∈ q ⁻¹' {some i}) :
    partitionAdj q p = true ↔ p.2 ∉ q ⁻¹' {some i} := by
  change q p.1 = some i at hi
  change decide (q p.1 ≠ q p.2 ∨ q p.1 = none) = true ↔ q p.2 ≠ some i
  rw [hi]
  simp only [Option.some_ne_none, or_false, decide_eq_true_eq]
  exact ne_comm
theorem objective_le_two_head_price (W : CappedModel.Model Ω μ) (hW : CappedModel.FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q) (i j : ι) (hij : i ≠ j)
    {t : ℝ} (ht : 1 / 3 < t) (hmI : μ.real (q ⁻¹' {some i}) = t)
    (hmJ : μ.real (q ⁻¹' {some j}) = t)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0) :
    CappedModel.objective W ≤ t ^ 2 - t * (3 * t - 1) *
      (1 - headPrice W (q ⁻¹' {some i}) (q ⁻¹' {some j})) := by
  let G := partitionAdj q
  have hG : Measurable G := measurable_partitionAdj q hq
  have hGsym : ∀ x y, G (x, y) = G (y, x) := partitionAdj_symm q
  have hAbool : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.adjacency p = if G p = true then 1 else 0 := by
    simpa only [G, partitionAdj, decide_eq_true_eq] using hA
  obtain ⟨Y, hY, hYsym, hbound, hzero, hYe, htests⟩ :=
    CappedModel.BinaryRepresentative.exists_scalar_representative W hW G hG hGsym hAbool
  have hI := hq (measurableSet_singleton (some i))
  have hJ := hq (measurableSet_singleton (some j))
  have hdis : Disjoint (q ⁻¹' {some i}) (q ⁻¹' {some j}) :=
    disjoint_left.mpr (fun x hx hy => hij (Option.some.inj (hx.symm.trans hy)))
  have hphys : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), Clique G v → charge Y v ≤ 1 := by
    intro n _
    filter_upwards [htests n] with v hv hc
    change charge (Function.uncurry (fun x y => Y (x, y))) v ≤ 1
    rw [physicalCharge_eq_tupleCharge]
    exact hv hc
  have hscalar := scalar_objective_le_head_price G hG (fun p => hGsym p.2 p.1) Y hY
    (fun p => hYsym p.2 p.1) 3 (by norm_num)
    (fun p => abs_le.mpr ⟨(hbound p).1, (hbound p).2.trans (by norm_num)⟩)
    (fun p => (hbound p).2) hzero hphys hI hJ hdis ht hmI hmJ
    (Eventually.of_forall (partitionAdj_head_row q i))
    (Eventually.of_forall (partitionAdj_head_row q j))
  have hI0 : μ (q ⁻¹' {some i}) ≠ 0 := by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmI
    linarith
  have hJ0 : μ (q ⁻¹' {some j}) ≠ 0 := by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmJ
    linarith
  have : IsProbabilityMeasure (headLaw μ (q ⁻¹' {some i})) := cellLaw_probability μ _ hI0
  have : IsProbabilityMeasure (headLaw μ (q ⁻¹' {some j})) := cellLaw_probability μ _ hJ0
  have hhead := ((cellLaw_absolutelyContinuous μ (q ⁻¹' {some i})).prod
    (cellLaw_absolutelyContinuous μ (q ⁻¹' {some j}))).ae_le hYe
  rw [integral_congr_ae hYe, integral_congr_ae hhead] at hscalar
  exact hscalar
end Multipartite
end Erdos1017.MultipartiteHeadPrice
end
end
-- SelectedTwoCenterHeadPrice
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def currentHeadPrice (R : S.ReverseRecovery) (r u : S.I) : ℝ :=
  MultipartiteHeadPrice.headPrice R.isFullReverseFlow.endpoint
    (S.collapsedPartLabel ⁻¹' {some r}) (S.collapsedPartLabel ⁻¹' {some u})
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem currentHeadPrice_le_one (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r u : S.I) (hr : r ∈ R.plateau) (hu : u ∈ R.plateau) :
    R.currentHeadPrice r u ≤ 1 := by
  have := R.isFullReverseFlow.endpoint_probability
  have hmr := (R.classMass_eq_iff hW r).mpr hr
  have hmu := (R.classMass_eq_iff hW u).mpr hu
  have hr0 : missingFlowEndpointLaw μ R.flow (S.collapsedPartLabel ⁻¹' {some r}) ≠ 0 := by
    intro hz
    change (missingFlowEndpointLaw μ R.flow).real (S.collapsedPartLabel ⁻¹' {some r}) = R.height at hmr
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmr
    linarith [R.height_pos]
  have hu0 : missingFlowEndpointLaw μ R.flow (S.collapsedPartLabel ⁻¹' {some u}) ≠ 0 := by
    intro hz
    change (missingFlowEndpointLaw μ R.flow).real (S.collapsedPartLabel ⁻¹' {some u}) = R.height at hmu
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmu
    linarith [R.height_pos]
  exact MultipartiteHeadPrice.headPrice_le_one R.isFullReverseFlow.endpoint _ _ hr0 hu0
theorem two_center_parameters (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hcard : R.plateau.card = 2)
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    0 < -m ∧ -m < 1 ∧ 1 / 3 < R.height ∧ R.height ≤ 1 / 2 := by
  have hs := hW.strict_gap_structure hd hgap
  have hm : 0 < -m := neg_pos.mpr hs.multiplier_neg
  have hplateau : ∀ r ∈ R.plateau, S.reverseClassMass R.flow r = R.height :=
    fun r hr => (R.classMass_eq_iff hW r).mpr hr
  have hmass := R.isFullReverseFlow.plateau_mass_bounds hW hd hgap R.plateau R.height hplateau
  have hcount := R.card_lt_two_div_neg_multiplier hW hd hgap
  rw [hcard] at hmass hcount
  norm_num only [Nat.cast_ofNat] at hmass hcount
  have hmul := (lt_div_iff₀ hm).mp hcount
  have hell : -m < 1 := by linarith
  have hbudget := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau R.height
    (R.classMass_le hW) hplateau
  rw [hcard] at hbudget
  norm_num only [Nat.cast_ofNat] at hbudget
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hplain : 2 * (c - m * d) + m ≤ 2 * (1 + m) * R.height ^ 2 := by
    nlinarith [hbudget.1, hbudget.2]
  have ht := TwoCenterHeadPrice.one_third_lt_of_intercept R.height_pos.le
    (show 0 < 1 + m by linarith) hintercept hplain
  exact ⟨hm, hell, ht, by linarith [hmass.1]⟩
theorem two_center_objective_bound (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r u : S.I) (hru : r ≠ u) (hr : r ∈ R.plateau)
    (hu : u ∈ R.plateau) (ht : 1 / 3 < R.height) :
    objective R.isFullReverseFlow.endpoint ≤ R.height ^ 2 - R.height * (3 * R.height - 1) *
      (1 - R.currentHeadPrice r u) := by
  have := R.isFullReverseFlow.endpoint_probability
  have : NullSingletonClass (missingFlowEndpointLaw μ R.flow) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  apply MultipartiteHeadPrice.objective_le_two_head_price R.isFullReverseFlow.endpoint
    (R.isFullReverseFlow.endpoint_fullFeasible hW.full) S.collapsedPartLabel
    S.measurable_collapsedPartLabel r u hru ht
    ((R.classMass_eq_iff hW r).mpr hr) ((R.classMass_eq_iff hW u).mpr hu)
  filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
  by_cases he : S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
  · simpa only [he, ite_true] using hp
  · simpa only [he, ite_false] using hp
theorem current_head_price_lower_bound (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hcard : R.plateau.card = 2)
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (r u : S.I) (hru : r ≠ u) (hr : r ∈ R.plateau) (hu : u ∈ R.plateau) :
    -m + 2 * (2 * (c - m * d) + m) ≤ R.currentHeadPrice r u := by
  obtain ⟨_, hell, ht, htop⟩ := R.two_center_parameters hW hd hgap hcard hintercept
  have hcost := R.two_center_objective_bound hW hd hgap r u hru hr hu ht
  have hplateau : ∀ v ∈ R.plateau, S.reverseClassMass R.flow v = R.height :=
    fun v hv => (R.classMass_eq_iff hW v).mpr hv
  have hmissing := (R.isFullReverseFlow.plateau_mass_bounds hW hd hgap R.plateau R.height hplateau).2
  rw [hcard] at hmissing
  norm_num only [Nat.cast_ofNat] at hmissing
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hmissingCost := mul_le_mul_of_nonpos_left hmissing hm.le
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hhead : 2 * (c - m * d) + m ≤ 2 * (1 - -m) * R.height ^ 2 -
      2 * R.height * (3 * R.height - 1) * (1 - R.currentHeadPrice r u) := by
    nlinarith
  apply TwoCenterHeadPrice.head_price_lower_bound ht htop hell
    (R.currentHeadPrice_le_one hW r u hr hu)
  · simpa only [sub_neg_eq_add] using hintercept
  · exact hhead
omit [StandardBorelSpace Ω] [MeasurableEq Ω] in
private theorem integral_cellLaw_prod_of_const (ν : Measure Ω) [IsProbabilityMeasure ν]
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) (hI0 : ν I ≠ 0) (hJ0 : ν J ≠ 0)
    (Y : Ω × Ω → ℝ) (k : ℝ)
    (hconst : ∀ᵐ p ∂ν.prod ν, p.1 ∈ I → p.2 ∈ J → Y p = k) :
    (∫ p, Y p ∂(MultipartiteHeadPrice.headLaw ν I).prod (MultipartiteHeadPrice.headLaw ν J)) = k := by
  have := PhysicalCliqueRepresentative.cellLaw_probability ν I hI0
  have := PhysicalCliqueRepresentative.cellLaw_probability ν J hJ0
  have hc := ((PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous ν I).prod
    (PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous ν J)).ae_le hconst
  have heq : Y =ᵐ[(MultipartiteHeadPrice.headLaw ν I).prod (MultipartiteHeadPrice.headLaw ν J)]
      fun _ => k := by
    filter_upwards [hc,
      Measure.quasiMeasurePreserving_fst.ae (MultipartiteHeadPrice.ae_mem_headLaw (μ := ν) hI),
      Measure.quasiMeasurePreserving_snd.ae (MultipartiteHeadPrice.ae_mem_headLaw (μ := ν) hJ)]
      with p hp hi hj
    exact hp hi hj
  rw [integral_congr_ae heq]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem current_head_price_eq_original (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (r u : S.I) (hr : r ∈ R.plateau) (hu : u ∈ R.plateau) :
    R.currentHeadPrice r u = MultipartiteHeadPrice.headPrice W
      (S.collapsedPartLabel ⁻¹' {some r}) (S.collapsedPartLabel ⁻¹' {some u}) := by
  have := R.isFullReverseFlow.endpoint_probability
  let ν := missingFlowEndpointLaw μ R.flow
  have hν : ν ≪ μ := by
    change μ.withDensity _ ≪ μ
    exact withDensity_absolutelyContinuous _ _
  have hIr := S.hfibers r.val r.property
  have hIu := S.hfibers u.val u.property
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hx => hx.symm)
  obtain ⟨q, _, _, _, hcross⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ r.val u.val
    hIr.2.1 hIu.2.1 hIr.2.2.2 hIu.2.2.2 (shiftedKernel_measurable W m)
    (adjacencyKernel_measurable W) (chargeKernel_measurable W) hsym hW.moment_mem
  let k := q + m * (if 0 < q then 1 else 0)
  have hy : ∀ᵐ p ∂μ.prod μ, p.1 ∈ {x | S.ρ x = r.val} → p.2 ∈ {x | S.ρ x = u.val} →
      chargeKernel W p.1 p.2 = k := by
    have h := hcross.mono (fun _ hp => hp.2.2)
    rw [Measure.prod_restrict] at h
    exact ((ae_restrict_iff' (hIr.1.prod hIu.1)).mp h).mono (fun _ hp hi hj => hp ⟨hi, hj⟩)
  have hmr := (R.classMass_eq_iff hW r).mpr hr
  have hmu := (R.classMass_eq_iff hW u).mpr hu
  rw [reverseClassMass, S.collapsedPartLabel_fiber] at hmr hmu
  have hνr : ν {x | S.ρ x = r.val} ≠ 0 := by
    intro hz
    change ν.real {x | S.ρ x = r.val} = R.height at hmr
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmr
    linarith [R.height_pos]
  have hνu : ν {x | S.ρ x = u.val} ≠ 0 := by
    intro hz
    change ν.real {x | S.ρ x = u.val} = R.height at hmu
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hmu
    linarith [R.height_pos]
  have hcurrent := integral_cellLaw_prod_of_const ν _ _ hIr.1 hIu.1 hνr hνu
    (fun p => chargeKernel W p.1 p.2) k ((hν.prod hν).ae_le hy)
  have horiginal := integral_cellLaw_prod_of_const μ _ _ hIr.1 hIu.1 hIr.2.1.ne' hIu.2.1.ne'
    (fun p => chargeKernel W p.1 p.2) k hy
  rw [currentHeadPrice, MultipartiteHeadPrice.headPrice, MultipartiteHeadPrice.headPrice,
    S.collapsedPartLabel_fiber, S.collapsedPartLabel_fiber]
  exact hcurrent.trans horiginal.symm
theorem original_head_price_lower_bound (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hcard : R.plateau.card = 2)
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (r u : S.I) (hru : r ≠ u) (hr : r ∈ R.plateau) (hu : u ∈ R.plateau) :
    -m + 2 * (2 * (c - m * d) + m) ≤ MultipartiteHeadPrice.headPrice W
      (S.collapsedPartLabel ⁻¹' {some r}) (S.collapsedPartLabel ⁻¹' {some u}) := by
  have h := R.current_head_price_lower_bound hW hd hgap hcard hintercept r u hru hr hu
  rwa [R.current_head_price_eq_original hW r u hr hu] at h
theorem exists_original_head_price_lower_bound (R : S.ReverseRecovery) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hcard : R.plateau.card = 2)
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    ∃ r u : S.I, r ≠ u ∧ R.plateau = {r, u} ∧
      -m + 2 * (2 * (c - m * d) + m) ≤ MultipartiteHeadPrice.headPrice W
        (S.collapsedPartLabel ⁻¹' {some r}) (S.collapsedPartLabel ⁻¹' {some u}) := by
  obtain ⟨r, u, hru, hp⟩ := Finset.card_eq_two.mp hcard
  refine ⟨r, u, hru, hp, R.original_head_price_lower_bound hW hd hgap hcard hintercept r u hru ?_ ?_⟩
  · rw [hp]; exact Finset.mem_insert_self r {u}
  · rw [hp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedHeadPeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
def IsCommonForwardPeak (S : SelectedHighLowStructure W m) (d c : ℝ) (r : S.I) : Prop :=
  ∀ q, S.IsFullForwardFlow q → 0 < S.forwardClassMass q r ∧
    ForwardPeak.massPeak (S.forwardClassMass q) = S.forwardClassMass q r ∧
    ForwardPeak.IsSeparatedPeak (S.forwardClassMass q) (forwardPeakGap d c m) r
theorem ae_neutral_not_zeroRelation (S : SelectedHighLowStructure W m) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.N → p ∉ actualZeroRelation W m S.ρ := by
  have hmeas : MeasurableSet {p : Ω × Ω |
      p.1 ∈ S.N → p ∉ actualZeroRelation W m S.ρ} := by
    convert (S.hpartition.2.2.1.preimage measurable_fst).compl.union
      (measurableSet_actualZeroRelation W m S.ρ S.hρ).compl using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
    tauto
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  filter_upwards [S.hneutral] with x hx
  by_cases hN : x ∈ S.N
  · have hn : ∀ᵐ y ∂μ, (x, y) ∉ actualZeroRelation W m S.ρ := by
      exact (ae_iff.mpr (by simpa only [not_not] using hx hN))
    exact hn.mono (fun _ hy _ => hy)
  · exact Eventually.of_forall (fun _ hi => False.elim (hN hi))
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem neutral_atom_adjacency (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val then 0 else 1 := by
  have hf := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hN
  have hz := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp
    (S.root_row_zero_on_fiber r)
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  filter_upwards [S.ae_neutral_not_zeroRelation,
    Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hz,
    S.ae_kernel_eq_fiber_row r.val r.property, hW.moment_mem, hs]
    with p hn hf hz hr hk hg hpr
  change adjacencyKernel W p.1 p.2 = if 0 < shiftedKernel W m p.1 p.2 then 1 else 0 at hg
  by_cases hsame : S.ρ p.2 = r.val
  · have hzero : shiftedKernel W m p.1 p.2 = 0 := (hr hpr).trans (hz hsame)
    rw [hg, hzero]
    simp only [lt_irrefl, ite_false, hsame, ite_true]
  · have hpos : 0 < shiftedKernel W m p.1 p.2 := by
      apply lt_of_le_of_ne hk.1
      intro he
      exact hn (hf hpr) ⟨he.symm, fun h => hsame (h.symm.trans hpr)⟩
    rw [hg]
    simp only [hpos, ite_true, hsame, ite_false]
namespace ReverseRecovery
variable {S : SelectedHighLowStructure W m} (R : S.ReverseRecovery)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem common_peak_head_neutral (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hpeak : S.IsCommonForwardPeak d c r) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N := by
  rcases S.eligibleReverseAtom_low_or_neutral r (R.plateau_eligible r hr) with hL | hN
  · have hp := (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).1
    rw [S.forwardFlow_isFullForwardFlow.classMass_eq_zero_of_low r hL] at hp
    exact False.elim (lt_irrefl _ hp)
  · exact hN
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
theorem reverse_marginals_zero_on_neutral (r : S.I)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ, S.ρ x = r.val →
      MissingFlow.receipt μ R.flow x = 0 ∧ MissingFlow.supply μ R.flow x = 0 := by
  have hf := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hN
  filter_upwards [hf, R.isFullReverseFlow.receipt_zero_off_low, R.isFullReverseFlow.supply]
    with x hf hr hs hx
  have hn := hf hx
  have hL : x ∉ S.L := fun h => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 h hn
  have hH : x ∉ S.H := fun h => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 h hn
  exact ⟨hr hL, hs.trans (indicator_of_notMem hH _)⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem common_peak_head_mass (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hpeak : S.IsCommonForwardPeak d c r) :
    μ.real {x | S.ρ x = r.val} = R.height := by
  have hm := R.reverse_marginals_zero_on_neutral r (R.common_peak_head_neutral r hr hpeak)
  have he := MissingFlow.endpoint_real_set_eq_original R.flow R.isFullReverseFlow.integrable
    R.isFullReverseFlow.nonnegative R.isFullReverseFlow.supply_le_one
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
    (hm.mono (fun _ h hx => (h hx).1)) (hm.mono (fun _ h hx => (h hx).2))
  have ht := (R.classMass_eq_iff hW r).mpr hr
  rw [reverseClassMass, S.collapsedPartLabel_fiber r, he] at ht
  exact ht
theorem common_peak_head_square_budget (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c r)
    (hcard : R.plateau.card = 2) :
    2 * (c - m * d) + m ≤ 2 * (1 + m) * (μ.real {x | S.ρ x = r.val}) ^ 2 := by
  have hb := R.isFullReverseFlow.plateau_budget hW hd hgap R.plateau R.height
    (R.classMass_le hW) (fun i hi => (R.classMass_eq_iff hW i).mpr hi)
  rw [hcard] at hb
  norm_num only [Nat.cast_ofNat] at hb
  rw [R.common_peak_head_mass r hr hW hpeak]
  nlinarith [R.isFullReverseFlow.energy_nonnegative hW hd hgap]
theorem common_peak_head_adjacency (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c r) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val then 0 else 1 :=
  S.neutral_atom_adjacency r hW hd hgap (R.common_peak_head_neutral r hr hpeak)
theorem common_peak_head_mass_sq_lower (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c r)
    (hcard : R.plateau.card = 2)
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m) :
    (2 * (c - m * d) + m) / (2 * (1 + m)) ≤
      (μ.real {x | S.ρ x = r.val}) ^ 2 := by
  have hp := R.two_center_parameters hW hd hgap hcard hintercept
  apply (div_le_iff₀ (show 0 < 2 * (1 + m) by linarith [hp.2.1])).mpr
  nlinarith only [R.common_peak_head_square_budget r hr hW hd hgap hpeak hcard]
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CappedMaximizerSequences
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem capValue_tendsto_of_growing_cutoff (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (d : ℝ) (hd : d ∈ Set.Icc 0 (1 / 2)) :
    Tendsto (fun n => capValue Ω μ (r n) d) atTop (𝓝 (FractionalGraph.densityLimit d)) := by
  have herr : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := (herr.eventually (gt_mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (eventually_ge_atTop (s + 2)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := capValue_error_bound (μ := μ) s (r n) (hN n hn) d hd
  rw [Real.dist_eq, abs_of_nonneg hlo]
  exact hhi.trans_lt hs
theorem capValue_tendsto_of_density_cutoff (r : ℕ → ℕ) (d : ℕ → ℝ) (d₀ : ℝ)
    (hr : Tendsto r atTop atTop) (hd : ∀ n, d n ∈ Set.Icc 0 (1 / 2))
    (hlim : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => capValue Ω μ (r n) (d n)) atTop (𝓝 (FractionalGraph.densityLimit d₀)) := by
  have hd₀ : d₀ ∈ Set.Icc 0 (1 / 2) :=
    isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hd)
  have hzero : Tendsto (fun n => capValue Ω μ (r n) (d n) - capValue Ω μ (r n) d₀) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _)
      (fun n => capValue_abs_sub_le (μ := μ) (r n) (d n) d₀ (hd n) hd₀)
    simpa using ((hlim.sub_const d₀).abs.const_mul 3)
  simpa only [sub_add_cancel, zero_add] using
    hzero.add (capValue_tendsto_of_growing_cutoff (μ := μ) r hr d₀ hd₀)
end Erdos1017.CappedModel
end
end
-- KernelPositiveGap
section
noncomputable section
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem map_mem_positiveSpectralSubspace (S : E →L[ℝ] E) (x : E)
    (hx : x ∈ positiveSpectralSubspace S) : S x ∈ positiveSpectralSubspace S := by
  have hle : positiveSpectralSubspace S ≤ (positiveSpectralSubspace S).comap S.toLinearMap := by
    apply iSup_le
    intro σ
    apply iSup_le
    intro hσ y hy
    change S y ∈ positiveSpectralSubspace S
    have hSy : S y = σ • y := Module.End.mem_eigenspace_iff.mp hy
    have hsub : Module.End.eigenspace S.toLinearMap σ ≤ positiveSpectralSubspace S :=
      le_iSup_of_le σ (le_iSup_of_le hσ le_rfl)
    rw [hSy]
    exact (positiveSpectralSubspace S).smul_mem σ (hsub hy)
  exact hle hx
variable [CompleteSpace E]
theorem quadratic_le_positive_projection (S : E →L[ℝ] E) (hcompact : IsCompactOperator S)
    (hsym : S.toLinearMap.IsSymmetric) [FiniteDimensional ℝ (positiveSpectralSubspace S)]
    (x : E) :
    ⟪S x, x⟫ ≤ ⟪S ((positiveSpectralSubspace S).orthogonalProjectionOnto x : E),
      ((positiveSpectralSubspace S).orthogonalProjectionOnto x : E)⟫ := by
  let P := positiveSpectralSubspace S
  let y := P.starProjection x
  let z := x - y
  have hy : y ∈ P := P.starProjection_apply_mem x
  have hz : z ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
  have hcross : ⟪S y, z⟫ = 0 :=
    (Submodule.mem_orthogonal P z).mp hz (S y) (map_mem_positiveSpectralSubspace S y hy)
  have hcross' : ⟪S z, y⟫ = 0 := by
    calc
      _ = ⟪z, S y⟫ := hsym z y
      _ = ⟪S y, z⟫ := real_inner_comm _ _
      _ = 0 := hcross
  have hx : x = y + z := by dsimp [z]; abel
  have hform : ⟪S x, x⟫ = ⟪S y, y⟫ + ⟪S z, z⟫ := by
    calc
      _ = ⟪S (y + z), y + z⟫ := congrArg (fun w => ⟪S w, w⟫) hx
      _ = _ := by simp only [map_add, inner_add_left, inner_add_right, hcross, hcross']; ring
  have hnonpos := quadratic_nonpos_on_positive_orthogonal S hcompact hsym z hz
  change ⟪S x, x⟫ ≤ ⟪S y, y⟫
  linarith
theorem positive_subspace_coercive_of_coercive_plane
    (S : E →L[ℝ] E) (hcompact : IsCompactOperator S) (hsym : S.toLinearMap.IsSymmetric)
    [FiniteDimensional ℝ (positiveSpectralSubspace S)]
    (hindex : Module.finrank ℝ (positiveSpectralSubspace S) ≤ 2)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2)
    (η : ℝ) (hη : 0 < η) (hcoercive : ∀ x ∈ W, η * ‖x‖ ^ 2 ≤ ⟪S x, x⟫) :
    ∀ y ∈ positiveSpectralSubspace S, η * ‖y‖ ^ 2 ≤ ⟪S y, y⟫ := by
  let P := positiveSpectralSubspace S
  let C : W →ₗ[ℝ] P := P.orthogonalProjectionOnto.toLinearMap.comp W.subtype
  have hzero (x : W) (hx : C x = 0) : x = 0 := by
    by_contra hx0
    have hxE : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hpositive : 0 < ⟪S (x : E), (x : E)⟫ :=
      (mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr hxE))).trans_le (hcoercive x x.property)
    change P.orthogonalProjectionOnto (x : E) = 0 at hx
    have hq := quadratic_le_positive_projection S hcompact hsym (x : E)
    change ⟪S (x : E), (x : E)⟫ ≤ ⟪S (P.orthogonalProjectionOnto (x : E) : E),
      (P.orthogonalProjectionOnto (x : E) : E)⟫ at hq
    rw [hx] at hq
    have hnonpos : ⟪S (x : E), (x : E)⟫ ≤ 0 := by
      simpa only [Submodule.coe_zero, map_zero, inner_zero_left] using hq
    exact (not_le_of_gt hpositive) hnonpos
  have hinj : Function.Injective C := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank ℝ P ≤ 2 at hindex
  have heqdim : Module.finrank ℝ W = Module.finrank ℝ P := by omega
  have hsurj : Function.Surjective C :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heqdim).mp hinj
  intro y hy
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hproj : (P.orthogonalProjectionOnto (x : E) : E) = y := congrArg Subtype.val hx
  have hnorm : ‖y‖ ≤ ‖(x : E)‖ := by
    have h := P.norm_orthogonalProjectionOnto_apply_le (x : E)
    change ‖(P.orthogonalProjectionOnto (x : E) : E)‖ ≤ ‖(x : E)‖ at h
    rwa [hproj] at h
  have hnormsq : ‖y‖ ^ 2 ≤ ‖(x : E)‖ ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg (x : E)]
  have hq := quadratic_le_positive_projection S hcompact hsym (x : E)
  change ⟪S (x : E), (x : E)⟫ ≤ ⟪S (P.orthogonalProjectionOnto (x : E) : E),
    (P.orthogonalProjectionOnto (x : E) : E)⟫ at hq
  rw [hproj] at hq
  exact (mul_le_mul_of_nonneg_left hnormsq hη.le).trans ((hcoercive x x.property).trans hq)
theorem positive_eigenvalue_ge_of_coercive_plane
    (S : E →L[ℝ] E) (hcompact : IsCompactOperator S) (hsym : S.toLinearMap.IsSymmetric)
    [FiniteDimensional ℝ (positiveSpectralSubspace S)]
    (hindex : Module.finrank ℝ (positiveSpectralSubspace S) ≤ 2)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2)
    (η : ℝ) (hη : 0 < η) (hcoercive : ∀ x ∈ W, η * ‖x‖ ^ 2 ≤ ⟪S x, x⟫)
    (σ : ℝ) (hσ : 0 < σ) (w : E) (hw : w ≠ 0) (heigen : S w = σ • w) : η ≤ σ := by
  have hsub : Module.End.eigenspace S.toLinearMap σ ≤ positiveSpectralSubspace S :=
    le_iSup_of_le σ (le_iSup_of_le hσ le_rfl)
  have hmem : w ∈ positiveSpectralSubspace S := hsub (Module.End.mem_eigenspace_iff.mpr heigen)
  have hq := positive_subspace_coercive_of_coercive_plane S hcompact hsym hindex W hdim η hη hcoercive w hmem
  rw [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq] at hq
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))).mp hq
theorem eventually_positive_eigenvalue_gap_of_tendsto
    {T : E →L[ℝ] E} {S : ℕ → E →L[ℝ] E}
    (hlim : Filter.Tendsto S Filter.atTop (nhds T))
    (hcompact : ∀ n, IsCompactOperator (S n)) (hsym : ∀ n, (S n).toLinearMap.IsSymmetric)
    (hfinite : ∀ n, FiniteDimensional ℝ (positiveSpectralSubspace (S n)))
    (hindex : ∀ n, Module.finrank ℝ (positiveSpectralSubspace (S n)) ≤ 2)
    (hlimit : ¬(FiniteDimensional ℝ (positiveSpectralSubspace T) ∧
      Module.finrank ℝ (positiveSpectralSubspace T) ≤ 1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in Filter.atTop,
      ∀ (σ : ℝ), 0 < σ → ∀ w : E, w ≠ 0 → S n w = σ • w → η ≤ σ := by
  have hcompactT := isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hcompact)
  have hsymT := symmetric_of_tendsto hlim hsym
  obtain ⟨W, hfiniteW, hdim, η, hη, hpersist⟩ :=
    two_dimensional_positive_subspace_persists hlim hcompactT hsymT hlimit
  let := hfiniteW
  refine ⟨η, hη, hpersist.mono ?_⟩
  intro n hn σ hσ w hw heigen
  let := hfinite n
  exact positive_eigenvalue_ge_of_coercive_plane (S n) (hcompact n) (hsym n) (hindex n)
    W hdim η hη hn σ hσ w hw heigen
end Erdos1017.KernelOperator
end
end
-- CappedPositiveGap
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_meanzero_eigenvector_with_gap_of_coercive_plane
    (V : Model Ω μ) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel V m x y ∂μ) = ν)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m))]
    (hindex : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ≤ 2)
    (P : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ P] (hdim : Module.finrank ℝ P = 2)
    (η : ℝ) (hη : 0 < η)
    (hcoercive : ∀ x ∈ P, η * ‖x‖ ^ 2 ≤ ⟪shiftedOperator V m x, x⟫) :
    ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧ 0 < σ ∧
      η ≤ σ ∧ shiftedOperator V m w = σ • w := by
  have hcompact : IsCompactOperator (shiftedOperator V m) := KernelOperator.operator_isCompact _ _ _ _
  have hsym : (shiftedOperator V m).toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric _ _ _ _
    filter_upwards [shiftedMoment_symm V m] with p hp
    exact hp.symm
  have hpositive : ∀ x ∈ P, x ≠ 0 → 0 < ⟪shiftedOperator V m x, x⟫ := by
    intro x hx hx0
    exact (mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr hx0))).trans_le (hcoercive x hx)
  have htwo : 2 ≤ Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) := by
    have h := KernelOperator.positive_subspace_finrank_le_index (shiftedOperator V m) hcompact hsym P hpositive
    rwa [hdim] at h
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := exists_positive_meanzero_eigenvector V m ν hrow htwo
  exact ⟨w, σ, hw, hmean, hσ,
    KernelOperator.positive_eigenvalue_ge_of_coercive_plane (shiftedOperator V m) hcompact hsym hindex
      P hdim η hη hcoercive σ hσ w hw heigen, heigen⟩
theorem exists_eventual_meanzero_eigenvalue_gap_of_tendsto
    (V : ℕ → Model Ω μ) (m ν : ℕ → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hlim : Filter.Tendsto (fun n => shiftedOperator (V n) (m n)) Filter.atTop (nhds T))
    (hrow : ∀ n, ∀ᵐ x ∂μ, (∫ y, shiftedKernel (V n) (m n) x y ∂μ) = ν n)
    (hfinite : ∀ n, FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (V n) (m n))))
    (hindex : ∀ n, Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (V n) (m n))) ≤ 2)
    (hlimit : ¬(FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace T) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace T) ≤ 1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in Filter.atTop,
      ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧ 0 < σ ∧
        η ≤ σ ∧ shiftedOperator (V n) (m n) w = σ • w := by
  have hcompact (n : ℕ) : IsCompactOperator (shiftedOperator (V n) (m n)) :=
    KernelOperator.operator_isCompact _ _ _ _
  have hsym (n : ℕ) : (shiftedOperator (V n) (m n)).toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric _ _ _ _
    filter_upwards [shiftedMoment_symm (V n) (m n)] with p hp
    exact hp.symm
  have hcompactT := isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hcompact)
  have hsymT := KernelOperator.symmetric_of_tendsto hlim hsym
  obtain ⟨P, hfiniteP, hdim, η, hη, hpersist⟩ :=
    KernelOperator.two_dimensional_positive_subspace_persists hlim hcompactT hsymT hlimit
  let := hfiniteP
  refine ⟨η, hη, hpersist.mono ?_⟩
  intro n hn
  let := hfinite n
  exact exists_meanzero_eigenvector_with_gap_of_coercive_plane (V n) (m n) (ν n) (hrow n)
    (hindex n) P hdim η hη hn
end Erdos1017.CappedModel
end
end
-- CappedRegularityConvergence
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem eventually_weightFirstVariation_ne_zero_of_tendsto
    (T : ℕ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : Tendsto T atTop (𝓝 S))
    (hregular : weightFirstVariation S ≠ 0) :
    ∀ᶠ n in atTop, weightFirstVariation (T n) ≠ 0 := by
  classical
  have ⟨f, hf⟩ : ∃ f : WeightDirections μ, weightFirstVariation S f ≠ 0 := by
    by_contra h
    push Not at h
    apply hregular
    apply LinearMap.ext
    intro f
    simpa using h f
  have hcontinuous : Continuous (fun R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ =>
      (2 : ℝ) * ⟪R (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫) := by
    fun_prop
  have hscalar : Tendsto (fun n => weightFirstVariation (T n) f) atTop
      (𝓝 (weightFirstVariation S f)) := by
    change Tendsto (fun n => (2 : ℝ) *
      ⟪T n (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫) atTop
      (𝓝 ((2 : ℝ) * ⟪S (Lp.const 2 μ (1 : ℝ)), directionToL2 f⟫))
    exact hcontinuous.continuousAt.tendsto.comp hT
  filter_upwards [hscalar.eventually (eventually_ne_nhds hf)] with n hn hzero
  exact hn (congrArg (fun L : WeightDirections μ →ₗ[ℝ] ℝ => L f) hzero)
end Erdos1017.Variation
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem eventually_adjacency_regular_of_operator_tendsto
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hOp : Tendsto (fun n => adjacencyOperator (W n)) atTop
      (𝓝 (adjacencyOperator V)))
    (hregular : Variation.weightFirstVariation (adjacencyOperator V) ≠ 0) :
    ∀ᶠ n in atTop,
      Variation.weightFirstVariation (adjacencyOperator (W n)) ≠ 0 :=
  Variation.eventually_weightFirstVariation_ne_zero_of_tendsto
    (fun n => adjacencyOperator (W n)) (adjacencyOperator V) hOp hregular
theorem adjacency_row_pullback (W : Model Ω μ) (c : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = c)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    ∀ᵐ x ∂μ,
      (∫ y, adjacencyKernel (W.pullback e he) x y ∂μ) = c := by
  filter_upwards [he.quasiMeasurePreserving.ae hrow] with x hx
  change (∫ y, adjacencyKernel W (e x) (e y) ∂μ) = c
  rw [he.integral_comp' (fun y => adjacencyKernel W (e x) y)]
  exact hx
theorem adjacency_regular_of_pullback (W : Model Ω μ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (hregular : Variation.weightFirstVariation
      (adjacencyOperator (W.pullback e he)) ≠ 0) :
    Variation.weightFirstVariation (adjacencyOperator W) ≠ 0 := by
  intro hsingular
  have hrow := (Variation.kernel_weightFirstVariation_eq_zero_iff
    (adjacencyKernel W) (by norm_num) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W)).mp hsingular
  obtain ⟨c, hc⟩ := hrow
  have hsingularPull := (Variation.kernel_weightFirstVariation_eq_zero_iff
    (adjacencyKernel (W.pullback e he)) (by norm_num)
    (adjacencyKernel_measurable (W.pullback e he))
    (adjacencyKernel_bound (W.pullback e he))).mpr
      ⟨c, adjacency_row_pullback W c hc e he⟩
  exact hregular hsingularPull
theorem eventually_adjacency_regular_original_of_aligned_operator_tendsto
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ)
    (hOp : Tendsto (fun n => adjacencyOperator ((W n).pullback (e n) (he n)))
      atTop (𝓝 (adjacencyOperator V)))
    (hregular : Variation.weightFirstVariation (adjacencyOperator V) ≠ 0) :
    ∀ᶠ n in atTop,
      Variation.weightFirstVariation (adjacencyOperator (W n)) ≠ 0 := by
  filter_upwards [eventually_adjacency_regular_of_operator_tendsto
    (fun n => (W n).pullback (e n) (he n)) V hOp hregular] with n hn
  exact adjacency_regular_of_pullback (W n) (e n) (he n) hn
end Erdos1017.CappedModel
end
end
-- CappedUniformGaps
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
structure SelectedCapData (r : ℕ) (W : Model Ω μ) (m ν : ℝ) : Prop where
  maximal : IsMaximizer r W
  multiplier_mem : m ∈ Icc (-3 : ℝ) 1
  deterministic : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, shiftedColor m z = shiftedMoment W m p
  moment_mem : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Icc 0 4
  complementary : ∀ᵐ p ∂μ.prod μ,
    (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0
  stationary : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν
  stationary_value : ν = 2 * (objective W - m * density W)
  finite_positive : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))
  index_le_two : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2
structure CapGapBounds (W : Model Ω μ) (m ν g s : ℝ) : Prop where
  multiplier_neg : m < 0
  regular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0
  gamma_lower : g ≤ ν + m
  meanzero_eigenvector : ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧
    0 < σ ∧ s ≤ σ ∧ shiftedOperator W m w = σ • w
  positive_gap : ∀ (σ : ℝ), 0 < σ → ∀ w : Lp ℝ 2 μ,
    w ≠ 0 → shiftedOperator W m w = σ • w → s ≤ σ
theorem CapGapBounds.mono {W : Model Ω μ} {m ν g s g' s' : ℝ}
    (h : CapGapBounds W m ν g s) (hg : g' ≤ g) (hs : s' ≤ s) : CapGapBounds W m ν g' s' := by
  obtain ⟨w, σ, hw, hmean, hσ, hgap, heigen⟩ := h.meanzero_eigenvector
  exact ⟨h.multiplier_neg, h.regular, hg.trans h.gamma_lower,
    ⟨w, σ, hw, hmean, hσ, hs.trans hgap, heigen⟩,
    fun σ hσ w hw heigen => hs.trans (h.positive_gap σ hσ w hw heigen)⟩
theorem positive_eigenvalue_gap_of_pullback (W : Model Ω μ) (m s : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (hgap : ∀ (σ : ℝ), 0 < σ → ∀ w : Lp ℝ 2 μ, w ≠ 0 →
      shiftedOperator (W.pullback e he) m w = σ • w → s ≤ σ) :
    ∀ (σ : ℝ), 0 < σ → ∀ w : Lp ℝ 2 μ, w ≠ 0 → shiftedOperator W m w = σ • w → s ≤ σ := by
  intro σ hσ w hw heigen
  let U := KernelOperator.reindexL2 e he
  have hUw : U w ≠ 0 := by
    intro hz
    exact hw (U.injective (hz.trans U.map_zero.symm))
  have heigen' : shiftedOperator (W.pullback e he) m (U w) = σ • U w := by
    rw [shiftedOperator_pullback_intertwines, heigen, map_smul]
  exact hgap σ hσ (U w) hUw heigen'
theorem positive_meanzero_eigenvector_of_pullback (W : Model Ω μ) (m s : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (hvector : ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧
      0 < σ ∧ s ≤ σ ∧ shiftedOperator (W.pullback e he) m w = σ • w) :
    ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧
      0 < σ ∧ s ≤ σ ∧ shiftedOperator W m w = σ • w := by
  obtain ⟨w, σ, hw, hmean, hσ, hgap, heigen⟩ := hvector
  let U := KernelOperator.reindexL2 e he
  let u := U.symm w
  have hUu : U u = w := U.apply_symm_apply w
  have hu : u ≠ 0 := by
    intro hz
    exact hw (hUu.symm.trans (by rw [hz, map_zero]))
  have hcoef : ∀ᵐ x ∂μ, w x = u (e x) := by
    have h := KernelOperator.reindexL2_ae e he u
    change ∀ᵐ x ∂μ, U u x = u (e x) at h
    simpa only [hUu] using h
  have hmean' : (∫ x, u x ∂μ) = 0 := by
    have heq : (∫ x, w x ∂μ) = ∫ x, u x ∂μ :=
      (integral_congr_ae hcoef).trans (he.integral_comp' (fun x => u x))
    exact heq.symm.trans hmean
  refine ⟨u, σ, hu, hmean', hσ, hgap, ?_⟩
  apply U.injective
  calc
    U (shiftedOperator W m u) = shiftedOperator (W.pullback e he) m (U u) :=
      (shiftedOperator_pullback_intertwines W m e he u).symm
    _ = σ • U u := by rw [hUu, heigen]
    _ = U (σ • u) := (U.map_smul σ u).symm
theorem objective_eq_capValue_of_isMaximizer (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W) :
    objective W = capValue Ω μ r (density W) := by
  let S : Set ℝ := {c | ∃ V : Model Ω μ, Feasible r V ∧ density V = density W ∧ objective V = c}
  have hmem : objective W ∈ S := ⟨W, hW.1, rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨density W, ?_⟩
    rintro c ⟨V, _, hd, rfl⟩
    exact (objective_le_density V).trans_eq hd
  change objective W = sSup S
  apply le_antisymm (le_csSup hbdd hmem)
  apply csSup_le ⟨objective W, hmem⟩
  rintro c ⟨V, hV, hd, rfl⟩
  exact hW.2 μ Measure.absolutelyContinuous_rfl V hV hd
theorem exists_selected_cap_data [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∃ (V : Model Ω μ) (m ν : ℝ), density V = density W ∧ objective V = objective W ∧
      SelectedCapData r V m ν := by
  obtain ⟨V, m, ν, hV, hdV, hcV, hm, hdet, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
    exists_selected_capped_kernel W hW hd0 hdhalf
  exact ⟨V, m, ν, hdV, hcV, ⟨hV, hm, hdet, hmem, hcomp, hrow, hν, hfinite, hindex⟩⟩
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem objective_tendsto_of_growing_maximizers (W : ℕ → Model Ω μ) (r : ℕ → ℕ) (d : ℝ)
    (hr : Tendsto r atTop atTop) (hW : ∀ n, IsMaximizer (r n) (W n))
    (hd : Tendsto (fun n => density (W n)) atTop (𝓝 d)) :
    Tendsto (fun n => objective (W n)) atTop (𝓝 (FractionalGraph.densityLimit d)) := by
  have heq (n : ℕ) := objective_eq_capValue_of_isMaximizer (W n) (hW n)
  simp_rw [heq]
  exact capValue_tendsto_of_density_cutoff r _ d hr (fun n => density_mem (W n)) hd
variable [StandardBorelSpace Ω] [MeasurableEq Ω]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_subseq_cap_gap_bounds (W : ℕ → Model Ω μ) (r : ℕ → ℕ) (m ν : ℕ → ℝ) (d : ℝ)
    (hr : Tendsto r atTop atTop) (hdata : ∀ n, SelectedCapData (r n) (W n) (m n) (ν n))
    (hd : Tendsto (fun n => density (W n)) atTop (𝓝 d))
    (hdomain : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < FractionalGraph.densityLimit d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g s : ℝ, 0 < g ∧ 0 < s ∧
      ∀ᶠ n in atTop, CapGapBounds (W (φ n)) (m (φ n)) (ν (φ n)) g s := by
  have hc := objective_tendsto_of_growing_maximizers W r d hr (fun n => (hdata n).maximal) hd
  obtain ⟨V, φ, hφ, e, he, m₀, hm₀, hfull, hdV, hcV, hweak, hcut, hmult, hνlim, hop,
      _, hmemV, hrowV, hfiniteV, hindexV, hL2⟩ :=
    exists_selected_cap_limit W r m ν d (FractionalGraph.densityLimit d) hr
      (fun n => (hdata n).maximal) (fun n => (hdata n).multiplier_mem)
      (fun n => (hdata n).deterministic) (fun n => (hdata n).moment_mem)
      (fun n => (hdata n).stationary) (fun n => (hdata n).finite_positive)
      (fun n => (hdata n).index_le_two) hd hc
  let A := fun n => (W (φ n)).pullback (e n) (he n)
  let ν₀ := 2 * (objective V - m₀ * density V)
  have hdetA (n : ℕ) : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂(A n).kernel p,
      shiftedColor (m (φ n)) z = shiftedMoment (A n) (m (φ n)) p :=
    ((he n).prod (he n)).quasiMeasurePreserving.ae (hdata (φ n)).deterministic
  have hmemA (n : ℕ) : ∀ᵐ p ∂μ.prod μ, shiftedMoment (A n) (m (φ n)) p ∈ Icc 0 4 :=
    ((he n).prod (he n)).quasiMeasurePreserving.ae (hdata (φ n)).moment_mem
  have hdetV := shifted_deterministic_of_jointLaw_L2_limit A V (fun n => m (φ n)) m₀ hm₀
    hweak hmult hdetA hmemA hmemV (by simpa only [shiftedKernel] using hL2)
  have hcompV := shifted_complementary_of_deterministic V m₀ hdetV
  have hoptV : objective V = FractionalGraph.densityLimit (density V) := by rw [hdV, hcV]
  have hdomainV : density V ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdV ▸ hdomain
  have hgapV : benchmark (density V) < objective V := by rw [hdV, hcV]; exact hgap
  have hstructure := full_strict_gap_structure V hfull hoptV hdomainV hgapV m₀ ν₀ hm₀ hrowV
    (hmemV.mono (fun _ h => h.1)) hcompV hdetV hfiniteV hindexV
  have hAdj := adjacencyOperator_tendsto_of_moment_cut A V (hcut adjacencyCutTest adjacencyCutTest_mem)
  have hregular := eventually_adjacency_regular_original_of_aligned_operator_tendsto
    (fun n => W (φ n)) V e he hAdj hstructure.regular
  have hnegative : ∀ᶠ n in atTop, m (φ n) < 0 := hmult.eventually (gt_mem_nhds hstructure.multiplier_neg)
  let g := (ν₀ + m₀) / 2
  have hg : 0 < g := half_pos hstructure.gamma_pos
  have hgamma : ∀ᶠ n in atTop, g ≤ ν (φ n) + m (φ n) :=
    (hνlim.add hmult).eventually (le_mem_nhds (by dsimp [g]; linarith [hstructure.gamma_pos]))
  have hfiniteA (n : ℕ) : FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (A n) (m (φ n)))) := by
    let := (hdata (φ n)).finite_positive
    exact finiteDimensional_positive_shiftedOperator_pullback (W (φ n)) (m (φ n)) (e n) (he n)
  have hindexA (n : ℕ) : Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (A n) (m (φ n)))) ≤ 2 := by
    rw [finrank_positive_shiftedOperator_pullback]
    exact (hdata (φ n)).index_le_two
  have hrowA (n : ℕ) : ∀ᵐ x ∂μ,
      (∫ y, shiftedKernel (A n) (m (φ n)) x y ∂μ) = ν (φ n) :=
    shifted_row_pullback (W (φ n)) (m (φ n)) (ν (φ n)) (hdata (φ n)).stationary (e n) (he n)
  have hlimit : ¬(FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ≤ 1) := by
    rintro ⟨_, hsmall⟩
    rw [hstructure.index_eq_two] at hsmall
    omega
  have hcompactV : IsCompactOperator (shiftedOperator V m₀) := KernelOperator.operator_isCompact _ _ _ _
  have hsymV : (shiftedOperator V m₀).toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric _ _ _ _
    filter_upwards [shiftedMoment_symm V m₀] with p hp
    exact hp.symm
  obtain ⟨P, hfiniteP, hdim, s, hs, hplane⟩ :=
    KernelOperator.two_dimensional_positive_subspace_persists hop hcompactV hsymV hlimit
  let := hfiniteP
  refine ⟨φ, hφ, g, s, hg, hs, ?_⟩
  filter_upwards [hnegative, hregular, hgamma, hplane] with n hmn hregn hgn hpn
  let := hfiniteA n
  refine ⟨hmn, hregn, hgn, ?_, ?_⟩
  · exact positive_meanzero_eigenvector_of_pullback (W (φ n)) (m (φ n)) s (e n) (he n)
      (exists_meanzero_eigenvector_with_gap_of_coercive_plane (A n) (m (φ n)) (ν (φ n)) (hrowA n)
        (hindexA n) P hdim s hs hpn)
  · have hcompactA : IsCompactOperator (shiftedOperator (A n) (m (φ n))) :=
      KernelOperator.operator_isCompact _ _ _ _
    have hsymA : (shiftedOperator (A n) (m (φ n))).toLinearMap.IsSymmetric := by
      apply KernelOperator.operator_symmetric _ _ _ _
      filter_upwards [shiftedMoment_symm (A n) (m (φ n))] with p hp
      exact hp.symm
    apply positive_eigenvalue_gap_of_pullback (W (φ n)) (m (φ n)) s (e n) (he n)
    exact fun σ hσ w hw heigen => KernelOperator.positive_eigenvalue_ge_of_coercive_plane
      (shiftedOperator (A n) (m (φ n))) hcompactA hsymA (hindexA n) P hdim s hs hpn σ hσ w hw heigen
theorem exists_uniform_cap_gap_bounds (J : Set ℝ) (hJ : IsCompact J)
    (hdomain : J ⊆ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : ∀ d ∈ J, benchmark d < FractionalGraph.densityLimit d) :
    ∃ r₀ : ℕ, ∃ g s : ℝ, 0 < g ∧ 0 < s ∧
      ∀ r : ℕ, r₀ ≤ r → ∀ (W : Model Ω μ) (m ν : ℝ),
        SelectedCapData r W m ν → density W ∈ J → CapGapBounds W m ν g s := by
  classical
  by_contra hnot
  push Not at hnot
  have hbad (n : ℕ) : ∃ r : ℕ, n ≤ r ∧ ∃ (W : Model Ω μ) (m ν : ℝ),
      SelectedCapData r W m ν ∧ density W ∈ J ∧
        ¬CapGapBounds W m ν (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) :=
    hnot n _ _ (by positivity) (by positivity)
  choose r hr W m ν hdata hdens hfail using hbad
  have hrgrow : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨d, hdJ, ψ, hψ, hdlim⟩ := hJ.tendsto_subseq hdens
  obtain ⟨φ, hφ, g, s, hg, hs, hgood⟩ := exists_subseq_cap_gap_bounds
    (W ∘ ψ) (r ∘ ψ) (m ∘ ψ) (ν ∘ ψ) d (hrgrow.comp hψ.tendsto_atTop)
    (fun n => hdata (ψ n)) hdlim (hdomain hdJ) (hgap d hdJ)
  have hsmall : Tendsto (fun n => 1 / ((ψ (φ n) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hψ.comp hφ).tendsto_atTop
  obtain ⟨n, hn, hgn, hsn⟩ :=
    (hgood.and ((hsmall.eventually (gt_mem_nhds hg)).and
      (hsmall.eventually (gt_mem_nhds hs)))).exists
  exact hfail (ψ (φ n)) (hn.mono hgn.le hsn.le)
theorem exists_uniform_cap_gap_bounds_at_density (d : ℝ)
    (hdomain : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < FractionalGraph.densityLimit d) :
    ∃ r₀ : ℕ, ∃ g s : ℝ, 0 < g ∧ 0 < s ∧
      ∀ r : ℕ, r₀ ≤ r → ∀ (W : Model Ω μ) (m ν : ℝ),
        SelectedCapData r W m ν → density W = d → CapGapBounds W m ν g s := by
  obtain ⟨r₀, g, s, hg, hs, hbound⟩ := exists_uniform_cap_gap_bounds (μ := μ) ({d} : Set ℝ) isCompact_singleton
    (by intro x hx; simpa only [mem_singleton_iff.mp hx] using hdomain)
    (by intro x hx; simpa only [mem_singleton_iff.mp hx] using hgap)
  exact ⟨r₀, g, s, hg, hs, fun r hr W m ν hdata hd => hbound r hr W m ν hdata hd⟩
end Erdos1017.CappedModel
end
end
-- BoundedFeatureArity
section
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.FiniteArity
structure PairRegular {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (x y : Ω) : Prop where
  adjacency_symm : A x y = A y x
  charge_symm : Y x y = Y y x
  charge_le_one : Y x y ≤ 1
  missing_zero : A x y = false → Y x y = 0
  charge_ge_neg_three : A x y = true → -3 ≤ Y x y
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem omitted_feasible_of_hubs (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (R g : ℝ) (hR : 0 < R) (hg : 0 < g)
    (hreg : ∀ᵐ z ∂μ.prod μ, PairRegular A Y z.1 z.2)
    (hcap : ∀ r, 2 ≤ r → r ≤ Certificate.testBudget R g → FeasibleOrder μ A Y r)
    (hubs : Fin (Certificate.hubCount R g) → Ω)
    (hcover : ∀ᵐ x ∂μ, Certificate.hubGap g ≤
      (Certificate.hubCount R g : ℝ)⁻¹ * ∑ i, Y (hubs i) x)
    (hhubreg : ∀ i, ∀ᵐ x ∂μ, PairRegular A Y (hubs i) x)
    (hroot : ∀ i, ∀ᵐ v ∂Measure.pi (fun _ : Fin (Certificate.testOrder g) => μ),
      TupleClique A (Fin.cons (hubs i) v) → tupleCharge Y (Fin.cons (hubs i) v) ≤ 1)
    (n : ℕ) (hn : Certificate.testBudget R g < n) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), TupleClique A v → tupleCharge Y v < 0 := by
  have hpairs := ae_all_pairs μ n (fun z => PairRegular A Y z.1 z.2) hreg
  have hrows : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ j,
      Certificate.hubGap g ≤ (Certificate.hubCount R g : ℝ)⁻¹ * ∑ i, Y (hubs i) (v j) := by
    apply ae_all_iff.mpr
    intro j
    exact (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae hcover
  have hhubs : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ i j, PairRegular A Y (hubs i) (v j) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae (hhubreg i)
  have hroots : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), ∀ i,
      ∀ e : Fin (Certificate.testOrder g) ↪ Fin n,
      TupleClique A (Fin.cons (hubs i) (fun j => v (e j))) →
        tupleCharge Y (Fin.cons (hubs i) (fun j => v (e j))) ≤ 1 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro e
    exact (measurePreserving_subtuple μ e).quasiMeasurePreserving.ae (hroot i)
  have hsmall := ae_small_subsets μ A Y (Certificate.testBudget R g) n hcap
  filter_upwards [hpairs, hrows, hhubs, hroots, hsmall] with v hv hrow hhub hrootv hsmallv
  intro hclique
  change pairCharge Finset.univ (fun i j => if i = j then 0 else Y (v i) (v j)) < 0
  apply Certificate.finite_omitted_negative R g hR hg Finset.univ
    (fun j i => A (hubs i) (v j)) (fun i j => Y (hubs i) (v j))
    (fun i j => if i = j then 0 else Y (v i) (v j))
  · intro i
    simp
  · intro i j
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using (hv i j hij).charge_le_one
  · intro i _ j _ hij
    simpa [hij] using (hv i j hij).charge_ge_neg_three (hclique i j hij)
  · intro j _
    exact hrow j
  · intro j _ i hi
    exact (hhub i j).missing_zero hi
  · intro i S _ hS hadj
    let e := (S.orderEmbOfFin hS).toEmbedding
    have heMem (j : Fin (Certificate.testOrder g)) : e j ∈ S := S.orderEmbOfFin_mem hS j
    have hl (j : Fin (Certificate.testOrder g)) : A (hubs i) (v (e j)) = true := hadj (e j) (heMem j)
    have hr (j : Fin (Certificate.testOrder g)) : A (v (e j)) (hubs i) = true :=
      (hhub i (e j)).adjacency_symm.symm.trans (hl j)
    have hc := (hclique.subtuple e).cons (hubs i) hl hr
    have ht := hrootv i e hc
    rw [tupleCharge_cons Y (hubs i) _ (fun j => (hhub i (e j)).charge_symm.symm),
      tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ S hS] at ht
    have hsum : (∑ j, Y (hubs i) (v (e j))) = ∑ a ∈ S, Y (hubs i) (v a) := by
      rw [← Finset.map_orderEmbOfFin_univ S hS, Finset.sum_map]
    rw [hsum] at ht
    exact ht
  · intro S _ hS
    exact hsmallv hclique S hS
  · simpa using hn
theorem bounded_feature_arity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (f : Ω → E)
    (hf : AEStronglyMeasurable f μ) (J : E →ₗᵢ[ℝ] E)
    (R g ν ℓ : ℝ) (hR : 0 < R) (hg : 0 < g) (hgap : g ≤ ν - ℓ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ R)
    (hrow : ∀ᵐ x ∂μ, ⟪J (∫ y, f y ∂μ), f x⟫ = ν)
    (hfeature : ∀ᵐ z ∂μ.prod μ, ⟪J (f z.1), f z.2⟫ - ℓ ≤ Y z.1 z.2)
    (hreg : ∀ᵐ z ∂μ.prod μ, PairRegular A Y z.1 z.2)
    (hcap : ∀ r, 2 ≤ r → r ≤ Certificate.testBudget R g → FeasibleOrder μ A Y r) :
    (∀ n, FeasibleOrder μ A Y n) ∧
      ∀ n, Certificate.testBudget R g < n →
        ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), TupleClique A v → tupleCharge Y v < 0 := by
  let k := Certificate.testOrder g
  have hk : 2 ≤ k := Certificate.testOrder_ge_two g
  have hbudget : k + 1 ≤ Certificate.testBudget R g := le_max_left _ _
  have hroot := ae_root_sections μ k
    (fun v => TupleClique A v → tupleCharge Y v ≤ 1)
    (hcap (k + 1) (by omega) hbudget)
  have hregular := Measure.ae_ae_of_ae_prod hreg
  let Good : (Fin (Certificate.hubCount R g) → Ω) → Prop := fun ω =>
    ∀ i, (∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      TupleClique A (Fin.cons (ω i) v) → tupleCharge Y (Fin.cons (ω i) v) ≤ 1) ∧
      ∀ᵐ x ∂μ, PairRegular A Y (ω i) x
  have hGood : ∀ᵐ ω ∂Measure.pi (fun _ : Fin (Certificate.hubCount R g) => μ), Good ω := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin (Certificate.hubCount R g) => μ) i).quasiMeasurePreserving.ae
      (hroot.and hregular)
  obtain ⟨hubs, hhub, hcover⟩ := Certificate.exists_hub_cover_at_gap μ f hf J Y R g ν ℓ hR hg hgap
    hbound hrow (Measure.ae_ae_of_ae_prod hfeature) Good hGood
  have hneg (n : ℕ) (hn : Certificate.testBudget R g < n) :
      ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), TupleClique A v → tupleCharge Y v < 0 :=
    omitted_feasible_of_hubs μ A Y R g hR hg hreg hcap hubs hcover
      (fun i => (hhub i).2) (fun i => (hhub i).1) n hn
  refine ⟨?_, hneg⟩
  intro n
  by_cases hsmall : n ≤ 1
  · exact Filter.Eventually.of_forall (fun v _ => by
      rw [tupleCharge_small hsmall Y v]
      norm_num)
  · by_cases hn : n ≤ Certificate.testBudget R g
    · exact hcap n (by omega) hn
    · exact (hneg n (Nat.lt_of_not_ge hn)).mono (fun v hv hc => (hv hc).le.trans zero_le_one)
theorem bounded_feature_arity_of_shifted_kernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (f : Ω → E)
    (hf : AEStronglyMeasurable f μ) (J : E →ₗᵢ[ℝ] E)
    (hself : ∀ u v : E, ⟪J u, v⟫ = ⟪u, J v⟫)
    (R g ν ℓ : ℝ) (hR : 0 < R) (hg : 0 < g) (hℓ : 0 < ℓ ∧ ℓ ≤ 3)
    (hgap : g ≤ ν - ℓ) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ R)
    (hsym : ∀ᵐ z ∂μ.prod μ, A z.1 z.2 = A z.2 z.1 ∧ Y z.1 z.2 = Y z.2 z.1)
    (hupper : ∀ᵐ z ∂μ.prod μ, Y z.1 z.2 ≤ 1)
    (hsupport : ∀ᵐ z ∂μ.prod μ, A z.1 z.2 = false → Y z.1 z.2 = 0)
    (hnonneg : ∀ᵐ z ∂μ.prod μ, 0 ≤ Y z.1 z.2 + ℓ * (if A z.1 z.2 then 1 else 0))
    (hrepresentation : ∀ᵐ z ∂μ.prod μ,
      Y z.1 z.2 + ℓ * (if A z.1 z.2 then 1 else 0) = ⟪J (f z.1), f z.2⟫)
    (hstationary : ∀ᵐ x ∂μ, (∫ y, Y x y + ℓ * (if A x y then 1 else 0) ∂μ) = ν)
    (hcap : ∀ r, 2 ≤ r → r ≤ Certificate.testBudget R g → FeasibleOrder μ A Y r) :
    (∀ n, FeasibleOrder μ A Y n) ∧
      ∀ n, Certificate.testBudget R g < n →
        ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ), TupleClique A v → tupleCharge Y v < 0 := by
  have hregular : ∀ᵐ z ∂μ.prod μ, PairRegular A Y z.1 z.2 := by
    filter_upwards [hsym, hupper, hsupport, hnonneg] with z hz hu hs hn
    refine ⟨hz.1, hz.2, hu, hs, ?_⟩
    intro hA
    simp only [hA, ite_true, mul_one] at hn
    linarith [hℓ.2]
  have hfeature : ∀ᵐ z ∂μ.prod μ, ⟪J (f z.1), f z.2⟫ - ℓ ≤ Y z.1 z.2 := by
    filter_upwards [hrepresentation] with z hz
    cases hA : A z.1 z.2
    · simp only [hA, Bool.false_eq_true, ite_false, mul_zero, add_zero] at hz
      rw [← hz]
      linarith [hℓ.1]
    · simp only [hA, ite_true, mul_one] at hz
      rw [← hz]
      linarith
  have hfi : Integrable f μ :=
    (show MemLp f 1 μ from MemLp.of_bound hf R hbound).integrable le_rfl
  have hrow : ∀ᵐ x ∂μ, ⟪J (∫ y, f y ∂μ), f x⟫ = ν := by
    filter_upwards [hstationary, Measure.ae_ae_of_ae_prod hrepresentation] with x hx hr
    have heq : (∫ y, Y x y + ℓ * (if A x y then 1 else 0) ∂μ) =
        ⟪J (f x), ∫ y, f y ∂μ⟫ := by
      rw [integral_congr_ae hr, integral_inner hfi]
    calc
      ⟪J (∫ y, f y ∂μ), f x⟫ = ⟪∫ y, f y ∂μ, J (f x)⟫ := hself _ _
      _ = ⟪J (f x), ∫ y, f y ∂μ⟫ := real_inner_comm _ _
      _ = ν := heq.symm.trans hx
  exact bounded_feature_arity μ A Y f hf J R g ν ℓ hR hg hgap hbound hrow hfeature hregular hcap
end Erdos1017.FiniteArity
end
end
-- CappedArityApplication
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 480000 in
theorem boolean_shift_operator_eq (W : Model Ω μ) (m : ℝ)
    (hA : ∀ᵐ (p : Ω × Ω) ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => chargeKernel W p.1 p.2 + (-m) *
      (if positiveAdjacency W m p.1 p.2 then 1 else 0)) (μ.prod μ))
    (hB : ∀ᵐ (p : Ω × Ω) ∂μ.prod μ, ‖chargeKernel W p.1 p.2 + (-m) *
      (if positiveAdjacency W m p.1 p.2 then 1 else 0)‖ ≤ 4) :
    KernelOperator.operator (fun x y => chargeKernel W x y + (-m) *
      (if positiveAdjacency W m x y then 1 else 0)) (by norm_num : (0 : ℝ) ≤ 4) hK hB = shiftedOperator W m := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [shiftedOperator, KernelOperator.operator_inner]
  apply integral_congr_ae
  filter_upwards [boolean_shift_eq W m hA] with p hp
  rw [hp]
theorem fullFeasible_of_explicit_spectral_budget [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (m ν g s₀ : ℝ) (hg : 0 < g) (hs₀ : 0 < s₀)
    (hm : -3 ≤ m ∧ m < 0) (hgap : g ≤ ν + m)
    (hA : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (hM : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hfinite : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)))
    (hindex : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : s₀ ≤ σ) (heigen : shiftedOperator W m w = σ • w)
    {r : ℕ} (hW : Feasible r W)
    (hbudget : FiniteArity.Certificate.testBudget (Real.sqrt (8 + 32 / s₀)) g ≤ r) :
    FullFeasible W ∧ ∀ n, FiniteArity.Certificate.testBudget (Real.sqrt (8 + 32 / s₀)) g < n →
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), FiniteArity.TupleClique (positiveAdjacency W m) x →
        FiniteArity.tupleCharge (chargeKernel W) x < 0 := by
  let A := positiveAdjacency W m
  let Y := chargeKernel W
  let K := fun x y => Y x y + (-m) * (if A x y then 1 else 0)
  have hEq : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = shiftedKernel W m p.1 p.2 := boolean_shift_eq W m hA
  have hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ) :=
    (shiftedKernel_measurable W m).congr (by
      filter_upwards [hEq] with p hp
      exact hp.symm)
  have hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ 4 := by
    filter_upwards [hEq, hM] with p he hp
    rw [he, shiftedKernel, Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2 := by
    filter_upwards [hEq, hM] with p he hp
    rw [he]
    exact hp.1
  have hsym : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = A p.2 p.1 ∧ Y p.1 p.2 = Y p.2 p.1 :=
    (positiveAdjacency_symm W m).and (chargeKernel_symm W)
  have hupper : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 ≤ 1 := by
    filter_upwards with p
    exact (charge_moment_le_adjacency W p).trans (adjacency_moment_mem W p).2
  have hsupport : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0 :=
    boolean_missing_charge_zero W m hA
  have hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hEq, hrow] with x hx hr
    exact (integral_congr_ae hx).trans hr
  have hop : KernelOperator.operator K (by norm_num) hK hB = shiftedOperator W m :=
    boolean_shift_operator_eq W m hA hK hB
  have hfiniteK : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace
      (KernelOperator.operator K (by norm_num) hK hB)) := by rwa [hop]
  have hindexK : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace
      (KernelOperator.operator K (by norm_num) hK hB)) ≤ 2 := by rwa [hop]
  have heigenK : KernelOperator.operator K (by norm_num) hK hB w = σ • w := by rwa [hop]
  have hν : 0 < ν := by linarith [hm.2]
  obtain ⟨ι, hcount, F, J, hF, hbound, hself, hrepr⟩ :=
    KernelOperator.exists_uniform_feature_of_stationary_positive_index_two K hK hB hnonneg
      (by
        filter_upwards [hsym] with p hp
        change Y p.1 p.2 + (-m) * (if A p.1 p.2 then 1 else 0) = _
        rw [hp.1, hp.2])
      ν hν hstationary hfiniteK hindexK w hw hmean σ s₀ hs₀ hσ heigenK
  let := hcount
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  have hcap : ∀ n, 2 ≤ n → n ≤ FiniteArity.Certificate.testBudget (Real.sqrt (8 + 32 / s₀)) g →
      FiniteArity.FeasibleOrder μ A Y n := by
    intro n hn hnr
    exact (feasible_iff_scalar_orders W m hA hdet r).mp hW n hn (hnr.trans hbudget)
  obtain ⟨hfull, hnegative⟩ := FiniteArity.bounded_feature_arity_of_shifted_kernel μ A Y F hF J hself
    (Real.sqrt (8 + 32 / s₀)) g ν (-m) (Real.sqrt_pos.mpr (by positivity)) hg
    (by constructor <;> linarith [hm.1, hm.2]) (by linarith [hgap])
    hbound hsym hupper hsupport hnonneg hrepr hstationary hcap
  exact ⟨fullFeasible_of_scalar_orders W m hA hdet hfull, hnegative⟩
end Erdos1017.CappedModel
end
end
-- CappedFiniteOrderStabilization
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem fullFeasible_of_selected_cap_gap_budget (W : Model Ω μ) (m ν g s : ℝ)
    (hg : 0 < g) (hs : 0 < s) {r : ℕ} (hdata : SelectedCapData r W m ν)
    (hgap : CapGapBounds W m ν g s)
    (hbudget : FiniteArity.Certificate.testBudget (Real.sqrt (8 + 32 / s)) g ≤ r) :
    FullFeasible W := by
  obtain ⟨w, σ, hw, hmean, hσ, hsσ, heigen⟩ := hgap.meanzero_eigenvector
  have hsupport := strict_support_of_positive_eigenvector W hdata.maximal m ν hdata.stationary
    hgap.regular w hw hmean σ hσ heigen (hdata.moment_mem.mono (fun _ h => h.1)) hdata.complementary
  exact (fullFeasible_of_explicit_spectral_budget W m ν g s hg hs
    ⟨hdata.multiplier_mem.1, hgap.multiplier_neg⟩ hgap.gamma_lower hsupport hdata.deterministic
    hdata.moment_mem hdata.stationary hdata.finite_positive hdata.index_le_two
    w hw hmean σ hsσ heigen hdata.maximal.1 hbudget).1
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem capValue_eq_densityLimit_of_selected_cap_gap_budget (W : Model Ω μ) (m ν g s : ℝ)
    (hg : 0 < g) (hs : 0 < s) {r : ℕ} (hdata : SelectedCapData r W m ν)
    (hgap : CapGapBounds W m ν g s)
    (hbudget : FiniteArity.Certificate.testBudget (Real.sqrt (8 + 32 / s)) g ≤ r) :
    capValue Ω μ r (density W) = FractionalGraph.densityLimit (density W) := by
  have hfull := fullFeasible_of_selected_cap_gap_budget W m ν g s hg hs hdata hgap hbudget
  have hobjective := objective_eq_capValue_of_isMaximizer W hdata.maximal
  apply le_antisymm
  · rw [← hobjective]
    exact fullFeasible_objective_le_densityLimit W hfull
  · exact densityLimit_le_capValue (μ := μ) r (density W) (density_mem W)
variable [StandardBorelSpace Ω] [MeasurableEq Ω]
omit [MeasurableEq Ω] in
theorem exists_selected_cap_data_at_density (r : ℕ) (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ (W : Model Ω μ) (m ν : ℝ), SelectedCapData r W m ν ∧ density W = d := by
  obtain ⟨U, hU, hdU, _⟩ := exists_maximizer (μ := μ) r d ⟨hd.1.le, hd.2.le⟩
  obtain ⟨W, m, ν, hdW, _, hdata⟩ := exists_selected_cap_data U hU
    (by rw [hdU]; exact hd.1) (by rw [hdU]; exact hd.2)
  exact ⟨W, m, ν, hdata, hdW.trans hdU⟩
theorem exists_uniform_finite_order_stabilization (J : Set ℝ) (hJ : IsCompact J)
    (hdomain : J ⊆ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : ∀ d ∈ J, benchmark d < FractionalGraph.densityLimit d) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ r : ℕ, N ≤ r → ∀ d ∈ J,
      capValue Ω μ r d = FractionalGraph.densityLimit d := by
  obtain ⟨r₀, g, s, hg, hs, hbounds⟩ := exists_uniform_cap_gap_bounds (μ := μ) J hJ hdomain hgap
  let b := FiniteArity.Certificate.testBudget (Real.sqrt (8 + 32 / s)) g
  let N := max 2 (max r₀ b)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro r hr d hdJ
  have hr₀ : r₀ ≤ r := (le_max_left r₀ b).trans ((le_max_right 2 (max r₀ b)).trans hr)
  have hbudget : b ≤ r := (le_max_right r₀ b).trans ((le_max_right 2 (max r₀ b)).trans hr)
  have hd : d ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [(hdomain hdJ).1], (hdomain hdJ).2⟩
  obtain ⟨W, m, ν, hdata, hdW⟩ := exists_selected_cap_data_at_density (μ := μ) r d hd
  have hboundsW := hbounds r hr₀ W m ν hdata (hdW ▸ hdJ)
  have heq := capValue_eq_densityLimit_of_selected_cap_gap_budget W m ν g s hg hs hdata hboundsW hbudget
  simpa only [hdW] using heq
theorem exists_eventual_capValue_eq_densityLimit (d : ℝ)
    (hdomain : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < FractionalGraph.densityLimit d) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ r : ℕ, N ≤ r → capValue Ω μ r d = FractionalGraph.densityLimit d := by
  obtain ⟨N, hN, hstable⟩ := exists_uniform_finite_order_stabilization (μ := μ) ({d} : Set ℝ)
    isCompact_singleton
    (by intro x hx; simpa only [mem_singleton_iff.mp hx] using hdomain)
    (by intro x hx; simpa only [mem_singleton_iff.mp hx] using hgap)
  exact ⟨N, hN, fun r hr => hstable r hr d (mem_singleton d)⟩
theorem exists_finite_order_equality (d : ℝ) (hdomain : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < FractionalGraph.densityLimit d) :
    ∃ N : ℕ, 2 ≤ N ∧ capValue Ω μ N d = FractionalGraph.densityLimit d := by
  obtain ⟨N, hN, hstable⟩ := exists_eventual_capValue_eq_densityLimit (μ := μ) d hdomain hgap
  exact ⟨N, hN, hstable N le_rfl⟩
theorem exists_finite_order_equality_of_strict_gap (d : ℝ) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hgap : benchmark d < FractionalGraph.densityLimit d) :
    ∃ N : ℕ, 2 ≤ N ∧ capValue Ω μ N d = FractionalGraph.densityLimit d := by
  have hquarter : 1 / 4 < d := by
    by_contra hnot
    have hdq : d ≤ 1 / 4 := not_lt.mp hnot
    rw [FractionalGraph.densityLimit_eq_self d ⟨hd0, hdq⟩, benchmark_of_le_quarter hdq] at hgap
    exact (lt_irrefl d) hgap
  exact exists_finite_order_equality (μ := μ) d ⟨hquarter, hdhalf⟩ hgap
end Erdos1017.CappedModel
end
end
-- PhysicalPrimalOptimalSampling
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.PhysicalPrimalSampling
variable {V : Type*} [MeasurableSpace V]
def optimalCliqueWeights {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) (hN : 2 ≤ N) :
    FractionalCappedGraph.Clique G N → ℝ :=
  Classical.choose (FractionalCappedGraph.exists_optimal G N hN)
theorem optimalCliqueWeights_feasible {n : ℕ} (G : SimpleGraph (Fin n))
    (N : ℕ) (hN : 2 ≤ N) :
    FractionalCappedGraph.Feasible G N (optimalCliqueWeights G N hN) :=
  (Classical.choose_spec (FractionalCappedGraph.exists_optimal G N hN)).1
def optimalSubsetWeights {n : ℕ} (N : ℕ) (hN : 2 ≤ N)
    (G : SimpleGraph (Fin n)) : Finset (Fin n) → ℝ :=
  FractionalCappedGraph.extendWeights G N (optimalCliqueWeights G N hN)
theorem optimalSubsetWeights_feasible {n : ℕ} (N : ℕ) (hN : 2 ≤ N)
    (G : SimpleGraph (Fin n)) :
    FractionalCappedGraph.SubsetFeasible G N (optimalSubsetWeights N hN G) :=
  FractionalCappedGraph.extendWeights_feasible G N (optimalCliqueWeights G N hN)
    (optimalCliqueWeights_feasible G N hN)
theorem optimalSubsetWeights_cost {n : ℕ} (N : ℕ) (hN : 2 ≤ N)
    (G : SimpleGraph (Fin n)) :
    (∑ S, optimalSubsetWeights N hN G S) = FractionalCappedGraph.value G N := by
  have heq := FractionalCappedGraph.value_eq_optimal G N (optimalCliqueWeights G N hN)
    (optimalCliqueWeights_feasible G N hN)
    (Classical.choose_spec (FractionalCappedGraph.exists_optimal G N hN)).2
  have hsum := FractionalCappedGraph.extendWeights_sum G N (optimalCliqueWeights G N hN)
    (fun _ => 1)
  simpa only [mul_one, FinitePrimal.cost, optimalSubsetWeights, heq] using hsum
def optimalSampledLaws (μ : Measure V) {n : ℕ} (N : ℕ) (hN : 2 ≤ N)
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x) : PhysicalPrimal.Laws V :=
  sampledLaws (n := n) μ A hsym (optimalSubsetWeights N hN)
instance optimalSampledLaws_finite (μ : Measure V) [IsProbabilityMeasure μ] {n : ℕ}
    (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (k : ℕ) : IsFiniteMeasure (optimalSampledLaws (n := n) μ N hN A hsym k) :=
  sampledLaws_finite μ A hsym _ k
theorem optimalSampledLaws_zero_of_order (μ : Measure V) {n : ℕ}
    (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (k : ℕ) (hk : k < 2 ∨ N < k) :
    optimalSampledLaws (n := n) μ N hN A hsym k = 0 :=
  sampledLaws_zero_of_order μ A hsym _
    (fun G => (optimalSubsetWeights_feasible N hN G).1)
    (fun G => (optimalSubsetWeights_feasible N hN G).2) k hk
theorem optimalSampledLaws_symmetric (μ : Measure V) {n : ℕ}
    (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (optimalSampledLaws (n := n) μ N hN A hsym k).map (fun v => v ∘ σ) =
      optimalSampledLaws (n := n) μ N hN A hsym k :=
  sampledLaws_symmetric μ A hsym _ k σ
theorem optimalSampledLaws_occupation (μ : Measure V) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    PhysicalPrimal.occupation (optimalSampledLaws (n := n) μ N hN A hsym) =
      (μ.prod μ).restrict {p | A p.1 p.2 = true} :=
  sampledLaws_occupation μ hn A hsym hA _
    (fun G => (optimalSubsetWeights_feasible N hN G).1)
theorem optimalSampledLaws_cost (μ : Measure V) [IsProbabilityMeasure μ]
    {n : ℕ} (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    PhysicalPrimal.cost (optimalSampledLaws (n := n) μ N hN A hsym) =
      (∫ v, FractionalCappedGraph.value (sampleGraph A hsym v) N
        ∂Measure.pi (fun _ : Fin n => μ)) / ((n * (n - 1) : ℕ) : ℝ) := by
  have h := sampledLaws_cost (n := n) μ A hsym hA (optimalSubsetWeights N hN)
    (fun G => (optimalSubsetWeights_feasible N hN G).1.1)
  simpa only [optimalSampledLaws, optimalSubsetWeights_cost] using h
theorem optimalSampledLaws_feasible (μ : Measure V) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A)) :
    PhysicalPrimal.Feasible (fun x y => A x y = true)
      ((μ.prod μ).restrict {p | A p.1 p.2 = true})
      (optimalSampledLaws (n := n) μ N hN A hsym) :=
  sampledLaws_feasible μ hn A hsym hA _
    (fun G => (optimalSubsetWeights_feasible N hN G).1)
    (fun G => (optimalSubsetWeights_feasible N hN G).2)
theorem optimalSampledLaws_absolutelyContinuous (μ : Measure V) [IsProbabilityMeasure μ]
    {n : ℕ} (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (k : ℕ) :
    optimalSampledLaws (n := n) μ N hN A hsym k ≪ Measure.pi (fun _ : Fin k => μ) :=
  sampledLaws_absolutelyContinuous μ A hsym _ k
theorem optimalSampledLaws_distinct [MeasurableEq V] (μ : Measure V)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {n : ℕ}
    (N : ℕ) (hN : 2 ≤ N) (A : V → V → Bool)
    (hsym : ∀ x y, A x y = A y x) (k : ℕ) :
    ∀ᵐ v ∂optimalSampledLaws (n := n) μ N hN A hsym k, Function.Injective v :=
  sampledLaws_distinct μ A hsym _ k
end Erdos1017.PhysicalPrimalSampling
end
end
-- PhysicalPrimalCompactness
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
namespace Erdos1017.PhysicalPrimal
variable {ι : Type*} [Fintype ι]
variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [∀ i, TopologicalSpace (Ω i)] [∀ i, CompactSpace (Ω i)]
  [∀ i, T2Space (Ω i)] [∀ i, BorelSpace (Ω i)]
variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S]
  [HasOuterApproxClosed S]
def pairLoad (c : ι → ℝ≥0) (π : ∀ i, Ω i → S)
    (μs : ∀ i, FiniteMeasure (Ω i)) : FiniteMeasure S :=
  ∑ i, c i • (μs i).map (π i)
def finiteCost (μs : ∀ i, FiniteMeasure (Ω i)) : ℝ≥0 := ∑ i, (μs i).mass
omit [TopologicalSpace S] [BorelSpace S] [HasOuterApproxClosed S] in
private theorem mass_sum {α : Type*} (s : Finset α) (μ : α → FiniteMeasure S) :
    (∑ i ∈ s, μ i).mass = ∑ i ∈ s, (μ i).mass := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FiniteMeasure.mass]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simpa [FiniteMeasure.mass, FiniteMeasure.coeFn_add] using ih
omit [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] [HasOuterApproxClosed S] in
theorem pairLoad_mass (c : ι → ℝ≥0) (π : ∀ i, Ω i → S)
    (hπ : ∀ i, Continuous (π i)) (μs : ∀ i, FiniteMeasure (Ω i)) :
    (pairLoad c π μs).mass = ∑ i, c i * (μs i).mass := by
  rw [pairLoad, mass_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [FiniteMeasure.mass, FiniteMeasure.smul_apply,
    FiniteMeasure.map_apply _ (hπ i).measurable MeasurableSet.univ]
omit [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] [HasOuterApproxClosed S] in
theorem continuous_pairLoad (c : ι → ℝ≥0) (π : ∀ i, Ω i → S)
    (hπ : ∀ i, Continuous (π i)) : Continuous (pairLoad c π) := by
  unfold pairLoad
  apply continuous_finsetSum
  intro i _
  have he : Continuous (fun μs : ∀ i, FiniteMeasure (Ω i) => μs i) := continuous_apply i
  exact ((FiniteMeasure.continuous_map (hπ i)).comp he).const_smul (c i)
omit [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] [HasOuterApproxClosed S] in
theorem component_mass_le (c : ι → ℝ≥0) (hc : ∀ i, 1 ≤ c i)
    (π : ∀ i, Ω i → S) (hπ : ∀ i, Continuous (π i))
    (ν : FiniteMeasure S) {μs : ∀ i, FiniteMeasure (Ω i)}
    (hμs : pairLoad c π μs = ν) (i : ι) : (μs i).mass ≤ ν.mass := by
  calc
    (μs i).mass ≤ c i * (μs i).mass := le_mul_of_one_le_left (zero_le) (hc i)
    _ ≤ ∑ j, c j * (μs j).mass :=
      Finset.single_le_sum (f := fun j => c j * (μs j).mass) (fun j _ => bot_le) (Finset.mem_univ i)
    _ = ν.mass := by rw [← pairLoad_mass c π hπ, hμs]
omit [TopologicalSpace S] [BorelSpace S] [HasOuterApproxClosed S] in
private theorem sum_apply {α : Type*} (s : Finset α) (μ : α → FiniteMeasure S)
    (B : Set S) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, FiniteMeasure.coeFn_add, Pi.add_apply, ih]
omit [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] [HasOuterApproxClosed S] in
theorem component_pair_le (c : ι → ℝ≥0) (hc : ∀ i, 1 ≤ c i)
    (π : ∀ i, Ω i → S) (hπ : ∀ i, Continuous (π i))
    (ν : FiniteMeasure S) {μs : ∀ i, FiniteMeasure (Ω i)}
    (hμs : pairLoad c π μs = ν) (i : ι) (B : Set S) (hB : MeasurableSet B) :
    μs i (π i ⁻¹' B) ≤ ν B := by
  have heq : ν B = ∑ j, c j * μs j (π j ⁻¹' B) := by
    rw [← hμs, pairLoad, sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [FiniteMeasure.smul_apply, FiniteMeasure.map_apply _ (hπ j).measurable hB]
  rw [heq]
  exact (le_mul_of_one_le_left (zero_le) (hc i)).trans
    (Finset.single_le_sum (f := fun j => c j * μs j (π j ⁻¹' B))
      (fun j _ => bot_le) (Finset.mem_univ i))
omit [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] [HasOuterApproxClosed S] in
theorem component_pair_null (c : ι → ℝ≥0) (hc : ∀ i, 1 ≤ c i)
    (π : ∀ i, Ω i → S) (hπ : ∀ i, Continuous (π i))
    (ν : FiniteMeasure S) {μs : ∀ i, FiniteMeasure (Ω i)}
    (hμs : pairLoad c π μs = ν) (i : ι) (B : Set S) (hB : MeasurableSet B)
    (hν : ν B = 0) : μs i (π i ⁻¹' B) = 0 := by
  exact le_antisymm ((component_pair_le c hc π hπ ν hμs i B hB).trans_eq hν) bot_le
theorem isCompact_balanced (c : ι → ℝ≥0) (hc : ∀ i, 1 ≤ c i)
    (π : ∀ i, Ω i → S) (hπ : ∀ i, Continuous (π i))
    (ν : FiniteMeasure S) :
    IsCompact {μs : ∀ i, FiniteMeasure (Ω i) | pairLoad c π μs = ν} := by
  have hbox : IsCompact {μs : ∀ i, FiniteMeasure (Ω i) | ∀ i, (μs i).mass ≤ ν.mass} :=
    isCompact_pi_infinite (fun i =>
      isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Ω i) ν.mass)
  exact hbox.of_isClosed_subset
    (isClosed_eq (continuous_pairLoad c π hπ) continuous_const)
    (fun μs hμs i => component_mass_le c hc π hπ ν hμs i)
omit [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] in
theorem continuous_cost : Continuous (finiteCost (Ω := Ω)) := by
  unfold finiteCost
  exact continuous_finsetSum _ (fun i _ => FiniteMeasure.continuous_mass.comp (continuous_apply i))
theorem exists_cost_limit (c : ι → ℝ≥0) (hc : ∀ i, 1 ≤ c i)
    (π : ∀ i, Ω i → S) (hπ : ∀ i, Continuous (π i))
    (ν : FiniteMeasure S) (A : Set (∀ i, FiniteMeasure (Ω i))) (hA : IsClosed A)
    (μs : ℕ → ∀ i, FiniteMeasure (Ω i))
    (hμs : ∀ n, μs n ∈ A ∧ pairLoad c π (μs n) = ν)
    (v : ℝ≥0) (hv : Filter.Tendsto (fun n => finiteCost (μs n)) Filter.atTop (nhds v)) :
    ∃ η ∈ A, pairLoad c π η = ν ∧ finiteCost η = v := by
  have hk := (isCompact_balanced c hc π hπ ν).inter_left hA
  have hclosed := (hk.image continuous_cost).isClosed
  have hv' : v ∈ finiteCost '' (A ∩ {η | pairLoad c π η = ν}) :=
    hclosed.mem_of_tendsto hv (Filter.Eventually.of_forall (fun n => ⟨μs n, hμs n, rfl⟩))
  obtain ⟨η, hη, heq⟩ := hv'
  exact ⟨η, hη.1, hη.2, heq⟩
omit [Fintype ι] [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω i)] in
theorem isClosed_invariant [∀ i, HasOuterApproxClosed (Ω i)]
    {J : ι → Type*} (σ : ∀ i, J i → Ω i → Ω i)
    (hσ : ∀ i j, Continuous (σ i j)) :
    IsClosed {μs : ∀ i, FiniteMeasure (Ω i) | ∀ i j, (μs i).map (σ i j) = μs i} := by
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_eq
    ((FiniteMeasure.continuous_map (hσ i j)).comp (continuous_apply i)) (continuous_apply i)
theorem exists_minimum (c : ι → ℝ≥0) (hc : ∀ i, 1 ≤ c i)
    (π : ∀ i, Ω i → S) (hπ : ∀ i, Continuous (π i))
    (ν : FiniteMeasure S) (A : Set (∀ i, FiniteMeasure (Ω i))) (hA : IsClosed A)
    (hne : (A ∩ {μs | pairLoad c π μs = ν}).Nonempty) :
    ∃ μs ∈ A, pairLoad c π μs = ν ∧
      ∀ η ∈ A, pairLoad c π η = ν → finiteCost μs ≤ finiteCost η := by
  have hk := (isCompact_balanced c hc π hπ ν).inter_left hA
  obtain ⟨μs, hμs, hmin⟩ := hk.exists_isMinOn hne continuous_cost.continuousOn
  exact ⟨μs, hμs.1, hμs.2, fun η hη heq => hmin ⟨hη, heq⟩⟩
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPrimalFiniteLimit
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
abbrev BoundedLaws (V : Type*) [MeasurableSpace V] (N : ℕ) :=
  ∀ i : Fin (N - 1), FiniteMeasure (Fin (i.val + 2) → V)
def boundedOccupation (N : ℕ) (μs : BoundedLaws V N) : FiniteMeasure (V × V) :=
  ∑ i, ∑ ij : PairIndex (i.val + 2),
    (μs i).map (fun v => (v ij.val.1, v ij.val.2))
def boundedLaws (N : ℕ) (μs : BoundedLaws V N) : Laws V :=
  assemble (fun i => i.val + 2) (fun i => (μs i : Measure _))
theorem boundedOccupation_toMeasure (N : ℕ) (μs : BoundedLaws V N) :
    (boundedOccupation N μs : Measure (V × V)) = occupation (boundedLaws N μs) := by
  rw [boundedLaws, occupation_assemble]
  simp [boundedOccupation, orderOccupation, FiniteMeasure.toMeasure_sum]
theorem boundedLaws_finite (N : ℕ) (μs : BoundedLaws V N) (n : ℕ) :
    IsFiniteMeasure (boundedLaws N μs n) := assemble_finite _ _ n
theorem boundedLaws_apply (N : ℕ) (μs : BoundedLaws V N) (i : Fin (N - 1)) :
    boundedLaws N μs (i.val + 2) = (μs i : Measure _) := by
  classical
  unfold boundedLaws assemble
  rw [Finset.sum_eq_single i]
  · exact singleOrder_self _ _
  · intro j _ hji
    apply singleOrder_ne
    intro h
    have hval : j.val + 2 = i.val + 2 := h
    exact hji (Fin.ext (by omega))
  · simp
theorem boundedLaws_eq_zero (N : ℕ) (μs : BoundedLaws V N) (n : ℕ)
    (hn : n < 2 ∨ N < n) : boundedLaws N μs n = 0 := by
  classical
  unfold boundedLaws assemble
  apply Finset.sum_eq_zero
  intro i _
  apply singleOrder_ne
  intro h
  have hval : i.val + 2 = n := h
  have hi := i.isLt
  omega
theorem cost_boundedLaws (N : ℕ) (μs : BoundedLaws V N) :
    cost (boundedLaws N μs) = (finiteCost μs : ℝ) := by
  rw [boundedLaws, cost_assemble]
  simp only [finiteCost, NNReal.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl
def restrictOrders (N : ℕ) (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)] : BoundedLaws V N :=
  fun i => ⟨μ (i.val + 2), inferInstance⟩
theorem boundedLaws_restrictOrders (N : ℕ) (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (hcap : ∀ n, n < 2 ∨ N < n → μ n = 0) :
    boundedLaws N (restrictOrders N μ) = μ := by
  funext n
  by_cases hn : n < 2 ∨ N < n
  · rw [boundedLaws_eq_zero N _ n hn, hcap n hn]
  · let i : Fin (N - 1) := ⟨n - 2, by omega⟩
    have hi : i.val + 2 = n := by dsimp [i]; omega
    rw [← hi, boundedLaws_apply]
    rfl
theorem boundedOccupation_restrictOrders (N : ℕ) (μ : Laws V)
    [∀ n, IsFiniteMeasure (μ n)] (hcap : ∀ n, n < 2 ∨ N < n → μ n = 0) :
    (boundedOccupation N (restrictOrders N μ) : Measure (V × V)) = occupation μ := by
  rw [boundedOccupation_toMeasure, boundedLaws_restrictOrders N μ hcap]
theorem cost_restrictOrders (N : ℕ) (μ : Laws V) [∀ n, IsFiniteMeasure (μ n)]
    (hcap : ∀ n, n < 2 ∨ N < n → μ n = 0) :
    (finiteCost (restrictOrders N μ) : ℝ) = cost μ := by
  rw [← cost_boundedLaws, boundedLaws_restrictOrders N μ hcap]
section Compactness
variable [MetricSpace V] [CompactSpace V] [BorelSpace V]
omit [MeasurableSpace V] [CompactSpace V] [BorelSpace V] in
private theorem continuous_tuplePair {n : ℕ} (ij : PairIndex n) :
    Continuous (fun v : Fin n → V => (v ij.val.1, v ij.val.2)) :=
  (continuous_apply _).prodMk (continuous_apply _)
theorem continuous_boundedOccupation (N : ℕ) :
    Continuous (boundedOccupation (V := V) N) := by
  unfold boundedOccupation
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro ij _
  exact (FiniteMeasure.continuous_map (continuous_tuplePair ij)).comp (continuous_apply i)
theorem bounded_component_mass_le (N : ℕ) (ν : FiniteMeasure (V × V))
    {μs : BoundedLaws V N} (hbalance : boundedOccupation N μs = ν) (i : Fin (N - 1)) :
    (μs i).mass ≤ ν.mass := by
  let ij : PairIndex (i.val + 2) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega⟩
  have hle : (μs i : Measure (Fin (i.val + 2) → V)).map
      (fun v => (v ij.val.1, v ij.val.2)) ≤
      (boundedOccupation N μs : Measure (V × V)) := by
    rw [boundedOccupation_toMeasure, boundedLaws, occupation_assemble]
    apply le_trans (pair_le_orderOccupation _ _ ij)
    exact Finset.single_le_sum
      (f := fun j : Fin (N - 1) => orderOccupation (j.val + 2)
        (μs j : Measure (Fin (j.val + 2) → V)))
      (fun _ _ => by intro s; exact bot_le) (Finset.mem_univ i)
  have hm := hle Set.univ
  rw [Measure.map_apply (continuous_tuplePair ij).measurable MeasurableSet.univ,
    Set.preimage_univ, hbalance] at hm
  exact ENNReal.toNNReal_mono (measure_ne_top _ _) hm
theorem isCompact_bounded_balanced (N : ℕ) (ν : FiniteMeasure (V × V)) :
    IsCompact {μs : BoundedLaws V N | boundedOccupation N μs = ν} := by
  have hbox : IsCompact {μs : BoundedLaws V N | ∀ i, (μs i).mass ≤ ν.mass} :=
    isCompact_pi_infinite (fun i : Fin (N - 1) =>
      isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Fin (i.val + 2) → V) ν.mass)
  exact hbox.of_isClosed_subset
    (isClosed_eq (continuous_boundedOccupation N) continuous_const)
    (fun μs hμs i => bounded_component_mass_le N ν hμs i)
theorem exists_bounded_cost_limit (N : ℕ) (ν : FiniteMeasure (V × V))
    (A : Set (BoundedLaws V N)) (hA : IsClosed A)
    (μs : ℕ → BoundedLaws V N)
    (hμs : ∀ m, μs m ∈ A ∧ boundedOccupation N (μs m) = ν)
    (c : ℝ≥0) (hc : Filter.Tendsto (fun m => finiteCost (μs m)) Filter.atTop (nhds c)) :
    ∃ η ∈ A, boundedOccupation N η = ν ∧ finiteCost η = c := by
  have hk := (isCompact_bounded_balanced N ν).inter_left hA
  have hclosed := (hk.image continuous_cost).isClosed
  have hmem : c ∈ finiteCost '' (A ∩ {η | boundedOccupation N η = ν}) :=
    hclosed.mem_of_tendsto hc (Filter.Eventually.of_forall (fun m => ⟨μs m, hμs m, rfl⟩))
  obtain ⟨η, hη, heq⟩ := hmem
  exact ⟨η, hη.1, hη.2, heq⟩
theorem isClosed_bounded_symmetric (N : ℕ) :
    IsClosed {μs : BoundedLaws V N | ∀ i (σ : Equiv.Perm (Fin (i.val + 2))),
      (μs i).map (fun v => v ∘ σ) = μs i} := by
  apply isClosed_invariant
    (Ω := fun i : Fin (N - 1) => Fin (i.val + 2) → V)
    (J := fun i => Equiv.Perm (Fin (i.val + 2))) (fun _ σ v => v ∘ σ)
  intro i σ
  exact continuous_pi (fun j => continuous_apply (σ j))
theorem exists_bounded_real_cost_limit (N : ℕ) (ν : FiniteMeasure (V × V))
    (A : Set (BoundedLaws V N)) (hA : IsClosed A)
    (μs : ℕ → BoundedLaws V N)
    (hμs : ∀ m, μs m ∈ A ∧ boundedOccupation N (μs m) = ν)
    (c : ℝ) (hc : Filter.Tendsto (fun m => (finiteCost (μs m) : ℝ))
      Filter.atTop (nhds c)) :
    ∃ η ∈ A, boundedOccupation N η = ν ∧ (finiteCost η : ℝ) = c := by
  have hk := (isCompact_bounded_balanced N ν).inter_left hA
  have hcont : Continuous (fun η : BoundedLaws V N => (finiteCost η : ℝ)) :=
    NNReal.continuous_coe.comp continuous_cost
  have hclosed := (hk.image hcont).isClosed
  have hmem : c ∈ (fun η => (finiteCost η : ℝ)) ''
      (A ∩ {η | boundedOccupation N η = ν}) :=
    hclosed.mem_of_tendsto hc (Filter.Eventually.of_forall (fun m => ⟨μs m, hμs m, rfl⟩))
  obtain ⟨η, hη, heq⟩ := hmem
  exact ⟨η, hη.1, hη.2, heq⟩
theorem exists_symmetric_laws_cost_limit (N : ℕ) (ν : FiniteMeasure (V × V))
    (μs : ℕ → Laws V) [∀ m n, IsFiniteMeasure (μs m n)]
    (hcap : ∀ m n, n < 2 ∨ N < n → μs m n = 0)
    (hsym : ∀ m n (σ : Equiv.Perm (Fin n)), (μs m n).map (fun v => v ∘ σ) = μs m n)
    (hbalance : ∀ m, occupation (μs m) = (ν : Measure (V × V)))
    (c : ℝ) (hc : Filter.Tendsto (fun m => cost (μs m)) Filter.atTop (nhds c)) :
    ∃ μ : Laws V, (∀ n, IsFiniteMeasure (μ n)) ∧
      (∀ n, n < 2 ∨ N < n → μ n = 0) ∧
      (∀ n (σ : Equiv.Perm (Fin n)), (μ n).map (fun v => v ∘ σ) = μ n) ∧
      occupation μ = (ν : Measure (V × V)) ∧ cost μ = c := by
  let A : Set (BoundedLaws V N) := {η | ∀ i (σ : Equiv.Perm (Fin (i.val + 2))),
    (η i).map (fun v => v ∘ σ) = η i}
  have hA : IsClosed A := isClosed_bounded_symmetric N
  have happrox (m : ℕ) : restrictOrders N (μs m) ∈ A ∧
      boundedOccupation N (restrictOrders N (μs m)) = ν := by
    constructor
    · intro i σ
      apply FiniteMeasure.toMeasure_injective
      exact hsym m (i.val + 2) σ
    · apply FiniteMeasure.toMeasure_injective
      rw [boundedOccupation_restrictOrders N (μs m) (hcap m), hbalance m]
  have hcost : Filter.Tendsto (fun m => (finiteCost (restrictOrders N (μs m)) : ℝ))
      Filter.atTop (nhds c) := by
    simpa only [cost_restrictOrders N (μs _) (hcap _)] using hc
  obtain ⟨η, hη, hbalanceη, hcostη⟩ :=
    exists_bounded_real_cost_limit N ν A hA (fun m => restrictOrders N (μs m)) happrox c hcost
  refine ⟨boundedLaws N η, boundedLaws_finite N η, boundedLaws_eq_zero N η, ?_, ?_, ?_⟩
  · intro n σ
    by_cases hn : n < 2 ∨ N < n
    · simp [boundedLaws_eq_zero N η n hn]
    · let i : Fin (N - 1) := ⟨n - 2, by omega⟩
      have hi : i.val + 2 = n := by dsimp [i]; omega
      revert σ
      rw [← hi]
      intro σ
      rw [boundedLaws_apply]
      exact congrArg FiniteMeasure.toMeasure (hη i σ)
  · rw [← boundedOccupation_toMeasure, hbalanceη]
  · rw [cost_boundedLaws, hcostη]
end Compactness
end Erdos1017.PhysicalPrimal
end
end
-- PhysicalPrimalAttainment
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace Erdos1017.PhysicalPrimal
private theorem charge_eq_tupleCharge {Ω : Type*} {n : ℕ}
    (Y : Ω → Ω → ℝ) (v : Fin n → Ω) :
    charge (Function.uncurry Y) v = FiniteArity.tupleCharge Y v := by
  classical
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then Y (v i) (v j) else 0) =
      ∑ ij : PairIndex n, Y (v ij.val.1) (v ij.val.2) := by
    rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
      if ij.1 ≠ ij.2 then Y (v ij.1) (v ij.2) else 0), ← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
      (fun ij => Y (v ij.1) (v ij.2))
  simp only [ne_eq, ite_not] at hsum
  unfold charge FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  exact congrArg (fun x : ℝ => x / 2) hsum.symm
variable {V : Type*} [MeasurableSpace V] [MetricSpace V] [CompactSpace V] [BorelSpace V]
  [MeasurableSpace.CountablyGenerated V] {μ : Measure V}
  [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem exists_primal_of_sampled_cost_tendsto (N : ℕ) (hN : 2 ≤ N)
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : V × V → ℝ) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique (Function.uncurry A) v → charge Y v ≤ 1)
    (hcost : Tendsto (fun m =>
      cost (PhysicalPrimalSampling.optimalSampledLaws (n := m + 2) μ N hN A hsym))
      atTop (nhds ((∫ z, Y z ∂graphDemand μ {p | A p.1 p.2 = true}) / 2))) :
    ∃ η : Laws V, (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, n < 2 ∨ N < n → η n = 0) ∧
      (∀ n (σ : Equiv.Perm (Fin n)), (η n).map (fun v => v ∘ σ) = η n) ∧
      Feasible (fun x y => A x y = true) (graphDemand μ {p | A p.1 p.2 = true}) η ∧
      cost η = (∫ z, Y z ∂graphDemand μ {p | A p.1 p.2 = true}) / 2 ∧
      (∀ n, ∀ᵐ v ∂η n, Function.Injective v) ∧
      ∀ n, ∀ᵐ v ∂η n, charge Y v = 1 := by
  let E : Set (V × V) := {p | A p.1 p.2 = true}
  have hE : MeasurableSet E := hA (measurableSet_singleton true)
  have : IsFiniteMeasure (graphDemand μ E) := by unfold graphDemand; infer_instance
  let ν : FiniteMeasure (V × V) := ⟨graphDemand μ E, inferInstance⟩
  let ρ : ℕ → Laws V := fun m =>
    PhysicalPrimalSampling.optimalSampledLaws (n := m + 2) μ N hN A hsym
  obtain ⟨η, hfinite, hcap, hperm, hbalance, hvalue⟩ :=
    exists_symmetric_laws_cost_limit N ν ρ
      (fun _ => PhysicalPrimalSampling.optimalSampledLaws_zero_of_order μ N hN A hsym)
      (fun _ => PhysicalPrimalSampling.optimalSampledLaws_symmetric μ N hN A hsym)
      (fun _ => PhysicalPrimalSampling.optimalSampledLaws_occupation μ (by omega) N hN A hsym hA)
      _ hcost
  have hbalance : occupation η = graphDemand μ E := hbalance
  have hfeasible : Feasible (fun x y => A x y = true) (graphDemand μ E) η :=
    feasible_graphDemand_of_balance η μ E hE (hcap 0 (Or.inl (by omega)))
      (hcap 1 (Or.inl (by omega))) hbalance
  have hint : Integrable Y (graphDemand μ E) :=
    (PhysicalCliqueRepresentative.integrable_of_bounded (μ.prod μ) hY b hbound).mono_measure
      Measure.restrict_le_self
  obtain ⟨Z, _, hZ0, _, _, hlicense⟩ :=
    PhysicalCliqueRepresentative.exists_common_pair_null μ hA hY b hb hbound htest
  have havoid : ∀ᵐ z ∂graphDemand μ E, z ∉ Z :=
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hZ0)
  have : ∀ n, IsFiniteMeasure (η n) := hfinite
  refine ⟨η, hfinite, hcap, hperm, hfeasible, hvalue, ?_, ?_⟩
  · exact ae_injective_graphDemand_of_balance η μ E hbalance
  · exact ae_tight_of_pairwise_tests η (fun x y => A x y = true) (graphDemand μ E)
      Y hfeasible hint (fun z => z ∉ Z) havoid hlicense hvalue
theorem exists_primal_of_finite_order_equality (N : ℕ) (hN : 2 ≤ N)
    (A : V → V → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : V → V → ℝ)
    (hY : Measurable (Function.uncurry Y))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Function.uncurry Y z| ≤ b)
    (hfull : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ A Y n)
    (hobjective : FiniteCappedSamplingCost.physicalObjective μ Y =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A))
    (hvalue : CappedModel.capValue V μ N (FiniteCappedSamplingCost.physicalDensity μ A) =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A)) :
    ∃ η : Laws V, (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, n < 2 ∨ N < n → η n = 0) ∧
      (∀ n (σ : Equiv.Perm (Fin n)), (η n).map (fun v => v ∘ σ) = η n) ∧
      Feasible (fun x y => A x y = true) (graphDemand μ {p | A p.1 p.2 = true}) η ∧
      cost η = FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A) ∧
      (∀ n, ∀ᵐ v ∂η n, Function.Injective v) ∧
      ∀ n, ∀ᵐ v ∂η n, charge (Function.uncurry Y) v = 1 := by
  let E : Set (V × V) := {p | A p.1 p.2 = true}
  have hE : MeasurableSet E := hA (measurableSet_singleton true)
  have hobj : (∫ z, Function.uncurry Y z ∂graphDemand μ E) / 2 =
      FiniteCappedSamplingCost.physicalObjective μ Y := by
    have heq : E.indicator (Function.uncurry Y) =ᵐ[μ.prod μ] Function.uncurry Y := by
      filter_upwards [hzero] with z hz
      by_cases h : A z.1 z.2 = true
      · simp [E, h]
      · have hf : A z.1 z.2 = false := Bool.eq_false_iff.mpr h
        simp [E, h, hz hf, Function.uncurry]
    rw [graphDemand, ← integral_indicator hE, integral_congr_ae heq]
    rfl
  have hdual := hobj.trans hobjective
  have hint := PhysicalCliqueRepresentative.integrable_of_bounded (μ.prod μ) hY b hbound
  have ht := FiniteCappedSamplingCost.expectedCappedCost_tendsto_densityLimit
    A hsym hA Y hint hYsym hzero N hN (fun k hk _ => hfull k hk) hobjective hvalue
  have hcost : Tendsto (fun m =>
      cost (PhysicalPrimalSampling.optimalSampledLaws (n := m + 2) μ N hN A hsym))
      atTop (nhds ((∫ z, Function.uncurry Y z ∂graphDemand μ E) / 2)) := by
    rw [hdual]
    have hshift : Tendsto (fun m =>
        FiniteCappedSamplingCost.expectedCappedCost μ A hsym N (m + 2)) atTop
        (nhds (FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A))) :=
      ht.comp (Filter.tendsto_add_atTop_nat 2)
    simpa only [PhysicalPrimalSampling.optimalSampledLaws_cost μ N hN A hsym hA,
      FiniteCappedSamplingCost.expectedCappedCost] using hshift
  have htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique (Function.uncurry A) v →
        charge (Function.uncurry Y) v ≤ 1 := by
    intro n hn
    filter_upwards [hfull n hn] with v hv hclique
    rw [charge_eq_tupleCharge]
    exact hv hclique
  obtain ⟨η, hfinite, hcap, hperm, hfeasible, hcost, hinjective, htight⟩ :=
    exists_primal_of_sampled_cost_tendsto N hN A hsym hA (Function.uncurry Y) hY
      b hb hbound htest hcost
  exact ⟨η, hfinite, hcap, hperm, hfeasible, hcost.trans hdual, hinjective, htight⟩
end Erdos1017.PhysicalPrimal
end
end
-- CappedPhysicalPrimal
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem ae_physical_charge_eq_original (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (η : PhysicalPrimal.Laws Ω)
    (hbalance : PhysicalPrimal.occupation η = PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}) (n : ℕ) :
    (PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m))) =ᵐ[η n]
      PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) := by
  have hpair : ∀ᵐ p ∂PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true},
      PhysicalRepresentative.charge W m p.1 p.2 = chargeKernel W p.1 p.2 :=
    ae_mono Measure.restrict_le_self (PhysicalRepresentative.charge_ae_eq W m hsupport)
  filter_upwards [PhysicalPrimal.ae_all_pairs_of_balance η _ hbalance _ hpair n] with v hv
  unfold PhysicalPrimal.charge
  congr 1
  apply Finset.sum_congr rfl
  intro ij _
  exact hv ij.val.1 ij.val.2 ij.property
theorem physical_graphDemand_eq_momentDemand (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0) :
    PhysicalPrimal.graphDemand μ {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} =
      (μ.prod μ).withDensity (fun p => ENNReal.ofReal (W.moment CappedColor.adjacency p)) := by
  let E : Set (Ω × Ω) := {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have heq : E.indicator (1 : Ω × Ω → ℝ≥0∞) =ᵐ[μ.prod μ]
      fun p => ENNReal.ofReal (W.moment CappedColor.adjacency p) := by
    filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport] with p hp
    rw [hp]
    by_cases h : PhysicalRepresentative.adjacency W m p.1 p.2 = true <;> simp [E, h]
  change (μ.prod μ).restrict E = _
  rw [← withDensity_indicator_one hE]
  exact withDensity_congr_ae heq
theorem ae_physical_original_clique (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (η : PhysicalPrimal.Laws Ω)
    (hbalance : PhysicalPrimal.occupation η = PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}) (n : ℕ) :
    ∀ᵐ v ∂η n, ∀ i j, i ≠ j → W.moment CappedColor.adjacency (v i, v j) = 1 := by
  have hE := (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hpair : ∀ᵐ p ∂PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true},
      W.moment CappedColor.adjacency p = 1 := by
    filter_upwards [ae_mono Measure.restrict_le_self
      (PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport), ae_restrict_mem hE] with p hp hG
    change PhysicalRepresentative.adjacency W m p.1 p.2 = true at hG
    simpa only [hG, ↓reduceIte] using hp
  exact PhysicalPrimal.ae_all_pairs_of_balance η _ hbalance _ hpair n
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [MeasurableSpace.CountablyGenerated Ω] [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem exists_physical_primal_of_finite_order_equality
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W)) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (N : ℕ) (hN : 2 ≤ N)
    (hvalue : capValue Ω μ N (density W) = FractionalGraph.densityLimit (density W)) :
    ∃ η : PhysicalPrimal.Laws Ω, (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, n < 2 ∨ N < n → η n = 0) ∧
      (∀ n (σ : Equiv.Perm (Fin n)), (η n).map (fun v => v ∘ σ) = η n) ∧
      PhysicalPrimal.Feasible (fun x y => PhysicalRepresentative.adjacency W m x y = true)
        (PhysicalPrimal.graphDemand μ {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}) η ∧
      PhysicalPrimal.cost η = objective W ∧
      (∀ n, ∀ᵐ v ∂η n, Function.Injective v) ∧
      ∀ n, ∀ᵐ v ∂η n, PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) v = 1 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hd : FiniteCappedSamplingCost.physicalDensity μ A = density W :=
    PhysicalRepresentative.density_eq W m hsupport
  have ho : FiniteCappedSamplingCost.physicalObjective μ Y = objective W :=
    PhysicalRepresentative.objective_eq W m hsupport
  have hphysicalObjective : FiniteCappedSamplingCost.physicalObjective μ Y =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A) := by
    rw [ho, hd]
    exact hopt
  have hphysicalValue : capValue Ω μ N (FiniteCappedSamplingCost.physicalDensity μ A) =
      FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity μ A) := by
    rw [hd]
    exact hvalue
  obtain ⟨η, hfinite, hcap, hperm, hfeasible, hcost, hinjective, htight⟩ :=
    PhysicalPrimal.exists_primal_of_finite_order_equality N hN A
      (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.measurable_adjacency W m)
      Y (PhysicalRepresentative.measurable_charge W m)
      (Filter.Eventually.of_forall (fun p => PhysicalRepresentative.charge_symm W m p.1 p.2))
      (Filter.Eventually.of_forall (fun p => PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2))
      3 (by norm_num) (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
      (fun n _ => PhysicalRepresentative.full_feasible W hW m hsupport hdet n)
      hphysicalObjective hphysicalValue
  have hcost : PhysicalPrimal.cost η = objective W := by
    rw [hd] at hcost
    exact hcost.trans hopt.symm
  refine ⟨η, hfinite, hcap, hperm, hfeasible, hcost, hinjective, ?_⟩
  intro n
  filter_upwards [htight n,
    ae_physical_charge_eq_original W m hsupport η hfeasible.2.2.2 n] with v hv heq
  rw [← heq]
  exact hv
theorem exists_original_physical_primal_of_finite_order_equality
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W)) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (N : ℕ) (hN : 2 ≤ N)
    (hvalue : capValue Ω μ N (density W) = FractionalGraph.densityLimit (density W)) :
    ∃ η : PhysicalPrimal.Laws Ω, (∀ n, IsFiniteMeasure (η n)) ∧
      (∀ n, n < 2 ∨ N < n → η n = 0) ∧
      (∀ n (σ : Equiv.Perm (Fin n)), (η n).map (fun v => v ∘ σ) = η n) ∧
      PhysicalPrimal.Feasible (fun x y => W.moment CappedColor.adjacency (x, y) = 1)
        ((μ.prod μ).withDensity (fun p => ENNReal.ofReal (W.moment CappedColor.adjacency p))) η ∧
      PhysicalPrimal.cost η = objective W ∧
      (∀ n, ∀ᵐ v ∂η n, Function.Injective v) ∧
      ∀ n, ∀ᵐ v ∂η n, PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) v = 1 := by
  obtain ⟨η, hfinite, hcap, hperm, hfeasible, hcost, hinjective, htight⟩ :=
    exists_physical_primal_of_finite_order_equality W hW hopt m hsupport hdet N hN hvalue
  refine ⟨η, hfinite, hcap, hperm, ?_, hcost, hinjective, htight⟩
  exact ⟨hfeasible.1, hfeasible.2.1,
    ae_physical_original_clique W m hsupport η hfeasible.2.2.2,
    hfeasible.2.2.2.trans (physical_graphDemand_eq_momentDemand W m hsupport)⟩
end Erdos1017.CappedModel
end
end
