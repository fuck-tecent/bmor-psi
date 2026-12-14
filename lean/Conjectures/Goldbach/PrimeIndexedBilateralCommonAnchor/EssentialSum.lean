import Mathlib

open MeasureTheory

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ConnectedSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

omit [T2Space G] [ConnectedSpace G] in
/-- Averaging the overlap of A with the reflected translates of B gives
the product of their measures by Fubini and translation invariance. -/
theorem overlap_mean {A B : Set G} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫ z : G, μ.real {x | x ∈ A ∧ z - x ∈ B} ∂μ) = μ.real A * μ.real B := by
  classical
  let S : Set (G × G) := {p | p.2 ∈ A ∧ p.1 - p.2 ∈ B}
  have hs : MeasurableSet S :=
    (ha.preimage measurable_snd).inter (hb.preimage (measurable_fst.sub measurable_snd))
  let F := fun z x : G => S.indicator (fun _ => (1 : ℝ)) (z,x)
  have hF : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hz (z : G) : (∫ x, F z x ∂μ) = μ.real {x | x ∈ A ∧ z - x ∈ B} := by
    have h : MeasurableSet {x | x ∈ A ∧ z - x ∈ B} :=
      ha.inter (hb.preimage (measurable_const.sub measurable_id))
    exact integral_indicator_one h
  have hx (x : G) : (∫ z, F z x ∂μ) = A.indicator (fun _ => μ.real B) x := by
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      calc
        _ = ∫ z, B.indicator (1 : G → ℝ) (z - x) ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z => by simp [F, S, Set.indicator, h]
        _ = ∫ z, B.indicator (1 : G → ℝ) z ∂μ := integral_sub_right_eq_self _ _
        _ = _ := integral_indicator_one hb
    · simp [F, S, Set.indicator, h]
  simp_rw [← hz]
  rw [integral_integral_swap hF]
  simp_rw [hx]
  rw [integral_indicator_const _ ha, smul_eq_mul]

end BilateralAnchor

open MeasureTheory
open scoped ENNReal

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [ConnectedSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  [IsProbabilityMeasure μ]

omit [ConnectedSpace G] [SecondCountableTopology G] in
/-- The measure of the overlap with a reflected translate is continuous. -/
theorem overlap_continuous {A B : Set G} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Continuous (fun z : G => μ.real {x | x ∈ A ∧ z - x ∈ B}) := by
  let T : G → C(G, G) := fun z => ⟨fun x => z - x, continuous_const.sub continuous_id⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_fst.sub continuous_snd)
  have hμ (z : G) : MeasurePreserving (T z) μ μ := μ.measurePreserving_sub_left z
  let f : Lp ℝ 1 μ := indicatorConstLp 1 hb (measure_ne_top μ B) (1 : ℝ)
  have hf : Continuous (fun _ : G => f) := continuous_const
  have hL := hf.compMeasurePreservingLp hT hμ ENNReal.one_ne_top
  refine ((continuous_setIntegral (E := ℝ) (μ := μ) A).comp hL).congr ?_
  intro z
  simp only [Function.comp_apply, f, Lp.indicatorConstLp_compMeasurePreserving,
    setIntegral_indicatorConstLp ha, smul_eq_mul, mul_one]
  rw [Set.inter_comm]
  rfl

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [ConnectedSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

private def kEss (μ : Measure G) (A B : Set G) : Set G :=
  {z : G | 0 < μ.real {x | x ∈ A ∧ z - x ∈ B}}

omit [SecondCountableTopology G] [ConnectedSpace G] [IsProbabilityMeasure μ] in
private theorem k_reflect (z : G) (A : Set G) :
    μ.real {x | z - x ∈ A} = μ.real A := by
  have e : {x | z - x ∈ A} = Neg.neg ⁻¹' ((fun x => z + x) ⁻¹' A) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
  rw [e, measureReal_def, μ.measure_preimage_neg, measure_preimage_add, measureReal_def]

omit [SecondCountableTopology G] [ConnectedSpace G] in
/-- The two branches of the transformed intersection lie in the original
intersection and a reflected copy of it, respectively. -/
private theorem k_transform (A B : Set G) (t : G) :
    kEss μ (A ∪ {x | x - t ∈ B}) (B ∩ {x | t + x ∈ A}) ⊆ kEss μ A B := by
  intro z hz
  let E := {x | x ∈ A ∧ z - x ∈ B}
  have hsub : {x | x ∈ A ∪ {x | x - t ∈ B} ∧ z - x ∈ B ∩ {x | t + x ∈ A}} ⊆
      E ∪ {x | t + z - x ∈ E} := by
    rintro x ⟨ha, hb, hc⟩
    rcases ha with hx | hx
    · exact Or.inl ⟨hx, hb⟩
    · right
      change t + (z - x) ∈ A at hc
      change x - t ∈ B at hx
      exact ⟨by rwa [add_sub_assoc], by rwa [show z - (t + z - x) = x - t by abel]⟩
  have h : 0 < μ.real E + μ.real {x | t + z - x ∈ E} :=
    lt_of_lt_of_le hz ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  rw [k_reflect] at h
  change 0 < μ.real E
  linarith

omit [ConnectedSpace G] in
private theorem k_bound {A B C : Set G} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (hb' : 0 < μ.real B) (hs : kEss μ A B ⊆ C) :
    μ.real A ≤ μ.real C := by
  have hi : Integrable (fun z : G => μ.real {x | x ∈ A ∧ z - x ∈ B}) μ :=
    (overlap_continuous (μ := μ) ha hb).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (C.indicator (fun _ => μ.real B)) μ :=
    (integrable_const _).indicator hc
  apply le_of_mul_le_mul_right _ hb'
  rw [← overlap_mean ha hb, ← smul_eq_mul, ← integral_indicator_const _ hc]
  refine integral_mono hi hj fun z => ?_
  by_cases hz : z ∈ C
  · rw [Set.indicator_of_mem hz]
    exact (measureReal_mono (show {x | x ∈ A ∧ z - x ∈ B} ⊆ {x | z - x ∈ B}
      from fun _ h => h.2)).trans_eq (k_reflect z B)
  · rw [Set.indicator_of_notMem hz]
    exact le_of_not_gt (fun h => hz (hs h))

/-- Choose the shift of the union and intersection transform so that
the intersection has exactly its mean measure. -/
private theorem k_move {A B : Set G} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ∃ A' B' : Set G, MeasurableSet A' ∧ MeasurableSet B' ∧
      kEss μ A' B' ⊆ kEss μ A B ∧
      μ.real A' + μ.real B' = μ.real A + μ.real B ∧
      μ.real B' = μ.real A * μ.real B ∧ μ.real A ≤ μ.real A' := by
  let R := Neg.neg ⁻¹' B
  have hr : MeasurableSet R := hb.preimage measurable_neg
  have he : μ.real R = μ.real B := by
    simp only [R, measureReal_def, μ.measure_preimage_neg]
  let f := fun t : G => μ.real {x | x ∈ A ∧ t - x ∈ R}
  have hcf : Continuous f := overlap_continuous ha hr
  have hf : Integrable f μ := hcf.integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨u, hu⟩ := exists_le_integral hf
  obtain ⟨v, hv⟩ := exists_integral_le hf
  obtain ⟨t, ht⟩ := intermediate_value_univ u v hcf (Set.mem_Icc.mpr ⟨hu, hv⟩)
  have hmean : (∫ t, f t ∂μ) = μ.real A * μ.real B :=
    (overlap_mean (μ := μ) ha hr).trans (by rw [he])
  rw [hmean] at ht
  let T := {x | x - t ∈ B}
  let J := B ∩ {x | t + x ∈ A}
  have hT : MeasurableSet T := hb.preimage (measurable_id.sub_const t)
  have hJ : MeasurableSet J := hb.inter (ha.preimage (measurable_const.add measurable_id))
  have heT : μ.real T = μ.real B := by
    have e : T = (fun x => -t + x) ⁻¹' B := by
      ext x
      simp only [T, Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg, add_comm]
    rw [e, measureReal_def, measure_preimage_add, measureReal_def]
  have heJ : μ.real J = μ.real (A ∩ T) := by
    have e : J = (fun x => t + x) ⁻¹' (A ∩ T) := by
      ext x
      simp only [J, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        and_comm, add_sub_cancel_left]
    rw [e, measureReal_def, measure_preimage_add, measureReal_def]
  have heF : f t = μ.real (A ∩ T) := by
    have e : {x | x ∈ A ∧ t - x ∈ R} = A ∩ T := by
      ext x
      simp only [R, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, neg_sub]
    exact congrArg μ.real e
  refine ⟨A ∪ T, J, ha.union hT, hJ, k_transform A B t, ?_,
    heJ.trans (heF.symm.trans ht), measureReal_mono Set.subset_union_left⟩
  rw [heJ, measureReal_union_add_inter hT, heT]

/-- Kneser's lower bound for the essential sum of two positive-measure
sets in a connected compact abelian group. -/
theorem essential_kneser {A B : Set G} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : 0 < μ.real A) (hb' : 0 < μ.real B) :
    min 1 (μ.real A + μ.real B) ≤ μ.real {z : G | 0 < μ.real {x | x ∈ A ∧ z - x ∈ B}} := by
  let C := kEss μ A B
  have hc : MeasurableSet C :=
    (isOpen_lt continuous_const (overlap_continuous (μ := μ) ha hb)).measurableSet
  change min 1 (μ.real A + μ.real B) ≤ μ.real C
  by_contra! h
  obtain ⟨hc1, hcs⟩ := lt_min_iff.mp h
  have hi (n : ℕ) : ∃ A' B' : Set G, MeasurableSet A' ∧ MeasurableSet B' ∧
      kEss μ A' B' ⊆ C ∧ μ.real A' + μ.real B' = μ.real A + μ.real B ∧
      0 < μ.real A' ∧ 0 < μ.real B' ∧ μ.real B' ≤ μ.real C ^ n * μ.real B := by
    induction n with
    | zero => exact ⟨A, B, ha, hb, Set.Subset.rfl, rfl, ha', hb', by simp⟩
    | succ n ih =>
      obtain ⟨D, E, hd, he, hs, hsum, hd', he', hsmall⟩ := ih
      have hdc := k_bound hd he hc he' hs
      obtain ⟨F, J, hf, hj, ht, hsum', hprod, hdf⟩ := k_move (μ := μ) hd he
      refine ⟨F, J, hf, hj, ht.trans hs, hsum'.trans hsum, hd'.trans_le hdf,
        (mul_pos hd' he').trans_eq hprod.symm, ?_⟩
      rw [hprod, pow_succ', mul_assoc]
      exact mul_le_mul hdc hsmall he'.le measureReal_nonneg
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hcs) hb') hc1
  obtain ⟨D, E, hd, he, hs, hsum, _, he', hsmall⟩ := hi n
  have hdc := k_bound hd he hc he' hs
  linarith only [hdc, hsum, hsmall, (lt_div_iff₀ hb').mp hn]

end BilateralAnchor
