import Conjectures.Erdos.P1017.Part040

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MaskedCompletionDensityReturn
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel.MaskedZeroCompletion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem weightedPairIntegral_affine
    (K K₀ K₁ : Ω → Ω → ℝ) (c : ℝ)
    {B₀ B₁ : ℝ} (hK₀ : AEStronglyMeasurable
      (fun p : Ω × Ω => K₀ p.1 p.2) (μ.prod μ))
    (hB₀ : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K₀ p.1 p.2‖ ≤ B₀)
    (hK₁ : AEStronglyMeasurable
      (fun p : Ω × Ω => K₁ p.1 p.2) (μ.prod μ))
    (hB₁ : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K₁ p.1 p.2‖ ≤ B₁)
    (hEq : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      K p.1 p.2 = K₀ p.1 p.2 + c * K₁ p.1 p.2)
    (f : Lp ℝ 2 μ) :
    Variation.weightedPairIntegral K f =
      Variation.weightedPairIntegral K₀ f +
        c * Variation.weightedPairIntegral K₁ f := by
  have hInt₀ := KernelOperator.integrable_bilinear hK₀ hB₀ f f
  have hInt₁ := KernelOperator.integrable_bilinear hK₁ hB₁ f f
  unfold Variation.weightedPairIntegral
  calc
    (∫ p : Ω × Ω, K p.1 p.2 * f p.2 * f p.1 ∂μ.prod μ) =
        ∫ p : Ω × Ω,
          K₀ p.1 p.2 * f p.2 * f p.1 +
            c * (K₁ p.1 p.2 * f p.2 * f p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hEq] with p hp
      rw [hp]
      ring
    _ = _ := by
      rw [integral_add hInt₀ (hInt₁.const_mul c), integral_const_mul]
private theorem missing_weight_continuous
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (u : Variation.WeightDirections μ) :
    Continuous (fun s : ℝ =>
      ⟪T (Variation.vertexWeight (s • u)), Variation.vertexWeight (s • u)⟫ / 2) := by
  have hv : Continuous (fun s : ℝ => Variation.vertexWeight (s • u)) := by
    simp only [Variation.vertexWeight, map_smul]
    fun_prop
  exact ((T.continuous.comp hv).inner hv).div_const 2
theorem missingMass_eq_zero_of_full_optimum
    (W : Model Ω μ)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (u : Variation.WeightDirections μ)
    (hL : Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0)
    (hQ : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (mask : Set (Ω × Ω)) [DecidablePred (· ∈ mask)] (hmask : MeasurableSet mask)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ mask ↔ p ∈ mask)
    (hcap : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ
      (FiniteArity.maskAdjacency (PhysicalRepresentative.adjacency W m) mask)
      (FiniteArity.maskCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) mask m) n) :
    missingMass W m mask = 0 := by
  by_contra hzero
  have hpositive : 0 < missingMass W m mask := by
    by_contra hnot
    exact hzero (le_antisymm (le_of_not_gt hnot) (missingMass_nonneg W m mask))
  let K : Ω → Ω → ℝ := fun x y => missing W m mask (x, y)
  have hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ) := by
    simpa only [K] using (measurable_missing W m mask hmask).aestronglyMeasurable
  have hB : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K p.1 p.2‖ ≤ (1 : ℝ) := by
    filter_upwards with p
    change ‖missing W m mask p‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (missing_mem W m mask p).1]
    exact (missing_mem W m mask p).2
  let T := KernelOperator.operator K (by norm_num : (0 : ℝ) ≤ 1) hK hB
  let Z : ℝ → ℝ := fun s =>
    ⟪T (Variation.vertexWeight (s • u)), Variation.vertexWeight (s • u)⟫ / 2
  have hZweighted (s : ℝ) : Z s =
      Variation.weightedPairIntegral K (Variation.vertexWeight (s • u)) / 2 := by
    dsimp only [Z, T]
    rw [Variation.weightedPairIntegral_eq K (by norm_num) hK hB]
  have hZcontinuous : ContinuousAt Z 0 := (missing_weight_continuous T u).continuousAt
  have hZzero : Z 0 = missingMass W m mask := by
    rw [hZweighted]
    simp only [zero_smul, Variation.vertexWeight, map_zero, add_zero]
    rw [weightedPairIntegral_one]
    rfl
  let L := Variation.weightFirstVariation (adjacencyOperator W) u / 2
  let qGraph := Variation.weightSecondVariation (adjacencyOperator W) u u / 2
  let qShift := Variation.weightSecondVariation (shiftedOperator W m) u u / 2
  have hLnonzero : L ≠ 0 := div_ne_zero hL (by norm_num)
  have hqpositive : 0 < qShift := div_pos hQ (by norm_num)
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  obtain ⟨s, t, hsε, ht, _, _, _, hreturn, hgain⟩ :=
    CompletionDensityReturn.exists_small_exact_density_return L qGraph qShift Z
      hLnonzero hZcontinuous (hZzero ▸ hpositive) hqpositive ε hε
  let τ : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
  have hnorm : ‖s • u‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hsε.le (norm_nonneg u)
    have hpos := mul_pos hε (by norm_num : (0 : ℝ) < 1)
    nlinarith
  have : IsProbabilityMeasure
      (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))) :=
    weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (s • u) hnorm)
      (Variation.vertexWeight_integral (s • u))
  let V := model W m mask hmask hsym hm τ
  have hAdj (f : Lp ℝ 2 μ) :
      Variation.weightedPairIntegral (adjacencyKernel V) f =
        Variation.weightedPairIntegral (adjacencyKernel W) f +
          t * Variation.weightedPairIntegral K f := by
    apply weightedPairIntegral_affine _ _ _ t
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W) hK hB
    filter_upwards [adjacency_moment_ae_eq W m mask hmask hsym hm hsupport τ] with p hp
    simpa only [V, adjacencyKernel, K] using hp
  have hCharge (f : Lp ℝ 2 μ) :
      Variation.weightedPairIntegral (chargeKernel V) f =
        Variation.weightedPairIntegral (chargeKernel W) f +
          (m * t) * Variation.weightedPairIntegral K f := by
    apply weightedPairIntegral_affine _ _ _ (m * t)
      (chargeKernel_measurable W) (chargeKernel_bound W) hK hB
    filter_upwards [charge_moment_ae_eq W m mask hmask hsym hm hsupport τ] with p hp
    simpa only [V, chargeKernel, K] using hp
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  have hfirstEq := LinearMap.congr_fun (firstVariation_identity_of_shifted_zero W m hfirst) u
  simp only [LinearMap.smul_apply, smul_eq_mul] at hfirstEq
  have hsecondEq : Variation.weightSecondVariation (shiftedOperator W m) u u =
      Variation.weightSecondVariation (chargeOperator W) u u -
        m * Variation.weightSecondVariation (adjacencyOperator W) u u := by
    change ⟪shiftedOperator W m (Variation.directionToL2 u),
      Variation.directionToL2 u⟫ = _
    rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    rfl
  have hdensity : density (reweight V (s • u) hnorm) =
      density W + L * s + qGraph * s ^ 2 + t * Z s := by
    calc
      density (reweight V (s • u) hnorm) =
          (Variation.weightedPairIntegral (adjacencyKernel W)
            (Variation.vertexWeight (s • u)) +
            t * Variation.weightedPairIntegral K (Variation.vertexWeight (s • u))) / 2 := by
        rw [density_reweight]
        change Variation.weightedPairIntegral (adjacencyKernel V)
          (Variation.vertexWeight (s • u)) / 2 = _
        rw [hAdj]
      _ = density (reweight W (s • u) hnorm) + t * Z s := by
        rw [density_reweight W (s • u) hnorm, hZweighted]
        unfold adjacencyKernel
        ring
      _ = density W + L * s + qGraph * s ^ 2 + t * Z s := by
        rw [density_reweight_smul]
        dsimp only [L, qGraph]
        ring
  have hobjective : objective (reweight V (s • u) hnorm) =
      objective W + m * (L * s + qGraph * s ^ 2 + t * Z s) + qShift * s ^ 2 := by
    calc
      objective (reweight V (s • u) hnorm) =
          (Variation.weightedPairIntegral (chargeKernel W)
            (Variation.vertexWeight (s • u)) +
            (m * t) * Variation.weightedPairIntegral K (Variation.vertexWeight (s • u))) / 2 := by
        rw [objective_reweight]
        change Variation.weightedPairIntegral (chargeKernel V)
          (Variation.vertexWeight (s • u)) / 2 = _
        rw [hCharge]
      _ = objective (reweight W (s • u) hnorm) + m * t * Z s := by
        rw [objective_reweight W (s • u) hnorm, hZweighted]
        unfold chargeKernel
        ring
      _ = objective W + m * (L * s + qGraph * s ^ 2 + t * Z s) + qShift * s ^ 2 := by
        rw [objective_reweight_smul]
        dsimp only [L, qGraph, qShift]
        have hsecondCharge : Variation.weightSecondVariation (chargeOperator W) u u =
            Variation.weightSecondVariation (shiftedOperator W m) u u +
              m * Variation.weightSecondVariation (adjacencyOperator W) u u := by
          linear_combination -hsecondEq
        rw [hfirstEq, hsecondCharge]
        ring
  have hfull : FullFeasible V := fullFeasible_model W m mask hmask hsym hm hcap τ
  have hfeasible : FullFeasible (reweight V (s • u) hnorm) :=
    fullFeasible_reweight V hfull (s • u) hnorm
  have hdensityEq : density (reweight V (s • u) hnorm) = density W := by
    rw [hdensity]
    linarith
  have hbound := full_objective_le_of_density_eq W hopt _
    (reweight V (s • u) hnorm) hfeasible hdensityEq
  have hgainExact : objective (reweight V (s • u) hnorm) =
      objective W + qShift * s ^ 2 := by
    rw [hobjective, hreturn]
    ring
  rw [hgainExact] at hbound
  linarith [hgain]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem missingMass_eq_zero_of_fullStationaryClass
    (W : Model Ω μ) {d c m : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (mask : Set (Ω × Ω)) [DecidablePred (· ∈ mask)] (hmask : MeasurableSet mask)
    (hsym : ∀ p : Ω × Ω, p.swap ∈ mask ↔ p ∈ mask)
    (hcap : ∀ n, 2 ≤ n → FiniteArity.FeasibleOrder μ
      (FiniteArity.maskAdjacency (PhysicalRepresentative.adjacency W m) mask)
      (FiniteArity.maskCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) mask m) n) : missingMass W m mask = 0 := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨u, hL, hQ⟩ := hW.exists_transverse_positive_direction hd hgap
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  exact missingMass_eq_zero_of_full_optimum W hopt m (2 * (c - m * d))
    hW.multiplier_mem hs.strict_support hW.stationary u hL hQ mask hmask hsym hcap
end Erdos1017.CappedModel.MaskedZeroCompletion
end
end
-- RootCancelledCrossCompletion
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.FiniteArity
def crossMask {Ω : Type*} (C F : Set Ω) : Set (Ω × Ω) := (C ×ˢ F) ∪ (F ×ˢ C)
theorem measurableSet_crossMask {Ω : Type*} [MeasurableSpace Ω] (C F : Set Ω)
    (hC : MeasurableSet C) (hF : MeasurableSet F) : MeasurableSet (crossMask C F) :=
  (hC.prod hF).union (hF.prod hC)
theorem crossMask_symm {Ω : Type*} (C F : Set Ω) (p : Ω × Ω) :
    p.swap ∈ crossMask C F ↔ p ∈ crossMask C F := by
  simp only [crossMask, mem_union, mem_prod, Prod.swap]
  tauto
private theorem pairCharge_erase_cross {α : Type*} [DecidableEq α]
    (U : Finset α) (a : α) (ha : a ∈ U) (Y : α → α → ℝ)
    (hdiag : ∀ i, Y i i = 0) (hsym : ∀ i j, Y i j = Y j i) :
    pairCharge U Y = pairCharge (U.erase a) Y + ∑ b ∈ U.erase a, Y a b := by
  have hU : {a} ∪ U.erase a = U := by ext b; simp; grind
  have hdisj : Disjoint ({a} : Finset α) (U.erase a) := by simp
  nth_rw 1 [← hU]
  rw [pairCharge_union _ _ hdisj]
  simp only [pairCharge, crossSum, Finset.sum_singleton, hdiag, zero_div, zero_add]
  simp_rw [hsym a]
  ring
theorem pairCharge_le_of_root_cancelled_cross {α : Type*} [DecidableEq α]
    (U : Finset α) (Y : α → α → ℝ) (R C F : Set α) (ell : ℝ)
    (hdiag : ∀ i, Y i i = 0) (hsym : ∀ i j, Y i j = Y j i)
    (hCR : ∀ c ∈ C, c ∉ R) (hFC : ∀ f ∈ F, f ∉ C)
    (hroot : ∀ a ∈ U, ∀ b ∈ U, a ∈ R → b ∈ R → a = b)
    (hcross : ∀ f ∈ U, ∀ c ∈ U, f ∈ F → c ∈ C → Y f c ≤ -ell)
    (hstar : ∀ f ∈ U, ∀ r ∈ U, f ∈ F → r ∈ R → Y f r ≤ ell)
    (hbody : ∀ f ∈ U, ∀ b ∈ U, f ≠ b → f ∈ F → b ∉ R → Y f b ≤ 0)
    (htest : ∀ S ⊆ U, ¬(∃ c ∈ S, c ∈ C ∧ ∃ f ∈ S, f ∈ F) → pairCharge S Y ≤ 1) :
    pairCharge U Y ≤ 1 := by
  have hall : ∀ S : Finset α, S ⊆ U → pairCharge S Y ≤ 1 := by
    intro S
    refine Finset.strongInductionOn S ?_
    intro S ih hS
    by_cases hcrossS : ∃ c ∈ S, c ∈ C ∧ ∃ f ∈ S, f ∈ F
    · obtain ⟨c, hc, hcC, f, hf, hfF⟩ := hcrossS
      have hfc : f ≠ c := fun he => hFC f hfF (he ▸ hcC)
      have hc' : c ∈ S.erase f := Finset.mem_erase.mpr ⟨hfc.symm, hc⟩
      have hrow : (∑ b ∈ S.erase f, Y f b) ≤ 0 := by
        by_cases hex : ∃ r ∈ S.erase f, r ∈ R
        · obtain ⟨r, hr, hrR⟩ := hex
          have hcr : c ≠ r := fun he => hCR c hcC (he.symm ▸ hrR)
          calc
            _ ≤ ∑ b ∈ S.erase f,
                ((if b = c then -ell else 0) + (if b = r then ell else 0)) := by
              apply Finset.sum_le_sum
              intro b hb
              have hbS := Finset.mem_of_mem_erase hb
              by_cases hbc : b = c
              · subst b
                simpa only [ite_true, hcr, ite_false, add_zero] using
                  hcross f (hS hf) c (hS hc) hfF hcC
              · by_cases hbr : b = r
                · subst b
                  simpa only [hbc, ite_false, ite_true, zero_add] using
                    hstar f (hS hf) r (hS hbS) hfF hrR
                · simp only [hbc, hbr, ite_false, add_zero]
                  apply hbody f (hS hf) b (hS hbS) (Finset.ne_of_mem_erase hb).symm hfF
                  intro hbR
                  exact hbr (hroot b (hS hbS) r (hS (Finset.mem_of_mem_erase hr)) hbR hrR)
            _ = 0 := by simp [Finset.sum_add_distrib, hc', hr]
        · apply Finset.sum_nonpos
          intro b hb
          exact hbody f (hS hf) b (hS (Finset.mem_of_mem_erase hb))
            (Finset.ne_of_mem_erase hb).symm hfF (fun hbR => hex ⟨b, hb, hbR⟩)
      rw [pairCharge_erase_cross S f hf Y hdiag hsym]
      have hle := ih (S.erase f) (Finset.erase_ssubset hf)
        (Finset.Subset.trans (Finset.erase_subset _ _) hS)
      linarith
    · exact htest S hS hcrossS
  exact hall U Finset.Subset.rfl
theorem feasibleOrder_root_cancelled_cross
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (R C F : Set Ω) (hRC : Disjoint R C) (hRF : Disjoint R F) (hCF : Disjoint C F)
    (ell : ℝ) (hell : 0 ≤ ell)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → A p.1 p.2 = false)
    (hcross : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ F → A p.1 p.2 = false)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → Y p.1 p.2 ≤ 0)
    (hstar : ∀ᵐ p ∂μ.prod μ, p.1 ∈ F → p.2 ∈ R → Y p.1 p.2 ≤ ell)
    (hfull : ∀ n, FeasibleOrder μ A Y n) (n : ℕ) :
    FeasibleOrder μ (maskAdjacency A (crossMask C F))
      (maskCharge A Y (crossMask C F) (-ell)) n := by
  have hpairs := ae_all_pairs μ n _ (hroot.and (hcross.and (hbody.and hstar)))
  have hsub := ae_all_subtuples μ n n
    (fun _ v => TupleClique A v → tupleCharge Y v ≤ 1) (fun k _ => hfull k)
  filter_upwards [hpairs, hsub] with v hp hv hclique
  let Z := maskCharge A Y (crossMask C F) (-ell)
  let z (i j : Fin n) : ℝ := if i = j then 0 else Z (v i) (v j)
  have hsepC {x : Ω} (hx : x ∈ C) : x ∉ R := fun hr => Set.disjoint_left.mp hRC hr hx
  have hsepF {x : Ω} (hx : x ∈ F) : x ∉ R := fun hr => Set.disjoint_left.mp hRF hr hx
  have hsepFC {x : Ω} (hx : x ∈ F) : x ∉ C := fun hc => Set.disjoint_left.mp hCF hc hx
  have hZsym (x y : Ω) : Z x y = Z y x := by
    simp only [Z, maskCharge, crossMask, mem_union, mem_prod, hAsym x y, hYsym x y]
    congr 1
    exact propext (by tauto)
  have hzsym (i j : Fin n) : z i j = z j i := by
    by_cases hij : i = j
    · simp [z, hij]
    · simp [z, hij, Ne.symm hij, hZsym]
  change pairCharge Finset.univ z ≤ 1
  apply pairCharge_le_of_root_cancelled_cross Finset.univ z
    (v ⁻¹' R) (v ⁻¹' C) (v ⁻¹' F) ell (fun i => by simp [z]) hzsym
    (fun i hi => hsepC hi) (fun i hi => hsepFC hi)
  · intro i _ j _ hiR hjR
    by_contra hij
    have hA := (hp i j hij).1 hiR hjR
    have hmask : (v i, v j) ∉ crossMask C F := by
      rintro (h | h)
      · exact hsepC h.1 hiR
      · exact hsepF h.1 hiR
    have ht := hclique i j hij
    simp only [maskAdjacency, ite_eq_right hmask, hA] at ht
    contradiction
  · intro i _ j _ hiF hjC
    have hij : i ≠ j := fun he => hsepFC hiF (he ▸ hjC)
    have hA : A (v i) (v j) = false := by
      rw [hAsym]
      exact (hp j i (Ne.symm hij)).2.1 hjC hiF
    have hmask : (v i, v j) ∈ crossMask C F := Or.inr ⟨hiF, hjC⟩
    simp [z, Z, maskCharge, hij, hmask, hA]
  · intro i _ j _ hiF hjR
    have hij : i ≠ j := fun he => hsepF hiF (he ▸ hjR)
    have hmask : (v i, v j) ∉ crossMask C F := by
      rintro (h | h)
      · exact hsepF h.2 hjR
      · exact hsepC h.2 hjR
    simpa only [z, hij, ite_false, Z, maskCharge, hmask, false_and] using
      (hp i j hij).2.2.2 hiF hjR
  · intro i _ j _ hij hiF hjR
    simp only [z, hij, ite_false, Z, maskCharge]
    split_ifs
    · exact neg_nonpos.mpr hell
    · exact (hp i j hij).2.2.1 (hsepF hiF) hjR
  · intro T _ hnocross
    let e := (T.orderEmbOfFin rfl).toEmbedding
    have he (i : Fin T.card) : e i ∈ T := T.orderEmbOfFin_mem rfl i
    have hn : T.card ≤ n := by simpa using Finset.card_le_univ T
    have hnotmask {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T) :
        (v i, v j) ∉ crossMask C F := by
      rintro (h | h)
      · exact hnocross ⟨i, hi, h.1, j, hj, h.2⟩
      · exact hnocross ⟨j, hj, h.2, i, hi, h.1⟩
    have hold : TupleClique A (fun i => v (e i)) := by
      intro i j hij
      have heij : e i ≠ e j := fun heq => hij (e.injective heq)
      simpa only [maskAdjacency, ite_eq_right (hnotmask (he i) (he j))] using
        hclique (e i) (e j) heij
    have ht := hv T.card hn e hold
    rw [tupleCharge_subtuple, Finset.map_orderEmbOfFin_univ T rfl] at ht
    convert ht using 1
    unfold pairCharge crossSum
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · simp [z, hij]
    · simp only [z, hij, ite_false, Z, maskCharge, hnotmask hi hj, false_and]
end Erdos1017.FiniteArity
end
end
-- FullCrossCompletionObstruction
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem not_ae_cross_root_star_le (W : Model Ω μ) {d c m : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (R C F : Set Ω) (hC : MeasurableSet C) (hF : MeasurableSet F)
    (hCpos : 0 < μ C) (hFpos : 0 < μ F)
    (hRC : Disjoint R C) (hRF : Disjoint R F) (hCF : Disjoint C F)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → adjacencyKernel W p.1 p.2 = 0)
    (hcross : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ F → adjacencyKernel W p.1 p.2 = 0)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → chargeKernel W p.1 p.2 ≤ 0) :
    ¬(∀ᵐ p ∂μ.prod μ, p.1 ∈ F → p.2 ∈ R → chargeKernel W p.1 p.2 ≤ -m) := by
  intro hstar
  have hs := hW.strict_gap_structure hd hgap
  have hphysical : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ R → p.2 ∈ R → PhysicalRepresentative.adjacency W m p.1 p.2 = false) ∧
      (p.1 ∈ C → p.2 ∈ F → PhysicalRepresentative.adjacency W m p.1 p.2 = false) ∧
      (p.1 ∉ R → p.2 ∉ R → PhysicalRepresentative.charge W m p.1 p.2 ≤ 0) ∧
      (p.1 ∈ F → p.2 ∈ R → PhysicalRepresentative.charge W m p.1 p.2 ≤ -m) := by
    filter_upwards [hroot, hcross, hbody, hstar,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hr hc hb ht hG hY
    have hzero (hz : adjacencyKernel W p.1 p.2 = 0) :
        PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
      change W.moment CappedColor.adjacency p = 0 at hz
      rw [hz] at hG
      cases hA : PhysicalRepresentative.adjacency W m p.1 p.2
      · rfl
      · simp only [hA, ite_true] at hG
        norm_num at hG
    exact ⟨fun hx hy => hzero (hr hx hy), fun hx hy => hzero (hc hx hy),
      fun hx hy => hY.trans_le (hb hx hy), fun hx hy => hY.trans_le (ht hx hy)⟩
  have hcap (n : ℕ) : FiniteArity.FeasibleOrder μ
      (FiniteArity.maskAdjacency (PhysicalRepresentative.adjacency W m) (FiniteArity.crossMask C F))
      (FiniteArity.maskCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) (FiniteArity.crossMask C F) m) n := by
    simpa only [neg_neg] using FiniteArity.feasibleOrder_root_cancelled_cross μ
      (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.charge W m)
      (PhysicalRepresentative.adjacency_symm W m) (PhysicalRepresentative.charge_symm W m)
      R C F hRC hRF hCF (-m) (neg_nonneg.mpr hs.multiplier_neg.le)
      (hphysical.mono (fun _ h => h.1)) (hphysical.mono (fun _ h => h.2.1))
      (hphysical.mono (fun _ h => h.2.2.1)) (hphysical.mono (fun _ h => h.2.2.2))
      (PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic) n
  have hmask := FiniteArity.measurableSet_crossMask C F hC hF
  have hmissing := MaskedZeroCompletion.missingMass_eq_zero_of_fullStationaryClass W hW hd hgap
    (FiniteArity.crossMask C F) hmask (FiniteArity.crossMask_symm C F) (fun n _ => hcap n)
  have hcomplete := MaskedZeroCompletion.ae_complete_of_missingMass_eq_zero W m
    (FiniteArity.crossMask C F) hmask hs.strict_support hmissing
  have hfalse : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ F → False := by
    filter_upwards [hcomplete, hcross] with p hp hc hx hy
    have hone := hp (Or.inl ⟨hx, hy⟩)
    have hzero := hc hx hy
    change W.moment CappedColor.adjacency p = 0 at hzero
    linarith
  obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hCpos.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hfalse))
  obtain ⟨y, hy, hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hFpos.ne'
    (ae_restrict_of_ae hrow)
  exact hxy hx hy
theorem cross_root_charge_gt_of_constant (W : Model Ω μ) {d c m v : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (R C F : Set Ω) (hC : MeasurableSet C) (hF : MeasurableSet F)
    (hCpos : 0 < μ C) (hFpos : 0 < μ F)
    (hRC : Disjoint R C) (hRF : Disjoint R F) (hCF : Disjoint C F)
    (hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → adjacencyKernel W p.1 p.2 = 0)
    (hcross : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ F → adjacencyKernel W p.1 p.2 = 0)
    (hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → chargeKernel W p.1 p.2 ≤ 0)
    (hconstant : ∀ᵐ p ∂μ.prod μ, p.1 ∈ F → p.2 ∈ R → chargeKernel W p.1 p.2 = v) :
    -m < v := by
  by_contra hnot
  apply not_ae_cross_root_star_le W hW hd hgap R C F hC hF hCpos hFpos hRC hRF hCF
    hroot hcross hbody
  exact hconstant.mono (fun _ hp hx hy => (hp hx hy).trans_le (le_of_not_gt hnot))
end Erdos1017.CappedModel
end
end
-- CoveredEStar
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem coveredCoefficient_root_E_gt (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) :
    -m < S.coveredCoefficient a (Sum.inl r) (Sum.inr false) := by
  obtain ⟨V, hV, hmom, _, _⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  let R := {x | S.ρ x = r.val}
  let C := {x | S.ρ x = a.val}
  let F := S.D \ S.rootNeighborhood a
  have hlabel (u : S.I) (x : Ω) (hx : S.ρ x = u.val) :
      S.coveredLabel a x = Sum.inl u := (S.coveredLabel_eq_inl_iff a u x).mpr hx
  have hlabelF (x : Ω) (hx : x ∈ F) : S.coveredLabel a x = Sum.inr false := by
    have hx' : x ∈ S.coveredLabel a ⁻¹' {Sum.inr false} := by
      rw [S.coveredLabel_fiber_false]
      exact hx
    exact hx'
  have hRC : Disjoint R C := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hpair.1 (Subtype.ext (hx.symm.trans hy))
  have hRF : Disjoint R F := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact S.row_ne_atom_of_mem_diffuse x hy.1 r hx
  have hCF : Disjoint C F := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact S.row_ne_atom_of_mem_diffuse x hy.1 a hx
  have hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R → p.2 ∈ R → adjacencyKernel V p.1 p.2 = 0 := by
    filter_upwards with p hx hy
    change V.moment CappedColor.adjacency p = 0
    rw [(hmom p).1, hlabel r p.1 hx, hlabel r p.2 hy]
    simp [coveredGraph]
  have hcross : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ F → adjacencyKernel V p.1 p.2 = 0 := by
    filter_upwards with p hx hy
    change V.moment CappedColor.adjacency p = 0
    rw [(hmom p).1, hlabel a p.1 hx, hlabelF p.2 hy]
    simp [coveredGraph]
  have hbody : ∀ᵐ p ∂μ.prod μ, p.1 ∉ R → p.2 ∉ R → chargeKernel V p.1 p.2 ≤ 0 := by
    filter_upwards with p hx hy
    change V.moment CappedColor.charge p ≤ 0
    rw [(hmom p).2]
    apply S.coveredCoefficient_nonpositive r a hzero
    · intro he
      exact hx ((S.coveredLabel_eq_inl_iff a r p.1).mp he)
    · intro he
      exact hy ((S.coveredLabel_eq_inl_iff a r p.2).mp he)
  have hconstant : ∀ᵐ p ∂μ.prod μ, p.1 ∈ F → p.2 ∈ R → chargeKernel V p.1 p.2 =
      S.coveredCoefficient a (Sum.inl r) (Sum.inr false) := by
    filter_upwards with p hx hy
    change V.moment CappedColor.charge p = _
    rw [(hmom p).2]
    change S.coveredCoefficient a (S.coveredLabel a p.1) (S.coveredLabel a p.2) = _
    rw [hlabelF p.1 hx, hlabel r p.2 hy]
    exact S.coveredCoefficient_symm a _ _
  exact cross_root_charge_gt_of_constant V hV hd hgap R C F
    (S.hfibers a.val a.property).1 (S.hD.diff (S.measurableSet_rootNeighborhood a))
    (S.hfibers a.val a.property).2.1 hE hRC hRF hCF hroot hcross hbody hconstant
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredPositiveContexts
section
namespace Erdos1017.CoveredRepeat
theorem bare_witness_of_three_contexts {ell t h v z d : ℝ}
    (hell : 1 / 2 < ell) (hv : ell < v) (hz : (1 - ell) / 2 < z)
    (hR : t + h - z ≤ 1) (hE : t + v - d ≤ 1)
    (hwitness : ell < 2 * t - 1 ∨
      ell < 2 * t - 1 + h - 2 * z ∨ ell < 2 * t - 1 + v - 2 * d) :
    ell < 2 * t - 1 := by
  rcases hwitness with hbare | hRcopy | hEcopy
  · exact hbare
  · have hh : h < 1 - ell := by linarith
    linarith
  · have hsmall : 2 * t - 1 + v - 2 * d ≤ 1 - v := by linarith
    linarith
theorem not_two_bare_witnesses {ell first second penalty : ℝ}
    (hfirst : ell < 2 * first - 1) (hsecond : ell < 2 * second - 1)
    (hjoint : first + second - penalty ≤ 1) (hpenalty : penalty ≤ ell) : False := by
  linarith
end Erdos1017.CoveredRepeat
end
-- CoveredCoefficientRepeatContexts
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem coveredCoefficient_repeat_contexts (S : SelectedHighLowStructure W m) (r a u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) :
    let t := S.coveredCoefficient a (Sum.inl r) (Sum.inl u);
    -m < 2 * t - 1 ∨
      -m < 2 * t - 1 + S.coveredCoefficient a (Sum.inl r) (Sum.inr true) +
        2 * S.coveredCoefficient a (Sum.inl u) (Sum.inr true) ∨
      -m < 2 * t - 1 + S.coveredCoefficient a (Sum.inl r) (Sum.inr false) +
        2 * S.coveredCoefficient a (Sum.inl u) (Sum.inr false) := by
  obtain ⟨n, E, q, Z, hdiag, hsym, hentries, hbad, ⟨b, hb, hbR, hroot⟩, hsmall, hclasses⟩ :=
    S.exists_covered_coefficient_context r a u hW hd hgap hpair hzero hR hE hell hratio hru
  dsimp only
  by_cases hex : ∃ j ∈ E, q j ≠ Sum.inl r
  · obtain ⟨j, hj, hjR⟩ := hex
    have hjb : j ≠ b := fun he => hjR (he ▸ hbR)
    have hEeq : E = {b, j} := by
      ext i
      constructor
      · intro hi
        by_cases hiR : q i = Sum.inl r
        · simp [hroot i hi hiR]
        · have he := Finset.card_le_one.mp hsmall i (Finset.mem_filter.mpr ⟨hi, hiR⟩)
            j (Finset.mem_filter.mpr ⟨hj, hjR⟩)
          simp [he]
      · intro hi
        rcases Finset.mem_insert.mp hi with he | he
        · exact he ▸ hb
        · exact (Finset.mem_singleton.mp he) ▸ hj
    obtain ⟨flag, hjflag⟩ := (hclasses j hj).resolve_left hjR
    have hcharge : FiniteArity.pairCharge E Z =
        S.coveredCoefficient a (Sum.inl r) (Sum.inr flag) := by
      rw [hEeq]
      simp [FiniteArity.pairCharge, FiniteArity.crossSum, Ne.symm hjb, hdiag,
        ← hsym b j, hentries b hb j hj (Ne.symm hjb), hbR, hjflag]
    have hsum : (∑ i ∈ E, S.coveredCoefficient a (Sum.inl u) (q i)) =
        S.coveredCoefficient a (Sum.inl r) (Sum.inl u) +
        S.coveredCoefficient a (Sum.inl u) (Sum.inr flag) := by
      rw [hEeq]
      simp [Ne.symm hjb, hbR, hjflag, S.coveredCoefficient_symm a (Sum.inl u) (Sum.inl r)]
    rw [hcharge, hsum] at hbad
    cases flag
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · have hEeq : E = {b} := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_singleton.mpr (hroot i hi (by by_contra hn; exact hex ⟨i, hi, hn⟩))
      · intro hi
        exact (Finset.mem_singleton.mp hi) ▸ hb
    have hcharge : FiniteArity.pairCharge E Z = 0 := by
      simp [hEeq, FiniteArity.pairCharge, FiniteArity.crossSum, hdiag]
    rw [hEeq] at hbad
    simp only [Finset.sum_singleton] at hbad
    rw [show FiniteArity.pairCharge {b} Z = 0 from hEeq ▸ hcharge, hbR,
      S.coveredCoefficient_symm a (Sum.inl u) (Sum.inl r)] at hbad
    exact Or.inl (by linarith)
theorem coveredCoefficient_bare_repeat (S : SelectedHighLowStructure W m) (r a u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) (hau : a ≠ u) :
    -m < 2 * S.coveredCoefficient a (Sum.inl r) (Sum.inl u) - 1 := by
  have hBR : S.coveredGraph r a (Sum.inl r) (Sum.inr true) = true := by
    simp [coveredGraph]
  have hBE : S.coveredGraph r a (Sum.inl r) (Sum.inr false) = true := by
    simp [coveredGraph, hpair.1]
  have hBu : S.coveredGraph r a (Sum.inl r) (Sum.inl u) = true := by
    simp [coveredGraph, hru, hpair.1]
  have huR : S.coveredGraph r a (Sum.inl u) (Sum.inr true) = true := by
    simp [coveredGraph]
  have huE : S.coveredGraph r a (Sum.inl u) (Sum.inr false) = true := by
    simp [coveredGraph, Ne.symm hau]
  have hv := S.coveredCoefficient_root_E_gt r a hW hd hgap hpair hzero hR hE
  have hz := S.coveredCoefficient_penalty_gt_half_delta r a hW hd hgap hpair hzero hR hE hratio
    (Sum.inl u) (Sum.inr true) (by simp [Ne.symm hru]) (by simp) huR
  have hRtri := S.coveredCoefficient_triangle r a hW hd hgap hpair hzero hR hE
    (Sum.inl r) (Sum.inl u) (Sum.inr true) hBu hBR huR
  have hEtri := S.coveredCoefficient_triangle r a hW hd hgap hpair hzero hR hE
    (Sum.inl r) (Sum.inl u) (Sum.inr false) hBu hBE huE
  have hw := S.coveredCoefficient_repeat_contexts r a u hW hd hgap hpair hzero hR hE hell hratio hru
  apply CoveredRepeat.bare_witness_of_three_contexts
    (h := S.coveredCoefficient a (Sum.inl r) (Sum.inr true))
    (v := S.coveredCoefficient a (Sum.inl r) (Sum.inr false))
    (z := -S.coveredCoefficient a (Sum.inl u) (Sum.inr true))
    (d := -S.coveredCoefficient a (Sum.inl u) (Sum.inr false))
    hell hv (by linarith) (by linarith) (by linarith)
  simpa only [sub_neg_eq_add, mul_neg, neg_neg] using hw
theorem covered_exterior_unique (S : SelectedHighLowStructure W m) (r a u v : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hru : r ≠ u) (hau : a ≠ u) (hrv : r ≠ v) (hav : a ≠ v) : u = v := by
  by_contra huv
  have hfirst := S.coveredCoefficient_bare_repeat r a u hW hd hgap hpair hzero hR hE hell hratio hru hau
  have hsecond := S.coveredCoefficient_bare_repeat r a v hW hd hgap hpair hzero hR hE hell hratio hrv hav
  have hBu : S.coveredGraph r a (Sum.inl r) (Sum.inl u) = true := by
    simp [coveredGraph, hru, hpair.1]
  have hBv : S.coveredGraph r a (Sum.inl r) (Sum.inl v) = true := by
    simp [coveredGraph, hrv, hpair.1]
  have huvG : S.coveredGraph r a (Sum.inl u) (Sum.inl v) = true := by
    simp [coveredGraph, huv, Ne.symm hau, Ne.symm hav]
  have hjoint := S.coveredCoefficient_triangle r a hW hd hgap hpair hzero hR hE
    (Sum.inl r) (Sum.inl u) (Sum.inl v) hBu hBv huvG
  have hfloor := S.coveredCoefficient_present_gt_m r a hW hd hgap hpair hzero hR hE
    (Sum.inl u) (Sum.inl v) huvG
  have hp : -S.coveredCoefficient a (Sum.inl u) (Sum.inl v) < -m := by linarith
  exact CoveredRepeat.not_two_bare_witnesses hfirst hsecond (by linarith) hp.le
theorem covered_atoms_eq_three (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m))
    (hrz : r ≠ z) (haz : a ≠ z) : ∀ u : S.I, u = r ∨ u = a ∨ u = z := by
  intro u
  by_cases hur : u = r
  · exact Or.inl hur
  by_cases hua : u = a
  · exact Or.inr (Or.inl hua)
  exact Or.inr (Or.inr (S.covered_exterior_unique r a u z hW hd hgap hpair hzero
    hR hE hell hratio (Ne.symm hur) (Ne.symm hua) hrz haz))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredCUniformSlack
section
noncomputable section
namespace Erdos1017.CoveredC
def countCharge (t a b p q r : ℝ) (k l : ℕ) : ℝ :=
  t + k * a + l * b - p * k * ((k : ℝ) - 1) / 2 -
    q * l * ((l : ℝ) - 1) / 2 - r * k * l
private theorem nat_pair_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk1)
theorem uniform_count_slack (t a b p q r s0 m0 : ℝ) (k l : ℕ)
    (ht : t = 1 - s0) (ha : a ≤ s0) (hb : b ≤ s0)
    (hp : m0 ≤ p) (hq : m0 ≤ q) (hr : m0 ≤ r) :
    ((k : ℝ) + l - 1) * (m0 * ((k : ℝ) + l) / 2 - s0) ≤
      1 - countCharge t a b p q r k l := by
  have hpa := mul_nonneg (sub_nonneg.mpr hp) (nat_pair_nonneg k)
  have hqa := mul_nonneg (sub_nonneg.mpr hq) (nat_pair_nonneg l)
  have hra := mul_nonneg (sub_nonneg.mpr hr)
    (mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg l))
  have hka := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_nonneg.mpr ha)
  have hlb := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) (sub_nonneg.mpr hb)
  unfold countCharge
  nlinarith
theorem countCharge_perturb_le_one (t a b p q r s0 m0 : ℝ)
    (ht : t = 1 - s0) (hs0 : 0 < s0) (hm0 : s0 < m0)
    (ha : a ≤ s0) (hb : b ≤ s0) (hp : m0 ≤ p) (hq : m0 ≤ q) (hr : m0 ≤ r)
    (eps : ℝ) (heps : |eps| ≤ min s0 (m0 - s0)) (k l : ℕ) :
    countCharge (t + eps) (a - eps) (b - eps) p q r k l ≤ 1 := by
  have heps0 : eps ≤ s0 := (le_abs_self eps).trans (heps.trans (min_le_left _ _))
  have hepsLow : -(m0 - s0) ≤ eps :=
    (neg_le_neg (heps.trans (min_le_right _ _))).trans (neg_abs_le eps)
  by_cases hzero : k + l = 0
  · have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    simp only [countCharge, hk, hl, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, sub_zero]
    linarith
  by_cases hone : k + l = 1
  · rcases (show (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 1) by omega) with h | h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [countCharge, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul,
        sub_self, mul_zero, zero_div, add_zero, sub_zero]
      linarith
    · obtain ⟨rfl, rfl⟩ := h
      simp only [countCharge, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul,
        sub_self, mul_zero, zero_div, add_zero, sub_zero]
      linarith
  have hn : (2 : ℝ) ≤ (k : ℝ) + l := by exact_mod_cast (show 2 ≤ k + l by omega)
  have hn0 : 0 ≤ (k : ℝ) + l - 1 := by linarith
  have hm0pos : 0 ≤ m0 := by linarith
  have hgap := mul_nonneg hm0pos (show 0 ≤ (k : ℝ) + l - 2 by linarith)
  have hfactor : m0 - s0 ≤ m0 * ((k : ℝ) + l) / 2 - s0 := by nlinarith
  have hpay := mul_le_mul_of_nonneg_left hfactor hn0
  have hslack := uniform_count_slack t a b p q r s0 m0 k l ht ha hb hp hq hr
  have hmove := mul_le_mul_of_nonneg_right hepsLow hn0
  have heq : countCharge (t + eps) (a - eps) (b - eps) p q r k l =
      countCharge t a b p q r k l - eps * ((k : ℝ) + l - 1) := by
    unfold countCharge
    ring
  rw [heq]
  nlinarith
theorem mass_balance_of_perturb_optimal (b u e cell radius : ℝ)
    (hcell : 0 < cell) (hradius : 0 < radius)
    (hopt : ∀ eps : ℝ, |eps| ≤ radius → eps * cell * (b - u - e) ≤ 0) :
    b = u + e := by
  have hpos := hopt radius (by rw [abs_of_pos hradius])
  have hneg := hopt (-radius) (by rw [abs_neg, abs_of_pos hradius])
  have hzero : radius * cell * (b - u - e) = 0 := by nlinarith
  have hnonzero : radius * cell ≠ 0 := ne_of_gt (mul_pos hradius hcell)
  have heq := (mul_eq_zero.mp hzero).resolve_left hnonzero
  linarith
theorem not_balanced_rows (b u e s0 h z ell v d : ℝ)
    (hu : 0 ≤ u) (he : 0 < e) (hmass : b = u + e)
    (hrow : b * s0 = u * (h - z) + e * (ell - d))
    (hR : h - z ≤ s0) (hE : v - d ≤ s0) (hv : ell < v) : False := by
  rw [hmass] at hrow
  have h₁ := mul_le_mul_of_nonneg_left hR hu
  have h₂ := mul_le_mul_of_nonneg_left hE he.le
  have hstrict := mul_pos he (sub_pos.mpr hv)
  nlinarith
end Erdos1017.CoveredC
end
end
-- CoveredCBlockPerturbation
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredC
open TwoAtomCountGate
def blockAdjacency : Fin 5 → Fin 5 → Bool :=
  ![![false, true, false, true, false], ![true, false, true, true, true],
    ![false, true, false, true, true], ![true, true, true, true, true],
    ![false, true, true, true, true]]
def blockCharge (x : Coefficients) (t z d : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![0, 1, 0, -x 0, 0], ![1, 0, t, x 0, x 1],
    ![0, t, 0, -z, -d], ![-x 0, x 0, -z, -x 2, -x 4],
    ![0, x 1, -d, -x 4, -x 3]]
theorem block_properties (x : Coefficients) (t z d : ℝ) :
    (∀ i j, blockAdjacency i j = blockAdjacency j i) ∧
      (∀ i j, blockCharge x t z d i j = blockCharge x t z d j i) ∧
      ∀ i j, blockAdjacency i j = false → blockCharge x t z d i j = 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [blockAdjacency, blockCharge]
theorem tupleCharge_eq_counts (x : Coefficients) (t z d : ℝ)
    {n : ℕ} (v : Fin n → Fin 5) :
    let a : ℝ := PhysicalPrimal.labelCount v 0
    let b : ℝ := PhysicalPrimal.labelCount v 1
    let c : ℝ := PhysicalPrimal.labelCount v 2
    let k : ℝ := PhysicalPrimal.labelCount v 3
    let l : ℝ := PhysicalPrimal.labelCount v 4
    FiniteArity.tupleCharge (blockCharge x t z d) v =
      a * b - a * k * x 0 + b * c * t + b * k * x 0 + b * l * x 1 -
        c * k * z - c * l * d - x 2 * k * (k - 1) / 2 -
        x 3 * l * (l - 1) / 2 - x 4 * k * l := by
  have hterm (i j : Fin n) : (if i = j then 0 else blockCharge x t z d (v i) (v j)) =
      blockCharge x t z d (v i) (v j) -
        if i = j then blockCharge x t z d (v i) (v j) else 0 := by
    by_cases hij : i = j <;> simp [hij]
  change (∑ i, ∑ j, if i = j then 0 else blockCharge x t z d (v i) (v j)) / 2 = _
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PhysicalPrimal.sum_pairs_by_label,
    PhysicalPrimal.sum_by_label v (fun i => blockCharge x t z d i i)]
  simp [blockCharge, Fin.sum_univ_succ]
  ring
private theorem count_le_one {n : ℕ} (v : Fin n → Fin 5)
    (hv : FiniteArity.TupleClique blockAdjacency v) (i : Fin 5)
    (hi : blockAdjacency i i = false) : PhysicalPrimal.labelCount v i ≤ 1 := by
  apply PhysicalPrimal.labelCount_le_one
  intro a b ha hb
  by_contra hab
  have h := hv a b hab
  simp [ha, hb, hi] at h
private theorem count_zero_of_absent {n : ℕ} (v : Fin n → Fin 5)
    (hv : FiniteArity.TupleClique blockAdjacency v) (i j : Fin 5) (hij : i ≠ j)
    (habsent : blockAdjacency i j = false) (hi : PhysicalPrimal.labelCount v i = 1) :
    PhysicalPrimal.labelCount v j = 0 := by
  have hex : ∃ a, v a = i := by
    by_contra h
    push Not at h
    simp [PhysicalPrimal.labelCount, h] at hi
  obtain ⟨a, ha⟩ := hex
  have hnot (b : Fin n) : v b ≠ j := by
    intro hb
    have hab : a ≠ b := fun h => hij (by simpa [h, hb] using ha.symm)
    have h := hv a b hab
    simp [ha, hb, habsent] at h
  simp [PhysicalPrimal.labelCount, hnot]
theorem tupleCharge_le_one (x : Coefficients) (hx : x ∈ feasible) (t z d : ℝ)
    (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hcount : ∀ k l, countCharge t (x 0 - z) (x 1 - d) (x 2) (x 3) (x 4) k l ≤ 1)
    {n : ℕ} (v : Fin n → Fin 5) (hv : FiniteArity.TupleClique blockAdjacency v) :
    FiniteArity.tupleCharge (blockCharge x t z d) v ≤ 1 := by
  have ha := count_le_one v hv 0 rfl
  have hb := count_le_one v hv 1 rfl
  have hc := count_le_one v hv 2 rfl
  have hinv := tupleCharge_eq_counts x t z d v
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc | hc
  · rw [hc] at hinv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha | ha
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
      · have h := hx.2.2.2.1 (PhysicalPrimal.labelCount v 3) (PhysicalPrimal.labelCount v 4)
        rw [unanchoredTest_apply] at h
        simp only [ha, hb, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero,
          zero_sub] at hinv
        linarith only [hinv, h]
      · have h := hx.2.2.1 (PhysicalPrimal.labelCount v 3) (PhysicalPrimal.labelCount v 4)
        rw [countTest_apply] at h
        simp only [ha, hb, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, add_zero,
          sub_zero, one_mul] at hinv
        linarith only [hinv, h]
    · have hl := count_zero_of_absent v hv 0 4 (by decide) rfl ha
      rw [ha, hl] at hinv
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
      · have h := hx.2.2.2.2 (PhysicalPrimal.labelCount v 3)
        rw [firstAtomTest_apply] at h
        simp only [hb, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, add_zero,
          sub_zero, zero_sub, one_mul] at hinv
        linarith only [hinv, h]
      · have hk : 0 ≤ (PhysicalPrimal.labelCount v 3 : ℝ) *
            ((PhysicalPrimal.labelCount v 3 : ℝ) - 1) := by
          simpa using TightCounts.gap_nonneg 0 (PhysicalPrimal.labelCount v 3)
        have hp := mul_nonneg hx.1 hk
        simp only [hb, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, add_zero,
          sub_zero, one_mul, mul_one] at hinv
        nlinarith only [hinv, hp]
  · have ha := count_zero_of_absent v hv 2 0 (by decide) rfl hc
    rw [ha, hc] at hinv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb
    · have h := hx.2.2.2.1 (PhysicalPrimal.labelCount v 3) (PhysicalPrimal.labelCount v 4)
      rw [unanchoredTest_apply] at h
      have hz' := mul_nonneg hz (show 0 ≤ (PhysicalPrimal.labelCount v 3 : ℝ) from
        Nat.cast_nonneg _)
      have hd' := mul_nonneg hd (show 0 ≤ (PhysicalPrimal.labelCount v 4 : ℝ) from
        Nat.cast_nonneg _)
      simp only [hb, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, add_zero,
        sub_zero, zero_sub, one_mul] at hinv
      nlinarith only [hinv, h, hz', hd']
    · have h := hcount (PhysicalPrimal.labelCount v 3) (PhysicalPrimal.labelCount v 4)
      unfold countCharge at h
      simp only [hb, Nat.cast_zero, Nat.cast_one, zero_mul, sub_zero, one_mul,
        mul_one] at hinv
      nlinarith only [hinv, h]
theorem full_scalar_tests (x : Coefficients) (hx : x ∈ feasible) (t z d : ℝ)
    (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hcount : ∀ k l, countCharge t (x 0 - z) (x 1 - d) (x 2) (x 3) (x 4) k l ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 5) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge x t z d (label a) (label b)) n := by
  intro n
  exact Eventually.of_forall (fun v hv =>
    tupleCharge_le_one x hx t z d hz hd hcount (fun i => label (v i)) hv)
def perturbRadius (s0 m0 z d : ℝ) : ℝ := min (min s0 (m0 - s0)) (min z d)
theorem perturbRadius_pos (s0 m0 z d : ℝ)
    (hs0 : 0 < s0) (hm0 : s0 < m0) (hz : 0 < z) (hd : 0 < d) :
    0 < perturbRadius s0 m0 z d := by
  exact lt_min (lt_min hs0 (sub_pos.mpr hm0)) (lt_min hz hd)
theorem perturb_full_scalar_tests (x : Coefficients) (hx : x ∈ feasible)
    (t z d s0 m0 : ℝ) (ht : t = 1 - s0) (hs0 : 0 < s0) (hm0 : s0 < m0)
    (ha : x 0 - z ≤ s0) (hb : x 1 - d ≤ s0)
    (hp : m0 ≤ x 2) (hq : m0 ≤ x 3) (hr : m0 ≤ x 4)
    (eps : ℝ) (heps : |eps| ≤ perturbRadius s0 m0 z d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Fin 5) :
    ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge x (t + eps) (z + eps) (d + eps) (label a) (label b)) n := by
  have hslack : |eps| ≤ min s0 (m0 - s0) := heps.trans (min_le_left _ _)
  have hpen : |eps| ≤ min z d := heps.trans (min_le_right _ _)
  have hz : 0 ≤ z + eps := by
    have h := (neg_le_neg (hpen.trans (min_le_left _ _))).trans (neg_abs_le eps)
    linarith
  have hd : 0 ≤ d + eps := by
    have h := (neg_le_neg (hpen.trans (min_le_right _ _))).trans (neg_abs_le eps)
    linarith
  apply full_scalar_tests x hx (t + eps) (z + eps) (d + eps) hz hd
  intro k l
  have h := countCharge_perturb_le_one t (x 0 - z) (x 1 - d)
    (x 2) (x 3) (x 4) s0 m0 ht hs0 hm0 ha hb hp hq hr eps hslack k l
  simpa only [sub_add_eq_sub_sub] using h
private theorem integral_label_pairs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (label : Ω → Fin 5) (hlabel : Measurable label)
    (f : Fin 5 → Fin 5 → ℝ) :
    (∫ p : Ω × Ω, f (label p.1) (label p.2) ∂μ.prod μ) =
      ∑ i, ∑ j, μ.real (label ⁻¹' {i}) * μ.real (label ⁻¹' {j}) * f i j := by
  let q : Ω × Ω → Fin 5 × Fin 5 := fun p => (label p.1, label p.2)
  have hq : Measurable q := (hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd)
  have heq : (fun p : Ω × Ω => f (label p.1) (label p.2)) =
      fun p => ∑ ij : Fin 5 × Fin 5, (q ⁻¹' {ij}).indicator (fun _ => f ij.1 ij.2) p := by
    funext p
    simp [q, Set.indicator_apply]
  rw [heq, integral_finsetSum Finset.univ (fun ij _ =>
    (integrable_const (f ij.1 ij.2)).indicator (hq (measurableSet_singleton ij)))]
  simp_rw [integral_indicator (hq (measurableSet_singleton _)), setIntegral_const, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hpre : q ⁻¹' {(i, j)} = (label ⁻¹' {i}) ×ˢ (label ⁻¹' {j}) := by
    ext p
    simp [q]
  rw [hpre, measureReal_prod_prod]
theorem physicalObjective {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (label : Ω → Fin 5) (hlabel : Measurable label)
    (x : Coefficients) (t z d : ℝ) :
    let a := μ.real (label ⁻¹' {0})
    let b := μ.real (label ⁻¹' {1})
    let c := μ.real (label ⁻¹' {2})
    let u := μ.real (label ⁻¹' {3})
    let e := μ.real (label ⁻¹' {4})
    FiniteCappedSamplingCost.physicalObjective μ
      (fun v w => blockCharge x t z d (label v) (label w)) =
        objective a b u e x + c * (b * t - u * z - e * d) := by
  change (∫ p : Ω × Ω, blockCharge x t z d (label p.1) (label p.2) ∂μ.prod μ) / 2 = _
  rw [integral_label_pairs label hlabel, objective_apply]
  simp [blockCharge, Fin.sum_univ_succ]
  ring
theorem perturb_physicalObjective {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (label : Ω → Fin 5) (hlabel : Measurable label)
    (x : Coefficients) (t z d eps : ℝ) :
    FiniteCappedSamplingCost.physicalObjective μ
      (fun v w => blockCharge x (t + eps) (z + eps) (d + eps) (label v) (label w)) =
        FiniteCappedSamplingCost.physicalObjective μ
          (fun v w => blockCharge x t z d (label v) (label w)) +
        eps * μ.real (label ⁻¹' {2}) *
          (μ.real (label ⁻¹' {1}) - μ.real (label ⁻¹' {3}) - μ.real (label ⁻¹' {4})) := by
  rw [physicalObjective label hlabel, physicalObjective label hlabel]
  ring
end Erdos1017.CoveredC
end
end
-- SelectedCoveredFiveRegion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredFiveCode (S : SelectedHighLowStructure W m) (r a : S.I) : S.I ⊕ Bool → Fin 5
  | Sum.inl u => if u = a then 0 else if u = r then 1 else 2
  | Sum.inr true => 3
  | Sum.inr false => 4
def coveredFiveLabel (S : SelectedHighLowStructure W m) (r a : S.I) (x : Ω) : Fin 5 :=
  S.coveredFiveCode r a (S.coveredLabel a x)
def coveredFiveIndex (S : SelectedHighLowStructure W m) (r a z : S.I) :
    Fin 5 → S.I ⊕ Bool :=
  ![Sum.inl a, Sum.inl r, Sum.inl z, Sum.inr true, Sum.inr false]
theorem coveredFiveCode_index (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a) (i : Fin 5) :
    S.coveredFiveCode r a (S.coveredFiveIndex r a z i) = i := by
  fin_cases i <;> simp [coveredFiveCode, coveredFiveIndex, hra, hzr, hza]
theorem coveredFiveIndex_code (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) (i : S.I ⊕ Bool) :
    S.coveredFiveIndex r a z (S.coveredFiveCode r a i) = i := by
  cases i with
  | inl u =>
    rcases hatoms u with hur | hua | huz
    · subst u
      by_cases hra : r = a
      · simp [coveredFiveCode, coveredFiveIndex, hra]
      · simp [coveredFiveCode, coveredFiveIndex, hra]
    · subst u
      simp [coveredFiveCode, coveredFiveIndex]
    · subst u
      by_cases hza : z = a
      · simp [coveredFiveCode, coveredFiveIndex, hza]
      · by_cases hzr : z = r
        · subst z
          simp [coveredFiveCode, coveredFiveIndex, hza]
        · simp [coveredFiveCode, coveredFiveIndex, hza, hzr]
  | inr b => cases b <;> rfl
theorem measurable_coveredFiveLabel (S : SelectedHighLowStructure W m) (r a : S.I) :
    Measurable (S.coveredFiveLabel r a) := by
  let : MeasurableSpace (S.I ⊕ Bool) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable (S.coveredFiveCode r a)).comp (S.measurable_coveredLabel a)
theorem coveredFiveLabel_fibers (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    (S.coveredFiveLabel r a ⁻¹' {0}) = {x | S.ρ x = a.val} ∧
    (S.coveredFiveLabel r a ⁻¹' {1}) = {x | S.ρ x = r.val} ∧
    (S.coveredFiveLabel r a ⁻¹' {2}) = {x | S.ρ x = z.val} ∧
    (S.coveredFiveLabel r a ⁻¹' {3}) = S.D ∩ S.rootNeighborhood a ∧
    (S.coveredFiveLabel r a ⁻¹' {4}) = S.D \ S.rootNeighborhood a := by
  have he (i : Fin 5) : S.coveredFiveLabel r a ⁻¹' {i} =
      S.coveredLabel a ⁻¹' {S.coveredFiveIndex r a z i} := by
    ext x
    change S.coveredFiveCode r a (S.coveredLabel a x) = i ↔
      S.coveredLabel a x = S.coveredFiveIndex r a z i
    constructor
    · intro h
      rw [← S.coveredFiveIndex_code r a z hatoms (S.coveredLabel a x), h]
    · intro h
      rw [h, S.coveredFiveCode_index r a z hra hzr hza]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he 0]; exact S.coveredLabel_fiber_inl a a
  · rw [he 1]; exact S.coveredLabel_fiber_inl a r
  · rw [he 2]; exact S.coveredLabel_fiber_inl a z
  · rw [he 3]; exact S.coveredLabel_fiber_true a
  · rw [he 4]; exact S.coveredLabel_fiber_false a
theorem coveredFiveLabel_fibers_positive (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (i : Fin 5) :
    0 < μ (S.coveredFiveLabel r a ⁻¹' {i}) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := S.coveredFiveLabel_fibers r a z hra hzr hza hatoms
  fin_cases i
  · change 0 < μ (S.coveredFiveLabel r a ⁻¹' {0})
    rw [h0]; exact (S.hfibers a.val a.property).2.1
  · change 0 < μ (S.coveredFiveLabel r a ⁻¹' {1})
    rw [h1]; exact (S.hfibers r.val r.property).2.1
  · change 0 < μ (S.coveredFiveLabel r a ⁻¹' {2})
    rw [h2]; exact (S.hfibers z.val z.property).2.1
  · change 0 < μ (S.coveredFiveLabel r a ⁻¹' {3})
    rwa [h3]
  · change 0 < μ (S.coveredFiveLabel r a ⁻¹' {4})
    rwa [h4]
theorem coveredGraph_fiveIndex (S : SelectedHighLowStructure W m) (r a z : S.I)
    (hra : r ≠ a) (hzr : z ≠ r) (hza : z ≠ a) (i j : Fin 5) :
    S.coveredGraph r a (S.coveredFiveIndex r a z i) (S.coveredFiveIndex r a z j) =
      CoveredC.blockAdjacency i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coveredGraph, coveredFiveIndex, CoveredC.blockAdjacency,
      hra, hzr, hza, Ne.symm hra, Ne.symm hzr, Ne.symm hza]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem ae_covered_five_graph (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∀ᵐ p ∂μ.prod μ, PhysicalRepresentative.adjacency W m p.1 p.2 =
      CoveredC.blockAdjacency (S.coveredFiveLabel r a p.1) (S.coveredFiveLabel r a p.2) := by
  filter_upwards [S.ae_covered_graph r a hW hd hgap hpair hzero,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with p hg hp
  have he (x : Ω) : S.coveredLabel a x =
      S.coveredFiveIndex r a z (S.coveredFiveLabel r a x) :=
    (S.coveredFiveIndex_code r a z hatoms (S.coveredLabel a x)).symm
  rw [he p.1, he p.2, S.coveredGraph_fiveIndex r a z hpair.1 hzr hza] at hg
  change W.moment CappedColor.adjacency p = _ at hg
  have hh := hp.symm.trans hg
  cases h0 : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
    cases h1 : CoveredC.blockAdjacency (S.coveredFiveLabel r a p.1)
      (S.coveredFiveLabel r a p.2) <;> simp_all
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCoveredFiveRegionEntry
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def coveredCEntry (S : SelectedHighLowStructure W m) (r a z : S.I) : Fin 3 → ℝ :=
  ![S.coveredCoefficient a (Sum.inl r) (Sum.inl z),
    -S.coveredCoefficient a (Sum.inl z) (Sum.inr true),
    -S.coveredCoefficient a (Sum.inl z) (Sum.inr false)]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
set_option maxHeartbeats 694000 in
theorem coveredCEntry_table (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hzr : z ≠ r) (i j : Fin 5) :
    S.coveredCoefficient a (S.coveredFiveIndex r a z i) (S.coveredFiveIndex r a z j) =
      CoveredC.blockCharge (S.coveredEntry r a)
        (S.coveredCEntry r a z 0) (S.coveredCEntry r a z 1) (S.coveredCEntry r a z 2) i j := by
  obtain ⟨V, _, hmom, _, _⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  have hz (u v : S.I ⊕ Bool) (huv : S.coveredGraph r a u v = false) :
      S.coveredCoefficient a u v = 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
      (S.coveredLabel_fibers_positive a hR hE u).ne'
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero
      (S.coveredLabel_fibers_positive a hR hE v).ne'
    have hG := (hmom (x, y)).1
    change S.coveredLabel a x = u at hx
    change S.coveredLabel a y = v at hy
    rw [hx, hy, huv] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    have hY := (hmom (x, y)).2
    change V.moment CappedColor.charge (x, y) =
      S.coveredCoefficient a (S.coveredLabel a x) (S.coveredLabel a y) at hY
    rw [hx, hy] at hY
    have hlo := neg_three_adjacency_moment_le_charge V (x, y)
    have hhi := charge_moment_le_adjacency V (x, y)
    rw [hG, hY] at hlo hhi
    linarith
  have hAC := hz (Sum.inl a) (Sum.inl z)
    (by simp [coveredGraph, hzr])
  have hCC := hz (Sum.inl z) (Sum.inl z) (by simp [coveredGraph])
  have h4 := S.coveredEntry_table r a hW hd hgap hpair hzero hR hE
  fin_cases i <;> fin_cases j
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 0 0
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 0 1
  · exact hAC
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 0 2
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 0 3
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 1 0
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 1 1
  · rfl
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 1 2
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 1 3
  · exact (S.coveredCoefficient_symm a (Sum.inl z) (Sum.inl a)).trans hAC
  · exact S.coveredCoefficient_symm a (Sum.inl z) (Sum.inl r)
  · exact hCC
  · simp [coveredFiveIndex, CoveredC.blockCharge, coveredCEntry]
  · simp [coveredFiveIndex, CoveredC.blockCharge, coveredCEntry]
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 2 0
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 2 1
  · simpa [coveredFiveIndex, CoveredC.blockCharge, coveredCEntry] using
      S.coveredCoefficient_symm a (Sum.inr true) (Sum.inl z)
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 2 2
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 2 3
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 3 0
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 3 1
  · simpa [coveredFiveIndex, CoveredC.blockCharge, coveredCEntry] using
      S.coveredCoefficient_symm a (Sum.inr false) (Sum.inl z)
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 3 2
  · simpa [coveredFourIndex, coveredFiveIndex, CoveredC.blockCharge, TwoAtomCountGate.blockCharge] using h4 3 3
theorem coveredCEntry_block_mem (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r)
    (i j : Fin 5) :
    CoveredC.blockCharge (S.coveredEntry r a)
      (S.coveredCEntry r a z 0) (S.coveredCEntry r a z 1) (S.coveredCEntry r a z 2) i j ∈
        Icc (-3 : ℝ) 1 := by
  rw [← S.coveredCEntry_table r a z hW hd hgap hpair hzero hR hE hzr i j]
  exact S.coveredCoefficient_mem a hR hE _ _
theorem exists_covered_five_region_entry (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      (∀ p : Ω × Ω,
        V.moment CappedColor.adjacency p =
          (if CoveredC.blockAdjacency
            (S.coveredFiveLabel r a p.1) (S.coveredFiveLabel r a p.2) = true then 1 else 0) ∧
        V.moment CappedColor.charge p = CoveredC.blockCharge (S.coveredEntry r a)
          (S.coveredCEntry r a z 0) (S.coveredCEntry r a z 1) (S.coveredCEntry r a z 2)
          (S.coveredFiveLabel r a p.1) (S.coveredFiveLabel r a p.2)) ∧
      (∀ p, ∀ᵐ w ∂V.kernel p,
        CappedColor.charge w = conditionalCharge V p * CappedColor.adjacency w) ∧
      (∀ x, (∫ y, shiftedKernel V m x y ∂μ) = 2 * (c - m * d)) ∧
      0 < S.coveredEntry r a 0 ∧ S.coveredEntry r a ∈ TwoAtomCountGate.feasible := by
  obtain ⟨V, hV, hmom, hrow, hphysical⟩ :=
    S.exists_covered_stationary_average r a hW hd hgap hpair hzero hR hE
  have he (x : Ω) : S.coveredLabel a x =
      S.coveredFiveIndex r a z (S.coveredFiveLabel r a x) :=
    (S.coveredFiveIndex_code r a z hatoms (S.coveredLabel a x)).symm
  refine ⟨V, hV, ?_, hphysical, hrow,
    S.coveredEntry_h_pos r a hW hd hgap hzero hR hE,
    S.coveredEntry_feasible r a hW hd hgap hzero hR hE⟩
  intro p
  have hg := (hmom p).1
  rw [he p.1, he p.2, S.coveredGraph_fiveIndex r a z hpair.1 hzr hza] at hg
  have hy := (hmom p).2
  change V.moment CappedColor.charge p =
    S.coveredCoefficient a (S.coveredLabel a p.1) (S.coveredLabel a p.2) at hy
  rw [he p.1, he p.2,
    S.coveredCEntry_table r a z hW hd hgap hpair hzero hR hE hzr] at hy
  exact ⟨hg, hy⟩
theorem covered_five_objective (S : SelectedHighLowStructure W m) (r a z : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a)) (hzr : z ≠ r) (hza : z ≠ a)
    (hatoms : ∀ u : S.I, u = r ∨ u = a ∨ u = z) :
    TwoAtomCountGate.objective (μ.real {v | S.ρ v = a.val})
      (μ.real {v | S.ρ v = r.val}) (μ.real (S.D ∩ S.rootNeighborhood a))
      (μ.real (S.D \ S.rootNeighborhood a)) (S.coveredEntry r a) +
        μ.real {v | S.ρ v = z.val} *
          (μ.real {v | S.ρ v = r.val} * S.coveredCEntry r a z 0 -
            μ.real (S.D ∩ S.rootNeighborhood a) * S.coveredCEntry r a z 1 -
            μ.real (S.D \ S.rootNeighborhood a) * S.coveredCEntry r a z 2) = c := by
  obtain ⟨V, hV, hmom, _⟩ :=
    S.exists_covered_five_region_entry r a z hW hd hgap hpair hzero hR hE hzr hza hatoms
  have hi := CoveredC.physicalObjective (μ := μ)
    (S.coveredFiveLabel r a) (S.measurable_coveredFiveLabel r a)
    (S.coveredEntry r a) (S.coveredCEntry r a z 0)
    (S.coveredCEntry r a z 1) (S.coveredCEntry r a z 2)
  obtain ⟨h0, h1, h2, h3, h4⟩ := S.coveredFiveLabel_fibers r a z hpair.1 hzr hza hatoms
  dsimp only at hi
  rw [h0, h1, h2, h3, h4] at hi
  rw [← hi, ← hV.objective_eq]
  change (∫ p : Ω × Ω, CoveredC.blockCharge (S.coveredEntry r a)
    (S.coveredCEntry r a z 0) (S.coveredCEntry r a z 1) (S.coveredCEntry r a z 2)
      (S.coveredFiveLabel r a p.1) (S.coveredFiveLabel r a p.2) ∂μ.prod μ) / 2 =
      (∫ p, V.moment CappedColor.charge p ∂μ.prod μ) / 2
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredCPhysicalExclusion
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical
namespace Erdos1017.CoveredC
open CappedModel TwoAtomCountGate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integral_five_label_row (label : Ω → Fin 5) (hlabel : Measurable label)
    (f : Fin 5 → ℝ) :
    (∫ w, f (label w) ∂μ) = ∑ i, μ.real (label ⁻¹' {i}) * f i := by
  have heq : (fun w => f (label w)) =
      fun w => ∑ i : Fin 5, (label ⁻¹' {i}).indicator (fun _ => f i) w := by
    funext w
    simp [Set.indicator_apply]
  rw [heq, integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (f i)).indicator (hlabel (measurableSet_singleton i)))]
  simp_rw [integral_indicator (hlabel (measurableSet_singleton _)), setIntegral_const,
    smul_eq_mul]
theorem finite_rows_of_fullStationaryClass {V : Model Ω μ} {m d c : ℝ}
    (hV : FullStationaryClass d c V m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (t z dc : ℝ)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x t z dc (label p.1) (label p.2)) :
    ∀ i, (∑ j, μ.real (label ⁻¹' {j}) *
      (blockCharge x t z dc i j - m * (if blockAdjacency i j = true then 1 else 0))) =
        2 * (c - m * d) := by
  have hrow : ∀ᵐ v ∂μ, (∫ w,
      blockCharge x t z dc (label v) (label w) - m *
        (if blockAdjacency (label v) (label w) = true then 1 else 0) ∂μ) =
      2 * (c - m * d) := by
    filter_upwards [hV.stationary] with v hv
    convert hv using 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      change blockCharge x t z dc (label v) (label w) - m *
        (if blockAdjacency (label v) (label w) = true then 1 else 0) =
          shiftedMoment V m (v, w)
      rw [shiftedMoment_eq, (hmom (v, w)).1, (hmom (v, w)).2])
  intro i
  obtain ⟨v, hv, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hpositive i).ne' (ae_restrict_of_ae hrow)
  change label v = i at hv
  rw [hv] at hgood
  exact (integral_five_label_row label hlabel (fun j =>
    blockCharge x t z dc i j - m * (if blockAdjacency i j = true then 1 else 0))).symm.trans hgood
theorem scalar_objective_le_own_optimum {V : Model Ω μ} {m d c : ℝ}
    (hV : FullStationaryClass d c V m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hgraph : ∀ p : Ω × Ω, V.moment CappedColor.adjacency p =
      if blockAdjacency (label p.1) (label p.2) = true then 1 else 0)
    (x : Coefficients) (t z dc : ℝ)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ
      (fun a b => blockAdjacency (label a) (label b))
      (fun a b => blockCharge x t z dc (label a) (label b)) n) :
    FiniteCappedSamplingCost.physicalObjective μ
      (fun a b => blockCharge x t z dc (label a) (label b)) ≤ c := by
  have hpair : Measurable (fun p : Ω × Ω => (label p.1, label p.2)) :=
    (hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd)
  have hG := (measurable_of_countable (Function.uncurry blockAdjacency)).comp hpair
  have hY := (measurable_of_countable (Function.uncurry (blockCharge x t z dc))).comp hpair
  obtain ⟨hGsym, hYsym, hzero⟩ := block_properties x t z dc
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun ij : Fin 5 × Fin 5 => ‖blockCharge x t z dc ij.1 ij.2‖)).bddAbove
  have hbound :=
    FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
      (fun a b => blockAdjacency (label a) (label b)) (fun a b => hGsym _ _) hG
      (fun a b => blockCharge x t z dc (label a) (label b)) hY B
      (fun p => hB ⟨(label p.1, label p.2), rfl⟩)
      (Eventually.of_forall (fun p => hYsym (label p.1) (label p.2)))
      (Eventually.of_forall (fun p hp => hzero (label p.1) (label p.2) hp)) hfull
  have hd : FiniteCappedSamplingCost.physicalDensity μ
      (fun a b => blockAdjacency (label a) (label b)) = d := by
    rw [← hV.density_eq]
    unfold density FiniteCappedSamplingCost.physicalDensity
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hgraph p).symm))
  simpa only [hd, ← hV.optimal] using hbound
theorem mass_balance_of_fullStationaryClass {V : Model Ω μ} {m d c : ℝ}
    (hV : FullStationaryClass d c V m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hC : 0 < μ (label ⁻¹' {2})) (x : Coefficients) (hx : x ∈ feasible)
    (t z dc s0 m0 : ℝ) (ht : t = 1 - s0) (hs0 : 0 < s0) (hm0 : s0 < m0)
    (hz : 0 < z) (hdc : 0 < dc) (ha : x 0 - z ≤ s0) (hb : x 1 - dc ≤ s0)
    (hp : m0 ≤ x 2) (hq : m0 ≤ x 3) (hr : m0 ≤ x 4)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x t z dc (label p.1) (label p.2)) :
    μ.real (label ⁻¹' {1}) = μ.real (label ⁻¹' {3}) + μ.real (label ⁻¹' {4}) := by
  have hc : 0 < μ.real (label ⁻¹' {2}) := ENNReal.toReal_pos hC.ne' (measure_ne_top _ _)
  apply mass_balance_of_perturb_optimal _ _ _ _ _ hc
    (perturbRadius_pos s0 m0 z dc hs0 hm0 hz hdc)
  intro eps heps
  have hcomp := scalar_objective_le_own_optimum hV label hlabel (fun p => (hmom p).1)
    x (t + eps) (z + eps) (dc + eps)
    (perturb_full_scalar_tests x hx t z dc s0 m0 ht hs0 hm0 ha hb hp hq hr eps heps μ label)
  have hobj : FiniteCappedSamplingCost.physicalObjective μ
      (fun a b => blockCharge x t z dc (label a) (label b)) = c := by
    rw [← hV.objective_eq]
    unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
  rw [perturb_physicalObjective label hlabel, hobj] at hcomp
  linarith only [hcomp]
theorem not_fullStationaryClass {V : Model Ω μ} {m d c : ℝ}
    (hV : FullStationaryClass d c V m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (t z dc : ℝ) (ht1 : t < 1) (hz : 0 < z) (hdc : 0 < dc)
    (hp : 1 - t < x 2) (hq : 1 - t < x 3) (hr : 1 - t < x 4) (hv : -m < x 1)
    (hcount : ∀ k l, countCharge t (x 0 - z) (x 1 - dc) (x 2) (x 3) (x 4) k l ≤ 1)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x t z dc (label p.1) (label p.2)) :
    False := by
  have hR := hcount 1 0
  have hE := hcount 0 1
  norm_num [countCharge] at hR hE
  have hmin : 1 - t < min (x 2) (min (x 3) (x 4)) := lt_min hp (lt_min hq hr)
  have hmass := mass_balance_of_fullStationaryClass hV label hlabel (hpositive 2) x hx
    t z dc (1 - t) (min (x 2) (min (x 3) (x 4))) (by ring) (by linarith) hmin hz hdc
    (by linarith) (by linarith) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hmom
  have hrows := finite_rows_of_fullStationaryClass hV label hlabel hpositive x t z dc hmom
  have hA := hrows 0
  have hC := hrows 2
  norm_num [blockAdjacency, blockCharge, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail]
    at hA hC
  have hrow : μ.real (label ⁻¹' {1}) * (1 - t) =
      μ.real (label ⁻¹' {3}) * (x 0 - z) + μ.real (label ⁻¹' {4}) * (-m - dc) := by
    nlinarith only [hA, hC]
  exact not_balanced_rows _ _ _ _ _ _ _ _ _ measureReal_nonneg
    (ENNReal.toReal_pos (hpositive 4).ne' (measure_ne_top _ _)) hmass hrow
    (by linarith) (by linarith) hv
theorem count_tests_of_fullStationaryClass {V : Model Ω μ} {m d c : ℝ}
    (hV : FullStationaryClass d c V m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (t z dc : ℝ)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x t z dc (label p.1) (label p.2)) :
    ∀ k l, countCharge t (x 0 - z) (x 1 - dc) (x 2) (x 3) (x 4) k l ≤ 1 := by
  let G : Ω × Ω → Bool := fun p => blockAdjacency (label p.1) (label p.2)
  have hG : Measurable G :=
    (measurable_of_countable (Function.uncurry blockAdjacency)).comp
      ((hlabel.comp measurable_fst).prodMk (hlabel.comp measurable_snd))
  obtain ⟨Y, hY, _, hbox, _, hyeq, hfull⟩ :=
    BinaryRepresentative.exists_scalar_representative V hV.full G hG
      (fun a b => (block_properties x t z dc).1 _ _)
      (Eventually.of_forall (fun p => (hmom p).1))
  have hbound (a b : Ω) : ‖Y (a, b)‖ ≤ 3 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(hbox (a, b)).1, (hbox (a, b)).2.trans (by norm_num)⟩
  have hcoeff (i j : Fin 5) :
      (∫ p, Y p ∂(cond μ (label ⁻¹' {i})).prod (cond μ (label ⁻¹' {j}))) =
        blockCharge x t z dc i j := by
    let : IsProbabilityMeasure (cond μ (label ⁻¹' {i})) :=
      cond_isProbabilityMeasure (hpositive i).ne'
    let : IsProbabilityMeasure (cond μ (label ⁻¹' {j})) :=
      cond_isProbabilityMeasure (hpositive j).ne'
    have heq : ∀ᵐ p ∂(cond μ (label ⁻¹' {i})).prod (cond μ (label ⁻¹' {j})),
        Y p = blockCharge x t z dc i j := by
      filter_upwards [(cond_absolutelyContinuous.prod cond_absolutelyContinuous).ae_le hyeq,
        Measure.quasiMeasurePreserving_fst.ae
          (ae_cond_mem (hlabel (measurableSet_singleton i))),
        Measure.quasiMeasurePreserving_snd.ae
          (ae_cond_mem (hlabel (measurableSet_singleton j)))] with p hp hi hj
      change label p.1 = i at hi
      change label p.2 = j at hj
      rw [hp]
      change V.moment CappedColor.charge p = _
      rw [(hmom p).2, hi, hj]
    rw [integral_congr_ae heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  intro k l
  have htest := FiniteArity.conditional_multiplicity_average_le_one
    (fun i : Fin 5 => label ⁻¹' {i}) (fun i => hlabel (measurableSet_singleton i))
    hpositive (fun a b => G (a, b)) (fun a b => Y (a, b)) hY 3 hbound
    (![0, 1, 1, k, l] : Fin 5 → ℕ) (hfull _)
    (by
      intro i hi
      fin_cases i <;> first
      | (norm_num at hi; done)
      | exact Eventually.of_forall (fun p hp hq => by
          change label p.1 = _ at hp
          change label p.2 = _ at hq
          simp [G, hp, hq, blockAdjacency]))
    (by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first
      | (norm_num at hi; done)
      | (norm_num at hj; done)
      | (norm_num at hij; done)
      | exact Eventually.of_forall (fun p hp hq => by
          change label p.1 = _ at hp
          change label p.2 = _ at hq
          simp [G, hp, hq, blockAdjacency]))
  change FiniteArity.multiplicityCharge
    (fun i j => ∫ p, Y p ∂(cond μ (label ⁻¹' {i})).prod (cond μ (label ⁻¹' {j})))
      (![0, 1, 1, k, l] : Fin 5 → ℕ) ≤ 1 at htest
  simp_rw [hcoeff] at htest
  have heq : FiniteArity.multiplicityCharge (blockCharge x t z dc)
      (![0, 1, 1, k, l] : Fin 5 → ℕ) =
      countCharge t (x 0 - z) (x 1 - dc) (x 2) (x 3) (x 4) k l := by
    simp [FiniteArity.multiplicityCharge, blockCharge, countCharge, Fin.sum_univ_succ]
    ring
  rwa [heq] at htest
theorem not_fullStationaryClass_of_moments {V : Model Ω μ} {m d c : ℝ}
    (hV : FullStationaryClass d c V m) (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i})) (x : Coefficients) (hx : x ∈ feasible)
    (t z dc : ℝ) (ht1 : t < 1) (hz : 0 < z) (hdc : 0 < dc)
    (hp : 1 - t < x 2) (hq : 1 - t < x 3) (hr : 1 - t < x 4) (hv : -m < x 1)
    (hmom : ∀ p : Ω × Ω,
      V.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      V.moment CappedColor.charge p = blockCharge x t z dc (label p.1) (label p.2)) :
    False :=
  not_fullStationaryClass hV label hlabel hpositive x hx t z dc ht1 hz hdc hp hq hr hv
    (count_tests_of_fullStationaryClass hV label hlabel hpositive x t z dc hmom) hmom
end Erdos1017.CoveredC
end
end
-- SelectedCoveredNoExterior
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem covered_atoms_eq_root_or_saturated (S : SelectedHighLowStructure W m) (r a : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpair : S.IsSaturatedAtomPair r a)
    (hzero : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry (chargeKernel W))
      {x | S.ρ x = r.val} = 0)
    (hR : 0 < μ (S.D ∩ S.rootNeighborhood a))
    (hE : 0 < μ (S.D \ S.rootNeighborhood a))
    (hell : 1 / 2 < -m)
    (hratio : μ.real {x | S.ρ x = r.val} * (1 + m) < 2 * (2 * (c - m * d) + m)) :
    ∀ u : S.I, u = r ∨ u = a := by
  intro u
  by_cases hur : u = r
  · exact Or.inl hur
  by_cases hua : u = a
  · exact Or.inr hua
  exfalso
  have hru : r ≠ u := Ne.symm hur
  have hau : a ≠ u := Ne.symm hua
  have hatoms := S.covered_atoms_eq_three r a u hW hd hgap hpair hzero hR hE hell hratio hru hau
  obtain ⟨V, hV, hmom, _, _, _, hx⟩ :=
    S.exists_covered_five_region_entry r a u hW hd hgap hpair hzero hR hE hur hua hatoms
  have hbare := S.coveredCoefficient_bare_repeat r a u hW hd hgap hpair hzero
    hR hE hell hratio hru hau
  have hm := S.ell_lt_one_of_exterior_atom r u hru hW hd hgap hzero
  have hBE : S.coveredGraph r a (Sum.inl r) (Sum.inr false) = true := by
    simp [coveredGraph, hpair.1]
  have hBu : S.coveredGraph r a (Sum.inl r) (Sum.inl u) = true := by
    simp [coveredGraph, hru, hpair.1]
  have huE : S.coveredGraph r a (Sum.inl u) (Sum.inr false) = true := by
    simp [coveredGraph, hua]
  have htri := S.coveredCoefficient_triangle r a hW hd hgap hpair hzero hR hE
    (Sum.inl r) (Sum.inl u) (Sum.inr false) hBu hBE huE
  have hfloor := S.coveredCoefficient_present_gt_m r a hW hd hgap hpair hzero hR hE
    (Sum.inl u) (Sum.inr false) huE
  have hv := S.coveredCoefficient_root_E_gt r a hW hd hgap hpair hzero hR hE
  have hpen (i j : Bool) : (1 + m) / 2 <
      -S.coveredCoefficient a (Sum.inr i) (Sum.inr j) :=
    S.coveredCoefficient_penalty_gt_half_delta r a hW hd hgap hpair hzero hR hE
      hratio (Sum.inr i) (Sum.inr j) (by simp) (by simp) rfl
  have huR : S.coveredGraph r a (Sum.inl u) (Sum.inr true) = true := by
    simp [coveredGraph]
  have hz := S.coveredCoefficient_penalty_gt_half_delta r a hW hd hgap hpair hzero hR hE
    hratio (Sum.inl u) (Sum.inr true) (by simp [hur]) (by simp) huR
  have hdc := S.coveredCoefficient_penalty_gt_half_delta r a hW hd hgap hpair hzero hR hE
    hratio (Sum.inl u) (Sum.inr false) (by simp [hur]) (by simp) huE
  apply CoveredC.not_fullStationaryClass_of_moments hV (S.coveredFiveLabel r a)
    (S.measurable_coveredFiveLabel r a)
    (S.coveredFiveLabel_fibers_positive r a u hpair.1 hur hua hatoms hR hE)
    (S.coveredEntry r a) hx (S.coveredCEntry r a u 0) (S.coveredCEntry r a u 1)
    (S.coveredCEntry r a u 2) _ _ _ _ _ _ _ hmom
  · change S.coveredCoefficient a (Sum.inl r) (Sum.inl u) < 1
    linarith
  · change 0 < -S.coveredCoefficient a (Sum.inl u) (Sum.inr true)
    linarith
  · change 0 < -S.coveredCoefficient a (Sum.inl u) (Sum.inr false)
    linarith
  · change 1 - S.coveredCoefficient a (Sum.inl r) (Sum.inl u) <
      -S.coveredCoefficient a (Sum.inr true) (Sum.inr true)
    linarith [hpen true true]
  · change 1 - S.coveredCoefficient a (Sum.inl r) (Sum.inl u) <
      -S.coveredCoefficient a (Sum.inr false) (Sum.inr false)
    linarith [hpen false false]
  · change 1 - S.coveredCoefficient a (Sum.inl r) (Sum.inl u) <
      -S.coveredCoefficient a (Sum.inr true) (Sum.inr false)
    linarith [hpen true false]
  · exact hv
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TwoAtomOptimalFace
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
def optimalFace (a b u e V : ℝ) : Set Coefficients :=
  {x ∈ feasible | objective a b u e x = V}
theorem optimalFace_isClosed (a b u e V : ℝ) : IsClosed (optimalFace a b u e V) :=
  feasible_isClosed.inter (isClosed_eq
    (continuous_const.add (linearObjective a b u e).continuous_of_finiteDimensional)
    continuous_const)
theorem optimalFace_charge_lower {a b u e V : ℝ} (hab : a < b) (hb : 0 < b)
    (hu : 0 < u) (he : 0 < e) {x : Coefficients} (hx : x ∈ optimalFace a b u e V)
    (i : Fin 5) :
    1 - ((∑ j, objectiveWeights a b u e j) - (V - a * b)) / objectiveWeights a b u e i ≤
      chargeCoordinate x i := by
  have hw := objectiveWeights_pos hab hb hu he
  have hdef (j : Fin 5) : 0 ≤ objectiveWeights a b u e j * (1 - chargeCoordinate x j) :=
    mul_nonneg (hw j).le (sub_nonneg.mpr (chargeCoordinate_le_one hx.1 j))
  have hsum : (∑ j, objectiveWeights a b u e j * (1 - chargeCoordinate x j)) =
      (∑ j, objectiveWeights a b u e j) - (V - a * b) := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← linearObjective_eq_sum]
    have ho := hx.2
    change a * b + linearObjective a b u e x = V at ho
    linarith
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hdef j) (Finset.mem_univ i)
  rw [hsum] at hi
  have hdiv : 1 - chargeCoordinate x i ≤
      ((∑ j, objectiveWeights a b u e j) - (V - a * b)) / objectiveWeights a b u e i :=
    (le_div_iff₀ (hw i)).mpr (by nlinarith only [hi])
  linarith
theorem optimalFace_isCompact {a b u e V : ℝ} (hab : a < b) (hb : 0 < b)
    (hu : 0 < u) (he : 0 < e) : IsCompact (optimalFace a b u e V) := by
  let L : Coefficients := fun i =>
    1 - ((∑ j, objectiveWeights a b u e j) - (V - a * b)) / objectiveWeights a b u e i
  let lower : Coefficients := fun i => if i < 2 then L i else -1
  let upper : Coefficients := fun i => if i < 2 then 1 else -L i
  apply (isCompact_Icc : IsCompact (Icc lower upper)).of_isClosed_subset
    (optimalFace_isClosed a b u e V)
  intro x hx
  have hlo := optimalFace_charge_lower hab hb hu he hx
  have hhi := chargeCoordinate_le_one hx.1
  constructor
  · intro i
    have hl := hlo i
    have hh := hhi i
    dsimp only [lower]
    by_cases hi : i < 2
    · simpa only [hi, ite_true, chargeCoordinate] using hl
    · simp only [chargeCoordinate, hi, ite_false] at hh
      simp only [hi, ite_false]
      linarith
  · intro i
    have hl := hlo i
    have hh := hhi i
    dsimp only [upper]
    by_cases hi : i < 2
    · simpa only [chargeCoordinate, hi, ite_true] using hh
    · simp only [chargeCoordinate, hi, ite_false] at hl
      simp only [hi, ite_false]
      change x i ≤ -(1 - ((∑ j, objectiveWeights a b u e j) - (V - a * b)) /
        objectiveWeights a b u e i)
      linarith
theorem optimalFace_isExposed (a b u e V : ℝ)
    (hmax : ∀ x ∈ feasible, objective a b u e x ≤ V) :
    IsExposed ℝ feasible (optimalFace a b u e V) := by
  rintro ⟨x, hx⟩
  refine ⟨(linearObjective a b u e).toContinuousLinearMap, ?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨hy.1, ?_⟩
    intro z hz
    have hb := hmax z hz
    have hye := hy.2
    change a * b + linearObjective a b u e y = V at hye
    change linearObjective a b u e z ≤ linearObjective a b u e y
    change a * b + linearObjective a b u e z ≤ V at hb
    linarith
  · intro hy
    refine ⟨hy.1, ?_⟩
    have hb := hmax y hy.1
    have hc := hy.2 x hx.1
    have hxe := hx.2
    change a * b + linearObjective a b u e x = V at hxe
    change a * b + linearObjective a b u e y ≤ V at hb
    change linearObjective a b u e x ≤ linearObjective a b u e y at hc
    change a * b + linearObjective a b u e y = V
    linarith
theorem exists_h_maximizing_optimal_vertex {a b u e V : ℝ}
    (hab : a < b) (hb : 0 < b) (hu : 0 < u) (he : 0 < e)
    (hne : (optimalFace a b u e V).Nonempty)
    (hmax : ∀ x ∈ feasible, objective a b u e x ≤ V) :
    ∃ x ∈ feasible.extremePoints ℝ, objective a b u e x = V ∧
      ∀ y ∈ optimalFace a b u e V, y 0 ≤ x 0 := by
  have hcompact := optimalFace_isCompact hab hb hu he (V := V)
  obtain ⟨z, hz, hzh⟩ := hcompact.exists_isMaxOn hne (continuous_apply 0).continuousOn
  let F : Set Coefficients := {x ∈ optimalFace a b u e V | x 0 = z 0}
  have hFcompact : IsCompact F := hcompact.inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)
  have hFn : F.Nonempty := ⟨z, hz, rfl⟩
  obtain ⟨x, hx⟩ := hFcompact.extremePoints_nonempty hFn
  have hFface : IsExposed ℝ (optimalFace a b u e V) F := by
    intro _
    refine ⟨(LinearMap.proj 0 : Coefficients →ₗ[ℝ] ℝ).toContinuousLinearMap, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hye⟩
      refine ⟨hy, ?_⟩
      intro w hw
      change w 0 ≤ y 0
      rw [hye]
      exact hzh hw
    · rintro ⟨hy, hym⟩
      refine ⟨hy, le_antisymm (hzh hy) ?_⟩
      exact hym z hz
  have hxFace := hFface.isExtreme.extremePoints_subset_extremePoints hx
  have hxFull :=
    (optimalFace_isExposed a b u e V hmax).isExtreme.extremePoints_subset_extremePoints hxFace
  refine ⟨x, hxFull, hx.1.1.2, ?_⟩
  intro y hy
  exact (hzh hy).trans_eq hx.1.2.symm
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomCountActive
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem penalized_count_le (M a : ℝ) (ha : 0 < a)
    (s p : ℝ) (hs : s ≤ M) (hp : a ≤ p) (n : ℕ) :
    (n : ℝ) * s - p * n * ((n : ℝ) - 1) / 2 ≤ (M + a) ^ 2 / a := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    simpa using TightCounts.gap_nonneg 0 n
  have h₁ := mul_le_mul_of_nonneg_left hs hn
  have h₂ := mul_nonneg (sub_nonneg.mpr hp) hnn
  have hD : a * ((M + a) ^ 2 / a) = (M + a) ^ 2 :=
    mul_div_cancel₀ _ (ne_of_gt ha)
  have hbase : (n : ℝ) * M - a * n * ((n : ℝ) - 1) / 2 ≤ (M + a) ^ 2 / a := by
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith [sq_nonneg (a * (n : ℝ) - (M + a)),
      mul_nonneg (sq_nonneg a) hn, sq_nonneg (M + a)]
  nlinarith
theorem count_uniform_tail (M a : ℝ) (hM : 0 < M) (ha : 0 < a) :
    ∃ N : ℕ, ∀ x : Coefficients, x 0 ≤ M → x 1 ≤ M → a ≤ x 2 → a ≤ x 3 →
      0 ≤ x 4 → ∀ k l, N ≤ k ∨ N ≤ l → countTest k l x < 1 := by
  let D := (M + a) ^ 2 / a
  let C := |D| + M + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := VertexClassification.uniform_tail C a hC ha
  refine ⟨N, ?_⟩
  intro x hh hv hp hq hr k l hlarge
  have hDC : D ≤ C := by dsimp [C]; linarith [le_abs_self D]
  have hMC : M ≤ C := by dsimp [C]; linarith [abs_nonneg D]
  have hmix := mul_nonneg (mul_nonneg hr (Nat.cast_nonneg k)) (Nat.cast_nonneg l)
  have hk := penalized_count_le M a ha (x 0) (x 2) hh hp k
  have hl := penalized_count_le M a ha (x 1) (x 3) hv hq l
  rw [countTest_apply]
  rcases hlarge with hlarge | hlarge
  · have ht := hN D (x 0) (x 2) hDC (hh.trans hMC) hp k hlarge
    unfold TightCounts.value at ht
    dsimp only [D] at ht
    nlinarith
  · have ht := hN D (x 1) (x 3) hDC (hv.trans hMC) hq l hlarge
    unfold TightCounts.value at ht
    dsimp only [D] at ht
    nlinarith
theorem local_finiteness (x : Coefficients) (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, (∀ i, 0 < y i) ∧
      ∀ k l, N ≤ k ∨ N ≤ l → countTest k l y < 1 := by
  let M := |x 0| + |x 1| + 1
  let a := min (x 2) (x 3) / 2
  have hM : 0 < M := by dsimp [M]; positivity
  have ha : 0 < a := by dsimp [a]; exact half_pos (lt_min (hx 2) (hx 3))
  obtain ⟨N, hN⟩ := count_uniform_tail M a hM ha
  have hh : ∀ᶠ y in 𝓝 x, y 0 < M :=
    (continuous_apply 0).continuousAt.eventually_lt_const
      (by dsimp [M]; linarith [le_abs_self (x 0), abs_nonneg (x 1)])
  have hv : ∀ᶠ y in 𝓝 x, y 1 < M :=
    (continuous_apply 1).continuousAt.eventually_lt_const
      (by dsimp [M]; linarith [le_abs_self (x 1), abs_nonneg (x 0)])
  have hp : ∀ᶠ y in 𝓝 x, a < y 2 :=
    (continuous_apply 2).continuousAt.eventually_const_lt
      (by dsimp [a]; have := min_le_left (x 2) (x 3); linarith [hx 2])
  have hq : ∀ᶠ y in 𝓝 x, a < y 3 :=
    (continuous_apply 3).continuousAt.eventually_const_lt
      (by dsimp [a]; have := min_le_right (x 2) (x 3); linarith [hx 3])
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    Filter.eventually_all.mpr (fun i =>
      (continuous_apply i).continuousAt.eventually_const_lt (hx i))
  refine ⟨N, ?_⟩
  filter_upwards [hh, hv, hp, hq, hpos] with y hh hv hp hq hpos
  exact ⟨hpos, hN y hh.le hv.le hp.le hq.le (hpos 4).le⟩
theorem finite_local_description (x : Coefficients) (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      (∀ i : Fin N × Fin N, countTest i.1.val i.2.val y ≤ 1) → y ∈ feasible := by
  obtain ⟨N, hN⟩ := local_finiteness x hx
  refine ⟨N, {y | (∀ i, 0 < y i) ∧
    ∀ k l, N ≤ k ∨ N ≤ l → countTest k l y < 1}, hN, ?_⟩
  intro y hy htests
  apply mem_feasible_of_nonnegative y (fun i => (hy.1 i).le)
  intro k l
  by_cases hk : k < N
  · by_cases hl : l < N
    · exact htests (⟨k, hk⟩, ⟨l, hl⟩)
    · exact (hy.2 k l (Or.inr (Nat.le_of_not_gt hl))).le
  · exact (hy.2 k l (Or.inl (Nat.le_of_not_gt hk))).le
theorem five_active_tests (x : Coefficients) (hvertex : x ∈ feasible.extremePoints ℝ)
    (hx : ∀ i, 0 < x i) :
    ∃ N : ℕ, 5 ≤ Nat.card {i : Fin N × Fin N // countTest i.1.val i.2.val x = 1} := by
  obtain ⟨N, U, hU, hlocal⟩ := finite_local_description x hx
  let L : Fin N × Fin N → Coefficients →L[ℝ] ℝ :=
    fun i => (countTest i.1.val i.2.val).toContinuousLinearMap
  have hcard := PolyhedralVertex.finrank_le_active_card feasible x L hvertex
    (fun i => hvertex.1.2.2.1 i.1.val i.2.val) ⟨U, hU, hlocal⟩
  refine ⟨N, ?_⟩
  simpa [L, Module.finrank_pi_fintype] using hcard
theorem active_direction_eq_zero (x : Coefficients)
    (hvertex : x ∈ feasible.extremePoints ℝ) (hx : ∀ i, 0 < x i)
    (v : Coefficients) (hv : ∀ k l, countTest k l x = 1 → countTest k l v = 0) : v = 0 := by
  obtain ⟨N, U, hU, hlocal⟩ := finite_local_description x hx
  let L : Fin N × Fin N → Coefficients →L[ℝ] ℝ :=
    fun i => (countTest i.1.val i.2.val).toContinuousLinearMap
  exact PolyhedralVertex.active_direction_eq_zero feasible x L hvertex
    (fun i => hvertex.1.2.2.1 i.1.val i.2.val) ⟨U, hU, hlocal⟩ v
    (fun i hi => hv i.1.val i.2.val hi)
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomScalarContact
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
def scalarTilt (x : Coefficients) (t : ℝ) : Coefficients := x + t • ![0, 1, 0, 0, 1]
theorem countTest_scalarTilt (x : Coefficients) (t : ℝ) (k l : ℕ) :
    countTest k l (scalarTilt x t) = countTest k l x + t * l * (1 - (k : ℝ)) := by
  simp [scalarTilt, countTest_apply, Matrix.vecHead, Matrix.vecTail]
  ring
theorem objective_scalarTilt (a b u e : ℝ) (x : Coefficients) (t : ℝ) :
    objective a b u e (scalarTilt x t) = objective a b u e x + e * (b - u) * t := by
  simp [objective_apply, scalarTilt, Matrix.vecHead, Matrix.vecTail]
  ring
theorem exists_scalar_axis_contact_of_optimal {a b u e : ℝ} (hbu : u < b) (he : 0 < e)
    (x : Coefficients) (hx : x ∈ feasible) (hpos : ∀ i, 0 < x i)
    (hmax : ∀ y ∈ feasible, objective a b u e y ≤ objective a b u e x) :
    ∃ l : ℕ, countTest 0 l x = 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨N, hN⟩ := local_finiteness x hpos
  have hcont : ContinuousAt (scalarTilt x) 0 := by
    unfold scalarTilt
    fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (∀ i, 0 < scalarTilt x t i) ∧
      ∀ k l, N ≤ k ∨ N ≤ l → countTest k l (scalarTilt x t) < 1 := by
    have ht : Tendsto (scalarTilt x) (𝓝 0) (𝓝 x) := by simpa [scalarTilt] using hcont.tendsto
    exact ht.eventually hN
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ l : Fin N, countTest 0 l.val (scalarTilt x t) < 1 := by
    apply Filter.eventually_all.mpr
    intro l
    have hl : countTest 0 l.val x < 1 := lt_of_le_of_ne (hx.2.2.1 0 l.val) (hn l.val)
    have hc : ContinuousAt (fun t => countTest 0 l.val (scalarTilt x t)) 0 := by
      exact (countTest 0 l.val).continuous_of_finiteDimensional.continuousAt.comp hcont
    have ht : Tendsto (fun t => countTest 0 l.val (scalarTilt x t)) (𝓝 0)
        (𝓝 (countTest 0 l.val x)) := by simpa [scalarTilt] using hc.tendsto
    exact ht.eventually_lt_const hl
  have hgood : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → scalarTilt x t ∈ feasible := by
    filter_upwards [hnear, hsmall] with t ht hs ht0
    apply mem_feasible_of_nonnegative _ (fun i => (ht.1 i).le)
    intro k l
    by_cases hk : k = 0
    · subst k
      by_cases hl : l < N
      · exact (hs ⟨l, hl⟩).le
      · exact (ht.2 0 l (Or.inr (Nat.le_of_not_gt hl))).le
    · rw [countTest_scalarTilt]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
      have hchange := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg ht0 (Nat.cast_nonneg l)) (by linarith : 1 - (k : ℝ) ≤ 0)
      linarith [hx.2.2.1 k l]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood
  have hhalf : 0 < ε / 2 := half_pos hε
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    linarith
  have hfeas := hball hmem hhalf.le
  have hbound := hmax _ hfeas
  rw [objective_scalarTilt] at hbound
  have hgain := mul_pos (mul_pos he (sub_pos.mpr hbu)) hhalf
  linarith
theorem smallest_scalar_contact_two_or_three (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hell : 1 / 2 < ell) (hqell : x 3 < ell) (hvell : ell < x 1)
    (hcontact : ∃ l : ℕ, countTest 0 l x = 1) :
    (1 / 3 ≤ x 3 ∧ x 1 = (1 + x 3) / 2 ∧ countTest 0 2 x = 1) ∨
      (1 / 6 < x 3 ∧ x 3 < 1 / 3 ∧ x 1 = 1 / 3 + x 3 ∧ countTest 0 3 x = 1) := by
  let m := Nat.find hcontact
  have hm : countTest 0 m x = 1 := Nat.find_spec hcontact
  have hmOriginal := hm
  have hleast : ∀ l < m, countTest 0 l x ≠ 1 := fun l hl => Nat.find_min hcontact hl
  have hm2 : 2 ≤ m := by
    by_contra hn
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with hm0 | hm1
    · simp [hm0, countTest_apply] at hm
    · have haxis2 := hx.2.2.1 0 2
      norm_num [hm1, countTest_apply] at hm haxis2
      linarith
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hprev := hx.2.2.1 0 (m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [countTest_apply] at hm hprev
  simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add, hcast] at hm hprev
  have hprevMul := mul_le_mul_of_nonneg_right hprev (show 0 ≤ (m : ℝ) by positivity)
  have hpen : x 3 * m * ((m : ℝ) - 1) ≤ 2 := by nlinarith
  have hmv : (m : ℝ) * x 1 ≤ 2 := by nlinarith
  have hm3 : m ≤ 3 := by
    by_contra h
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    have hv : (1 / 2 : ℝ) < x 1 := hell.trans hvell
    have hmult := mul_lt_mul_of_pos_left hv (show 0 < (m : ℝ) by linarith)
    nlinarith
  have hm23 : m = 2 ∨ m = 3 := by omega
  rcases hm23 with hm2 | hm3
  · left
    have haxis3 := hx.2.2.1 0 3
    norm_num [hm2, countTest_apply] at hm haxis3
    exact ⟨by linarith, by linarith, by simpa only [hm2] using hmOriginal⟩
  · right
    have haxis2 := hx.2.2.1 0 2
    have hnot2 := hleast 2 (by omega)
    norm_num [hm3, countTest_apply] at hm haxis2
    have hqhi : x 3 < 1 / 3 := by
      by_contra h
      have heq : countTest 0 2 x = 1 := by
        rw [countTest_apply]
        norm_num
        linarith
      exact hnot2 heq
    refine ⟨by linarith, hqhi, by linarith, ?_⟩
    simpa only [hm3] using hmOriginal
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomAxisContact
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem unanchoredTest_scalarTilt (x : Coefficients) (t : ℝ) (k l : ℕ) :
    unanchoredTest k l (scalarTilt x t) = unanchoredTest k l x - t * k * l := by
  simp [scalarTilt, unanchoredTest_apply, Matrix.vecHead, Matrix.vecTail]
  ring
theorem firstAtomTest_scalarTilt (x : Coefficients) (t : ℝ) (k : ℕ) :
    firstAtomTest k (scalarTilt x t) = firstAtomTest k x := by
  simp [scalarTilt, firstAtomTest_apply, Matrix.vecHead, Matrix.vecTail]
theorem exists_scalar_axis_contact_of_optimal_of_q_pos {a b u e : ℝ}
    (hbu : u < b) (he : 0 < e) (x : Coefficients) (hx : x ∈ feasible) (hq : 0 < x 3)
    (hmax : ∀ y ∈ feasible, objective a b u e y ≤ objective a b u e x) :
    ∃ l : ℕ, countTest 0 l x = 1 := by
  by_contra hn
  push Not at hn
  let M := |x 1| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨N, hN⟩ := VertexClassification.uniform_tail M (x 3) hM hq
  have hcont : ContinuousAt (scalarTilt x) 0 := by unfold scalarTilt; fun_prop
  have hv : ∀ᶠ t : ℝ in 𝓝 0, scalarTilt x t 1 < M := by
    have hc : ContinuousAt (fun t => scalarTilt x t 1) 0 := by
      exact (continuous_apply 1).continuousAt.comp hcont
    have ht : Tendsto (fun t => scalarTilt x t 1) (𝓝 0) (𝓝 (x 1)) := by
      simpa [scalarTilt] using hc.tendsto
    exact ht.eventually_lt_const (by dsimp [M]; linarith [le_abs_self (x 1)])
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ l : Fin N, countTest 0 l.val (scalarTilt x t) < 1 := by
    apply Filter.eventually_all.mpr
    intro l
    have hl : countTest 0 l.val x < 1 := lt_of_le_of_ne (hx.2.2.1 0 l.val) (hn l.val)
    have hc : ContinuousAt (fun t => countTest 0 l.val (scalarTilt x t)) 0 := by
      exact (countTest 0 l.val).continuous_of_finiteDimensional.continuousAt.comp hcont
    have ht : Tendsto (fun t => countTest 0 l.val (scalarTilt x t)) (𝓝 0)
        (𝓝 (countTest 0 l.val x)) := by simpa [scalarTilt] using hc.tendsto
    exact ht.eventually_lt_const hl
  have hgood : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → scalarTilt x t ∈ feasible := by
    filter_upwards [hv, hsmall] with t ht hs ht0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [scalarTilt, Matrix.vecHead, Matrix.vecTail] using hx.1
    · simpa [scalarTilt, Matrix.vecHead, Matrix.vecTail] using hx.2.1
    · intro k l
      by_cases hk : k = 0
      · subst k
        by_cases hl : l < N
        · exact (hs ⟨l, hl⟩).le
        · have htail := hN 0 (scalarTilt x t 1) (x 3) (by dsimp [M]; positivity)
            ht.le le_rfl l (Nat.le_of_not_gt hl)
          simpa [TightCounts.value, countTest_apply, scalarTilt, Matrix.vecHead, Matrix.vecTail,
            mul_comm]
            using htail.le
      · rw [countTest_scalarTilt]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
        have hchange := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg ht0 (Nat.cast_nonneg l)) (by linarith : 1 - (k : ℝ) ≤ 0)
        linarith [hx.2.2.1 k l]
    · intro k l
      rw [unanchoredTest_scalarTilt]
      have hchange := mul_nonneg (mul_nonneg ht0 (Nat.cast_nonneg k)) (Nat.cast_nonneg l)
      linarith [hx.2.2.2.1 k l]
    · intro k
      rw [firstAtomTest_scalarTilt]
      exact hx.2.2.2.2 k
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood
  have hhalf : 0 < ε / 2 := half_pos hε
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    linarith
  have hbound := hmax _ (hball hmem hhalf.le)
  rw [objective_scalarTilt] at hbound
  have hgain := mul_pos (mul_pos he (sub_pos.mpr hbu)) hhalf
  linarith
theorem r_pos_of_scalar_axis_contact (x : Coefficients) (hx : x ∈ feasible)
    (hh : 0 < x 0) (hcontact : ∃ l, countTest 0 l x = 1) : 0 < x 4 := by
  obtain ⟨l, hl⟩ := hcontact
  have hl0 : l ≠ 0 := by intro h; simp [h, countTest_apply] at hl
  have hln : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl0
  have htest := hx.2.2.1 1 l
  rw [countTest_apply] at htest hl
  norm_num only [Nat.cast_one, Nat.cast_zero, zero_mul, mul_zero, one_mul, sub_zero,
    zero_add, sub_self, zero_div] at htest hl
  by_contra h
  have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hln.le
  nlinarith only [htest, hl, hh, hprod]
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomPenaltyPositivity
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem nonpos_of_all_nat_linear_tests (s : ℝ) (hs : ∀ n : ℕ, (n : ℝ) * s ≤ 1) : s ≤ 0 := by
  by_contra h
  have hs0 : 0 < s := lt_of_not_ge h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
  have hlarge := (div_lt_iff₀ hs0).mp hn
  linarith [hs n]
theorem p_pos_of_h_pos (x : Coefficients) (hx : x ∈ feasible) (hh : 0 < x 0) : 0 < x 2 := by
  by_contra h
  have hp0 : x 2 = 0 := le_antisymm (le_of_not_gt h) hx.1
  have hs := nonpos_of_all_nat_linear_tests (x 0) (fun n => by
    have ht := hx.2.2.1 n 0
    simpa [countTest_apply, hp0, mul_comm] using ht)
  linarith
theorem v_nonpos_of_q_zero (x : Coefficients) (hx : x ∈ feasible) (hq : x 3 = 0) : x 1 ≤ 0 :=
  nonpos_of_all_nat_linear_tests (x 1) (fun n => by
    simpa [countTest_apply, hq, mul_comm] using hx.2.2.1 0 n)
theorem r_nonneg_of_q_zero (x : Coefficients) (hx : x ∈ feasible) (hq : x 3 = 0) : 0 ≤ x 4 := by
  have hs := nonpos_of_all_nat_linear_tests (-x 4) (fun n => by
    simpa [unanchoredTest_apply, hq, mul_comm] using hx.2.2.2.1 1 n)
  linarith
theorem q_pos_of_positive_E_charge_row (x : Coefficients) (hx : x ∈ feasible)
    {b u e : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hE : 0 < b * x 1 - x 4 * u - x 3 * e) : 0 < x 3 := by
  by_contra h
  have hq : x 3 = 0 := le_antisymm (le_of_not_gt h) hx.2.1
  have hv := v_nonpos_of_q_zero x hx hq
  have hr := r_nonneg_of_q_zero x hx hq
  have hB := mul_nonpos_of_nonneg_of_nonpos hb hv
  have hR := mul_nonneg hr hu
  rw [hq, zero_mul, sub_zero] at hE
  linarith
theorem q_pos_of_own_E_row (x : Coefficients) (hx : x ∈ feasible)
    {a b u e ell gamma : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hell : 0 ≤ ell) (hgamma : 0 < gamma)
    (hrow : gamma + ell * a = b * x 1 - x 4 * u - x 3 * e) : 0 < x 3 := by
  apply q_pos_of_positive_E_charge_row x hx hb hu
  rw [← hrow]
  exact add_pos_of_pos_of_nonneg hgamma (mul_nonneg hell ha)
theorem v_pos_of_scalar_axis_contact (x : Coefficients) (hx : x ∈ feasible)
    (hcontact : ∃ l, countTest 0 l x = 1) : 0 < x 1 := by
  obtain ⟨l, hl⟩ := hcontact
  have hbin : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := by
    simpa using TightCounts.gap_nonneg 0 l
  have hpen := mul_nonneg hx.2.1 hbin
  rw [countTest_apply] at hl
  norm_num only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add] at hl
  by_contra h
  have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Nat.cast_nonneg l)
  nlinarith only [hl, hpen, hprod]
theorem positive_coefficients_and_contact_of_own_E_row
    {a b u e ell gamma : ℝ} (hbu : u < b) (he : 0 < e)
    (x : Coefficients) (hx : x ∈ feasible) (hh : 0 < x 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hell : 0 ≤ ell) (hgamma : 0 < gamma)
    (hrow : gamma + ell * a = b * x 1 - x 4 * u - x 3 * e)
    (hmax : ∀ y ∈ feasible, objective a b u e y ≤ objective a b u e x) :
    (∀ i, 0 < x i) ∧ ∃ l, countTest 0 l x = 1 := by
  have hp := p_pos_of_h_pos x hx hh
  have hq := q_pos_of_own_E_row x hx ha hb hu hell hgamma hrow
  have hcontact := exists_scalar_axis_contact_of_optimal_of_q_pos hbu he x hx hq hmax
  have hr := r_pos_of_scalar_axis_contact x hx hh hcontact
  have hv := v_pos_of_scalar_axis_contact x hx hcontact
  refine ⟨?_, hcontact⟩
  intro i
  fin_cases i
  · exact hh
  · exact hv
  · exact hp
  · exact hq
  · exact hr
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomCountLines
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
structure OwnCountGuards (x : Coefficients) (ell : ℝ) : Prop where
  h_pos : 0 < x 0
  ell_half : 1 / 2 < ell
  h_lt_ell : x 0 < ell
  p_lt_ell : x 2 < ell
  q_lt_ell : x 3 < ell
  r_lt_ell : x 4 < ell
  ell_lt_v : ell < x 1
  v_le_one : x 1 ≤ 1
  p_floor : (1 - ell) / 2 < x 2
  q_floor : (1 - ell) / 2 < x 3
  r_floor : (1 - ell) / 2 < x 4
theorem OwnCountGuards.ell_lt_one {x : Coefficients} {ell : ℝ}
    (h : OwnCountGuards x ell) : ell < 1 := h.ell_lt_v.trans_le h.v_le_one
theorem OwnCountGuards.positive {x : Coefficients} {ell : ℝ}
    (h : OwnCountGuards x ell) : ∀ i, 0 < x i := by
  intro i
  have hd : 0 < (1 - ell) / 2 := by linarith [h.ell_lt_one]
  fin_cases i
  · exact h.h_pos
  · change 0 < x 1
    exact (show 0 < ell by linarith [h.ell_half]).trans h.ell_lt_v
  · exact hd.trans h.p_floor
  · exact hd.trans h.q_floor
  · exact hd.trans h.r_floor
theorem countTest_eq_line (x : Coefficients) (k l : ℕ) :
    countTest k l x = TightCounts.value
      (x 1 * l - x 3 * l * ((l : ℝ) - 1) / 2) (x 0 - x 4 * l) (x 2) k := by
  rw [countTest_apply]
  unfold TightCounts.value
  ring
theorem tight_line_adjacent (x : Coefficients) (hx : x ∈ feasible) (hp : 0 < x 2)
    (l k n : ℕ) (hkn : k < n) (hk : countTest k l x = 1) (hn : countTest n l x = 1) :
    n = k + 1 := by
  exact TightCounts.tight_counts_adjacent _ _ _ hp
    (fun j => by rw [← countTest_eq_line]; exact hx.2.2.1 j l) k n hkn
    (by rwa [← countTest_eq_line]) (by rwa [← countTest_eq_line])
theorem adjacent_line_relations (x : Coefficients) (l k : ℕ)
    (hC : x 1 * l - x 3 * l * ((l : ℝ) - 1) / 2 < 1)
    (hk : countTest k l x = 1) (hk1 : countTest (k + 1) l x = 1) :
    1 ≤ k ∧ x 0 - x 4 * l = x 2 * k ∧
      x 2 * k * ((k : ℝ) + 1) = 2 * (1 - (x 1 * l - x 3 * l * ((l : ℝ) - 1) / 2)) := by
  have hk0 : k ≠ 0 := by
    intro h
    subst k
    norm_num [countTest_apply] at hk
    linarith
  have hs := TightCounts.slope_of_adjacent_tight
    (x 1 * l - x 3 * l * ((l : ℝ) - 1) / 2) (x 0 - x 4 * l) (x 2) k
    (by rwa [← countTest_eq_line]) (by rwa [← countTest_eq_line])
  refine ⟨Nat.one_le_iff_ne_zero.mpr hk0, hs, ?_⟩
  rw [countTest_eq_line] at hk
  unfold TightCounts.value at hk
  have hmul := congrArg (fun z : ℝ => z * (k : ℝ)) hs
  nlinarith only [hk, hmul]
theorem tight_line_unique_of_no_adjacent (x : Coefficients) (hx : x ∈ feasible)
    (hp : 0 < x 2) (l : ℕ)
    (hno : ∀ k, ¬(countTest k l x = 1 ∧ countTest (k + 1) l x = 1)) :
    ∀ k n, countTest k l x = 1 → countTest n l x = 1 → k = n := by
  intro k n hk hn
  rcases lt_trichotomy k n with h | h | h
  · have hadj := tight_line_adjacent x hx hp l k n h hk hn
    exact False.elim (hno k ⟨hk, hadj ▸ hn⟩)
  · exact h
  · have hadj := tight_line_adjacent x hx hp l n k h hn hk
    exact False.elim (hno n ⟨hn, hadj ▸ hk⟩)
theorem penalty_bound_of_tight (C s p : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hprev : TightCounts.value C s p (k - 1) ≤ 1)
    (htight : TightCounts.value C s p k = 1) :
    p * k * ((k : ℝ) - 1) ≤ 2 * (1 - C) := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  unfold TightCounts.value at hprev htight
  rw [hcast] at hprev
  have hp := mul_le_mul_of_nonneg_right hprev (Nat.cast_nonneg k)
  have ht := congrArg (fun z : ℝ => z * ((k : ℝ) - 1)) htight
  nlinarith only [hp, ht]
theorem exists_line_tight_cover (x : Coefficients) (hx : x ∈ feasible) (hp : 0 < x 2)
    (l : ℕ) : ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ k, countTest k l x = 1 → k ∈ s := by
  by_cases ht : ∃ k, countTest k l x = 1
  · let k := Nat.find ht
    have hk : countTest k l x = 1 := Nat.find_spec ht
    refine ⟨{k, k + 1}, Finset.card_le_two, ?_⟩
    intro n hn
    have hkn : k ≤ n := Nat.find_min' ht hn
    by_cases heq : k = n
    · simp [← heq]
    · have hadj := tight_line_adjacent x hx hp l k n (lt_of_le_of_ne hkn heq) hk hn
      simp [hadj]
  · refine ⟨∅, by simp, ?_⟩
    intro k hk
    exact False.elim (ht ⟨k, hk⟩)
theorem exists_single_line_tight_cover (x : Coefficients) (hx : x ∈ feasible)
    (hp : 0 < x 2) (l : ℕ)
    (hno : ∀ k, ¬(countTest k l x = 1 ∧ countTest (k + 1) l x = 1)) :
    ∃ s : Finset ℕ, s.card ≤ 1 ∧ ∀ k, countTest k l x = 1 → k ∈ s := by
  by_cases ht : ∃ k, countTest k l x = 1
  · obtain ⟨k, hk⟩ := ht
    refine ⟨{k}, by simp, ?_⟩
    intro n hn
    have heq := tight_line_unique_of_no_adjacent x hx hp l hno n k hn hk
    simp [heq]
  · refine ⟨∅, by simp, ?_⟩
    intro k hk
    exact False.elim (ht ⟨k, hk⟩)
theorem not_vertex_of_tight_cover (x : Coefficients) (hpos : ∀ i, 0 < x i)
    (s : Finset (ℕ × ℕ)) (hcard : s.card ≤ 4)
    (hsupport : ∀ k l, countTest k l x = 1 → (k, l) ∈ s) :
    x ∉ feasible.extremePoints ℝ := by
  intro hvertex
  obtain ⟨N, hN⟩ := five_active_tests x hvertex hpos
  let T := {i : Fin N × Fin N // countTest i.1.val i.2.val x = 1}
  let f : T → {p : ℕ × ℕ // p ∈ s} := fun i =>
    ⟨(i.val.1.val, i.val.2.val), hsupport _ _ i.property⟩
  have hinj : Function.Injective f := by
    intro i j heq
    have hp := congrArg Subtype.val heq
    apply Subtype.ext
    exact Prod.ext (Fin.ext (congrArg Prod.fst hp)) (Fin.ext (congrArg Prod.snd hp))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Nat.card_eq_fintype_card] at hN
  change 5 ≤ Fintype.card T at hN
  have hc' : Fintype.card T ≤ s.card := by simpa only [Fintype.card_coe] using hc
  omega
theorem tight_line_iff_of_adjacent (x : Coefficients) (hp : 0 < x 2) (l j : ℕ)
    (hj : countTest j l x = 1) (hj1 : countTest (j + 1) l x = 1) (n : ℕ) :
    countTest n l x = 1 ↔ n = j ∨ n = j + 1 := by
  let C := x 1 * l - x 3 * l * ((l : ℝ) - 1) / 2
  let s := x 0 - x 4 * l
  have hs := TightCounts.slope_of_adjacent_tight C s (x 2) j
    (by rwa [← countTest_eq_line]) (by rwa [← countTest_eq_line])
  have hv : TightCounts.value C s (x 2) j = 1 := by rwa [← countTest_eq_line]
  rw [countTest_eq_line]
  change (TightCounts.value C s (x 2) n = 1 ↔ n = j ∨ n = j + 1)
  conv_lhs => rhs; rw [← hv]
  exact TightCounts.integer_slope_maximum_iff C s (x 2) hp j n hs
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomContactThree
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem contact_three_r_strict (x : Coefficients) (hx : x ∈ feasible) (ell : ℝ)
    (hg : OwnCountGuards x ell) (hv : x 1 = 1 / 3 + x 3) : x 0 < 3 * x 4 := by
  have h13 := hx.2.2.1 1 3
  have h11 := hx.2.2.1 1 1
  norm_num [countTest_apply] at h13 h11
  have hle : x 0 ≤ 3 * x 4 := by linarith
  by_contra hn
  have heq : x 0 = 3 * x 4 := le_antisymm hle (le_of_not_gt hn)
  nlinarith [hg.r_floor, hg.ell_lt_v]
theorem contact_three_high_rows_slack (x : Coefficients) (hx : x ∈ feasible) (ell : ℝ)
    (hg : OwnCountGuards x ell) (hr : x 0 < 3 * x 4) (k l : ℕ)
    (hk : 0 < k) (hl : 3 ≤ l) : countTest k l x < 1 := by
  have haxis := hx.2.2.1 0 l
  have hln : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hkn : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlr := mul_nonneg (hg.positive 4).le (sub_nonneg.mpr hln)
  have hneg : x 0 - x 4 * l < 0 := by nlinarith only [hr, hlr]
  have hstrict := mul_neg_of_pos_of_neg hkn hneg
  have hbin : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    simpa using TightCounts.gap_nonneg 0 k
  have hpen := mul_nonneg (hg.positive 2).le hbin
  rw [countTest_apply] at haxis ⊢
  norm_num only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add] at haxis
  nlinarith only [haxis, hstrict, hpen]
theorem contact_three_axis_unique (x : Coefficients) (hx : x ∈ feasible)
    (hqlo : 1 / 6 < x 3) (hqhi : x 3 < 1 / 3) (hv : x 1 = 1 / 3 + x 3)
    (hcontact : countTest 0 3 x = 1) (l : ℕ) (hl : countTest 0 l x = 1) : l = 3 := by
  have hp : 0 < x 3 := by linarith
  have hline (n : ℕ) : countTest 0 n x = TightCounts.value 0 (x 1) (x 3) n := by
    rw [countTest_apply]
    unfold TightCounts.value
    ring
  have hfeas (n : ℕ) : TightCounts.value 0 (x 1) (x 3) n ≤ 1 := by
    rw [← hline]
    exact hx.2.2.1 0 n
  rcases lt_trichotomy l 3 with h | h | h
  · have hadj := TightCounts.tight_counts_adjacent 0 (x 1) (x 3) hp hfeas l 3 h
      (by rwa [← hline]) (by rwa [← hline])
    have hl2 : l = 2 := by omega
    norm_num [hl2, countTest_apply] at hl
    linarith
  · exact h
  · have hadj := TightCounts.tight_counts_adjacent 0 (x 1) (x 3) hp hfeas 3 l h
      (by rwa [← hline]) (by rwa [← hline])
    norm_num [hadj, countTest_apply] at hl
    linarith
theorem contact_three_no_double_axis (x : Coefficients) (ell : ℝ)
    (hg : OwnCountGuards x ell) (hv : x 1 = 1 / 3 + x 3) (hqhi : x 3 < 1 / 3) :
    ∀ k, ¬(countTest k 0 x = 1 ∧ countTest (k + 1) 0 x = 1) := by
  intro k hk
  have hvhi : x 1 < 2 / 3 := by linarith
  have hhhi : x 0 < 2 / 3 := hg.h_lt_ell.trans (hg.ell_lt_v.trans hvhi)
  have hp16 : 1 / 6 < x 2 := by linarith [hg.p_floor, hg.ell_lt_v]
  obtain ⟨hk1, hs, hp⟩ := adjacent_line_relations x 0 k (by norm_num) hk.1 hk.2
  norm_num at hs hp
  by_cases hk3 : 3 ≤ k
  · have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hprod : (12 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (hg.positive 2).le
    nlinarith only [hp16, hmul, hp]
  · have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with h | h <;> subst k <;> norm_num at hs hp <;> nlinarith
theorem contact_three_no_double_two (x : Coefficients) (ell : ℝ)
    (hg : OwnCountGuards x ell) (hv : x 1 = 1 / 3 + x 3) (hqhi : x 3 < 1 / 3) :
    ∀ k, ¬(countTest k 2 x = 1 ∧ countTest (k + 1) 2 x = 1) := by
  intro k hk
  have hC : x 1 * (2 : ℝ) - x 3 * 2 * (2 - 1) / 2 < 1 := by linarith
  obtain ⟨hk1, _, hp⟩ := adjacent_line_relations x 2 k hC hk.1 hk.2
  norm_num at hp
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hprod : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hprod (hg.positive 2).le
  nlinarith [hg.p_floor, hg.ell_lt_v, hg.positive 3]
theorem contact_three_no_double_one (x : Coefficients) (hx : x ∈ feasible) (ell : ℝ)
    (hg : OwnCountGuards x ell) (hv : x 1 = 1 / 3 + x 3) (hqhi : x 3 < 1 / 3) :
    ∀ k, ¬(countTest k 1 x = 1 ∧ countTest (k + 1) 1 x = 1) := by
  intro k hk
  have hvhi : x 1 < 2 / 3 := by linarith
  have hhhi : x 0 < 2 / 3 := hg.h_lt_ell.trans (hg.ell_lt_v.trans hvhi)
  have hC : x 1 * (1 : ℝ) - x 3 * 1 * (1 - 1) / 2 < 1 := by linarith
  obtain ⟨hk1, hs, hp⟩ := adjacent_line_relations x 1 k
    (by simpa only [Nat.cast_one] using hC) hk.1 hk.2
  norm_num at hs hp
  have hkEq : k = 1 := by
    by_contra h
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hprod : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (hg.positive 2).le
    nlinarith [hg.p_floor, hg.ell_lt_v]
  subst k
  norm_num at hs hp
  have h12 := hx.2.2.1 1 2
  norm_num [countTest_apply] at h12
  nlinarith
def contactThreeRowClass (k l : ℕ) : Fin 4 :=
  ⟨if k = 0 then 0 else if l = 0 then 1 else if l = 1 then 2 else 3, by split_ifs <;> omega⟩
theorem contact_three_tight_row_class_injective (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hg : OwnCountGuards x ell) (hqlo : 1 / 6 < x 3)
    (hqhi : x 3 < 1 / 3) (hv : x 1 = 1 / 3 + x 3) (hcontact : countTest 0 3 x = 1)
    (k l a b : ℕ) (hkl : countTest k l x = 1) (hab : countTest a b x = 1)
    (hclass : contactThreeRowClass k l = contactThreeRowClass a b) : k = a ∧ l = b := by
  have hr := contact_three_r_strict x hx ell hg hv
  have hsmall (i j : ℕ) (hi : i ≠ 0) (hij : countTest i j x = 1) : j ≤ 2 := by
    by_contra h
    have hs := contact_three_high_rows_slack x hx ell hg hr i j
      (Nat.pos_of_ne_zero hi) (by omega)
    linarith only [hs, hij]
  have huniq (j : ℕ) (hj : j ≤ 2) :
      ∀ i n, countTest i j x = 1 → countTest n j x = 1 → i = n := by
    apply tight_line_unique_of_no_adjacent x hx (hg.positive 2) j
    interval_cases j
    · exact contact_three_no_double_axis x ell hg hv hqhi
    · exact contact_three_no_double_one x hx ell hg hv hqhi
    · exact contact_three_no_double_two x ell hg hv hqhi
  have hc := congrArg Fin.val hclass
  change (if k = 0 then 0 else if l = 0 then 1 else if l = 1 then 2 else 3) =
    (if a = 0 then 0 else if b = 0 then 1 else if b = 1 then 2 else 3) at hc
  by_cases hk : k = 0
  · have ha : a = 0 := by
      by_contra ha
      by_cases hb0 : b = 0
      · simp [hk, ha, hb0] at hc
      · by_cases hb1 : b = 1 <;> simp [hk, ha, hb0, hb1] at hc
    subst k
    subst a
    exact ⟨rfl, (contact_three_axis_unique x hx hqlo hqhi hv hcontact l hkl).trans
      (contact_three_axis_unique x hx hqlo hqhi hv hcontact b hab).symm⟩
  · have ha : a ≠ 0 := by
      intro ha
      by_cases hl0 : l = 0
      · simp [hk, ha, hl0] at hc
      · by_cases hl1 : l = 1 <;> simp [hk, ha, hl0, hl1] at hc
    have hl := hsmall k l hk hkl
    have hb := hsmall a b ha hab
    interval_cases l <;> interval_cases b <;> norm_num [hk, ha] at hc
    all_goals exact ⟨huniq _ (by omega) k a hkl hab, rfl⟩
theorem not_vertex_of_scalar_contact_three (x : Coefficients)
    (hx : x ∈ feasible) (ell : ℝ) (hg : OwnCountGuards x ell)
    (hqlo : 1 / 6 < x 3) (hqhi : x 3 < 1 / 3)
    (hv : x 1 = 1 / 3 + x 3) (hcontact : countTest 0 3 x = 1) :
    x ∉ feasible.extremePoints ℝ := by
  intro hvertex
  obtain ⟨N, hN⟩ := five_active_tests x hvertex hg.positive
  let T := {i : Fin N × Fin N // countTest i.1.val i.2.val x = 1}
  let f : T → Fin 4 := fun i => contactThreeRowClass i.val.1.val i.val.2.val
  have hinj : Function.Injective f := by
    intro i j heq
    have hh := contact_three_tight_row_class_injective x hx ell hg hqlo hqhi hv hcontact
      i.val.1.val i.val.2.val j.val.1.val j.val.2.val i.property j.property heq
    apply Subtype.ext
    exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Nat.card_eq_fintype_card] at hN
  change 5 ≤ Fintype.card T at hN
  change Fintype.card T ≤ Fintype.card (Fin 4) at hcard
  norm_num only [Fintype.card_fin] at hcard
  omega
end Erdos1017.TwoAtomCountGate
end
end
-- TwoAtomContactTwoRows
section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace Erdos1017.TwoAtomCountGate
theorem contact_two_r_lower (x : Coefficients) (hx : x ∈ feasible)
    (hcontact : countTest 0 2 x = 1) : x 0 ≤ 2 * x 4 := by
  have h12 := hx.2.2.1 1 2
  norm_num [countTest_apply] at hcontact h12
  linarith
theorem contact_two_axis_support (x : Coefficients) (hx : x ∈ feasible)
    (hqlo : 1 / 3 ≤ x 3) (hqhi : x 3 < 1) (hv : x 1 = (1 + x 3) / 2)
    (hcontact : countTest 0 2 x = 1) (l : ℕ) (hl : countTest 0 l x = 1) :
    l = 2 ∨ (l = 3 ∧ x 3 = 1 / 3) := by
  have hp : 0 < x 3 := by linarith
  have hline (n : ℕ) : countTest 0 n x = TightCounts.value 0 (x 1) (x 3) n := by
    rw [countTest_apply]
    unfold TightCounts.value
    ring
  have hfeas (n : ℕ) : TightCounts.value 0 (x 1) (x 3) n ≤ 1 := by
    rw [← hline]
    exact hx.2.2.1 0 n
  rcases lt_trichotomy l 2 with h | h | h
  · have hadj := TightCounts.tight_counts_adjacent 0 (x 1) (x 3) hp hfeas l 2 h
      (by rwa [← hline]) (by rwa [← hline])
    have hl1 : l = 1 := by omega
    norm_num [hl1, countTest_apply] at hl
    linarith
  · exact Or.inl h
  · have hadj := TightCounts.tight_counts_adjacent 0 (x 1) (x 3) hp hfeas 2 l h
      (by rwa [← hline]) (by rwa [← hline])
    right
    refine ⟨hadj, ?_⟩
    norm_num [hadj, countTest_apply] at hl
    linarith
theorem contact_two_mixed_two_tight (x : Coefficients) (hx : x ∈ feasible)
    (hp : 0 < x 2) (hcontact : countTest 0 2 x = 1) (k : ℕ) (hk : 0 < k)
    (htight : countTest k 2 x = 1) : k = 1 ∧ x 0 = 2 * x 4 := by
  have hr := contact_two_r_lower x hx hcontact
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiff := mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg k)
  have hk1 : k = 1 := by
    by_contra h
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hbin : 0 < (k : ℝ) * ((k : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    have hpen := mul_pos hp hbin
    norm_num [countTest_apply] at htight hcontact
    nlinarith only [hpen, hdiff, htight, hcontact]
  refine ⟨hk1, ?_⟩
  norm_num [hk1, countTest_apply] at htight hcontact
  linarith
theorem contact_two_high_rows_slack (x : Coefficients) (hx : x ∈ feasible) (ell : ℝ)
    (hg : OwnCountGuards x ell) (hcontact : countTest 0 2 x = 1) (k l : ℕ)
    (hk : 0 < k) (hl : 3 ≤ l) : countTest k l x < 1 := by
  have hr := contact_two_r_lower x hx hcontact
  have hr3 : x 0 < 3 * x 4 := by nlinarith [hg.h_pos]
  exact contact_three_high_rows_slack x hx ell hg hr3 k l hk hl
theorem contact_two_third_strict_mixed_slack (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hg : OwnCountGuards x ell)
    (hv : x 1 = 2 / 3) (hr : x 0 < 2 * x 4)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) : countTest k l x < 1 := by
  have hkn : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp := hg.positive 2
  by_cases hl1 : l = 1
  · subst l
    have hbase : (k : ℝ) * x 0 / 2 - x 2 * k * ((k : ℝ) - 1) / 2 ≤ 1 / 3 := by
      by_cases hk1 : k = 1
      · norm_num [hk1]
        linarith [hg.h_lt_ell, hg.ell_lt_v]
      · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have hc := hx.2.2.1 (2 * k - 1) 0
        have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        norm_num [countTest_apply, hcast] at hc
        by_cases hs : 0 ≤ x 0 - x 2 * ((k : ℝ) - 1)
        · have hscale := mul_nonneg hs (show 0 ≤ (k : ℝ) / 2 - 1 by linarith)
          nlinarith only [hc, hscale]
        · have hneg := mul_nonpos_of_nonneg_of_nonpos hkn.le (le_of_not_ge hs)
          nlinarith only [hneg]
    have hstrict := mul_pos hkn (sub_pos.mpr hr)
    norm_num [countTest_apply, hv] at ⊢
    nlinarith only [hbase, hstrict]
  · have hln : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
    have hlr := mul_nonneg (hg.positive 4).le (sub_nonneg.mpr hln)
    have hneg : x 0 - x 4 * l < 0 := by nlinarith only [hr, hlr]
    have hstrict := mul_neg_of_pos_of_neg hkn hneg
    have hbin : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      simpa using TightCounts.gap_nonneg 0 k
    have hpen := mul_nonneg hp.le hbin
    have haxis := hx.2.2.1 0 l
    rw [countTest_apply] at haxis ⊢
    norm_num only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add] at haxis
    nlinarith only [haxis, hstrict, hpen]
theorem not_vertex_contact_two_third_strict (x : Coefficients) (hx : x ∈ feasible)
    (ell : ℝ) (hg : OwnCountGuards x ell)
    (hv : x 1 = 2 / 3) (hr : x 0 < 2 * x 4) : x ∉ feasible.extremePoints ℝ := by
  intro hvertex
  let v : Coefficients := ![0, 0, 0, 0, 1]
  have heq := active_direction_eq_zero x hvertex hg.positive v (by
    intro k l ht
    have haxis : k = 0 ∨ l = 0 := by
      by_contra h
      push Not at h
      have hs := contact_two_third_strict_mixed_slack x hx ell hg hv hr k l
        (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
      linarith only [hs, ht]
    rcases haxis with h | h <;> subst_vars <;> norm_num [v, countTest_apply])
  have h := congrFun heq 4
  norm_num [v] at h
end Erdos1017.TwoAtomCountGate
end
end
