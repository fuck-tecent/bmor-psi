import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart017
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart024
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart026
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart027
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart028

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherRestrictedSecondMoment.Drift -/
section HarperUnit123
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

theorem IsRademacherRMF.tiltedMeasure₂_apply (hf : IsRademacherRMF f μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {A : Set Ω} (hA : MeasurableSet A) :
    tiltedMeasure₂ f y s₁ s₂ μ A
      = ENNReal.ofReal ((∫ ω in A, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ)
          / ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ) := by
  have hZ : (∫ ω, Real.exp (tiltExponent₂ f y s₁ s₂ ω) ∂μ)
      = ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2 * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂)
  rw [tiltedMeasure₂, tilted_apply_eq_ofReal_integral' _ hA, hZ, ← integral_div]
  refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂)] with ω hω
  rw [hω]

theorem IsRademacherRMF.integral_normSq_mul_normSq_pos (hf : IsRademacherRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    0 < ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2 * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ := by
  haveI := hf.isProbabilityMeasure_tiltedMeasure₂ y hs₁ hs₂
  have h := hf.integral_tiltedMeasure₂_real y hs₁ hs₂ (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  have hnn : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
      * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ := integral_nonneg fun ω => by positivity
  rcases hnn.lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0, div_zero] at h
    exact absurd h one_ne_zero

theorem IsRademacherRMF.setIntegral_normSq_mul_normSq_eq (hf : IsRademacherRMF f μ) (y : ℕ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω in A, ‖randomEulerProduct f y s₁ ω‖ ^ 2 * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ)
      = (tiltedMeasure₂ f y s₁ s₂ μ A).toReal
          * ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ := by
  have hZ0 := hf.integral_normSq_mul_normSq_pos y hs₁ hs₂
  have hA0 : (0 : ℝ) ≤ ∫ ω in A, ‖randomEulerProduct f y s₁ ω‖ ^ 2
      * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ :=
    setIntegral_nonneg hA fun _ _ => by positivity
  rw [hf.tiltedMeasure₂_apply y hs₁ hs₂ hA, ENNReal.toReal_ofReal (div_nonneg hA0 hZ0.le)]
  field_simp

theorem IsRademacherRMF.integral_indicator_mul_indicator_normSq_eq (hf : IsRademacherRMF f μ)
    (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ ω, Set.indicator A (fun ω => ‖randomEulerProduct f y s₁ ω‖ ^ 2) ω
        * Set.indicator B (fun ω => ‖randomEulerProduct f y s₂ ω‖ ^ 2) ω ∂μ)
      = (tiltedMeasure₂ f y s₁ s₂ μ (A ∩ B)).toReal
          * ∫ ω, ‖randomEulerProduct f y s₁ ω‖ ^ 2
              * ‖randomEulerProduct f y s₂ ω‖ ^ 2 ∂μ := by
  have hprod : ∀ ω : Ω, Set.indicator A (fun ω => ‖randomEulerProduct f y s₁ ω‖ ^ 2) ω
      * Set.indicator B (fun ω => ‖randomEulerProduct f y s₂ ω‖ ^ 2) ω
      = Set.indicator (A ∩ B) (fun ω => ‖randomEulerProduct f y s₁ ω‖ ^ 2
          * ‖randomEulerProduct f y s₂ ω‖ ^ 2) ω :=
    fun ω => (Set.inter_indicator_mul _ _ ω).symm
  simp_rw [hprod]
  rw [integral_indicator (hA.inter hB), hf.setIntegral_normSq_mul_normSq_eq y hs₁ hs₂
    (hA.inter hB)]

lemma ae_forall_norm_randomEulerProduct_shiftLine_sqfree_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    ∀ᵐ ω ∂ν, ∀ t : ℝ,
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ t) ω‖
        ≤ eulerBound y := by
  filter_upwards [ae_forall_norm_le_one hY norm_le_one_rademacherLaw y] with ω hω t
  exact norm_randomEulerProduct_sqfree_le hω (by rw [re_shiftLine]; linarith)

lemma ae_forall_norm_indicator_normSq_shiftLine_sqfree_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') :
    ∀ᵐ ω ∂ν, ∀ t : ℝ, ‖Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω‖ ≤ eulerBound y ^ 2 := by
  filter_upwards [ae_forall_norm_randomEulerProduct_shiftLine_sqfree_le hY y hσ] with ω hω t
  by_cases hmem : ω ∈ L t
  · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    exact sq_nonneg _

theorem integral_mul_setIntegral_indicator_normSq_sqfree_eq {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTfin : volume T ≠ ⊤)
    (ψ : Ω' → ℝ) (hψm : AEStronglyMeasurable ψ ν) {c : ℝ} (hψb : ∀ᵐ ω ∂ν, ‖ψ ω‖ ≤ c) :
    (∫ ω, ψ ω * (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ∂ν)
      = ∫ t in T, ∫ ω, ψ ω * Set.indicator (L t)
          (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ t) ω‖ ^ 2) ω ∂ν := by
  have hσ0 : (0 : ℝ) < 1 / 2 + σ := by linarith
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hTfin⟩
  have hbase := integrable_uncurry_indicator_normSq_rademacher hY y hσ0 L hLmeas hSmeas hTfin
  have hψprod : AEStronglyMeasurable (fun q : Ω' × ℝ => ψ q.1) (ν.prod (volume.restrict T)) :=
    hψm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hψbprod : ∀ᵐ q ∂(ν.prod (volume.restrict T)), ‖ψ q.1‖ ≤ c :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hψb
  have hInt : Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) => ψ ω * Set.indicator (L t)
      (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
        (shiftLine σ t) ω‖ ^ 2) ω) (ν.prod (volume.restrict T)) :=
    hbase.bdd_mul hψprod hψbprod
  rw [← integral_integral_swap hInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (integral_const_mul _ _).symm)

theorem integral_sq_setIntegral_indicator_normSq_sqfree_eq {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTfin : volume T ≠ ⊤) :
    (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν)
      = ∫ t in T, ∫ u in T,
          (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => Y p ω) y
              (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
            * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ t) ω‖ ^ 2
                * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν := by
  have hσ0 : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hsre : ∀ t : ℝ, 0 < (shiftLine σ t).re := fun t => by rw [re_shiftLine]; exact hσ0
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hTfin⟩
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hbase := integrable_uncurry_indicator_normSq_rademacher hY y hσ0 L hLmeas hSmeas hTfin
  have hbnd := ae_forall_norm_indicator_normSq_shiftLine_sqfree_le hY y hσ L
  
  have hXm : AEStronglyMeasurable (fun ω => ∫ t in T, Set.indicator (L t) (g t) ω) ν :=
    hbase.integral_prod_left.aestronglyMeasurable
  have hXb : ∀ᵐ ω ∂ν, ‖∫ t in T, Set.indicator (L t) (g t) ω‖
      ≤ eulerBound y ^ 2 * volume.real T := by
    filter_upwards [hbnd] with ω hω
    exact norm_setIntegral_le_of_norm_le_const (lt_of_le_of_ne le_top hTfin)
      fun t _ => hω t
  
  have hexp : (∫ ω, (∫ t in T, Set.indicator (L t) (g t) ω) ^ 2 ∂ν)
      = ∫ ω, (∫ t in T, Set.indicator (L t) (g t) ω)
          * (∫ t in T, Set.indicator (L t) (g t) ω) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => sq _)
  rw [hexp, integral_mul_setIntegral_indicator_normSq_sqfree_eq hY y hσ L hLmeas hSmeas hTfin
    _ hXm hXb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  
  have hφm : AEStronglyMeasurable (fun ω => Set.indicator (L t) (g t) ω) ν :=
    ((hf'.integrable_norm_randomEulerProduct_sq y (shiftLine σ t)).indicator
      (hLmeas t)).aestronglyMeasurable
  have hφb : ∀ᵐ ω ∂ν, ‖Set.indicator (L t) (g t) ω‖ ≤ eulerBound y ^ 2 := by
    filter_upwards [hbnd] with ω hω
    exact hω t
  calc (∫ ω, (∫ u in T, Set.indicator (L u) (g u) ω) * Set.indicator (L t) (g t) ω ∂ν)
      = ∫ ω, Set.indicator (L t) (g t) ω * (∫ u in T, Set.indicator (L u) (g u) ω) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    _ = ∫ u in T, ∫ ω, Set.indicator (L t) (g t) ω * Set.indicator (L u) (g u) ω ∂ν :=
        integral_mul_setIntegral_indicator_normSq_sqfree_eq hY y hσ L hLmeas hSmeas hTfin
          _ hφm hφb
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun u =>
        hf'.integral_indicator_mul_indicator_normSq_eq y (hsre t) (hsre u) (hLmeas t) (hLmeas u))

@[simp]
lemma norm_randomEulerProductIco_sqfree_self_eq_one {Ω : Type*} {Y : ℕ → Ω → ℂ} {y : ℕ} {s : ℂ}
    {ω : Ω} :
    ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => Y p ω) y y s ω‖ = 1 := by
  rw [randomEulerProductIco_sqfree_eq, primesIco_self, Finset.prod_empty, norm_one]

lemma log_norm_randomEulerProductIco_sqfree_eq_walk {Ω : Type*} {Y : ℕ → Ω → ℂ} (θ : ℝ) (j : ℕ)
    {s : ℂ} (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1), ‖Y p ω‖ ≤ 1) :
    Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => Y p ω)
        (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1) s ω‖
      = walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y ((p : Nat.Primes) : ℕ) ω)) j ω := by
  rw [log_norm_randomEulerProductIco_sqfree_eq hs hω, walk_apply]
  exact sum_primesIco_eq_sum_blocks θ j fun p => localLogAdd ((p : ℂ) ^ (-s)) (Y p ω)

theorem norm_randomEulerProductIco_sqfree_le_of_mem_barrierEvent {Ω : Type*} {Y : ℕ → Ω → ℂ}
    (θ : ℝ) {n j : ℕ} {u v : ℕ → ℝ} {s : ℂ} (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1), ‖Y p ω‖ ≤ 1)
    (hmem : ω ∈ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y ((p : Nat.Primes) : ℕ) ω)) n u v)
    (h1 : 1 ≤ j) (hjn : j ≤ n) :
    ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => Y p ω)
        (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1) s ω‖ ≤ Real.exp (v j) := by
  have hpos := norm_randomEulerProductIco_sqfree_pos hs hω
  have hlog := log_norm_randomEulerProductIco_sqfree_eq_walk θ j hs hω
  have hle := (hmem j h1 hjn).2
  calc ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => Y p ω)
          (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1) s ω‖
      = Real.exp (Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => Y p ω)
          (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1) s ω‖) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (v j) := Real.exp_le_exp.2 (by rw [hlog]; exact hle)

theorem normSq_randomEulerProductIco_sqfree_le_of_mem_barrierEvent {Ω : Type*} {Y : ℕ → Ω → ℂ}
    (θ : ℝ) {n j : ℕ} {u v : ℕ → ℝ} {s : ℂ} (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1), ‖Y p ω‖ ≤ 1)
    (hmem : ω ∈ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y ((p : Nat.Primes) : ℕ) ω)) n u v)
    (h1 : 1 ≤ j) (hjn : j ≤ n) :
    ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => Y p ω)
        (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1) s ω‖ ^ 2 ≤ Real.exp (v j) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (norm_randomEulerProductIco_sqfree_le_of_mem_barrierEvent θ hs hω hmem h1 hjn) 2

theorem integral_normSq_split_factor_sqfree {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ)
    {y₀ c y : ℕ} (h₀ : y₀ ≤ c) (h₁ : c ≤ y) (s₁ s₂ : ℂ) :
    (∫ ω, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ c s₁ ω‖ ^ 2
        * (‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) c y s₁ ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) c y s₂ ω‖ ^ 2)
        ∂μ)
      = (∫ ω, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ c s₁ ω‖ ^ 2
            ∂μ)
        * ∫ ω, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) c y s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) c y s₂ ω‖ ^ 2
            ∂μ := by
  classical
  set g : ℕ → ℂ → ℝ := fun p z =>
    ‖1 + z * (p : ℂ) ^ (-s₁)‖ ^ 2 * (if p < c then 1 else ‖1 + z * (p : ℂ) ^ (-s₂)‖ ^ 2)
    with hgdef
  have hae : ∀ ω : Ω,
      ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ c s₁ ω‖ ^ 2
          * (‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) c y s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) c y s₂ ω‖ ^ 2)
        = ∏ p ∈ primesIco y₀ y, g p (X p ω) := by
    intro ω
    rw [← primesIco_union h₀ h₁, Finset.prod_union (disjoint_primesIco y₀ c y),
      randomEulerProductIco_sqfree_eq, randomEulerProductIco_sqfree_eq,
      randomEulerProductIco_sqfree_eq, norm_prod, norm_prod, norm_prod,
      ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => ?_)
      (Finset.prod_congr rfl fun p hp => ?_)
    · rw [hgdef]
      simp only [if_pos (mem_primesIco.1 hp).2.2, mul_one]
    · rw [hgdef]
      simp only [if_neg (not_lt.2 (mem_primesIco.1 hp).2.1)]
  have hmeas : ∀ p ∈ primesIco y₀ y, AEStronglyMeasurable (g p) ν := by
    intro p _
    rw [hgdef]
    by_cases hc : p < c <;> simp only [hc, if_true, if_false] <;> fun_prop
  rw [integral_congr_ae (Filter.Eventually.of_forall hae),
    hX.integral_prod (fun _ hp => prime_of_mem_primesIco hp) g hmeas,
    ← primesIco_union h₀ h₁, Finset.prod_union (disjoint_primesIco y₀ c y),
    integral_norm_randomEulerProductIco_sq_sqfree hX y₀ c s₁,
    integral_norm_randomEulerProductIco_sq_mul_sq_sqfree hX c y s₁ s₂]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · rw [hgdef]
    simp only [if_pos (mem_primesIco.1 hp).2.2, mul_one]
  · rw [hgdef]
    simp only [if_neg (not_lt.2 (mem_primesIco.1 hp).2.1)]

theorem IsRademacherRMF.integral_norm_randomEulerProductIco_sq' {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ)
    (s : ℂ) :
    (∫ ω, ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ primesIco y₀ y₁, (1 + (p : ℝ) ^ (-2 * s.re)) := by
  rw [hf.integral_norm_randomEulerProductIco_sq y₀ y₁ s]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : 0 < p := (prime_of_mem_primesIco hp).pos
  rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]
  ring_nf

lemma one_add_rpow_le_one_sub_rpow_inv {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 ≤ σ) :
    (1 : ℝ) + (p : ℝ) ^ (-1 - 2 * σ) ≤ (1 - (p : ℝ) ^ (-1 - 2 * σ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hu0 : (0 : ℝ) < (p : ℝ) ^ (-1 - 2 * σ) := Real.rpow_pos_of_pos (by linarith) _
  have hle : (p : ℝ) ^ (-1 - 2 * σ) ≤ ((p : ℝ))⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : (-1 - 2 * σ) ≤ (-1 : ℝ))
    rwa [Real.rpow_neg_one] at h
  have hhalf : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hu : (p : ℝ) ^ (-1 - 2 * σ) ≤ 1 / 2 := le_trans hle hhalf
  rw [inv_eq_one_div,
    le_div_iff₀ (by linarith : (0 : ℝ) < 1 - (p : ℝ) ^ (-1 - 2 * σ))]
  nlinarith [sq_nonneg ((p : ℝ) ^ (-1 - 2 * σ))]

lemma prod_one_add_rpow_le {y₀ c : ℕ} (hy : y₀ ≤ c) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∏ p ∈ primesIco y₀ c, (1 + (p : ℝ) ^ (-1 - 2 * σ)))
      ≤ ∏ p ∈ Nat.primesBelow c, (1 - ((p : ℝ))⁻¹)⁻¹ := by
  refine le_trans (Finset.prod_le_prod₀ (fun p _ => by positivity)
    fun p hp => one_add_rpow_le_one_sub_rpow_inv (prime_of_mem_primesIco hp) hσ) ?_
  exact prod_one_sub_rpow_inv_le hy hσ

theorem exists_integral_norm_randomEulerProductIco_sq_le_rademacher :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (y₀ : ℕ) (z : ℝ) (s : ℂ) (σ : ℝ), 2 ≤ z → y₀ ≤ ⌊z⌋₊ + 1 → 0 ≤ σ → s.re = 1 / 2 + σ →
        (∫ ω, ‖randomEulerProductIco f y₀ (⌊z⌋₊ + 1) s ω‖ ^ 2 ∂μ) ≤ C * Real.log z := by
  obtain ⟨C₀, hC₀, hmert⟩ := exists_abs_log_prod_primesBelow_sub_log_log_le
  refine ⟨Real.exp C₀, Real.exp_pos _, fun f μ hf y₀ z s σ hz hy hσ hre => ?_⟩
  have hz0 : (0 : ℝ) < z := by linarith
  have hN2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hNz : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := Nat.floor_le hz0.le
  have hN2R : (2 : ℝ) ≤ ((⌊z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN2
  rw [hf.integral_norm_randomEulerProductIco_sq' y₀ (⌊z⌋₊ + 1) s]
  have hexp : (-2 : ℝ) * s.re = -1 - 2 * σ := by rw [hre]; ring
  simp only [hexp]
  refine le_trans (prod_one_add_rpow_le hy hσ) ?_
  have hpos : (0 : ℝ) < ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹ :=
    Finset.prod_pos fun p hp => lt_of_lt_of_le zero_lt_one
      (one_le_one_sub_inv_inv (Nat.prime_of_mem_primesBelow hp))
  have hlog := (abs_le.1 (hmert ⌊z⌋₊ hN2)).2
  have hlogN : (0 : ℝ) < Real.log ((⌊z⌋₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  calc ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹
      = Real.exp (Real.log (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (Real.log (Real.log ((⌊z⌋₊ : ℕ) : ℝ)) + C₀) := Real.exp_le_exp.2 (by linarith)
    _ = Real.log ((⌊z⌋₊ : ℕ) : ℝ) * Real.exp C₀ := by
        rw [Real.exp_add, Real.exp_log hlogN]
    _ ≤ Real.exp C₀ * Real.log z := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hNz) (Real.exp_pos _).le

theorem exists_abs_cos_primesIco_weight_le :
    ∃ B > 0, ∀ τ σ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ σ → ∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ ≤ N₂ →
      1 / τ ≤ Real.log (N₁ : ℝ) → 2 * σ * Real.log (N₂ : ℝ) ≤ 1 →
      |∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          Real.cos (τ * Real.log (p : ℝ)) * (p : ℝ) ^ (-1 - 2 * σ)| ≤ B := by
  obtain ⟨K, hK, h⟩ := exists_abs_cos_prime_sum_block_weight_le
  refine ⟨2 * K, by positivity, fun τ σ hτ hτ1 hσ N₁ N₂ hN₁ hN12 hlog hσN => ?_⟩
  have hN₁R : (2 : ℝ) ≤ ((N₁ : ℕ) : ℝ) := by exact_mod_cast hN₁
  have hN12R : ((N₁ : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hN12
  have hN₂R : (2 : ℝ) ≤ ((N₂ : ℕ) : ℝ) := le_trans hN₁R hN12R
  have hlogN₁ : (0 : ℝ) < Real.log ((N₁ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogN₂ : (0 : ℝ) < Real.log ((N₂ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have habs : |σ| = σ := abs_of_nonneg hσ
  have hσ2 : 0 ≤ σ * Real.log ((N₂ : ℕ) : ℝ) := mul_nonneg hσ hlogN₂.le
  have hσ1 : 0 ≤ σ * Real.log ((N₁ : ℕ) : ℝ) := mul_nonneg hσ hlogN₁.le
  have hb := h τ hτ hτ1 σ ((N₁ : ℕ) : ℝ) ((N₂ : ℕ) : ℝ) hN₁R hN12R (by rw [habs]; linarith)
  have hconv : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
        Real.cos (τ * Real.log (p : ℝ)) * (p : ℝ) ^ (-1 - 2 * σ))
      = ∑ p ∈ Finset.Ioc ⌊((N₁ : ℕ) : ℝ)⌋₊ ⌊((N₂ : ℕ) : ℝ)⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) ^ (1 + 2 * σ) := by
    rw [Nat.floor_natCast, Nat.floor_natCast, filter_prime_Ioc_eq_primesIco]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (prime_of_mem_primesIco hp).pos
    rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le]
    congr 2
    ring
  rw [hconv]
  refine le_trans hb ?_
  have hden : (1 : ℝ) ≤ τ * Real.log ((N₁ : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).1 hlog
  have hnum : K * (1 + 2 * |σ| * Real.log (((N₂ : ℕ) : ℝ) / ((N₁ : ℕ) : ℝ))) ≤ 2 * K := by
    rw [habs, Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have hX : 1 + 2 * σ * (Real.log ((N₂ : ℕ) : ℝ) - Real.log ((N₁ : ℕ) : ℝ)) ≤ 2 := by
      nlinarith
    calc K * (1 + 2 * σ * (Real.log ((N₂ : ℕ) : ℝ) - Real.log ((N₁ : ℕ) : ℝ)))
        ≤ K * 2 := mul_le_mul_of_nonneg_left hX hK.le
      _ = 2 * K := by ring
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < τ * Real.log ((N₁ : ℕ) : ℝ))]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * K)
    (by linarith : (0 : ℝ) ≤ τ * Real.log ((N₁ : ℕ) : ℝ) - 1)]

theorem exists_sum_two_add_four_cos_rpow_le :
    ∃ D > 0, ∀ (t σ : ℝ), 0 < |t| → |t| ≤ 1 → 0 ≤ σ → ∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ ≤ N₂ →
      1 / |t| ≤ Real.log (N₁ : ℝ) → 2 * σ * Real.log (N₂ : ℝ) ≤ 1 →
      (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 2 * (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + D := by
  obtain ⟨B, hB, hcos⟩ := exists_abs_cos_primesIco_weight_le
  obtain ⟨C, hC, hmert⟩ := exists_abs_sum_primesIco_inv_sub_le
  refine ⟨4 * B + 2 * C, by positivity, fun t σ ht ht1 hσ N₁ N₂ hN₁ hN12 hlog hσN => ?_⟩
  
  have habs : ∀ p : ℕ, Real.cos (t * Real.log (p : ℝ)) = Real.cos (|t| * Real.log (p : ℝ)) := by
    intro p
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_mul, Real.cos_neg]
  have hsplit : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
        (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ))
      = 2 * (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1), (p : ℝ) ^ (-1 - 2 * σ))
        + 4 * ∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
            Real.cos (|t| * Real.log (p : ℝ)) * (p : ℝ) ^ (-1 - 2 * σ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [habs p]; ring
  
  have hmain : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1), (p : ℝ) ^ (-1 - 2 * σ))
      ≤ ∑ p ∈ primesIco (N₁ + 1) (N₂ + 1), ((p : ℝ))⁻¹ := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (prime_of_mem_primesIco hp).two_le
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (p : ℝ))
      (by linarith : (-1 - 2 * σ) ≤ (-1 : ℝ))
    rwa [Real.rpow_neg_one] at h
  have hc := hcos |t| σ ht ht1 hσ N₁ N₂ hN₁ hN12 hlog hσN
  have hm := hmert N₁ N₂ hN₁ hN12
  rw [abs_le] at hc hm
  rw [hsplit]
  linarith [hm.1, hm.2, hc.1, hc.2, hmain]

theorem exists_sum_two_add_four_cos_rpow_split_le :
    ∃ D > 0, ∀ (t σ : ℝ), 0 < |t| → |t| ≤ 1 → 0 ≤ σ → ∀ N₁ M N₂ : ℕ,
      2 ≤ N₁ → N₁ ≤ M → M ≤ N₂ → 1 / |t| ≤ Real.log (N₁ : ℝ) →
      1 ≤ 2 * σ * Real.log (M : ℝ) →
      (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 2 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + D := by
  obtain ⟨D₀, hD₀, hlow⟩ := exists_sum_two_add_four_cos_rpow_le
  obtain ⟨C, hC, htail⟩ := exists_sum_prime_Ioc_rpow_tail_le
  refine ⟨D₀ + 6 * C, by positivity, fun t σ ht ht1 hσ N₁ M N₂ hN₁ hNM hMN₂ hlog hM => ?_⟩
  have hN₁R : (2 : ℝ) ≤ ((N₁ : ℕ) : ℝ) := by exact_mod_cast hN₁
  have hNMR : ((N₁ : ℕ) : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast hNM
  have hMN₂R : ((M : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hMN₂
  have hlogN₁ : (0 : ℝ) < Real.log ((N₁ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogNM : Real.log ((N₁ : ℕ) : ℝ) ≤ Real.log ((M : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hNMR
  have hloglog : 0 ≤ 2 * (Real.log (Real.log ((M : ℕ) : ℝ))
      - Real.log (Real.log ((N₁ : ℕ) : ℝ))) := by
    have := Real.log_le_log hlogN₁ hlogNM
    linarith
  
  have hsix : ∀ S : Finset ℕ,
      (∑ p ∈ S, (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 6 * ∑ p ∈ S, (p : ℝ) ^ (-1 - 2 * σ) := by
    intro S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hc := Real.cos_le_one (t * Real.log (p : ℝ))
    have hnn : (0 : ℝ) ≤ (p : ℝ) ^ (-1 - 2 * σ) := Real.rpow_nonneg (by positivity) _
    nlinarith
  rcases le_or_gt 1 (2 * σ * Real.log ((N₁ : ℕ) : ℝ)) with hcase | hcase
  · 
    refine le_trans (hsix _) ?_
    have hconv : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1), (p : ℝ) ^ (-1 - 2 * σ))
        = ∑ p ∈ Finset.Ioc ⌊((N₁ : ℕ) : ℝ)⌋₊ ⌊((N₂ : ℕ) : ℝ)⌋₊ with Nat.Prime p,
            (p : ℝ) ^ (-1 - 2 * σ) := by
      rw [Nat.floor_natCast, Nat.floor_natCast, filter_prime_Ioc_eq_primesIco]
    rw [hconv]
    have hb := htail (2 * σ) ((N₁ : ℕ) : ℝ) ((N₂ : ℕ) : ℝ) (by linarith) hN₁R
      (le_trans hNMR hMN₂R) hcase
    linarith
  · have hσ0 : 0 < σ := by
      rcases hσ.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h] at hM
        simp only [mul_zero, zero_mul] at hM
        linarith
    have h2σ : (0 : ℝ) < 2 * σ := by linarith
    
    have hA : Real.log ((N₁ : ℕ) : ℝ) < 1 / (2 * σ) := by
      rw [lt_div_iff₀ h2σ]
      linarith
    have hB : 1 / (2 * σ) ≤ Real.log ((M : ℕ) : ℝ) := by
      rw [div_le_iff₀ h2σ]
      linarith
    have hN₁y : ((N₁ : ℕ) : ℝ) < Real.exp (1 / (2 * σ)) := by
      rw [← Real.exp_log (show (0 : ℝ) < ((N₁ : ℕ) : ℝ) by linarith)]
      exact Real.exp_lt_exp.2 hA
    have hMy : Real.exp (1 / (2 * σ)) ≤ ((M : ℕ) : ℝ) := by
      rw [← Real.exp_log (show (0 : ℝ) < ((M : ℕ) : ℝ) by linarith)]
      exact Real.exp_le_exp.2 hB
    have hy2 : (2 : ℝ) ≤ Real.exp (1 / (2 * σ)) := by linarith
    have hytilt : 1 ≤ 2 * σ * Real.log (Real.exp (1 / (2 * σ))) := by
      rw [Real.log_exp, mul_one_div, div_self (ne_of_gt h2σ)]
    
    have hN₁K : N₁ ≤ ⌊Real.exp (1 / (2 * σ))⌋₊ := Nat.le_floor hN₁y.le
    have hKM : ⌊Real.exp (1 / (2 * σ))⌋₊ ≤ M := Nat.floor_le_of_le hMy
    have hKR : (2 : ℝ) ≤ ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) := by
      have : (N₁ : ℝ) ≤ ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN₁K
      linarith
    have hKy : ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) ≤ Real.exp (1 / (2 * σ)) :=
      Nat.floor_le (Real.exp_pos _).le
    have hKlog : Real.log ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) ≤ 1 / (2 * σ) := by
      have h := Real.log_le_log (by linarith) hKy
      rwa [Real.log_exp] at h
    have hKtilt : 2 * σ * Real.log ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hKlog h2σ.le
      rwa [mul_one_div, div_self (ne_of_gt h2σ)] at h
    
    have hsum : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ))
        = (∑ p ∈ primesIco (N₁ + 1) (⌊Real.exp (1 / (2 * σ))⌋₊ + 1),
            (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ))
          + ∑ p ∈ primesIco (⌊Real.exp (1 / (2 * σ))⌋₊ + 1) (N₂ + 1),
              (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ) := by
      rw [← primesIco_union (by omega : N₁ + 1 ≤ ⌊Real.exp (1 / (2 * σ))⌋₊ + 1)
          (by omega : ⌊Real.exp (1 / (2 * σ))⌋₊ + 1 ≤ N₂ + 1),
        Finset.sum_union (disjoint_primesIco _ _ _)]
    rw [hsum]
    
    have hbelow := hlow t σ ht ht1 hσ N₁ ⌊Real.exp (1 / (2 * σ))⌋₊ hN₁ hN₁K hlog hKtilt
    
    have habove : (∑ p ∈ primesIco (⌊Real.exp (1 / (2 * σ))⌋₊ + 1) (N₂ + 1),
        (2 + 4 * Real.cos (t * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)) ≤ 6 * C := by
      refine le_trans (hsix _) ?_
      have hconv : (∑ p ∈ primesIco (⌊Real.exp (1 / (2 * σ))⌋₊ + 1) (N₂ + 1),
            (p : ℝ) ^ (-1 - 2 * σ))
          = ∑ p ∈ Finset.Ioc ⌊Real.exp (1 / (2 * σ))⌋₊ ⌊((N₂ : ℕ) : ℝ)⌋₊ with Nat.Prime p,
              (p : ℝ) ^ (-1 - 2 * σ) := by
        rw [Nat.floor_natCast, filter_prime_Ioc_eq_primesIco]
      rw [hconv]
      have hb := htail (2 * σ) (Real.exp (1 / (2 * σ))) ((N₂ : ℕ) : ℝ) (by linarith) hy2
        (by linarith) hytilt
      linarith
    
    have hKlogM : Real.log ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) ≤ Real.log ((M : ℕ) : ℝ) := by
      have hle : ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast hKM
      exact Real.log_le_log (by linarith) hle
    have hKlogpos : (0 : ℝ) < Real.log ((⌊Real.exp (1 / (2 * σ))⌋₊ : ℕ) : ℝ) :=
      Real.log_pos (by linarith)
    have hfin := Real.log_le_log hKlogpos hKlogM
    linarith

theorem exists_sum_two_add_two_cos_pair_rpow_split_le :
    ∃ D > 0, ∀ (u v σ : ℝ), 0 < |u| → |u| ≤ 1 → 0 < |v| → |v| ≤ 1 → 0 ≤ σ →
      ∀ N₁ M N₂ : ℕ, 2 ≤ N₁ → N₁ ≤ M → M ≤ N₂ →
      1 / |u| ≤ Real.log (N₁ : ℝ) → 1 / |v| ≤ Real.log (N₁ : ℝ) →
      1 ≤ 2 * σ * Real.log (M : ℝ) →
      (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
          (2 + 2 * Real.cos (u * Real.log (p : ℝ)) + 2 * Real.cos (v * Real.log (p : ℝ)))
            * (p : ℝ) ^ (-1 - 2 * σ))
        ≤ 2 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + D := by
  obtain ⟨D, hD, h⟩ := exists_sum_two_add_four_cos_rpow_split_le
  refine ⟨D, hD, fun u v σ hu hu1 hv hv1 hσ N₁ M N₂ hN₁ hNM hMN₂ hlogu hlogv hM => ?_⟩
  have hU := h u σ hu hu1 hσ N₁ M N₂ hN₁ hNM hMN₂ hlogu hM
  have hV := h v σ hv hv1 hσ N₁ M N₂ hN₁ hNM hMN₂ hlogv hM
  have havg : (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
        (2 + 2 * Real.cos (u * Real.log (p : ℝ)) + 2 * Real.cos (v * Real.log (p : ℝ)))
          * (p : ℝ) ^ (-1 - 2 * σ))
      = (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
            (2 + 4 * Real.cos (u * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)) / 2
        + (∑ p ∈ primesIco (N₁ + 1) (N₂ + 1),
            (2 + 4 * Real.cos (v * Real.log (p : ℝ))) * (p : ℝ) ^ (-1 - 2 * σ)) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [havg]
  linarith

theorem exists_integral_normSq_high_le_rademacher_at :
    ∃ K > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ : ℝ) (s₁ s₂ : ℂ) (N₁ M N₂ : ℕ), 0 ≤ σ → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        0 < |s₁.im - s₂.im| → |s₁.im - s₂.im| ≤ 1 →
        0 < |s₁.im + s₂.im| → |s₁.im + s₂.im| ≤ 1 →
        400 ≤ (N₁ : ℝ) → N₁ ≤ M → M ≤ N₂ →
        1 / |s₁.im - s₂.im| ≤ Real.log (N₁ : ℝ) → 1 / |s₁.im + s₂.im| ≤ Real.log (N₁ : ℝ) →
        1 ≤ 2 * σ * Real.log (M : ℝ) →
        (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₂ ω‖ ^ 2 ∂μ)
          ≤ K * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := by
  obtain ⟨C, hC, h51⟩ := exists_abs_log_integral_two_point_le_rademacher_at (Ω := Ω)
  obtain ⟨D, hD, hsum⟩ := exists_sum_two_add_two_cos_pair_rpow_split_le
  refine ⟨Real.exp (D + C), Real.exp_pos _,
    fun f μ hf σ s₁ s₂ N₁ M N₂ hσ hre₁ hre₂ hu hu1 hv hv1 hN₁ hNM hMN₂ hlogu hlogv hM => ?_⟩
  have hN₁pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hlogN : (1 : ℝ) ≤ Real.log (N₁ : ℝ) := by
    rw [Real.le_log_iff_exp_le hN₁pos]
    linarith [Real.exp_one_lt_d9]
  have hMR : ((N₁ : ℕ) : ℝ) ≤ ((M : ℕ) : ℝ) := by exact_mod_cast hNM
  have hN₂R : ((M : ℕ) : ℝ) ≤ ((N₂ : ℕ) : ℝ) := by exact_mod_cast hMN₂
  have hlogM : (1 : ℝ) ≤ Real.log (M : ℝ) := le_trans hlogN (Real.log_le_log hN₁pos hMR)
  have hs₁ : (0 : ℝ) < s₁.re := by rw [hre₁]; linarith
  have hs₂ : (0 : ℝ) < s₂.re := by rw [hre₂]; linarith
  have hσ' : -(1 / Real.log ((N₂ : ℕ) : ℝ)) ≤ σ := by
    have : (0 : ℝ) ≤ 1 / Real.log ((N₂ : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < Real.log ((N₂ : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.log ((N₂ : ℕ) : ℝ) :=
          le_trans hlogM (Real.log_le_log (by linarith) hN₂R)
        linarith
      positivity
    linarith
  have h := h51 f μ hf σ ((N₁ : ℕ) : ℝ) ((N₂ : ℕ) : ℝ) s₁ s₂ (by exact_mod_cast hN₁)
    (le_trans hMR hN₂R) hσ' hre₁ hre₂
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  have herr : C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ C := by
    have hsq : (1 : ℝ) ≤ Real.sqrt ((N₁ : ℕ) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden : (1 : ℝ) ≤ Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ) := by nlinarith
    calc C / (Real.sqrt ((N₁ : ℕ) : ℝ) * Real.log ((N₁ : ℕ) : ℝ)) ≤ C / 1 :=
          div_le_div_of_nonneg_left hC.le (by norm_num) hden
      _ = C := by ring
  have hps := hsum (s₁.im - s₂.im) (s₁.im + s₂.im) σ hu hu1 hv hv1 hσ N₁ M N₂
    (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (N₁ : ℝ))) hNM hMN₂ hlogu hlogv hM
  rw [filter_prime_Ioc_eq_primesIco] at h
  rw [abs_le] at h
  have hlogE : Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₁ ω‖ ^ 2
      * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₂ ω‖ ^ 2 ∂μ)
      ≤ 2 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + C) := by
    linarith [h.2, hps, herr]
  have hEpos := hf.integral_normSq_mul_normSq_Ico_pos (N₁ + 1) (N₂ + 1) hs₁ hs₂
  have hconv : Real.exp (2 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ)))
      + (D + C)) = Real.exp (D + C) * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := by
    have hratio : (0 : ℝ) < Real.log (M : ℝ) / Real.log (N₁ : ℝ) := by
      apply div_pos <;> linarith
    rw [← Real.log_div (by linarith) (by linarith)]
    rw [show (2 : ℝ) * Real.log (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) + (D + C)
        = (Real.log (Real.log (M : ℝ) / Real.log (N₁ : ℝ))
          + Real.log (Real.log (M : ℝ) / Real.log (N₁ : ℝ))) + (D + C) by ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hratio]
    ring
  calc (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₁ ω‖ ^ 2
        * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₂ ω‖ ^ 2 ∂μ)
      = Real.exp (Real.log (∫ ω, ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProductIco f (N₁ + 1) (N₂ + 1) s₂ ω‖ ^ 2 ∂μ)) :=
        (Real.exp_log hEpos).symm
    _ ≤ Real.exp (2 * (Real.log (Real.log (M : ℝ)) - Real.log (Real.log (N₁ : ℝ))) + (D + C)) :=
        Real.exp_le_exp.2 hlogE
    _ = Real.exp (D + C) * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := hconv

theorem abs_sum_blockMeanAdd_shift_sub_le_of_offset {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {s : ℂ}
    {θ σ Kd : ℝ} {t : ℕ → ℝ} {n r j y : ℕ}
    (hθ14 : (14 : ℝ) ≤ θ) (hj : r + j ≤ n + 1)
    (hy : blockCutoff θ n ≤ y) (hres : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1)
    (ht : ∀ m, m < r + j →
      |t m| * Real.log (blockScale θ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
    (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < r + j →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub θ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ))) :
    |(∑ m ∈ Finset.range j, blockMeanAdd X μ y s (blockOffsetWeight θ t s)
        (primeBlockSub θ (m + r))) - (j : ℝ)|
      ≤ 2 * driftConstAdd Kd θ := by
  set F : ℕ → ℝ := fun m => blockMeanAdd X μ y s (blockOffsetWeight θ t s) (primeBlockSub θ m)
    with hFdef
  have hsplit : (∑ m ∈ Finset.range j, F (m + r))
      = (∑ m ∈ Finset.range (r + j), F m) - ∑ m ∈ Finset.range r, F m := by
    rw [Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun m _ => by rw [add_comm]
  have h1 := abs_sum_blockGaussMeanAddAt_sub_le_of_offset (n := n) (y := y) hX hθ14 hj hy hres hσ
    ht hKd hosc
  have h2 := abs_sum_blockGaussMeanAddAt_sub_le_of_offset (n := n) (y := y) hX hθ14
    (by omega : r ≤ n + 1) hy hres hσ (fun m hm => ht m (by omega)) hKd
    (fun m hm => hosc m (by omega))
  rw [sum_blockGaussMeanAddAt_eq X μ θ y n s _ hj] at h1
  rw [sum_blockGaussMeanAddAt_eq X μ θ y n s _ (by omega : r ≤ n + 1)] at h2
  have hcast : ((r + j : ℕ) : ℝ) = (r : ℝ) + (j : ℝ) := by push_cast; ring
  rw [hFdef] at hsplit
  rw [hsplit]
  rw [abs_le] at h1 h2 ⊢
  rw [hcast] at h1
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem abs_blockMeanAdd₂_sub_blockMeanAdd_sub_re_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {B : Finset Nat.Primes} (hB : B ⊆ primesBelowSub y)
    (hA : ∀ p ∈ B, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2)
    {w : Nat.Primes → ℂ} (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    |blockMeanAdd₂ X μ y s₁ s₂ w B - blockMeanAdd X μ y s₁ w B
        - ∑ p ∈ B, 2 * ((((p : ℕ) : ℂ) ^ (-s₂)).re * (w p).re)|
      ≤ ∑ p ∈ B, (72 * ‖w p‖ ^ 3
          + (6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w p‖
            + 2 * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 3 * ‖w p‖)) := by
  have h₂ := abs_blockMeanAdd₂_sub_sum_le hX y hs₁ hs₂ hB hA hw
  have h₁ := abs_blockMeanAdd_sub_sum_le hX y hs₁ hB hw
  
  have hM : (∑ p ∈ B, (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re) * (w p).re
        - ((w p) ^ 2).re / 2))
      - (∑ p ∈ B, (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re) * (w p).re - ((w p) ^ 2).re / 2))
      = ∑ p ∈ B, 2 * ((((p : ℕ) : ℂ) ^ (-s₂)).re * (w p).re) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hsplit : blockMeanAdd₂ X μ y s₁ s₂ w B - blockMeanAdd X μ y s₁ w B
      - ∑ p ∈ B, 2 * ((((p : ℕ) : ℂ) ^ (-s₂)).re * (w p).re)
      = (blockMeanAdd₂ X μ y s₁ s₂ w B
          - ∑ p ∈ B, (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re + (((p : ℕ) : ℂ) ^ (-s₂)).re) * (w p).re
              - ((w p) ^ 2).re / 2))
        - (blockMeanAdd X μ y s₁ w B
            - ∑ p ∈ B, (2 * ((((p : ℕ) : ℂ) ^ (-s₁)).re) * (w p).re - ((w p) ^ 2).re / 2)) := by
    rw [← hM]
    ring
  
  have hE : (∑ p ∈ B, (72 * ‖w p‖ ^ 3
        + (6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w p‖
          + 2 * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 3 * ‖w p‖)))
      = (∑ p ∈ B, (36 * ‖w p‖ ^ 3
            + 6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w p‖))
        + ∑ p ∈ B, (36 * ‖w p‖ ^ 3 + 2 * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 3 * ‖w p‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsplit, hE, abs_le]
  obtain ⟨a₂, b₂⟩ := abs_le.1 h₂
  obtain ⟨a₁, b₁⟩ := abs_le.1 h₁
  constructor <;> linarith

theorem abs_blockMeanAdd₂_sub_blockMeanAdd_sub_cos_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {m n : ℕ}
    {s₁ s₂ : ℂ} (hmθ : (8 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1) :
    |blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m)
        - blockMeanAdd X μ (blockCutoff θ n) s₁
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m)
        - ∑ p ∈ primeBlockSub θ m,
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ 600 * blockWeightSize θ m := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hs₁ : 0 < s₁.re := re_pos_of_block hm3 hre₁ hσ
  have hs₂ : 0 < s₂.re := re_pos_of_block hm3 hre₂ hσ
  have hB := primeBlockSub_subset_primesBelowSub θ hmn
  set κ := blockWeightSize θ m with hκdef
  have hκ0 : (0 : ℝ) < κ := blockWeightSize_pos θ m
  have hκm : κ ≤ 1 / 1000000 := blockWeightSize_le_millionth hm4
  set w : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s₁) with hwdef
  have hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
    fun p _ => norm_sq_prime_cpow_neg p hre₁
  have hnorm₂ : ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₂)‖ = ‖w p‖ := by
    intro p hp
    have h : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 2 = ‖w p‖ ^ 2 := by
      rw [norm_sq_prime_cpow_neg p hre₂, hwn p hp]
    calc ‖((p : ℕ) : ℂ) ^ (-s₂)‖ = Real.sqrt (‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖w p‖ ^ 2) := by rw [h]
      _ = ‖w p‖ := Real.sqrt_sq (norm_nonneg _)
  have hwκ : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ κ := fun p hp =>
    norm_le_of_mem_primeBlockSub hσ hp (hwn p hp)
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := by
    intro p hp
    linarith [hwκ p hp]
  have hA : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2 := by
    intro p hp
    rw [hnorm₂ p hp]
    have hid : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ = ‖w p‖ := rfl
    rw [hid]
    linarith [hwκ p hp]
  have hmain := abs_blockMeanAdd₂_sub_blockMeanAdd_sub_re_le hX (blockCutoff θ n) hs₁ hs₂ hB hA hw5
  
  have hcos : ∑ p ∈ primeBlockSub θ m, 2 * ((((p : ℕ) : ℂ) ^ (-s₂)).re * (w p).re)
      = ∑ p ∈ primeBlockSub θ m,
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hmul : ((p : ℕ) : ℝ) ^ (-(1 / 2 + σ)) * ((p : ℕ) : ℝ) ^ (-(1 / 2 + σ))
        = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
      rw [← Real.rpow_add hp0]
      congr 1
      ring
    rw [hwdef, re_natCast_cpow_neg p.2.pos s₂, re_natCast_cpow_neg p.2.pos s₁, hre₁, hre₂,
      show (s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ)
          = s₁.im * Real.log ((p : ℕ) : ℝ) - s₂.im * Real.log ((p : ℕ) : ℝ) by ring,
      show (s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)
          = s₁.im * Real.log ((p : ℕ) : ℝ) + s₂.im * Real.log ((p : ℕ) : ℝ) by ring,
      Real.cos_sub, Real.cos_add, ← hmul]
    ring
  rw [hcos] at hmain
  refine hmain.trans ?_
  
  set S := ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 with hSdef
  have hS0 : (0 : ℝ) ≤ S := Finset.sum_nonneg fun p _ => sq_nonneg _
  have herr : ∑ p ∈ primeBlockSub θ m, (72 * ‖w p‖ ^ 3
        + (6 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 3 * ‖w p‖
          + 2 * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 3 * ‖w p‖))
      ≤ 73 * κ * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hn₁ : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ = ‖w p‖ := rfl
    rw [hn₁, hnorm₂ p hp]
    have hn0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    have hk := hwκ p hp
    have hcube : ‖w p‖ * ‖w p‖ ^ 2 ≤ κ * ‖w p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    have hsq : ‖w p‖ ^ 2 ≤ κ ^ 2 := by nlinarith [hn0, hk]
    have hquart : ‖w p‖ ^ 2 * ‖w p‖ ^ 2 ≤ κ ^ 2 * ‖w p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hκsmall : 50 * κ ^ 2 ≤ κ := by nlinarith [hκ0, hκm]
    nlinarith [hcube, hquart, hκsmall, sq_nonneg (‖w p‖)]
  have hSb : S ≤ 8 := sum_norm_sq_primeBlockSub_le hmθ hre₁ hσ
  nlinarith [herr, hSb, hκ0, hS0]

theorem abs_sum_blockMeanAdd₂_shift_sub_sum_cos_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ)
    {θ σ Kd : ℝ} {n r j : ℕ} {s₁ s₂ : ℂ}
    (hθ : (14 : ℝ) ≤ θ) (hj : r + j ≤ n + 1)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1) (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < r + j →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos (2 * s₁.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) :
    |(∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))
        - (j : ℝ)
        - ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ 2 * driftConstAdd Kd θ
        + 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
            * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
  have hσm : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσ
  
  have hone := abs_sum_blockMeanAdd_shift_sub_le_of_offset (X := X) (μ := μ) (s := s₁) (θ := θ)
    (σ := σ) (Kd := Kd) (t := fun _ => 0) (n := n) (r := r) (j := j) (y := blockCutoff θ n)
    hX hθ hj le_rfl hre₁ hσ
    (fun m _ => by
      simp only [abs_zero, zero_mul]
      positivity)
    hKd
    (fun m hm => by
      have h := hosc m hm
      simp only [add_zero] at *
      linarith [abs_nonneg (∑ p ∈ primeBlockSub θ m,
        Real.cos (2 * s₁.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))])
  rw [blockOffsetWeight_zero] at hone
  
  have hbridge : ∀ m ∈ Finset.range j,
      |blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))
          - blockMeanAdd X μ (blockCutoff θ n) s₁
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))
          - ∑ p ∈ primeBlockSub θ (m + r),
              (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                  + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
                * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        ≤ 600 * blockWeightSize θ (m + r) := by
    intro m hm
    have hmj : m < j := Finset.mem_range.1 hm
    have hmn : m + r ≤ n := by omega
    refine abs_blockMeanAdd₂_sub_blockMeanAdd_sub_cos_le (m := m + r) (n := n) hX ?_ hmn hre₁ hre₂
      (hσm (m + r) hmn)
    have hmr : (0 : ℝ) ≤ ((m + r : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hsum := (Finset.abs_sum_le_sum_abs (fun m =>
      blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))
        - blockMeanAdd X μ (blockCutoff θ n) s₁
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))
        - ∑ p ∈ primeBlockSub θ (m + r),
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) (Finset.range j)).trans
    (Finset.sum_le_sum hbridge)
  have hκ : (∑ m ∈ Finset.range j, 600 * blockWeightSize θ (m + r))
      ≤ 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
          * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_blockWeightSize_shift_le θ r j) (by norm_num)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have hid : (∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))
        - (j : ℝ)
        - ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)
      = ((∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))
            - (∑ m ∈ Finset.range j, blockMeanAdd X μ (blockCutoff θ n) s₁
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))
            - ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
                (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                    + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
                  * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
        + ((∑ m ∈ Finset.range j, blockMeanAdd X μ (blockCutoff θ n) s₁
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))) - (j : ℝ)) := by
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  linarith [hsum, hκ, hone]

lemma norm_prime_cpow_neg_le_fifth_of_mem_primeBlockSub {θ σ : ℝ} {m : ℕ} {s : ℂ}
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ) (hre : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1) {p : Nat.Primes}
    (hp : p ∈ primeBlockSub θ m) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5 := by
  have hκ : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ blockWeightSize θ m :=
    norm_le_of_mem_primeBlockSub hσ hp (norm_sq_prime_cpow_neg p hre)
  linarith [blockWeightSize_le hmθ]

lemma blockMeanAdd₂_comm {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω) (y : ℕ)
    (s₁ s₂ : ℂ) (w : Nat.Primes → ℂ) (B : Finset Nat.Primes) :
    blockMeanAdd₂ X μ y s₁ s₂ w B = blockMeanAdd₂ X μ y s₂ s₁ w B := by
  rw [blockMeanAdd₂, blockMeanAdd₂,
    tiltedMeasure₂_comm (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ]

theorem abs_sum_blockMeanAdd₂_snd_shift_sub_sum_cos_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ)
    {θ σ Kd : ℝ} {n r j : ℕ} {s₁ s₂ : ℂ}
    (hθ : (14 : ℝ) ≤ θ) (hj : r + j ≤ n + 1)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1) (hKd : 0 ≤ Kd)
    (hosc : ∀ m, m < r + j →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos (2 * s₂.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) :
    |(∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r)))
        - (j : ℝ)
        - ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ 2 * driftConstAdd Kd θ
        + 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
            * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
  have hcomm : ∀ m : ℕ, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))
      = blockMeanAdd₂ X μ (blockCutoff θ n) s₂ s₁
        (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r)) :=
    fun m => blockMeanAdd₂_comm X μ (blockCutoff θ n) s₁ s₂ _ _
  simp only [hcomm]
  have h := abs_sum_blockMeanAdd₂_shift_sub_sum_cos_le (s₁ := s₂) (s₂ := s₁) hX hθ hj hre₂ hre₁
    hσ hKd hosc
  have hcos : ∀ m : ℕ, (∑ p ∈ primeBlockSub θ (m + r),
        (Real.cos ((s₂.im - s₁.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₂.im + s₁.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = ∑ p ∈ primeBlockSub θ (m + r),
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    intro m
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show s₂.im - s₁.im = -(s₁.im - s₂.im) by ring, neg_mul, Real.cos_neg,
      show s₂.im + s₁.im = s₁.im + s₂.im by ring]
  simp only [hcos] at h
  exact h

theorem abs_blockMatchedCovAdd_prime_le {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {m n : ℕ} {s₁ s₂ : ℂ}
    (hmθ : (8 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1) :
    |blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
        (primeBlockSub θ m)|
      ≤ |∑ p ∈ primeBlockSub θ m,
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        + 100 * blockWeightSize θ m := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hs₁ : 0 < s₁.re := re_pos_of_block hm3 hre₁ hσ
  have hs₂ : 0 < s₂.re := re_pos_of_block hm3 hre₂ hσ
  have hB := primeBlockSub_subset_primesBelowSub θ hmn
  set κ := blockWeightSize θ m with hκdef
  have hκ0 : (0 : ℝ) < κ := blockWeightSize_pos θ m
  have hκm : κ ≤ 1 / 1000000 := blockWeightSize_le_millionth hm4
  have hwn : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
    fun p _ => norm_sq_prime_cpow_neg p hre₁
  have hnorm₂ : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₂)‖ = ‖((p : ℕ) : ℂ) ^ (-s₁)‖ := by
    intro p hp
    have h : ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 2 = ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 := by
      rw [norm_sq_prime_cpow_neg p hre₂, hwn p hp]
    calc ‖((p : ℕ) : ℂ) ^ (-s₂)‖ = Real.sqrt (‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2) := by rw [h]
      _ = ‖((p : ℕ) : ℂ) ^ (-s₁)‖ := Real.sqrt_sq (norm_nonneg _)
  have hwκ : ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ κ := fun p hp =>
    norm_le_of_mem_primeBlockSub hσ hp (hwn p hp)
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ≤ 1 / 5 := by
    intro p hp
    linarith [hwκ p hp]
  have hw5₂ : ∀ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 5 := by
    intro p hp
    rw [hnorm₂ p hp]
    exact hw5 p hp
  have hA : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ≤ 1 / 2 := by
    intro p hp
    rw [hnorm₂ p hp]
    linarith [hwκ p hp]
  have hcov := abs_blockMatchedCovAdd_sub_le hX (blockCutoff θ n) hs₁ hs₂ hB hA hw5 hw5₂
  
  have hmainform : (∑ p ∈ primeBlockSub θ m,
        (((p : ℕ) : ℂ) ^ (-s₁)).re * (((p : ℕ) : ℂ) ^ (-s₂)).re)
      = (∑ p ∈ primeBlockSub θ m,
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hmul : ((p : ℕ) : ℝ) ^ (-(1 / 2 + σ)) * ((p : ℕ) : ℝ) ^ (-(1 / 2 + σ))
        = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
      rw [← Real.rpow_add hp0]
      congr 1
      ring
    rw [re_natCast_cpow_neg p.2.pos s₁, re_natCast_cpow_neg p.2.pos s₂, hre₁, hre₂,
      show (s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ)
          = s₁.im * Real.log ((p : ℕ) : ℝ) - s₂.im * Real.log ((p : ℕ) : ℝ) by ring,
      show (s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)
          = s₁.im * Real.log ((p : ℕ) : ℝ) + s₂.im * Real.log ((p : ℕ) : ℝ) by ring,
      Real.cos_sub, Real.cos_add, ← hmul]
    ring
  rw [hmainform] at hcov
  
  have herr : (∑ p ∈ primeBlockSub θ m,
        (4 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 3 + ‖((p : ℕ) : ℂ) ^ (-s₂)‖ ^ 3)
          + 36 * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ + ‖((p : ℕ) : ℂ) ^ (-s₂)‖) ^ 2
              * (‖((p : ℕ) : ℂ) ^ (-s₁)‖ * ‖((p : ℕ) : ℂ) ^ (-s₂)‖)))
      ≤ 9 * κ * ∑ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hnorm₂ p hp]
    have hn0 : (0 : ℝ) ≤ ‖((p : ℕ) : ℂ) ^ (-s₁)‖ := norm_nonneg _
    have hk := hwκ p hp
    have hcube : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2
        ≤ κ * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    have hsq : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 ≤ κ ^ 2 := by nlinarith
    have hquart : ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2
        ≤ κ ^ 2 * ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hκsmall : 144 * κ ^ 2 ≤ κ := by nlinarith
    nlinarith [hcube, hquart, hκsmall, sq_nonneg ‖((p : ℕ) : ℂ) ^ (-s₁)‖]
  have hS := sum_norm_sq_primeBlockSub_le hmθ hre₁ hσ
  have hS0 : (0 : ℝ) ≤ ∑ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  have h72 : 9 * κ * ∑ p ∈ primeBlockSub θ m, ‖((p : ℕ) : ℂ) ^ (-s₁)‖ ^ 2 ≤ 72 * κ := by
    nlinarith [hS, hκ0, hS0]
  have h1 := abs_add_le (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ m)
      - (∑ p ∈ primeBlockSub θ m,
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) / 2)
    ((∑ p ∈ primeBlockSub θ m,
        (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) / 2)
  rw [sub_add_cancel] at h1
  have h2 : |(∑ p ∈ primeBlockSub θ m,
        (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) / 2|
      = |∑ p ∈ primeBlockSub θ m,
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2 := by
    rw [abs_div]
    norm_num
  rw [h2] at h1
  linarith [hcov, herr, h72, h1]

theorem abs_pairSlopeAdd_block_le {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {m n : ℕ} {s₁ s₂ : ℂ}
    (hmθ : (8 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hV : 1 / 16 ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ)) :
    |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
        (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
          (primeBlockSub θ m))|
      ≤ 8 * |∑ p ∈ primeBlockSub θ m,
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + 1600 * blockWeightSize θ m := by
  have hVpos : (0 : ℝ) < ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ) := by linarith
  have hcovb := abs_blockMatchedCovAdd_prime_le hX hmθ hmn hre₁ hre₂ hσ
  have hslope : |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ m) : ℝ≥0) : ℝ)
      (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
        (primeBlockSub θ m))|
      ≤ 16 * |blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
        (primeBlockSub θ m)| := by
    rw [pairSlope, abs_div, abs_of_pos hVpos, div_le_iff₀ hVpos]
    nlinarith [abs_nonneg (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
      (primeBlockSub θ m)), hV]
  linarith [hslope, hcovb, abs_nonneg (∑ p ∈ primeBlockSub θ m,
    (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
        + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
      * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))]

theorem exists_sum_abs_pairSlopeAdd_shift_sub_sum_cos_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsRademacherPrimeValues X μ → ∀ (θ σ τ : ℝ) (n r j : ℕ) (s₁ s₂ : ℂ),
        (125 : ℝ) ≤ θ → r + j ≤ n + 1 → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (n + 1)) ≤ 1 →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → 1 ≤ τ * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < j → 1 / 16 ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)) →
        (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
            |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
              (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                (primeBlockSub θ (m + r)))|)
          ≤ 8 * (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
              |∑ p ∈ primeBlockSub θ (m + r),
                Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
                  * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|) + C := by
  obtain ⟨K, hK, hcos⟩ := exists_abs_sum_cos_primeBlockSub_shift_weighted_le
  have he1 : Real.exp (-(1 / 4 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hden : (0 : ℝ) < 1 - Real.exp (-(1 / 4 : ℝ)) := by linarith
  have hinv0 : (0 : ℝ) < (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹ := inv_pos.2 hden
  refine ⟨8 * K + 1600 * (4 * Real.exp 1 * (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹), ?_, ?_⟩
  · nlinarith [hK, Real.exp_pos (1 : ℝ), hinv0]
  intro Ω' _ X μ hX θ σ τ n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hτ0 hτ1 hτeq hshift hV
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hσm : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσ
  
  have hsplit : ∀ k : ℕ, (∑ p ∈ primeBlockSub θ k,
        (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = (∑ p ∈ primeBlockSub θ k,
          Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ))
        + ∑ p ∈ primeBlockSub θ k,
            Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := by
    intro k
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hinv1 : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) = 1 / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
      rw [one_div, ← Real.rpow_neg hp0.le]
      congr 1
      ring
    have hcosDiff : Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
        = Real.cos (τ * Real.log ((p : ℕ) : ℝ)) := by
      rcases (abs_eq hτ0.le).1 hτeq with h | h
      · rw [h]
      · rw [h, show -τ * Real.log ((p : ℕ) : ℝ) = -(τ * Real.log ((p : ℕ) : ℝ)) by ring,
          Real.cos_neg]
    rw [hcosDiff, hinv1]
    ring
  
  have hstep : ∀ m ∈ Finset.range j, ((m : ℝ) + 1) *
      |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
        (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
          (primeBlockSub θ (m + r)))|
      ≤ 8 * (((m : ℝ) + 1) * |∑ p ∈ primeBlockSub θ (m + r),
            Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ)|)
        + 8 * (((m : ℝ) + 1) * |∑ p ∈ primeBlockSub θ (m + r),
            Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|)
        + 1600 * (((m : ℝ) + 1) * blockWeightSize θ (m + r)) := by
    intro m hm
    have hm' : m < j := Finset.mem_range.1 hm
    have hmr : m + r ≤ n := by omega
    have hb := abs_pairSlopeAdd_block_le hX
      (show (8 : ℝ) ≤ ((m + r : ℕ) : ℝ) + θ by
        push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith)
      hmr hre₁ hre₂ (hσm (m + r) hmr) (hV m hm')
    rw [hsplit (m + r)] at hb
    have htri := abs_add_le (∑ p ∈ primeBlockSub θ (m + r),
        Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ))
      (∑ p ∈ primeBlockSub θ (m + r),
        Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith [hb, htri, hm1, (blockWeightSize_pos θ (m + r)).le,
      abs_nonneg (∑ p ∈ primeBlockSub θ (m + r),
        Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ)),
      abs_nonneg (∑ p ∈ primeBlockSub θ (m + r),
        Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  
  have hc := hcos τ σ θ r j hτ0 hτ1 hθ0 (fun m hm => hσm (m + r) (by omega))
  have hcb : (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
      |∑ p ∈ primeBlockSub θ (m + r),
        Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ)|) ≤ K := by
    refine hc.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hK, hshift]
  have hkb : (∑ m ∈ Finset.range j, ((m : ℝ) + 1) * blockWeightSize θ (m + r))
      ≤ 4 * Real.exp 1 * (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹ := by
    refine (sum_blockWeightSize_shift_weighted_le θ r j).trans ?_
    have hθb : Real.exp (-(θ / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hrb : Real.exp (-((r : ℝ) / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    calc 4 * Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
            * (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹
        ≤ 4 * Real.exp 1 * 1 * 1 * (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹ := by gcongr
      _ = 4 * Real.exp 1 * (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹ := by ring
  linarith [hcb, hkb]

lemma abs_blockMeanAdd₂_le_forty {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {m n : ℕ} {s₁ s₂ : ℂ}
    {w : Nat.Primes → ℂ} (hmθ : (8 : ℝ) ≤ (m : ℝ) + θ) (hmn : m ≤ n)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    |blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂ w (primeBlockSub θ m)| ≤ 40 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  refine (abs_blockMeanAdd₂_le hX hm3 hmn le_rfl hre₁ hre₂ (by norm_num) le_rfl hσ hwn).trans ?_
  have hL := log_blockScale_ge hmθ
  have hdiv : (60 : ℝ) / Real.log (blockScale θ (m + 1)) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hdiv0 : (0 : ℝ) ≤ 60 / Real.log (blockScale θ (m + 1)) := by
    have hLpos : (0 : ℝ) < Real.log (blockScale θ (m + 1)) := by linarith
    positivity
  have he2 : Real.exp (2 * 1) ≤ 7.39 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp (2 * 1) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith [h1, h0]
  have hprod : Real.exp (2 * 1) * (1 + 60 / Real.log (blockScale θ (m + 1)))
      ≤ 7.39 * (1 + 1 / 100) :=
    mul_le_mul he2 (by linarith) (by linarith) (by norm_num)
  linarith [hprod]

theorem exists_abs_sum_blockMeanAdd₂_regression_shift_sub_sum_cos_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsRademacherPrimeValues X μ → ∀ (θ σ τ Kd : ℝ) (n r j : ℕ) (s₁ s₂ : ℂ),
        (125 : ℝ) ≤ θ → r + j ≤ n + 1 → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (n + 1)) ≤ 1 → 0 ≤ Kd →
        (∀ m, m < r + j →
          |∑ p ∈ primeBlockSub θ m,
              Real.cos (2 * s₂.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
            ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → 1 ≤ τ * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < j → 1 / 16 ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)) →
        |(∑ m ∈ Finset.range j,
            (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))
              - pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
                (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                  (primeBlockSub θ (m + r)))
                * blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))) - (j : ℝ)|
          ≤ |∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
                (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                    + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
                  * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
            + 320 * (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
                |∑ p ∈ primeBlockSub θ (m + r),
                  Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
                    * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|)
            + (2 * driftConstAdd Kd θ
                + 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
                    * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
                + 40 * C) := by
  obtain ⟨C₂, hC₂, hslope⟩ := exists_sum_abs_pairSlopeAdd_shift_sub_sum_cos_le
  refine ⟨C₂, hC₂, ?_⟩
  intro Ω' _ X μ hX θ σ τ Kd n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hKd hosc hτ0 hτ1 hτeq hshift hV
  have hθ14 : (14 : ℝ) ≤ θ := by linarith
  have hσm : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσ
  have hid : (∑ m ∈ Finset.range j,
        (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))
          - pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
            (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
              (primeBlockSub θ (m + r)))
            * blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))) - (j : ℝ)
      = ((∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))) - (j : ℝ))
        - ∑ m ∈ Finset.range j,
            pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
              (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                (primeBlockSub θ (m + r)))
              * blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  refine le_trans (abs_sub _ _) ?_
  have hA : |(∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))) - (j : ℝ)|
      ≤ |∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + (2 * driftConstAdd Kd θ
            + 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
                * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)) := by
    
    have h := abs_sum_blockMeanAdd₂_snd_shift_sub_sum_cos_le hX hθ14 hj hre₁ hre₂ hσ hKd hosc
    have htri := abs_add_le ((∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))) - (j : ℝ)
        - ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
            (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
                + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    rw [sub_add_cancel] at htri
    have hpos : (0 : ℝ) ≤ 320 * (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
        |∑ p ∈ primeBlockSub θ (m + r),
          Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
      positivity
    have hC₂0 : (0 : ℝ) ≤ 40 * C₂ := by linarith
    linarith [h, htri]
  have hB : |∑ m ∈ Finset.range j,
        pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
          (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
            (primeBlockSub θ (m + r)))
          * blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))|
      ≤ 320 * (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
          |∑ p ∈ primeBlockSub θ (m + r),
            Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|) + 40 * C₂ := by
    
    have hbound : ∀ m ∈ Finset.range j,
        |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
            (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
              (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
              (primeBlockSub θ (m + r)))
          * blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))|
        ≤ 40 * (((m : ℝ) + 1) *
            |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
              (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                (primeBlockSub θ (m + r)))|) := by
      intro m hm
      have hm' : m < j := Finset.mem_range.1 hm
      have hmr : m + r ≤ n := by omega
      have hm8 : (8 : ℝ) ≤ ((m + r : ℕ) : ℝ) + θ := by
        push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith
      have hM₁b := abs_blockMeanAdd₂_le_forty hX hm8 hmr hre₁ hre₂ (hσm (m + r) hmr)
        (fun p _ => norm_sq_prime_cpow_neg p hre₁)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      rw [abs_mul]
      nlinarith [abs_nonneg (pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
          (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
            (primeBlockSub θ (m + r)))),
        abs_nonneg (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
          (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))), hM₁b, hm1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hbound).trans ?_
    rw [← Finset.mul_sum]
    have hsl := hslope Ω' X μ hX θ σ τ n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hτ0 hτ1 hτeq hshift hV
    linarith [hsl]
  linarith [hA, hB]

lemma exists_abs_sum_sum_cos_pair_shift_le :
    ∃ K > 0, ∀ (θ σ τ ν : ℝ) (r j : ℕ) (s₁ s₂ : ℂ), 0 ≤ θ →
      (∀ m, m < j → |σ| * Real.log (blockScale θ (m + r + 1)) ≤ 1) →
      0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → 1 ≤ τ * Real.exp ((r : ℝ) + θ) →
      0 < ν → ν ≤ 1 → |s₁.im + s₂.im| = ν → 1 ≤ ν * Real.exp ((r : ℝ) + θ) →
      |∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| ≤ K := by
  obtain ⟨K₁, hK₁, hcos⟩ := exists_abs_sum_cos_primeBlockSub_shift_le
  refine ⟨2 * K₁, by positivity, ?_⟩
  intro θ σ τ ν r j s₁ s₂ hθ0 hσm hτ0 hτ1 hτeq hτsh hν0 hν1 hνeq hνsh
  have hsplit : (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
        (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
          Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ))
        + ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
            Real.cos (ν * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hinv1 : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) = 1 / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
      rw [one_div, ← Real.rpow_neg hp0.le]
      congr 1
      ring
    have hcd : Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
        = Real.cos (τ * Real.log ((p : ℕ) : ℝ)) := by
      rcases (abs_eq hτ0.le).1 hτeq with h | h
      · rw [h]
      · rw [h, show -τ * Real.log ((p : ℕ) : ℝ) = -(τ * Real.log ((p : ℕ) : ℝ)) by ring,
          Real.cos_neg]
    have hcs : Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
        = Real.cos (ν * Real.log ((p : ℕ) : ℝ)) := by
      rcases (abs_eq hν0.le).1 hνeq with h | h
      · rw [h]
      · rw [h, show -ν * Real.log ((p : ℕ) : ℝ) = -(ν * Real.log ((p : ℕ) : ℝ)) by ring,
          Real.cos_neg]
    rw [hcd, hcs, hinv1]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have b1 : |∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
      Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ)| ≤ K₁ := by
    refine (hcos τ σ θ r j hτ0 hτ1 hθ0 hσm).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hK₁, hτsh]
  have b2 : |∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
      Real.cos (ν * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ)| ≤ K₁ := by
    refine (hcos ν σ θ r j hν0 hν1 hθ0 hσm).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hK₁, hνsh]
  linarith

theorem exists_abs_sum_blockMeanAdd₂_shift_sub_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsRademacherPrimeValues X μ → ∀ (θ σ τ ν Kd : ℝ) (n r j : ℕ) (s₁ s₂ : ℂ),
        (125 : ℝ) ≤ θ → r + j ≤ n + 1 → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (n + 1)) ≤ 1 → 0 ≤ Kd →
        (∀ m, m < r + j →
          |∑ p ∈ primeBlockSub θ m,
              Real.cos (2 * s₁.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
            ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → 1 ≤ τ * Real.exp ((r : ℝ) + θ) →
        0 < ν → ν ≤ 1 → |s₁.im + s₂.im| = ν → 1 ≤ ν * Real.exp ((r : ℝ) + θ) →
        |(∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))) - (j : ℝ)|
          ≤ 2 * driftConstAdd Kd θ + C := by
  obtain ⟨K, hK, hpair⟩ := exists_abs_sum_sum_cos_pair_shift_le
  have he1 : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hinv : (0 : ℝ) < (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := inv_pos.2 (by linarith)
  refine ⟨K + 600 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹), ?_, ?_⟩
  · nlinarith [hK, Real.exp_pos (1 : ℝ), hinv]
  intro Ω' _ X μ hX θ σ τ ν Kd n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hKd hosc hτ0 hτ1 hτeq hτsh
    hν0 hν1 hνeq hνsh
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hθ14 : (14 : ℝ) ≤ θ := by linarith
  have hσm : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσ
  have h := abs_sum_blockMeanAdd₂_shift_sub_sum_cos_le hX hθ14 hj hre₁ hre₂ hσ hKd hosc
  have hc := hpair θ σ τ ν r j s₁ s₂ hθ0
    (fun m hm => hσm (m + r) (by omega)) hτ0 hτ1 hτeq hτsh hν0 hν1 hνeq hνsh
  have htri := abs_add_le ((∑ m ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r))) - (j : ℝ)
      - ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
          (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
              + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
            * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
    (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ (m + r),
        (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
  rw [sub_add_cancel] at htri
  have hE : 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
      ≤ 600 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
    have hA : Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2)) ≤ Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    linarith [mul_le_mul_of_nonneg_right hA hinv.le]
  linarith [h, hc, htri, hE]

lemma exists_sum_weighted_abs_cos_sum_shift_le :
    ∃ K > 0, ∀ (θ σ ν : ℝ) (r j : ℕ) (s₁ s₂ : ℂ), 0 ≤ θ →
      (∀ m, m < j → |σ| * Real.log (blockScale θ (m + r + 1)) ≤ 1) →
      0 < ν → ν ≤ 1 → |s₁.im + s₂.im| = ν → 1 ≤ ν * Real.exp ((r : ℝ) + θ) →
      (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
          |∑ p ∈ primeBlockSub θ (m + r),
            Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|) ≤ K := by
  obtain ⟨K₁, hK₁, hcos⟩ := exists_abs_sum_cos_primeBlockSub_shift_weighted_le
  refine ⟨K₁, hK₁, ?_⟩
  intro θ σ ν r j s₁ s₂ hθ0 hσm hν0 hν1 hνeq hνsh
  have hconv : ∀ m : ℕ, (∑ p ∈ primeBlockSub θ (m + r),
        Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = ∑ p ∈ primeBlockSub θ (m + r),
          Real.cos (ν * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
    intro m
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hinv1 : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) = 1 / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
      rw [one_div, ← Real.rpow_neg hp0.le]
      congr 1
      ring
    have hcs : Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
        = Real.cos (ν * Real.log ((p : ℕ) : ℝ)) := by
      rcases (abs_eq hν0.le).1 hνeq with h | h
      · rw [h]
      · rw [h, show -ν * Real.log ((p : ℕ) : ℝ) = -(ν * Real.log ((p : ℕ) : ℝ)) by ring,
          Real.cos_neg]
    rw [hcs, hinv1]
    ring
  simp only [hconv]
  refine (hcos ν σ θ r j hν0 hν1 hθ0 hσm).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hK₁, hνsh]

theorem exists_sum_abs_pairSlopeAdd_shift_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsRademacherPrimeValues X μ → ∀ (θ σ τ ν : ℝ) (n r j : ℕ) (s₁ s₂ : ℂ),
        (125 : ℝ) ≤ θ → r + j ≤ n + 1 → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (n + 1)) ≤ 1 →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → 1 ≤ τ * Real.exp ((r : ℝ) + θ) →
        0 < ν → ν ≤ 1 → |s₁.im + s₂.im| = ν → 1 ≤ ν * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < j → 1 / 16 ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)) →
        (∑ m ∈ Finset.range j, ((m : ℝ) + 1) *
            |pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
              (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                (primeBlockSub θ (m + r)))|) ≤ C := by
  obtain ⟨C₀, hC₀, hexp⟩ := exists_sum_abs_pairSlopeAdd_shift_sub_sum_cos_le
  obtain ⟨K, hK, hw⟩ := exists_sum_weighted_abs_cos_sum_shift_le
  refine ⟨8 * K + C₀, by positivity, ?_⟩
  intro Ω' _ X μ hX θ σ τ ν n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hτ0 hτ1 hτeq hτsh hν0 hν1 hνeq hνsh hV
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hσm : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσ
  have h := hexp Ω' X μ hX θ σ τ n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hτ0 hτ1 hτeq hτsh hV
  have hwb := hw θ σ ν r j s₁ s₂ hθ0 (fun m hm => hσm (m + r) (by omega)) hν0 hν1 hνeq hνsh
  linarith

theorem exists_abs_sum_blockMeanAdd₂_regression_shift_sub_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsRademacherPrimeValues X μ → ∀ (θ σ τ ν Kd : ℝ) (n r j : ℕ) (s₁ s₂ : ℂ),
        (125 : ℝ) ≤ θ → r + j ≤ n + 1 → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (n + 1)) ≤ 1 → 0 ≤ Kd →
        (∀ m, m < r + j →
          |∑ p ∈ primeBlockSub θ m,
              Real.cos (2 * s₂.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
            ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → 1 ≤ τ * Real.exp ((r : ℝ) + θ) →
        0 < ν → ν ≤ 1 → |s₁.im + s₂.im| = ν → 1 ≤ ν * Real.exp ((r : ℝ) + θ) →
        (∀ m, m < j → 1 / 16 ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)) →
        |(∑ m ∈ Finset.range j,
            (blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (m + r))
              - pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
                (blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                  (primeBlockSub θ (m + r)))
                * blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)))) - (j : ℝ)|
          ≤ 2 * driftConstAdd Kd θ + C := by
  obtain ⟨C₀, hC₀, hexp⟩ := exists_abs_sum_blockMeanAdd₂_regression_shift_sub_sum_cos_le
  obtain ⟨K, hK, hpair⟩ := exists_abs_sum_sum_cos_pair_shift_le
  obtain ⟨K', hK', hw⟩ := exists_sum_weighted_abs_cos_sum_shift_le
  have he1 : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hinv : (0 : ℝ) < (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := inv_pos.2 (by linarith)
  refine ⟨K + 320 * K' + 600 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) + 40 * C₀, ?_, ?_⟩
  · nlinarith [hK, hK', hC₀, Real.exp_pos (1 : ℝ), hinv]
  intro Ω' _ X μ hX θ σ τ ν Kd n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hKd hosc hτ0 hτ1 hτeq hτsh
    hν0 hν1 hνeq hνsh hV
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hσm : ∀ m, m ≤ n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := hsigma_of_top hσ
  have h := hexp Ω' X μ hX θ σ τ Kd n r j s₁ s₂ hθ hj hre₁ hre₂ hσ hKd hosc hτ0 hτ1 hτeq hτsh hV
  have hc := hpair θ σ τ ν r j s₁ s₂ hθ0 (fun m hm => hσm (m + r) (by omega))
    hτ0 hτ1 hτeq hτsh hν0 hν1 hνeq hνsh
  have hwb := hw θ σ ν r j s₁ s₂ hθ0 (fun m hm => hσm (m + r) (by omega)) hν0 hν1 hνeq hνsh
  have hE : 600 * (Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
      ≤ 600 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
    have hA : Real.exp 1 * Real.exp (-(θ / 2)) * Real.exp (-((r : ℝ) / 2)) ≤ Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    linarith [mul_le_mul_of_nonneg_right hA hinv.le]
  linarith [h, hc, hwb, hE]

theorem exists_abs_blockMatchedCovAdd_shift_le :
    ∃ Tsh > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
      IsRademacherPrimeValues X μ → ∀ (θ σ τ ν : ℝ) (n r m : ℕ) (s₁ s₂ : ℂ),
        (125 : ℝ) ≤ θ → m + r ≤ n → s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
        |σ| * Real.log (blockScale θ (m + r + 1)) ≤ 1 →
        0 < τ → τ ≤ 1 → |s₁.im - s₂.im| = τ → Tsh ≤ τ * Real.exp ((r : ℝ) + θ) →
        0 < ν → ν ≤ 1 → |s₁.im + s₂.im| = ν → Tsh ≤ ν * Real.exp ((r : ℝ) + θ) →
        |blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
            (primeBlockSub θ (m + r))| ≤ 1 / 100 := by
  obtain ⟨K₁, hK₁, hcosblock⟩ := exists_abs_sum_cos_primeBlockSub_le
  refine ⟨400 * K₁ + 1, by positivity, ?_⟩
  intro Ω' _ X μ hX θ σ τ ν n r m s₁ s₂ hθ hmn hre₁ hre₂ hσ hτ0 hτ1 hτeq hτsh hν0 hν1 hνeq hνsh
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hmθ : (8 : ℝ) ≤ ((m + r : ℕ) : ℝ) + θ := by
    push_cast
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hb := abs_blockMatchedCovAdd_prime_le hX hmθ hmn hre₁ hre₂ hσ
  
  have hmono : ∀ f : ℝ, 0 < f → f * Real.exp ((r : ℝ) + θ)
      ≤ f * Real.exp (((m + r : ℕ) : ℝ) + θ) := by
    intro f hf
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hone : ∀ f : ℝ, 0 < f → f ≤ 1 → 400 * K₁ + 1 ≤ f * Real.exp ((r : ℝ) + θ) →
      |∑ p ∈ primeBlockSub θ (m + r),
          Real.cos (f * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ)| ≤ 1 / 400 := by
    intro f hf0 hf1 hfsh
    refine (hcosblock f σ θ (m + r) hf0 hf1 hθ0 hσ).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hK₁, hmono f hf0, hfsh]
  have hbd := hone τ hτ0 hτ1 hτsh
  have hbs := hone ν hν0 hν1 hνsh
  
  have hconv : (∑ p ∈ primeBlockSub θ (m + r),
        (Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
            + Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ)))
          * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ))
      = (∑ p ∈ primeBlockSub θ (m + r),
          Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ))
        + ∑ p ∈ primeBlockSub θ (m + r),
            Real.cos (ν * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hinv1 : ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) = 1 / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
      rw [one_div, ← Real.rpow_neg hp0.le]
      congr 1
      ring
    have hcd : Real.cos ((s₁.im - s₂.im) * Real.log ((p : ℕ) : ℝ))
        = Real.cos (τ * Real.log ((p : ℕ) : ℝ)) := by
      rcases (abs_eq hτ0.le).1 hτeq with h | h
      · rw [h]
      · rw [h, show -τ * Real.log ((p : ℕ) : ℝ) = -(τ * Real.log ((p : ℕ) : ℝ)) by ring,
          Real.cos_neg]
    have hcs : Real.cos ((s₁.im + s₂.im) * Real.log ((p : ℕ) : ℝ))
        = Real.cos (ν * Real.log ((p : ℕ) : ℝ)) := by
      rcases (abs_eq hν0.le).1 hνeq with h | h
      · rw [h]
      · rw [h, show -ν * Real.log ((p : ℕ) : ℝ) = -(ν * Real.log ((p : ℕ) : ℝ)) by ring,
          Real.cos_neg]
    rw [hcd, hcs, hinv1]
    ring
  rw [hconv] at hb
  have htri := abs_add_le (∑ p ∈ primeBlockSub θ (m + r),
      Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ))
    (∑ p ∈ primeBlockSub θ (m + r),
      Real.cos (ν * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ))
  have hκm : blockWeightSize θ (m + r) ≤ 1 / 1000000 :=
    blockWeightSize_le_millionth (by linarith)
  linarith [hb, htri, hbd, hbs, hκm]

lemma driftConstAdd_le {Kd θ : ℝ} (hθ : 0 ≤ θ) :
    driftConstAdd Kd θ
      ≤ 4 * Real.exp 2 + 120 * Real.exp 2 + 4 * blockDriftConst
        + 76 * Real.exp 2 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) + 2 * Kd := by
  have he1 : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hinv : (0 : ℝ) < (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := inv_pos.2 (by linarith)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.exp (-(1 + θ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have h2 : Real.exp (-(θ / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  rw [driftConstAdd]
  have hA : 120 * Real.exp 2 * Real.exp (-(1 + θ)) ≤ 120 * Real.exp 2 * 1 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hB : 76 * Real.exp 2 * (Real.exp 1 * Real.exp (-(θ / 2))
        * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
      ≤ 76 * Real.exp 2 * (Real.exp 1 * 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 he.le) hinv.le
  linarith [hA, hB]

lemma integral_comp_tiltedMeasure₂_congr_cutoff_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {y y' : ℕ} {p : Nat.Primes}
    (hp : p ∈ primesBelowSub y) (hp' : p ∈ primesBelowSub y') {g : ℂ → ℝ}
    (hg : Integrable g (rademacherLaw.tilted fun z =>
      2 * localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) z + 2 * localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) z)) :
    (∫ ω, g (X (p : ℕ) ω)
        ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y s₁ s₂ μ))
      = ∫ ω, g (X (p : ℕ) ω)
          ∂(tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω) y' s₁ s₂ μ) := by
  rw [integral_comp_tiltedMeasure₂_rademacher hX y hs₁ hs₂ hp hg,
    integral_comp_tiltedMeasure₂_rademacher hX y' hs₁ hs₂ hp' hg]

lemma blockMeanAdd₂_congr_cutoff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {y y' : ℕ} {B : Finset Nat.Primes}
    (hB : B ⊆ primesBelowSub y) (hB' : B ⊆ primesBelowSub y') {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    blockMeanAdd₂ X μ y s₁ s₂ w B = blockMeanAdd₂ X μ y' s₁ s₂ w B :=
  Finset.sum_congr rfl fun p hp =>
    integral_comp_tiltedMeasure₂_congr_cutoff_rademacher hX hs₁ hs₂ (hB hp) (hB' hp)
      (integrable_localLogAdd_tilted_pair (norm_prime_cpow_neg_lt_one p.2 hs₁)
        (norm_prime_cpow_neg_lt_one p.2 hs₂) (hw p hp))

lemma blockMatchedVarAdd₂_congr_cutoff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {y y' : ℕ} {B : Finset Nat.Primes}
    (hB : B ⊆ primesBelowSub y) (hB' : B ⊆ primesBelowSub y') {w : Nat.Primes → ℂ}
    (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    blockMatchedVarAdd₂ X μ y s₁ s₂ w B = blockMatchedVarAdd₂ X μ y' s₁ s₂ w B := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have ha₁ := norm_prime_cpow_neg_lt_one p.2 hs₁
  have ha₂ := norm_prime_cpow_neg_lt_one p.2 hs₂
  rw [integral_comp_tiltedMeasure₂_congr_cutoff_rademacher hX hs₁ hs₂ (hB hp) (hB' hp)
      (integrable_localLogAdd_tilted_pair ha₁ ha₂ (hw p hp)),
    integral_comp_tiltedMeasure₂_congr_cutoff_rademacher
      (g := fun z => localLogAdd (w p) z * localLogAdd (w p) z) hX hs₁ hs₂ (hB hp) (hB' hp)
      (integrable_localLogAdd_mul_tilted_pair ha₁ ha₂ (hw p hp) (hw p hp))]

lemma blockMatchedCovAdd_congr_cutoff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {s₁ s₂ : ℂ}
    (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {y y' : ℕ} {B : Finset Nat.Primes}
    (hB : B ⊆ primesBelowSub y) (hB' : B ⊆ primesBelowSub y') {v w : Nat.Primes → ℂ}
    (hv : ∀ p ∈ B, ‖v p‖ ≤ 1 / 5) (hw : ∀ p ∈ B, ‖w p‖ ≤ 1 / 5) :
    blockMatchedCovAdd X μ y s₁ s₂ v w B = blockMatchedCovAdd X μ y' s₁ s₂ v w B := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have ha₁ := norm_prime_cpow_neg_lt_one p.2 hs₁
  have ha₂ := norm_prime_cpow_neg_lt_one p.2 hs₂
  rw [integral_comp_tiltedMeasure₂_congr_cutoff_rademacher
      (g := fun z => localLogAdd (v p) z * localLogAdd (w p) z) hX hs₁ hs₂ (hB hp) (hB' hp)
      (integrable_localLogAdd_mul_tilted_pair ha₁ ha₂ (hv p hp) (hw p hp)),
    integral_comp_tiltedMeasure₂_congr_cutoff_rademacher hX hs₁ hs₂ (hB hp) (hB' hp)
      (integrable_localLogAdd_tilted_pair ha₁ ha₂ (hv p hp)),
    integral_comp_tiltedMeasure₂_congr_cutoff_rademacher hX hs₁ hs₂ (hB hp) (hB' hp)
      (integrable_localLogAdd_tilted_pair ha₁ ha₂ (hw p hp))]

end RMF
end HarperUnit123
