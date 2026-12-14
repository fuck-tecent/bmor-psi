import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart013
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart019
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart021
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart022

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RestrictedFirstMoment -/
section HarperUnit102
open MeasureTheory ProbabilityTheory

namespace RMF

noncomputable def shiftLine (σ t : ℝ) : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I

@[simp] lemma re_shiftLine (σ t : ℝ) : (shiftLine σ t).re = 1 / 2 + σ := by
  simp [shiftLine]

lemma continuous_shiftLine (σ : ℝ) : Continuous (shiftLine σ) := by
  unfold shiftLine
  fun_prop

lemma continuous_cpow_neg_shiftLine {p : ℕ} (hp : 0 < p) (σ : ℝ) :
    Continuous fun t : ℝ => ((p : ℂ)) ^ (-(shiftLine σ t)) := by
  have hp0 : ((p : ℂ)) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    omega
  exact (continuous_shiftLine σ).neg.const_cpow (Or.inl hp0)

variable {Ω' : Type*} [MeasurableSpace Ω']

lemma measurable_blockSum_uncurry {Y : ℕ → Ω' → ℂ}
    (hY : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ))) (σ : ℝ)
    (B : Finset Nat.Primes) :
    Measurable fun q : Ω' × ℝ => ∑ p ∈ B,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1) := by
  refine Finset.measurable_sum _ fun p _ => ?_
  have hrw : (fun q : Ω' × ℝ =>
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1))
      = fun q : Ω' × ℝ => -Real.log ‖1 - Y ((p : Nat.Primes) : ℕ) q.1
          * (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)))‖ := rfl
  rw [hrw]
  have h1 : Measurable fun q : Ω' × ℝ => Y ((p : Nat.Primes) : ℕ) q.1 :=
    (hY p).comp measurable_fst
  have h2 : Measurable fun q : Ω' × ℝ => ((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)) :=
    ((continuous_cpow_neg_shiftLine (p : Nat.Primes).2.pos σ).measurable).comp measurable_snd
  exact (Real.measurable_log.comp ((h1.mul h2).const_sub 1).norm).neg

lemma measurableSet_barrierEvent_uncurry {Y : ℕ → Ω' → ℂ}
    (hY : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ))) (σ : ℝ) (θ : ℝ) (n : ℕ)
    (u v : ℕ → ℝ) :
    MeasurableSet {q : Ω' × ℝ | q.1 ∈ barrierEvent
      (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) ω)) n u v} := by
  have hrw : {q : Ω' × ℝ | q.1 ∈ barrierEvent
      (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) ω)) n u v}
      = ⋂ j ∈ Set.Icc 1 n, {q : Ω' × ℝ | (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1))
            ∈ Set.Icc (u j) (v j)} := by
    ext q
    simp only [Set.mem_setOf_eq, barrierEvent, Set.mem_iInter, Set.mem_Icc, walk,
      Finset.sum_apply]
    constructor
    · intro h j hj
      exact h j hj.1 hj.2
    · intro h j hj1 hj2
      exact h j ⟨hj1, hj2⟩
  rw [hrw]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  have hm : Measurable fun q : Ω' × ℝ => ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1) :=
    Finset.measurable_sum _ fun m _ => measurable_blockSum_uncurry hY σ _
  exact hm measurableSet_Icc

lemma measurableSet_freeStartBarrier {X : ℕ → Ω' → ℝ} (hX : ∀ m, Measurable (X m)) (r n : ℕ)
    (u v : ℕ → ℝ) :
    MeasurableSet {ω | ∀ j, r ≤ j → j ≤ n → walk X j ω ∈ Set.Icc (u j) (v j)} := by
  have hrw : {ω | ∀ j, r ≤ j → j ≤ n → walk X j ω ∈ Set.Icc (u j) (v j)}
      = ⋂ j ∈ Set.Icc r n, (walk X j) ⁻¹' (Set.Icc (u j) (v j)) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
  rw [hrw]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    (measurable_walk_of hX j) measurableSet_Icc

lemma measurableSet_freeStartBarrier_uncurry {Y : ℕ → Ω' → ℂ}
    (hY : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ))) (σ : ℝ) (θ : ℝ) (r n : ℕ)
    (u v : ℕ → ℝ) :
    MeasurableSet {q : Ω' × ℝ | q.1 ∈ {ω | ∀ j, r ≤ j → j ≤ n →
      walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
        ∈ Set.Icc (u j) (v j)}} := by
  have hrw : {q : Ω' × ℝ | q.1 ∈ {ω | ∀ j, r ≤ j → j ≤ n →
      walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
        ∈ Set.Icc (u j) (v j)}}
      = ⋂ j ∈ Set.Icc r n, {q : Ω' × ℝ | (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
          localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1))
            ∈ Set.Icc (u j) (v j)} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Icc, walk, Finset.sum_apply]
    constructor
    · intro h j hj
      exact h j hj.1 hj.2
    · intro h j hj1 hj2
      exact h j ⟨hj1, hj2⟩
  rw [hrw]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  have hm : Measurable fun q : Ω' × ℝ => ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y ((p : Nat.Primes) : ℕ) q.1) :=
    Finset.measurable_sum _ fun m _ => measurable_blockSum_uncurry hY σ _
  exact hm measurableSet_Icc

lemma measure_eq_measure_inter_of_compl_null {μ : Measure Ω'} {G : Set Ω'} (hG : μ Gᶜ = 0)
    (s : Set Ω') : μ s = μ (G ∩ s) := by
  refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
  calc μ s ≤ μ ((G ∩ s) ∪ Gᶜ) := by
        refine measure_mono fun x hx => ?_
        by_cases h : x ∈ G
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr h
    _ ≤ μ (G ∩ s) + μ Gᶜ := measure_union_le _ _
    _ = μ (G ∩ s) := by rw [hG, add_zero]

lemma ae_forall_norm_le_one_finset {X : ℕ → Ω' → ℂ} {ν : Measure ℂ} {μ : Measure Ω'}
    (hX : IsIIDPrimeValues X ν μ) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (B : Finset Nat.Primes) :
    ∀ᵐ ω ∂μ, ∀ p ∈ B, ‖X ((p : Nat.Primes) : ℕ) ω‖ ≤ 1 := by
  refine (Filter.eventually_all_finset _).2 fun p _ => ?_
  have hmeasP : Measurable fun z : ℂ => ‖z‖ ≤ 1 :=
    measurableSet_setOf.1 (measurableSet_le measurable_norm measurable_const)
  exact ((hX.hasLaw ((p : Nat.Primes) : ℕ) p.2).ae_iff hmeasP).2 hν

lemma IsSteinhausRMF.setIntegral_normSq_eq {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y : ℕ) {s : ℂ}
    (hs : 0 < s.re) {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω in A, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ)
      = (tiltedMeasure f y s μ A).toReal * ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ := by
  have hZ0 : (0 : ℝ) < ∫ ω, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ := by
    rw [hf.integral_norm_randomEulerProduct_sq y hs]
    refine Finset.prod_pos fun p hp => ?_
    have h := norm_prime_cpow_neg_lt_one (Nat.prime_of_mem_primesBelow hp) hs
    have h0 : (0 : ℝ) ≤ ‖(p : ℂ) ^ (-s)‖ := norm_nonneg _
    exact inv_pos.2 (by nlinarith)
  have hA0 : (0 : ℝ) ≤ ∫ ω in A, ‖randomEulerProduct f y s ω‖ ^ 2 ∂μ :=
    setIntegral_nonneg hA fun _ _ => by positivity
  rw [hf.tiltedMeasure_apply y hs hA, ENNReal.toReal_ofReal (div_nonneg hA0 hZ0.le)]
  field_simp

lemma IsSteinhausRMF.integral_normSq_shiftLine_eq {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsSteinhausRMF f μ) (y : ℕ) {σ : ℝ}
    (hσ : 0 < 1 / 2 + σ) (t t' : ℝ) :
    (∫ ω, ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2 ∂μ)
      = ∫ ω, ‖randomEulerProduct f y (shiftLine σ t') ω‖ ^ 2 ∂μ := by
  have hs : ∀ r : ℝ, 0 < (shiftLine σ r).re := fun r => by rw [re_shiftLine]; exact hσ
  rw [hf.integral_norm_randomEulerProduct_sq y (hs t),
    hf.integral_norm_randomEulerProduct_sq y (hs t')]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hppos : 0 < p := (Nat.prime_of_mem_primesBelow hp).pos
  rw [Complex.norm_natCast_cpow_of_pos hppos, Complex.norm_natCast_cpow_of_pos hppos,
    Complex.neg_re, Complex.neg_re, re_shiftLine, re_shiftLine]

theorem integral_indicator_le_of_per_height {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [SFinite ν] {L : ℝ → Set Ω'} {g : ℝ → Ω' → ℝ}
    {T : Set ℝ} (hT : MeasurableSet T)
    (hTfin : volume T ≠ ⊤) {K : ℝ}
    (hInt : Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)))
    (hper : ∀ t ∈ T, (∫ ω, Set.indicator (L t) (g t) ω ∂ν) ≤ K * ∫ ω, g 0 ω ∂ν) :
    (∫ t in T, ∫ ω, Set.indicator (L t) (g t) ω ∂ν)
      ≤ (volume T).toReal * K * ∫ ω, g 0 ω ∂ν := by
  have hconst : IntegrableOn (fun _ : ℝ => K * ∫ ω, g 0 ω ∂ν) T := integrableOn_const hTfin
  have hmono := setIntegral_mono_on hInt.integral_prod_right hconst hT hper
  rw [setIntegral_const, smul_eq_mul] at hmono
  calc (∫ t in T, ∫ ω, Set.indicator (L t) (g t) ω ∂ν)
      ≤ (volume T).toReal * (K * ∫ ω, g 0 ω ∂ν) := hmono
    _ = (volume T).toReal * K * ∫ ω, g 0 ω ∂ν := by ring

theorem le_integral_indicator_of_per_height {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [SFinite ν] {L : ℝ → Set Ω'} {g : ℝ → Ω' → ℝ}
    {T : Set ℝ} (hT : MeasurableSet T)
    (hTfin : volume T ≠ ⊤) {K : ℝ}
    (hInt : Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)))
    (hper : ∀ t ∈ T, K * (∫ ω, g 0 ω ∂ν) ≤ ∫ ω, Set.indicator (L t) (g t) ω ∂ν) :
    (volume T).toReal * K * ∫ ω, g 0 ω ∂ν
      ≤ ∫ t in T, ∫ ω, Set.indicator (L t) (g t) ω ∂ν := by
  have hconst : IntegrableOn (fun _ : ℝ => K * ∫ ω, g 0 ω ∂ν) T := integrableOn_const hTfin
  have hmono := setIntegral_mono_on hconst hInt.integral_prod_right hT hper
  rw [setIntegral_const, smul_eq_mul] at hmono
  calc (volume T).toReal * K * ∫ ω, g 0 ω ∂ν
      = (volume T).toReal * (K * ∫ ω, g 0 ω ∂ν) := by ring
    _ ≤ _ := hmono

lemma integrable_uncurry_indicator_normSq {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ0 : 0 < 1 / 2 + σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2})
    {T : Set ℝ} (hTfin : volume T ≠ ⊤) :
    Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) =>
        Set.indicator (L t)
          (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) ω‖ ^ 2) ω)
      (ν.prod (volume.restrict T)) := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hTfin⟩
  have hsre : ∀ t : ℝ, 0 < (shiftLine σ t).re := fun t => by rw [re_shiftLine]; exact hσ0
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  
  have hunit : ∀ᵐ q ∂(ν.prod (volume.restrict T)),
      ∀ p ∈ Nat.primesBelow y, ‖Y p q.1‖ ≤ 1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
    · have hrw : {q : Ω' × ℝ | ∀ p ∈ Nat.primesBelow y, ‖Y p q.1‖ ≤ 1}
          = ⋂ p ∈ Nat.primesBelow y, {q : Ω' × ℝ | ‖Y p q.1‖ ≤ 1} := by
        ext q
        simp
      rw [hrw]
      refine MeasurableSet.biInter (Set.to_countable _) fun p hp => ?_
      exact measurableSet_le
        (((hY.measurable p (Nat.prime_of_mem_primesBelow hp)).comp measurable_fst).norm)
        measurable_const
    · filter_upwards [ae_forall_norm_le_one hY norm_le_one_steinhausLaw y] with ω hω
      exact Filter.Eventually.of_forall fun _ => hω
  have hclosed : (fun q : Ω' × ℝ => Set.indicator (L q.2) (g q.2) q.1)
      =ᵐ[ν.prod (volume.restrict T)] fun q : Ω' × ℝ => Set.indicator {q : Ω' × ℝ | q.1 ∈ L q.2}
        (fun q => ‖∏ p ∈ Nat.primesBelow y,
          (1 - Y p q.1 * ((p : ℂ)) ^ (-(shiftLine σ q.2)))⁻¹‖ ^ 2) q := by
    filter_upwards [hunit] with q hq
    by_cases hmem : q.1 ∈ L q.2
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by exact hmem : q ∈ _)]
      change ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
        (shiftLine σ q.2) q.1‖ ^ 2 = _
      rw [randomEulerProduct_compMult_eq (hsre q.2) hq]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by exact hmem : q ∉ _)]
  have hmeas' : Measurable fun q : Ω' × ℝ => Set.indicator {q : Ω' × ℝ | q.1 ∈ L q.2}
      (fun q => ‖∏ p ∈ Nat.primesBelow y,
        (1 - Y p q.1 * ((p : ℂ)) ^ (-(shiftLine σ q.2)))⁻¹‖ ^ 2) q := by
    refine (Measurable.indicator ?_ hSmeas)
    refine (Finset.measurable_prod _ fun p hp => ?_).norm.pow_const 2
    have h1 : Measurable fun q : Ω' × ℝ => Y p q.1 :=
      (hY.measurable p (Nat.prime_of_mem_primesBelow hp)).comp measurable_fst
    have h2 : Measurable fun q : Ω' × ℝ => ((p : ℂ)) ^ (-(shiftLine σ q.2)) :=
      ((continuous_cpow_neg_shiftLine (Nat.prime_of_mem_primesBelow hp).pos σ).measurable).comp
        measurable_snd
    exact ((h1.mul h2).const_sub 1).inv
  have hAEm : AEStronglyMeasurable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) :=
    (hmeas'.aestronglyMeasurable).congr hclosed.symm
  
  have hslice : ∀ t : ℝ, Integrable (fun ω => Set.indicator (L t) (g t) ω) ν := fun t =>
    ((hf'.integrable_norm_randomEulerProduct_sq y (hsre t)).indicator (hLmeas t)).congr
      (Filter.Eventually.of_forall fun ω => rfl)
  have hnn : ∀ t ω, 0 ≤ Set.indicator (L t) (g t) ω :=
    fun t ω => Set.indicator_nonneg (fun _ _ => by positivity) ω
  have hsliceval : ∀ t : ℝ, (∫ ω, ‖Set.indicator (L t) (g t) ω‖ ∂ν) ≤ ∫ ω, g 0 ω ∂ν := by
    intro t
    have hrw : (fun ω => ‖Set.indicator (L t) (g t) ω‖) = fun ω => Set.indicator (L t) (g t) ω :=
      funext fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ω)]
    rw [hrw, hf'.integral_normSq_shiftLine_eq y hσ0 0 t, integral_indicator (hLmeas t)]
    exact setIntegral_le_integral (hf'.integrable_norm_randomEulerProduct_sq y (hsre t))
      (Filter.Eventually.of_forall fun ω => by positivity)
  have hInt : Integrable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) := by
    refine (integrable_prod_iff' hAEm).2 ⟨Filter.Eventually.of_forall hslice, ?_⟩
    refine Integrable.mono' (integrable_const (∫ ω, g 0 ω ∂ν))
      (hAEm.norm.prod_swap).integral_prod_right' ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => by
      rw [Real.norm_eq_abs]; positivity)]
    exact hsliceval t
  exact hInt

lemma integrable_uncurry_indicator_barrier_normSq {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (y n : ℕ) {ϑ σ : ℝ}
    (hσ0 : 0 < 1 / 2 + σ) (u v : ℕ → ℝ) {T : Set ℝ} (hTfin : volume T ≠ ⊤) :
    Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) =>
        Set.indicator (barrierEvent
            (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
              localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) n u v)
          (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) ω‖ ^ 2) ω)
      (ν.prod (volume.restrict T)) := by
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  exact integrable_uncurry_indicator_normSq hY y hσ0
    (fun t => barrierEvent (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) n u v)
    (fun t => measurableSet_barrierEvent (fun m => Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hYm p)) _ _ _)
    (measurableSet_barrierEvent_uncurry hYm σ _ _ _ _) hTfin

theorem exists_setIntegral_restricted_normSq_le_of_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (D n₀ : ℕ) (x₀ a₀ A : ℝ), 4 ≤ D ∧ 0 < A ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          n₀ ≤ harperBlockCount D x - r →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x → |hf j| ≤ 10 * Real.log j) →
            (∫ ω in {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ)) (a + (j : ℝ) + hf j)},
                ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν)
              ≤ A * min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - r))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := by
  obtain ⟨D, n₀, x₀, a₀, A, hD, hA, H⟩ :=
    exists_const_freeStart_barrier_harper_le_of_le E₀ hE₀
  refine ⟨D, n₀, max x₀ (Real.exp (3 * (E₀ + 1))), a₀, A, hD, hA, ?_⟩
  intro Ω' _ Y ν hY x σ η a r s hf hx hres hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra hn₀ hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe3 : Real.exp (3 * (E₀ + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe3
  have hL3 : 3 * (E₀ + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe3
  have hσb : |σ| ≤ 1 / 3 :=
    abs_le_one_third_of_mul_log_le (by linarith) (by linarith) hσ
  have hs : 0 < s.re := by
    rw [hres]
    have h := abs_le.1 hσb
    linarith [h.1]
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hXmeas : ∀ m, Measurable fun ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := fun m =>
    Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)
  have hAm : MeasurableSet {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x →
      walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
        ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ)) (a + (j : ℝ) + hf j)} :=
    measurableSet_freeStartBarrier hXmeas _ _ _ _
  have hprop := H Ω' Y ν hY x σ η a r s hf hxx₀ hres hσ0 hη0 hηE hσ ha ha1 hr1 hrn
    hra hn₀ hhf
  have hZ0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
      (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := integral_nonneg fun ω => by positivity
  rw [hf'.setIntegral_normSq_eq (⌊x⌋₊ + 1) hs hAm]
  exact mul_le_mul_of_nonneg_right hprop hZ0

theorem exists_integral_restricted_normSq_le_of_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (D n₀ : ℕ) (x₀ a₀ A : ℝ), 4 ≤ D ∧ 0 < A ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          n₀ ≤ harperBlockCount D x - r →
          MeasurableSet T → volume T ≠ ⊤ →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x → |hf j| ≤ 10 * Real.log j) →
            (∫ ω, (∫ t in T, Set.indicator {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ)) (a + (j : ℝ) + hf j)}
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν)
              ≤ (volume T).toReal
                  * (A * min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - r)))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν := by
  obtain ⟨D, n₀, x₀, a₀, A, hD, hA, H⟩ :=
    exists_setIntegral_restricted_normSq_le_of_le E₀ hE₀
  refine ⟨D, n₀, max x₀ (Real.exp (3 * (E₀ + 1))), a₀, A, hD, hA, ?_⟩
  intro Ω' _ Y ν hY x σ η a r T hf hx hσnn hη0 hηE hσ ha ha1 hr1 hrn hra hn₀ hT hTfin
    hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe3 : Real.exp (3 * (E₀ + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe3
  have hL3 : 3 * (E₀ + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe3
  have hσb : |σ| ≤ 1 / 3 :=
    abs_le_one_third_of_mul_log_le (by linarith) (by linarith) hσ
  have hσ0 : (0 : ℝ) < 1 / 2 + σ := by
    have h := abs_le.1 hσb
    linarith [h.1]
  have hsre : ∀ t : ℝ, 0 < (shiftLine σ t).re := fun t => by rw [re_shiftLine]; exact hσ0
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  set y : ℕ := ⌊x⌋₊ + 1 with hydef
  set n : ℕ := harperBlockCount D x with hndef
  set L : ℝ → Set Ω' := fun t => {ω | ∀ j, r ≤ j → j ≤ n →
    walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
      ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ)) (a + (j : ℝ) + hf j)} with hLdef
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  have hLmeas : ∀ t, MeasurableSet (L t) := fun t =>
    measurableSet_freeStartBarrier (fun m => Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hYm p)) _ _ _ _
  have hInt : Integrable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) := by
    rw [hLdef, hgdef]
    exact integrable_uncurry_indicator_normSq hY y hσ0
      (fun t => {ω | ∀ j, r ≤ j → j ≤ n →
        walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
          localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
          ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ)) (a + (j : ℝ) + hf j)})
      (fun t => measurableSet_freeStartBarrier (fun m => Finset.measurable_sum _ fun p _ =>
        (measurable_localLog _).comp (hYm p)) _ _ _ _)
      (measurableSet_freeStartBarrier_uncurry hYm σ _ _ _ _ _) hTfin
  rw [integral_integral_swap hInt]
  have hper : ∀ t ∈ T, (∫ ω, Set.indicator (L t) (g t) ω ∂ν)
      ≤ A * min 1 (a / Real.sqrt ((n : ℝ) - r)) * ∫ ω, g 0 ω ∂ν := by
    intro t _
    have h := H Ω' Y ν hY x σ η a r (shiftLine σ t) hf hxx₀ (re_shiftLine σ t) hσnn hη0
      hηE hσ ha ha1 hr1 hrn hra hn₀ hhf
    rw [hf'.integral_normSq_shiftLine_eq y hσ0 0 t, integral_indicator (hLmeas t)]
    exact h
  exact integral_indicator_le_of_per_height hT hTfin hInt hper

theorem le_setIntegral_restricted_normSq_of_harper.{u} {D₀ : ℕ} {a₀ α A : ℝ}
    (H :
      ∀ D : ℕ, D₀ ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
          |σ| * Real.log x ≤ η → a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ))
                ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - blockSlope 125 * j)
                      (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - blockSlope 125 * j)
                      (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ))) :
    ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (x σ η a : ℝ) (s : ℂ) (hf : ℕ → ℝ),
        x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
        |σ| * Real.log x ≤ η → a₀ ≤ a →
        (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
          α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))
              * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν
            ≤ ∫ ω in barrierEvent
                  (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                  (harperBlockCount D x - d)
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j),
                ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := by
  intro D hDD d E₀ hE₀ hEd
  obtain ⟨x₀, H⟩ := H D hDD d
  refine ⟨max x₀ (Real.exp (3 * (E₀ + 1))), ?_⟩
  intro Ω' _ Y ν hY x σ η a s hf hx hres hσ0 hη0 hηE hσ ha hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe3 : Real.exp (3 * (E₀ + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe3
  have hL3 : 3 * (E₀ + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe3
  have hσb : |σ| ≤ 1 / 3 :=
    abs_le_one_third_of_mul_log_le (by linarith) (by linarith) hσ
  have hs : 0 < s.re := by
    rw [hres]
    have h := abs_le.1 hσb
    linarith [h.1]
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  
  have hXmeas : ∀ m, Measurable fun ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := fun m =>
    Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)
  have hA : MeasurableSet (barrierEvent
      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
      (harperBlockCount D x - d)
      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j)) :=
    measurableSet_barrierEvent hXmeas _ _ _
  
  have hprop :=
    (H Ω' Y ν hY x σ η a s hf hxx₀ hres hσ0 hη0 (le_trans hηE hEd) hσ ha hhf).1
  have hZ0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
      (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := integral_nonneg fun ω => by positivity
  rw [hf'.setIntegral_normSq_eq (⌊x⌋₊ + 1) hs hA]
  exact mul_le_mul_of_nonneg_right hprop hZ0

theorem exists_le_setIntegral_restricted_normSq_of_top :
    ∃ (D₀ : ℕ) (a₀ α : ℝ), 4 ≤ D₀ ∧ 0 < α ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν
              ≤ ∫ ω in barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j),
                  ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := by
  obtain ⟨D₀, a₀, α, A, hD, hα, hA, H⟩ := exists_const_proposition5_harper_of_top
  exact ⟨D₀, a₀, α, hD, hα,
    le_setIntegral_restricted_normSq_of_harper H⟩

theorem le_integral_restricted_normSq_of_setIntegral.{u} {D₀ : ℕ} {a₀ α : ℝ}
    (H :
      ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν
              ≤ ∫ ω in barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j),
                  ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν) :
    ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (x σ η a : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
        x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η → a₀ ≤ a →
        MeasurableSet T → volume T ≠ ⊤ →
        (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
          (volume T).toReal * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
              * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν
            ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                  (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                  (harperBlockCount D x - d)
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν := by
  intro D hDD d E₀ hE₀ hEd
  obtain ⟨x₀, H⟩ := H D hDD d E₀ hE₀ hEd
  refine ⟨max x₀ (Real.exp (3 * (E₀ + 1))), ?_⟩
  intro Ω' _ Y ν hY x σ η a T hf hx hσnn hη0 hηE hσ ha hT hTfin hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe3 : Real.exp (3 * (E₀ + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe3
  have hL3 : 3 * (E₀ + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe3
  have hσb : |σ| ≤ 1 / 3 :=
    abs_le_one_third_of_mul_log_le (by linarith) (by linarith) hσ
  have hσ0 : (0 : ℝ) < 1 / 2 + σ := by
    have h := abs_le.1 hσb
    linarith [h.1]
  have hsre : ∀ t : ℝ, 0 < (shiftLine σ t).re := fun t => by rw [re_shiftLine]; exact hσ0
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hTfin⟩
  set y : ℕ := ⌊x⌋₊ + 1 with hydef
  set n : ℕ := harperBlockCount D x - d with hndef
  set L : ℝ → Set Ω' := fun t => barrierEvent
    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) n
    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j) with hLdef
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  have hLmeas : ∀ t, MeasurableSet (L t) := fun t =>
    measurableSet_barrierEvent (fun m => Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hYm p)) _ _ _
  have hInt : Integrable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) := by
    rw [hLdef, hgdef]
    exact integrable_uncurry_indicator_barrier_normSq hY y n hσ0 _ _ hTfin
  
  rw [integral_integral_swap hInt]
  have hper : ∀ t ∈ T, α * min 1 (a / Real.sqrt n) * (∫ ω, g 0 ω ∂ν)
      ≤ ∫ ω, Set.indicator (L t) (g t) ω ∂ν := by
    intro t _
    have h := H Ω' Y ν hY x σ η a (shiftLine σ t) hf hxx₀ (re_shiftLine σ t) hσnn hη0
      hηE hσ ha hhf
    rw [hf'.integral_normSq_shiftLine_eq y hσ0 0 t, integral_indicator (hLmeas t)]
    exact h
  exact le_integral_indicator_of_per_height hT hTfin hInt hper

theorem exists_le_integral_restricted_normSq_of_top :
    ∃ (D₀ : ℕ) (a₀ α : ℝ), 4 ≤ D₀ ∧ 0 < α ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (volume T).toReal * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν := by
  obtain ⟨D₀, a₀, α, hD, hα, H⟩ := exists_le_setIntegral_restricted_normSq_of_top
  exact ⟨D₀, a₀, α, hD, hα,
    le_integral_restricted_normSq_of_setIntegral H⟩

theorem exists_setIntegral_restricted_normSq_le_of_top :
    ∃ (D n₀ : ℕ) (a₀ A : ℝ), 4 ≤ D ∧ 0 < A ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          2 * d ≤ harperBlockCount D x - r → n₀ ≤ harperBlockCount D x - r - d →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (∫ ω in {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ)) (a + (j : ℝ) + hf j)},
                ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν)
              ≤ A * min 1 (a / Real.sqrt ((((harperBlockCount D x - d : ℕ) : ℝ)) - r))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := by
  obtain ⟨D, n₀, a₀, A, hD, hA, H⟩ := exists_const_freeStart_barrier_harper_le_of_top
  refine ⟨D, n₀, a₀, A, hD, hA, ?_⟩
  intro d E₀ hE₀ hEd
  obtain ⟨x₀, H⟩ := H d E₀ hE₀ hEd
  refine ⟨max x₀ (Real.exp (3 * (E₀ + 1))), ?_⟩
  intro Ω' _ Y ν hY x σ η a r s hf hx hres hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra hdn hn₀
    hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe3 : Real.exp (3 * (E₀ + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe3
  have hL3 : 3 * (E₀ + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe3
  have hσb : |σ| ≤ 1 / 3 :=
    abs_le_one_third_of_mul_log_le (by linarith) (by linarith) hσ
  have hs : 0 < s.re := by
    rw [hres]
    have h := abs_le.1 hσb
    linarith [h.1]
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hXmeas : ∀ m, Measurable fun ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := fun m =>
    Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)
  have hAm : MeasurableSet {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
      walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
        ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ)) (a + (j : ℝ) + hf j)} :=
    measurableSet_freeStartBarrier hXmeas _ _ _ _
  have hprop := H Ω' Y ν hY x σ η a r s hf hxx₀ hres hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra
    hdn hn₀ hhf
  have hZ0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
      (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := integral_nonneg fun ω => by positivity
  rw [hf'.setIntegral_normSq_eq (⌊x⌋₊ + 1) hs hAm]
  exact mul_le_mul_of_nonneg_right hprop hZ0

theorem exists_integral_restricted_normSq_le_of_top :
    ∃ (D n₀ : ℕ) (a₀ A : ℝ), 4 ≤ D ∧ 0 < A ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          2 * d ≤ harperBlockCount D x - r → n₀ ≤ harperBlockCount D x - r - d →
          MeasurableSet T → volume T ≠ ⊤ →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (∫ ω, (∫ t in T, Set.indicator {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ)) (a + (j : ℝ) + hf j)}
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν)
              ≤ (volume T).toReal
                  * (A * min 1 (a / Real.sqrt ((((harperBlockCount D x - d : ℕ) : ℝ)) - r)))
                * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν := by
  obtain ⟨D, n₀, a₀, A, hD, hA, H⟩ := exists_setIntegral_restricted_normSq_le_of_top
  refine ⟨D, n₀, a₀, A, hD, hA, ?_⟩
  intro d E₀ hE₀ hEd
  obtain ⟨x₀, H⟩ := H d E₀ hE₀ hEd
  refine ⟨max x₀ (Real.exp (3 * (E₀ + 1))), ?_⟩
  intro Ω' _ Y ν hY x σ η a r T hf hx hσnn hη0 hηE hσ ha ha1 hr1 hrn hra hdn hn₀ hT
    hTfin hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe3 : Real.exp (3 * (E₀ + 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe3
  have hL3 : 3 * (E₀ + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe3
  have hσb : |σ| ≤ 1 / 3 :=
    abs_le_one_third_of_mul_log_le (by linarith) (by linarith) hσ
  have hσ0 : (0 : ℝ) < 1 / 2 + σ := by
    have h := abs_le.1 hσb
    linarith [h.1]
  have hsre : ∀ t : ℝ, 0 < (shiftLine σ t).re := fun t => by rw [re_shiftLine]; exact hσ0
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  set y : ℕ := ⌊x⌋₊ + 1 with hydef
  set n : ℕ := harperBlockCount D x - d with hndef
  set L : ℝ → Set Ω' := fun t => {ω | ∀ j, r ≤ j → j ≤ n →
    walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
      ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ)) (a + (j : ℝ) + hf j)} with hLdef
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  have hLmeas : ∀ t, MeasurableSet (L t) := fun t =>
    measurableSet_freeStartBarrier (fun m => Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hYm p)) _ _ _ _
  have hInt : Integrable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) := by
    rw [hLdef, hgdef]
    exact integrable_uncurry_indicator_normSq hY y hσ0
      (fun t => {ω | ∀ j, r ≤ j → j ≤ n →
        walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
          localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω)) j ω
          ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ)) (a + (j : ℝ) + hf j)})
      (fun t => measurableSet_freeStartBarrier (fun m => Finset.measurable_sum _ fun p _ =>
        (measurable_localLog _).comp (hYm p)) _ _ _ _)
      (measurableSet_freeStartBarrier_uncurry hYm σ _ _ _ _ _) hTfin
  rw [integral_integral_swap hInt]
  have hper : ∀ t ∈ T, (∫ ω, Set.indicator (L t) (g t) ω ∂ν)
      ≤ A * min 1 (a / Real.sqrt ((n : ℝ) - r)) * ∫ ω, g 0 ω ∂ν := by
    intro t _
    have h := H Ω' Y ν hY x σ η a r (shiftLine σ t) hf hxx₀ (re_shiftLine σ t) hσnn hη0
      hηE hσ ha ha1 hr1 hrn hra hdn hn₀ hhf
    rw [hf'.integral_normSq_shiftLine_eq y hσ0 0 t, integral_indicator (hLmeas t)]
    exact h
  exact integral_indicator_le_of_per_height hT hTfin hInt hper

end RMF
end HarperUnit102

/- Source: RMF.Probability.RestrictedChaos -/
section HarperUnit103
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

lemma le_add_sum_add_of_le_add_mul {Z : ℝ} {R I : ℕ → ℝ} (hZ : 0 ≤ Z)
    (hI0 : ∀ j, 0 ≤ I j) (hI1 : ∀ j, I j ≤ 1) (hstep : ∀ j, Z ≤ R j + I j * Z)
    (r m : ℕ) (hrm : r ≤ m) :
    Z ≤ R r + (∑ j ∈ Finset.Ico r m, I j * R (j + 1)) + I m * Z := by
  refine Nat.le_induction ?_ ?_ m hrm
  · simpa using hstep r
  · intro m hrm ih
    have h1 : I m * Z ≤ I m * (R (m + 1) + I (m + 1) * Z) :=
      mul_le_mul_of_nonneg_left (hstep (m + 1)) (hI0 m)
    have hnn : (0 : ℝ) ≤ I (m + 1) * Z := mul_nonneg (hI0 (m + 1)) hZ
    have h2 : I m * (I (m + 1) * Z) ≤ I (m + 1) * Z := by nlinarith [hI1 m]
    rw [Finset.sum_Ico_succ_top hrm]
    linarith

end RMF
end HarperUnit103

/- Source: RMF.Probability.RademacherBlockShift -/
section HarperUnit104
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

theorem exists_const_freeStart_barrier_le_rademacher_of_cutoff :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ C B Tsh : ℝ), 0 < C ∧ 20 ≤ B ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (ϑ σ a : ℝ) (n r y : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → blockCutoff ϑ n ≤ y → s.re = 1 / 2 + σ → 0 < s.re →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 / 10 →
          0 < 2 * s.im → (2 * s.im) ^ 2 ≤ Real.exp ϑ → Tsh ≤ 2 * s.im * Real.exp ϑ →
          a₀ ≤ a → 1 ≤ a → n₀ ≤ n - r → 1 ≤ r → r ≤ n → (r : ℝ) ≤ a / 4 + 1 →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                (y) s ν)
                {ω | ∀ j, r ≤ j → j ≤ n →
                  walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - B * (j : ℝ)) (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt ((n : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, B, Tsh, hα, hA, hB, hTsh, H⟩ :=
    exists_const_proposition5_rademacher_of_cutoff
  have hB0 : (0 : ℝ) < B := by linarith only [hB]
  refine ⟨ϑ₀, n₀, a₀, A * (29 + 2 * B), B, Tsh, by positivity, hB, hTsh, ?_⟩
  intro Ω' _ Y ν hY ϑ σ a n r y s hf hϑ hy hres hspos hσ hτ0 hτsq hT ha₀ ha1 hn₀ hr1 hrn hra hhf
  haveI := isProbabilityMeasure_tiltedMeasure_rademacher hY (y) hspos
  set a' := shiftedHeight a B hf r with ha'def
  have hc : (0 : ℝ) ≤ B := by linarith only [hB]
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hscale : blockScale (ϑ + r) (n - r + 1) = blockScale ϑ (n + 1) := by
    rw [← blockScale_add, show n - r + 1 + r = n + 1 from by omega]
  have ha'0 : a ≤ a' := by
    rw [ha'def, shiftedHeight]
    have h1 : (0 : ℝ) ≤ (B + 1) * (r : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ |hf r| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ Real.log (1 + (r : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  
  have hexpr : Real.exp ϑ ≤ Real.exp (ϑ + (r : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have hp1 : ϑ₀ ≤ ϑ + (r : ℝ) := by linarith
  have hp2 : |σ| * Real.log (blockScale (ϑ + r) (n - r + 1)) ≤ 1 / 10 := by
    rw [hscale]; exact hσ
  have hp3 : a₀ ≤ a' := by linarith
  have hpsq : (2 * s.im) ^ 2 ≤ Real.exp (ϑ + (r : ℝ)) := le_trans hτsq hexpr
  have hpT : Tsh ≤ 2 * s.im * Real.exp (ϑ + (r : ℝ)) :=
    le_trans hT (mul_le_mul_of_nonneg_left hexpr (by linarith))
  have hp4 : ∀ j : ℕ, 1 ≤ j → j ≤ n - r →
      |(fun m : ℕ => 10 * Real.log m) j| ≤ 10 * Real.log j := by
    intro j hj1 _
    have hl : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
    simp only
    rw [abs_of_nonneg (by linarith)]
  have hy' : blockCutoff (ϑ + r) (n - r) ≤ y :=
    le_of_eq_of_le (blockCutoff_add hrn) hy
  have hP5 := (H Ω' Y ν hY (ϑ + r) σ a' (n - r) y s (fun m => 10 * Real.log m)
    hp1 hy' hres hp2 hτ0 hpsq hpT hp3 hn₀ hp4).2
  rw [Nat.cast_sub hrn] at hP5
  
  have hXshift : (fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ (m + r),
        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
      = fun m ω => ∑ p ∈ primeBlockSub (ϑ + r) m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := by
    funext m
    rw [primeBlockSub_add]
  have hsub := freeStart_subset_barrierEvent (X := fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ m,
    localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (a := a) (c := B) (hf := hf) hrn hhf
  rw [hXshift] at hsub
  have hmono := measure_mono (μ := tiltedMeasure
    (fun ω => squarefreeExtension fun p => Y p ω) (y) s ν) hsub
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hmono) hP5) ?_
  
  have hheight : a' ≤ (29 + 2 * B) * a :=
    shiftedHeight_le ha1 hc hr1 hra (hhf r hr1 hrn)
  have hK : (1 : ℝ) ≤ 29 + 2 * B := by linarith
  have hsq : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) - r) := Real.sqrt_nonneg _
  have hdiv : a' / Real.sqrt ((n : ℝ) - r)
      ≤ (29 + 2 * B) * (a / Real.sqrt ((n : ℝ) - r)) := by
    rw [← mul_div_assoc]
    gcongr
  have h1 := min_one_le_mul_min_one hK hdiv
  calc A * min 1 (a' / Real.sqrt ((n : ℝ) - r))
      ≤ A * ((29 + 2 * B) * min 1 (a / Real.sqrt ((n : ℝ) - r))) :=
        mul_le_mul_of_nonneg_left h1 hA.le
    _ = A * (29 + 2 * B) * min 1 (a / Real.sqrt ((n : ℝ) - r)) := by ring

end RMF
end HarperUnit104
