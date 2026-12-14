import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart028
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart033

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RestrictedSecondMoment.Ranges -/
section HarperUnit126
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

lemma sum_blockPair_Ico_eq_sum_localTilt₂ {Ω' : Type*} {Y : ℕ → Ω' → ℂ} (θ : ℝ) {a b : ℕ}
    (hab : a ≤ b) (s₁ s₂ : ℂ) (ω : Ω') :
    (∑ m ∈ Finset.Ico a b,
        (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))
      = ∑ p ∈ primesBelowSub (⌊blockScale θ b⌋₊ + 1) \ primesBelowSub (⌊blockScale θ a⌋₊ + 1),
          localTilt₂ s₁ s₂ p (Y ((p : Nat.Primes) : ℕ) ω) := by
  classical
  rw [← biUnion_primeBlockSub_Ico_eq_sdiff θ hab,
    Finset.sum_biUnion fun i _ j _ hij => pairwise_disjoint_primeBlockSub θ hij]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [blockPair_fst, blockPair_snd]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by simp [localTilt₂, localTilt]

theorem integral_indicator_exp_eq_tilted_mul {ν : Measure Ω} [IsProbabilityMeasure ν]
    {g : Ω → ℝ} (hint : Integrable (fun ω => Real.exp (g ω)) ν)
    {R : Set Ω} (hR : MeasurableSet R) :
    (∫ ω, Set.indicator R (fun ω => Real.exp (g ω)) ω ∂ν)
      = (ν.tilted g R).toReal * ∫ ω, Real.exp (g ω) ∂ν := by
  have hZ : (0 : ℝ) < ∫ ω, Real.exp (g ω) ∂ν := integral_exp_pos hint
  have hR0 : (0 : ℝ) ≤ ∫ ω in R, Real.exp (g ω) ∂ν :=
    setIntegral_nonneg hR fun _ _ => (Real.exp_pos _).le
  rw [integral_indicator hR, tilted_apply_eq_ofReal_integral' _ hR, integral_div,
    ENNReal.toReal_ofReal (div_nonneg hR0 hZ.le), div_mul_cancel₀ _ hZ.ne']

noncomputable def augBlock (θ : ℝ) : ℕ → Finset Nat.Primes
  | 0 => primesBelowSub (⌊blockScale θ 0⌋₊ + 1)
  | m + 1 => primeBlockSub θ m

lemma disjoint_primesBelowSub_primeBlockSub (θ : ℝ) (m : ℕ) :
    Disjoint (primesBelowSub (⌊blockScale θ 0⌋₊ + 1)) (primeBlockSub θ m) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hp'
  rw [primeBlockSub_eq_sdiff, Finset.mem_sdiff] at hp'
  exact hp'.2 (primesBelowSub_floor_mono (Nat.zero_le m) hp)

lemma pairwise_disjoint_augBlock (θ : ℝ) :
    Pairwise fun i j => Disjoint (augBlock θ i) (augBlock θ j) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd rfl hij
    | succ n => exact disjoint_primesBelowSub_primeBlockSub θ n
  | succ m =>
    cases j with
    | zero => exact (disjoint_primesBelowSub_primeBlockSub θ m).symm
    | succ n => exact pairwise_disjoint_primeBlockSub θ fun h => hij (by omega)

noncomputable def blockPairAug {Ω' : Type*} (θ : ℝ) (s₁ s₂ : ℂ) (Y : ℕ → Ω' → ℂ) :
    ℕ → Ω' → ℝ × ℝ := fun m ω =>
  (∑ p ∈ augBlock θ m,
      localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
    ∑ p ∈ augBlock θ m,
      localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω))

@[simp] lemma blockPairAug_succ {Ω' : Type*} (θ : ℝ) (s₁ s₂ : ℂ) (Y : ℕ → Ω' → ℂ) (m : ℕ) :
    blockPairAug θ s₁ s₂ Y (m + 1) = blockPair θ s₁ s₂ Y m := rfl

lemma measurable_blockPairAug {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ) (s₁ s₂ : ℂ) (m : ℕ) :
    Measurable (blockPairAug θ s₁ s₂ Y m) := by
  refine Measurable.prodMk ?_ ?_ <;>
    exact Finset.measurable_sum _ fun p _ =>
      (measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)

lemma iIndepFun_blockPairAug {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ) (s₁ s₂ : ℂ) :
    iIndepFun (blockPairAug θ s₁ s₂ Y) ν := by
  have h := iIndepFun_finsetSum_of_pairwiseDisjoint
    (f := fun (p : Nat.Primes) (ω : Ω') =>
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
    (fun p => ((measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)).prodMk
      ((measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)))
    (hY.iIndep.comp
      (fun (p : Nat.Primes) (z : ℂ) => (localLog (((p : ℕ) : ℂ) ^ (-s₁)) z,
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) z))
      fun _ => (measurable_localLog _).prodMk (measurable_localLog _))
    (S := augBlock θ) (pairwise_disjoint_augBlock θ)
  have heq : (fun m (ω : Ω') => ∑ p ∈ augBlock θ m,
        (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
          localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
      = blockPairAug θ s₁ s₂ Y := by
    funext m
    exact sum_pair_eq _ _
  rwa [heq] at h

lemma biUnion_augBlock_eq (θ : ℝ) (j : ℕ) :
    (Finset.range (j + 1)).biUnion (augBlock θ)
      = primesBelowSub (⌊blockScale θ j⌋₊ + 1) := by
  classical
  induction j with
  | zero =>
    rw [Finset.range_one, Finset.singleton_biUnion]
    rfl
  | succ j ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    change primeBlockSub θ j ∪ primesBelowSub (⌊blockScale θ j⌋₊ + 1) = _
    rw [primeBlockSub_eq_sdiff]
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, _⟩ | h1)
      · exact h1
      · exact primesBelowSub_floor_mono (Nat.le_succ j) h1
    · intro h1
      by_cases hj : p ∈ primesBelowSub (⌊blockScale θ j⌋₊ + 1)
      · exact Or.inr hj
      · exact Or.inl ⟨h1, hj⟩

lemma sum_blockPairAug_range_eq_sum_localTilt₂ {Ω' : Type*} {Y : ℕ → Ω' → ℂ} (θ : ℝ) (j : ℕ)
    (s₁ s₂ : ℂ) (ω : Ω') :
    (∑ m ∈ Finset.range (j + 1),
        (2 * (blockPairAug θ s₁ s₂ Y m ω).1 + 2 * (blockPairAug θ s₁ s₂ Y m ω).2))
      = ∑ p ∈ primesBelowSub (⌊blockScale θ j⌋₊ + 1),
          localTilt₂ s₁ s₂ p (Y ((p : Nat.Primes) : ℕ) ω) := by
  classical
  rw [← biUnion_augBlock_eq θ j,
    Finset.sum_biUnion fun i _ k _ hik => pairwise_disjoint_augBlock θ hik]
  refine Finset.sum_congr rfl fun m _ => ?_
  change 2 * (∑ p ∈ augBlock θ m, localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω))
      + 2 * (∑ p ∈ augBlock θ m, localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω))
    = _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by simp [localTilt₂, localTilt]

lemma shiftExtend_blockPairAug {Ω' : Type*} {Y : ℕ → Ω' → ℂ} (θ : ℝ) (s₁ s₂ : ℂ) (r n : ℕ)
    (ω : Ω') :
    (shiftExtend (r + 1) n fun p : ↑(Finset.Ico (r + 1) (r + 1 + n)) =>
        blockPairAug θ s₁ s₂ Y (p : ℕ) ω)
      = shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) => blockPair θ s₁ s₂ Y (p : ℕ) ω := by
  funext m
  by_cases h : m + r ∈ Finset.Ico r (r + n)
  · have h' : m + (r + 1) ∈ Finset.Ico (r + 1) (r + 1 + n) := by
      rw [Finset.mem_Ico] at h ⊢
      omega
    simp only [shiftExtend, dif_pos h, dif_pos h']
    change blockPairAug θ s₁ s₂ Y (m + (r + 1)) ω = blockPair θ s₁ s₂ Y (m + r) ω
    rw [show m + (r + 1) = m + r + 1 by ring]
    rfl
  · have h' : m + (r + 1) ∉ Finset.Ico (r + 1) (r + 1 + n) := by
      rw [Finset.mem_Ico] at h ⊢
      omega
    simp only [shiftExtend, dif_neg h, dif_neg h']

lemma iIndepFun_blockPairAug_of {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℕ → Ω' → ℂ}
    (ν' : Measure Ω') (hm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)))
    (hi : iIndepFun (fun p : Nat.Primes => Y ((p : Nat.Primes) : ℕ)) ν') (θ : ℝ) (s₁ s₂ : ℂ) :
    iIndepFun (blockPairAug θ s₁ s₂ Y) ν' := by
  have h := iIndepFun_finsetSum_of_pairwiseDisjoint
    (f := fun (p : Nat.Primes) (ω : Ω') =>
      (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
    (fun p => ((measurable_localLog _).comp (hm p)).prodMk ((measurable_localLog _).comp (hm p)))
    (hi.comp
      (fun (p : Nat.Primes) (z : ℂ) => (localLog (((p : ℕ) : ℂ) ^ (-s₁)) z,
        localLog (((p : ℕ) : ℂ) ^ (-s₂)) z))
      fun _ => (measurable_localLog _).prodMk (measurable_localLog _))
    (S := augBlock θ) (pairwise_disjoint_augBlock θ)
  have heq : (fun m (ω : Ω') => ∑ p ∈ augBlock θ m,
        (localLog (((p : ℕ) : ℂ) ^ (-s₁)) (Y ((p : Nat.Primes) : ℕ) ω),
          localLog (((p : ℕ) : ℂ) ^ (-s₂)) (Y ((p : Nat.Primes) : ℕ) ω)))
      = blockPairAug θ s₁ s₂ Y := by
    funext m
    exact sum_pair_eq _ _
  rwa [heq] at h

theorem measure_tilted_quotient_eq_tiltedMeasure₂ {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N k r n : ℕ} (hkN : k + 1 ≤ N + 1)
    (hkr : k < r) (u₁' v₁' u₂' v₂' : ℕ → ℝ) :
    ν.tilted (fun ω => ∑ m ∈ Finset.Ico (k + 1) (N + 1),
          (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))
        (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
      = tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ s₂ ν
          (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂') := by
  classical
  haveI := hY.isProbabilityMeasure
  have hTS : primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1)
      ⊆ primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1) := primesBelowSub_floor_mono hkN
  have hS₁S : primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1)
        \ primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1)
      ⊆ primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1) := Finset.sdiff_subset
  have hdiff : primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1)
        \ (primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1)
          \ primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1))
      = primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1) := Finset.sdiff_sdiff_eq_self hTS
  have hexp : (fun ω => ∑ m ∈ Finset.Ico (k + 1) (N + 1),
        (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))
      = fun ω => ∑ p ∈ primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1)
            \ primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1),
          localTilt₂ s₁ s₂ p (Y ((p : Nat.Primes) : ℕ) ω) := by
    funext ω
    exact sum_blockPair_Ico_eq_sum_localTilt₂ θ hkN s₁ s₂ ω
  
  have hprimes : iIndepFun (fun p : Nat.Primes => Y ((p : Nat.Primes) : ℕ))
      (ν.tilted fun ω => ∑ p ∈ primesBelowSub (⌊blockScale θ (N + 1)⌋₊ + 1)
          \ primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1),
        localTilt₂ s₁ s₂ p (Y ((p : Nat.Primes) : ℕ) ω)) :=
    iIndepFun_tilted_finsetSum (𝓧 := fun _ : Nat.Primes => ℂ)
      (X := fun p : Nat.Primes => Y ((p : Nat.Primes) : ℕ)) (g := localTilt₂ s₁ s₂)
      hY.iIndep (fun p => hY.measurable ((p : Nat.Primes) : ℕ) p.2)
      (fun p => measurable_localTilt₂ s₁ s₂ p)
      (fun p _ => integrable_exp_localTilt₂ hY p hs₁ hs₂)
  have hAug := indepFun_barrierShift_lowBlocks
    (iIndepFun_blockPairAug_of _ (fun p => hY.measurable ((p : Nat.Primes) : ℕ) p.2)
      hprimes θ s₁ s₂)
    (measurable_blockPairAug hY θ s₁ s₂) (n := n) (r := r + 1) (k := k + 1) (by omega)
  have hfun1 : (fun ω => shiftExtend (r + 1) n fun p : ↑(Finset.Ico (r + 1) (r + 1 + n)) =>
        blockPairAug θ s₁ s₂ Y (p : ℕ) ω)
      = fun ω => shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) =>
        blockPair θ s₁ s₂ Y (p : ℕ) ω := by
    funext ω
    exact shiftExtend_blockPairAug θ s₁ s₂ r n ω
  have hfun2 : (fun ω => ∑ m ∈ Finset.range (k + 1 + 1),
        (2 * (blockPairAug θ s₁ s₂ Y m ω).1 + 2 * (blockPairAug θ s₁ s₂ Y m ω).2))
      = fun ω => ∑ p ∈ primesBelowSub (⌊blockScale θ (k + 1)⌋₊ + 1),
          localTilt₂ s₁ s₂ p (Y ((p : Nat.Primes) : ℕ) ω) := by
    funext ω
    exact sum_blockPairAug_range_eq_sum_localTilt₂ θ (k + 1) s₁ s₂ ω
  rw [hfun1, hfun2] at hAug
  have hu : Measurable (fun ω => shiftExtend r n fun p : ↑(Finset.Ico r (r + n)) =>
      blockPair θ s₁ s₂ Y (p : ℕ) ω) :=
    (measurable_shiftExtend r n).comp
      (measurable_pi_lambda fun p => measurable_blockPair hY θ s₁ s₂ (p : ℕ))
  rw [hexp, tiltedMeasure₂_eq_tilted_finsetSum hY _ hs₁ hs₂,
    barrierEventPair_shift_eq_preimage]
  refine (measure_tilted_sum_localTilt₂_congr hY hS₁S hs₁ hs₂ hu
    (measurableSet_barrierSet n u₁' v₁' u₂' v₂') ?_).symm
  rw [hdiff]
  exact hAug

lemma IsSteinhausRMF.integrable_normSq_pair_Ico {Ω' : Type*} [MeasurableSpace Ω']
    {f : Ω' → ArithmeticFunction ℂ} {μ : Measure Ω'} [IsFiniteMeasure μ]
    (hf : IsSteinhausRMF f μ) (c d : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) :
    Integrable (fun ω => ‖randomEulerProductIco f c d s₁ ω‖ ^ 2
      * ‖randomEulerProductIco f c d s₂ ω‖ ^ 2) μ := by
  have hpos : ∀ (y₀ y₁ : ℕ) (s : ℂ), 0 < s.re →
      (0 : ℝ) ≤ ∏ p ∈ primesIco y₀ y₁, (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := by
    intro y₀ y₁ s hs
    refine Finset.prod_nonneg fun p hp => ?_
    have := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    positivity
  refine Integrable.mono' (integrable_const
    ((∏ p ∈ primesIco c d, (1 - ‖((p : ℕ) : ℂ) ^ (-s₁)‖)⁻¹) ^ 2
      * (∏ p ∈ primesIco c d, (1 - ‖((p : ℕ) : ℂ) ^ (-s₂)‖)⁻¹) ^ 2)) ?_ ?_
  · exact (((hf.aemeasurable_randomEulerProductIco c d hs₁).norm.pow_const 2).mul
      ((hf.aemeasurable_randomEulerProductIco c d hs₂).norm.pow_const 2)).aestronglyMeasurable
  · filter_upwards [hf.ae_norm_randomEulerProductIco_le c d hs₁,
      hf.ae_norm_randomEulerProductIco_le c d hs₂] with ω h₁ h₂
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by positivity) (pow_nonneg (hpos c d s₁ hs₁) 2)

theorem setIntegral_normSq_pair_middle_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N b k r n : ℕ} (hkb : k + 1 ≤ b) (hbN : b ≤ N)
    (hkr : k < r) (hrn : r + n ≤ N + 1) {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : ℕ → ℝ}
    (hAR : barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
      ⊆ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂') :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      ≤ Real.exp (v₂ (k + 1)) ^ 2
        * ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ s₂ ν
                (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')).toReal
            * (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
                * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                    (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
          * ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2 ∂ν) := by
  classical
  haveI := hY.isProbabilityMeasure
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hRm : MeasurableSet
      (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂') :=
    measurableSet_barrierEventPair (fun m => measurable_blockPair hY θ s₁ s₂ (m + r))
      n u₁' v₁' u₂' v₂'
  refine le_trans (setIntegral_normSq_pair_le_pullout hY θ hs₁ hs₂ hkb hbN hkr hrn hAR)
    (le_of_eq ?_)
  have hae := ae_forall_norm_le_one_primesIco hY norm_le_one_steinhausLaw
    (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1)
  have hQae : ∀ᵐ ω ∂ν, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2
      = Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
          (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2)) := by
    filter_upwards [hae] with ω hω
    simp only [blockPair_fst, blockPair_snd]
    exact normSq_mul_normSq_randomEulerProductIco_eq_exp θ (by omega : k + 1 ≤ N + 1)
      hs₁ hs₂ hω
  have hint : Integrable (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
      (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))) ν :=
    (hf.integrable_normSq_pair_Ico (⌊blockScale θ (k + 1)⌋₊ + 1)
      (⌊blockScale θ (N + 1)⌋₊ + 1) hs₁ hs₂).congr hQae
  have h4 := integral_indicator_exp_eq_tilted_mul hint hRm
  have h5 := measure_tilted_quotient_eq_tiltedMeasure₂ hY θ hs₁ hs₂
    (by omega : k + 1 ≤ N + 1) hkr (n := n) u₁' v₁' u₂' v₂'
  have hind : (∫ ω, Set.indicator
        (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
        (fun ω => ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2) ω ∂ν)
      = ∫ ω, Set.indicator
          (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
          (fun ω => Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
            (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2))) ω ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hQae] with ω hω
    by_cases hmem : ω ∈ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂'
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hω]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hfree : (∫ ω, Real.exp (∑ m ∈ Finset.Ico (k + 1) (N + 1),
        (2 * (blockPair θ s₁ s₂ Y m ω).1 + 2 * (blockPair θ s₁ s₂ Y m ω).2)) ∂ν)
      = ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hQae] with ω hω
    rw [hω]
  rw [hind, h4, h5, hfree]

theorem integral_normSq_ico_pair_shift {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (N₁ N₂ : ℕ) {σ : ℝ} (hσ : 0 < 1 / 2 + σ) (t u : ℝ) :
    (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
            (shiftLine σ t) ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
            (shiftLine σ u) ω‖ ^ 2 ∂μ)
      = ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
            (shiftLine σ 0) ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) N₁ N₂
            (shiftLine σ (u - t)) ω‖ ^ 2 ∂μ := by
  have hre : ∀ v : ℝ, 0 < (shiftLine σ v).re := fun v => by rw [re_shiftLine]; exact hσ
  have h := integral_normSq_ico_triple_shift hX N₁ N₁ N₂ hσ t u
  simp only [norm_randomEulerProductIco_self_eq_one (hre t),
    norm_randomEulerProductIco_self_eq_one (hre 0), one_pow, one_mul] at h
  exact h

lemma exp_sum_localTilt₂_ae_eq {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    (hX : IsSteinhausPrimeValues X μ) (y : ℕ) {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re)
    (hs₂ : 0 < s₂.re) :
    (fun ω => Real.exp (∑ p ∈ primesBelowSub y, localTilt₂ s₁ s₂ p (X ((p : Nat.Primes) : ℕ) ω)))
      =ᵐ[μ] fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y s₁ ω‖ ^ 2
        * ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) y s₂ ω‖ ^ 2 := by
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  filter_upwards [tiltExponent₂_ae_eq_sum hX y hs₁ hs₂, hf.exp_tiltExponent₂_ae_eq y hs₁ hs₂]
    with ω h1 h2
  rw [← h1]
  exact h2

theorem setIntegral_normSq_pair_split_bottom {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) (N b : ℕ) (hbN : b ≤ N) (u₁ v₁ u₂ v₂ : ℕ → ℝ) :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      = (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
            ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
        * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν := by
  classical
  haveI := hY.isProbabilityMeasure
  have hAm : MeasurableSet (barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂) :=
    measurableSet_barrierEventPair (measurable_blockPair hY θ s₁ s₂) b u₁ v₁ u₂ v₂
  have hf0 : ⌊blockScale θ 0⌋₊ + 1 ≤ ⌊blockScale θ (N + 1)⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.floor_le_floor (blockScale_mono θ (Nat.zero_le _)))
  have hae := ae_forall_norm_le_one_primesIco hY norm_le_one_steinhausLaw
    (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1)
  have hbar : (fun m => blockPairAug θ s₁ s₂ Y (m + 1)) = blockPair θ s₁ s₂ Y := by
    funext m
    exact blockPairAug_succ θ s₁ s₂ Y m
  have hpull := integral_barrierHighProd_mul_lowBlocks (iIndepFun_blockPairAug hY θ s₁ s₂)
    (measurable_blockPairAug hY θ s₁ s₂) (n := b) (r := 1) (k := 0) (N := N + 1)
    (by omega) (by omega) u₁ v₁ u₂ v₂ 2 2
  rw [hbar] at hpull
  
  have hW : ∀ᵐ ω ∂ν, Real.exp (∑ m ∈ Finset.Ico (0 + 1) (N + 1 + 1),
        (2 * (blockPairAug θ s₁ s₂ Y m ω).1 + 2 * (blockPairAug θ s₁ s₂ Y m ω).2))
      = ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
        * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 := by
    filter_upwards [hae] with ω hω
    rw [← Finset.sum_Ico_add' (fun m => 2 * (blockPairAug θ s₁ s₂ Y m ω).1
      + 2 * (blockPairAug θ s₁ s₂ Y m ω).2) 0 (N + 1) 1]
    simp only [blockPairAug_succ, blockPair_fst, blockPair_snd]
    exact (normSq_mul_normSq_randomEulerProductIco_eq_exp θ (Nat.zero_le (N + 1)) hs₁ hs₂
      hω).symm
  have hP : ∀ᵐ ω ∂ν, Real.exp (∑ m ∈ Finset.range (0 + 1),
        (2 * (blockPairAug θ s₁ s₂ Y m ω).1 + 2 * (blockPairAug θ s₁ s₂ Y m ω).2))
      = ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) s₁ ω‖ ^ 2
        * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ 0⌋₊ + 1) s₂ ω‖ ^ 2 := by
    filter_upwards [exp_sum_localTilt₂_ae_eq hY (⌊blockScale θ 0⌋₊ + 1) hs₁ hs₂] with ω hω
    rw [sum_blockPairAug_range_eq_sum_localTilt₂ θ 0 s₁ s₂ ω]
    exact hω
  
  have hsplit : ∀ᵐ ω ∂ν,
      ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2
        = (‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2)
          * (‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) s₁ ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ 0⌋₊ + 1) s₂ ω‖ ^ 2) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hmul : ∀ s : ℂ, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
          (⌊blockScale θ (N + 1)⌋₊ + 1) s ω‖
        = ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) s ω‖
          * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s ω‖ := by
      intro s
      rw [← norm_mul]
      simp only [randomEulerProduct, randomEulerProductIco]
      rw [eulerProduct_mul_eulerProductIco _ hf0]
    rw [hmul s₁, hmul s₂, mul_pow, mul_pow]
    ring
  
  rw [← integral_indicator hAm, ← integral_indicator hAm]
  have hleft : (∫ ω, Set.indicator (barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂)
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2) ω ∂ν)
      = ∫ ω, Set.indicator (barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂)
          (fun ω => Real.exp (∑ m ∈ Finset.Ico (0 + 1) (N + 1 + 1),
            (2 * (blockPairAug θ s₁ s₂ Y m ω).1
              + 2 * (blockPairAug θ s₁ s₂ Y m ω).2))) ω
        * Real.exp (∑ m ∈ Finset.range (0 + 1),
            (2 * (blockPairAug θ s₁ s₂ Y m ω).1 + 2 * (blockPairAug θ s₁ s₂ Y m ω).2)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hW, hP, hsplit] with ω hw hp hs
    by_cases hmem : ω ∈ barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hs, hw, hp]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  rw [hleft, hpull]
  refine congrArg₂ (· * ·) (integral_congr_ae ?_) (integral_congr_ae hP)
  filter_upwards [hW] with ω hw
  by_cases hmem : ω ∈ barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hw]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

theorem setIntegral_normSq_pair_full_middle_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N b k r n : ℕ} (hkb : k + 1 ≤ b) (hbN : b ≤ N)
    (hkr : k < r) (hrn : r + n ≤ N + 1) {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : ℕ → ℝ}
    (hAR : barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
      ⊆ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂') :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      ≤ Real.exp (v₂ (k + 1)) ^ 2
          * ((tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω)
                  (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ s₂ ν
                  (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n
                    u₁' v₁' u₂' v₂')).toReal
              * (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                      (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
                    * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                        (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2
                    ∂ν)
            * ∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2 ∂ν)
        * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν := by
  rw [setIntegral_normSq_pair_split_bottom hY θ hs₁ hs₂ N b hbN u₁ v₁ u₂ v₂]
  exact mul_le_mul_of_nonneg_right
    (setIntegral_normSq_pair_middle_le hY θ hs₁ hs₂ hkb hbN hkr hrn hAR)
    (integral_nonneg fun ω => by positivity)

theorem exists_integral_normSq_pair_full_shift_le :
    ∃ K > 0, ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (σ t u : ℝ) (N₁ M N₂ : ℕ), 0 ≤ σ → 0 < |t - u| → |t - u| ≤ 1 →
        400 ≤ (N₁ : ℝ) → N₁ ≤ M → M ≤ N₂ →
        1 / |t - u| ≤ Real.log (N₁ : ℝ) → 1 ≤ 2 * σ * Real.log (M : ℝ) →
        (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (N₂ + 1)
                (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => X p ω) (N₂ + 1)
                (shiftLine σ u) ω‖ ^ 2 ∂μ)
          ≤ K * Real.log (N₁ : ℝ) ^ 4 * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := exists_integral_normSq_pair_full_le (Ω := Ω)
  refine ⟨K, hK, fun X μ hX σ t u N₁ M N₂ hσ htu htu1 hN₁ hNM hMN₂ hlg hM => ?_⟩
  have hσ' : (0 : ℝ) < 1 / 2 + σ := by linarith
  simp only [← randomEulerProductIco_zero]
  rw [integral_normSq_ico_pair_shift hX 0 (N₂ + 1) hσ' t u, shiftLine_zero_height, shiftLine]
  simp only [randomEulerProductIco_zero]
  have habs : |u - t| = |t - u| := abs_sub_comm u t
  exact hbound X μ hX σ (u - t) N₁ M N₂ hσ (by rwa [habs]) (by rwa [habs]) hN₁ hNM hMN₂
    (by rwa [habs]) hM

theorem integral_min_abs_inv_le {Lc : ℝ} (hLc : 1 ≤ Lc) :
    (∫ v in Set.Icc (-2 : ℝ) 2, min Lc (1 / |v|)) ≤ 2 * (1 + Real.log (2 * Lc)) := by
  have hLc0 : (0 : ℝ) < Lc := by linarith
  have hinv : (0 : ℝ) < 1 / Lc := by positivity
  have hinv2 : 1 / Lc ≤ 2 := by
    rw [div_le_iff₀ hLc0]
    linarith
  have hnn : ∀ v : ℝ, (0 : ℝ) ≤ min Lc (1 / |v|) := fun v => le_min hLc0.le (by positivity)
  have hbdd : ∀ v : ℝ, min Lc (1 / |v|) ≤ Lc := fun v => min_le_left _ _
  have hmeas : Measurable fun v : ℝ => min Lc (1 / |v|) := by fun_prop
  have hint : ∀ a b : ℝ, IntegrableOn (fun v : ℝ => min Lc (1 / |v|)) (Set.Icc a b) := by
    intro a b
    refine Measure.integrableOn_of_bounded (M := Lc) measure_Icc_lt_top.ne
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn v)]
    exact hbdd v
  have hintIoc : ∀ a b : ℝ, IntegrableOn (fun v : ℝ => min Lc (1 / |v|)) (Set.Ioc a b) :=
    fun a b => (hint a b).mono_set Set.Ioc_subset_Icc_self
  
  have hright : (∫ v in Set.Icc (0 : ℝ) 2, min Lc (1 / |v|)) ≤ 1 + Real.log (2 * Lc) := by
    have hsplit : Set.Icc (0 : ℝ) 2 = Set.Icc (0 : ℝ) (1 / Lc) ∪ Set.Ioc (1 / Lc) 2 :=
      (Set.Icc_union_Ioc_eq_Icc hinv.le hinv2).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / Lc)) (Set.Ioc (1 / Lc) 2) := by
      rw [Set.disjoint_left]
      rintro v ⟨_, h2⟩ ⟨h3, _⟩
      linarith
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc (hint 0 (1 / Lc))
      (hintIoc (1 / Lc) 2)]
    have hlow : (∫ v in Set.Icc (0 : ℝ) (1 / Lc), min Lc (1 / |v|)) ≤ 1 := by
      have hvol : (volume (Set.Icc (0 : ℝ) (1 / Lc))).toReal = 1 / Lc := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by positivity)]
        ring
      have h := setIntegral_le_of_le_const (F := fun v : ℝ => min Lc (1 / |v|)) (C := Lc)
        measurableSet_Icc measure_Icc_lt_top.ne (hint 0 (1 / Lc)) (fun v _ => hbdd v)
      rw [hvol] at h
      refine le_trans h (le_of_eq ?_)
      field_simp
    have hhigh : (∫ v in Set.Ioc (1 / Lc) 2, min Lc (1 / |v|)) ≤ Real.log (2 * Lc) := by
      have hcont : ContinuousOn (fun v : ℝ => 1 / v) (Set.uIcc (1 / Lc) 2) := by
        rw [Set.uIcc_of_le hinv2]
        refine continuousOn_const.div continuousOn_id fun v hv => ?_
        exact ne_of_gt (lt_of_lt_of_le hinv hv.1)
      have hintinv : IntegrableOn (fun v : ℝ => 1 / v) (Set.Ioc (1 / Lc) 2) := by
        refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
        have huI : IntegrableOn (fun v : ℝ => 1 / v) (Set.uIcc (1 / Lc) 2) volume :=
          hcont.integrableOn_uIcc
        rwa [Set.uIcc_of_le hinv2] at huI
      have hmono : (∫ v in Set.Ioc (1 / Lc) 2, min Lc (1 / |v|))
          ≤ ∫ v in Set.Ioc (1 / Lc) 2, 1 / v := by
        refine setIntegral_mono_on (hintIoc (1 / Lc) 2) hintinv measurableSet_Ioc fun v hv => ?_
        have hv0 : (0 : ℝ) < v := lt_trans hinv hv.1
        rw [abs_of_pos hv0]
        exact min_le_right _ _
      refine le_trans hmono (le_of_eq ?_)
      have hnot : (0 : ℝ) ∉ Set.uIcc (1 / Lc) 2 := by
        rw [Set.uIcc_of_le hinv2]
        exact fun hc => absurd hc.1 (not_le.2 hinv)
      rw [← intervalIntegral.integral_of_le hinv2, integral_one_div hnot]
      congr 1
      field_simp
    linarith
  
  have hpre : (fun v : ℝ => -v) ⁻¹' Set.Icc (-2 : ℝ) 0 = Set.Icc (0 : ℝ) 2 := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hleft : (∫ v in Set.Icc (-2 : ℝ) 0, min Lc (1 / |v|)) ≤ 1 + Real.log (2 * Lc) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      measurableEmbedding_neg (fun v : ℝ => min Lc (1 / |v|)) (Set.Icc (-2 : ℝ) 0)
    simp only [abs_neg, hpre] at h
    rw [← h]
    exact hright
  have hsplit2 : Set.Icc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 2 :=
    (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have hdisj2 : Disjoint (Set.Icc (-2 : ℝ) 0) (Set.Ioc (0 : ℝ) 2) := by
    rw [Set.disjoint_left]
    rintro v ⟨_, h2⟩ ⟨h3, _⟩
    linarith
  have hIoc_le : (∫ v in Set.Ioc (0 : ℝ) 2, min Lc (1 / |v|)) ≤ 1 + Real.log (2 * Lc) := by
    refine le_trans (setIntegral_mono_set (hint 0 2)
      (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall
        (fun v hv => Set.Ioc_subset_Icc_self hv))) hright
  rw [hsplit2, setIntegral_union hdisj2 measurableSet_Ioc (hint (-2) 0) (hintIoc 0 2)]
  linarith

noncomputable def outerEnvelope (C Lc D ε : ℝ) (τ : ℝ) : ℝ :=
  C * min Lc (1 / |τ|)
    + Set.indicator (Set.Ioc ε 1) (fun v => D / (v * Real.log (2 / v) ^ 2)) τ

lemma outerEnvelope_nonneg {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 0 ≤ Lc) (hD : 0 ≤ D)
    (hε : 0 < ε) (τ : ℝ) : 0 ≤ outerEnvelope C Lc D ε τ := by
  simp only [outerEnvelope]
  refine add_nonneg (mul_nonneg hC (le_min hLc (by positivity)))
    (Set.indicator_nonneg (fun v hv => ?_) τ)
  have hv0 : 0 < v := lt_of_lt_of_le hε hv.1.le
  have : (0 : ℝ) ≤ Real.log (2 / v) := Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith [hv.2])
  positivity

lemma measurable_outerEnvelope (C Lc D ε : ℝ) : Measurable (outerEnvelope C Lc D ε) := by
  unfold outerEnvelope
  have hA : Measurable (fun t : ℝ => C * min Lc (1 / |t|)) :=
    (measurable_const.min (measurable_const.div measurable_id.abs)).const_mul C
  have hB : Measurable (fun t : ℝ => D / (t * Real.log (2 / t) ^ 2)) :=
    measurable_const.div (measurable_id.mul ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const (2 : ℕ)))
  exact hA.add (hB.indicator measurableSet_Ioc)

lemma outerEnvelope_le {C Lc D ε : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 < ε) (τ : ℝ) :
    outerEnvelope C Lc D ε τ ≤ C * Lc + D / (ε * Real.log 2 ^ 2) := by
  have hmin : C * min Lc (1 / |τ|) ≤ C * Lc :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hC
  have key : Set.indicator (Set.Ioc ε 1) (fun v => D / (v * Real.log (2 / v) ^ 2)) τ
      ≤ D / (ε * Real.log 2 ^ 2) := by
   by_cases hv : τ ∈ Set.Ioc ε 1
   · rw [Set.indicator_of_mem hv]
     have hv0 : 0 < τ := lt_of_lt_of_le hε hv.1.le
     have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
     have hge : Real.log 2 ≤ Real.log (2 / τ) := by
       refine Real.log_le_log (by norm_num) ?_
       rw [le_div_iff₀ hv0]
       linarith [hv.2]
     have hden : ε * Real.log 2 ^ 2 ≤ τ * Real.log (2 / τ) ^ 2 := by
       have h1 : Real.log 2 ^ 2 ≤ Real.log (2 / τ) ^ 2 := pow_le_pow_left₀ hlog2.le hge 2
       nlinarith [hv.1.le, sq_nonneg (Real.log 2)]
     exact div_le_div_of_nonneg_left hD (by positivity) hden
   · rw [Set.indicator_of_notMem hv]
     positivity
  simp only [outerEnvelope]
  linarith

lemma integrableOn_min_abs_inv (Lc : ℝ) (hLc : 0 ≤ Lc) (a b : ℝ) :
    IntegrableOn (fun v : ℝ => min Lc (1 / |v|)) (Set.Icc a b) := by
  have hmeas : Measurable fun v : ℝ => min Lc (1 / |v|) := by fun_prop
  refine Measure.integrableOn_of_bounded (M := Lc) measure_Icc_lt_top.ne
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hLc (by positivity))]
  exact min_le_left _ _

lemma integrableOn_outerEnvelope {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 0 ≤ Lc) (hD : 0 ≤ D)
    (hε : 0 < ε) (a b : ℝ) :
    IntegrableOn (fun v => outerEnvelope C Lc D ε |v|) (Set.Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := C * Lc + D / (ε * Real.log 2 ^ 2))
    measure_Icc_lt_top.ne
    ((measurable_outerEnvelope C Lc D ε).comp measurable_norm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun v => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (outerEnvelope_nonneg hC hLc hD hε _)]
  exact outerEnvelope_le hC hD hε _

theorem integral_outerEnvelope_le {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 1 ≤ Lc) (hD : 0 ≤ D)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ v in Set.Icc (-2 : ℝ) 2, outerEnvelope C Lc D ε |v|)
      ≤ 2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2 := by
  have hS : Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε) ⊆ Set.Icc (-2 : ℝ) 2 := by
    rintro v (hv | hv)
    · exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · exact ⟨by linarith [hv.1], by linarith [hv.2, hε0]⟩
  have hSm : MeasurableSet (Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε)) :=
    measurableSet_Ioc.union measurableSet_Ico
  have hmem : ∀ v : ℝ, (|v| ∈ Set.Ioc ε 1) ↔ v ∈ Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε) := by
    intro v
    simp only [Set.mem_Ioc, Set.mem_Ico, Set.mem_union, abs_le, lt_abs]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2.2⟩
      · exact Or.inr ⟨h2.1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, ⟨by linarith, h2⟩⟩
      · exact ⟨Or.inr (by linarith), ⟨h1, by linarith⟩⟩
  have hsplit : ∀ v : ℝ, outerEnvelope C Lc D ε |v|
      = C * min Lc (1 / |v|) + Set.indicator (Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε))
          (fun w => D * (1 / (|w| * Real.log (2 / |w|) ^ 2))) v := by
    intro v
    simp only [outerEnvelope, abs_abs]
    congr 1
    by_cases hv : |v| ∈ Set.Ioc ε 1
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem ((hmem v).1 hv)]
      field_simp
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (fun hc => hv ((hmem v).2 hc))]
  simp only [hsplit]
  have hint1 : IntegrableOn (fun v : ℝ => C * min Lc (1 / |v|)) (Set.Icc (-2 : ℝ) 2) :=
    (integrableOn_min_abs_inv Lc (by linarith) (-2 : ℝ) 2).const_mul C
  have hint2 : IntegrableOn (fun v => Set.indicator (Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε))
      (fun w => D * (1 / (|w| * Real.log (2 / |w|) ^ 2))) v) (Set.Icc (-2 : ℝ) 2) := by
    have h := (integrableOn_outerEnvelope (Lc := Lc) hC (by linarith) hD hε0 (-2 : ℝ) 2)
    have h' : IntegrableOn (fun v : ℝ => C * min Lc (1 / |v|)
        + Set.indicator (Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε))
          (fun w => D * (1 / (|w| * Real.log (2 / |w|) ^ 2))) v) (Set.Icc (-2 : ℝ) 2) :=
      h.congr (Filter.Eventually.of_forall fun v => hsplit v)
    refine (h'.sub hint1).congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_left]
  rw [integral_add hint1 hint2,
    setIntegral_indicator hSm, Set.inter_eq_self_of_subset_right hS, integral_const_mul,
    integral_const_mul]
  have hmin : C * (∫ v in Set.Icc (-2 : ℝ) 2, min Lc (1 / |v|))
      ≤ 2 * C * (1 + Real.log (2 * Lc)) := by
    calc C * (∫ v in Set.Icc (-2 : ℝ) 2, min Lc (1 / |v|))
        ≤ C * (2 * (1 + Real.log (2 * Lc))) :=
          mul_le_mul_of_nonneg_left (integral_min_abs_inv_le hLc) hC
      _ = 2 * C * (1 + Real.log (2 * Lc)) := by ring
  have hI := integral_abs_inv_mul_log_sq_le hε0 hε1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hfin : D * (∫ v in Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε),
      1 / (|v| * Real.log (2 / |v|) ^ 2)) ≤ 2 * D / Real.log 2 := by
    calc D * (∫ v in Set.Ioc ε 1 ∪ Set.Ico (-1 : ℝ) (-ε), 1 / (|v| * Real.log (2 / |v|) ^ 2))
        ≤ D * (2 / Real.log 2) := mul_le_mul_of_nonneg_left hI hD
      _ = 2 * D / Real.log 2 := by ring
  linarith

theorem integral_sq_setIntegral_indicator_normSq_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTm : MeasurableSet T)
    (hTsub : T ⊆ Set.Icc (-1 : ℝ) 1) {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 1 ≤ Lc)
    (hD : 0 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpt : ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ outerEnvelope C Lc D ε |t - u|) :
    (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν)
      ≤ (volume T).toReal * (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) := by
  have hTfin : volume T ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hTsub) ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rw [integral_sq_setIntegral_indicator_normSq_eq hY y hσ L hLmeas hSmeas hTfin]
  have hnn : ∀ t u : ℝ, (0 : ℝ) ≤
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
        * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
              (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ u) ω‖ ^ 2 ∂ν := fun t u =>
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun ω => by positivity)
  have hinner : ∀ t ∈ T, (∫ u in T,
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
        * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
              (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ u) ω‖ ^ 2 ∂ν)
      ≤ 2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2 := by
    intro t ht
    have hmaj : IntegrableOn (fun u => outerEnvelope C Lc D ε |t - u|) T := by
      refine Measure.integrableOn_of_bounded (M := C * Lc + D / (ε * Real.log 2 ^ 2)) hTfin ?_ ?_
      · exact ((measurable_outerEnvelope C Lc D ε).comp
          ((measurable_const.sub measurable_id).norm)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs,
          abs_of_nonneg (outerEnvelope_nonneg (Lc := Lc) hC (by linarith) hD hε0 _)]
        exact outerEnvelope_le (Lc := Lc) hC hD hε0 _
    calc (∫ u in T,
        (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
              (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ ∫ u in T, outerEnvelope C Lc D ε |t - u| :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => hnn t u) hmaj
            (by
              have hne : ∀ᵐ u : ℝ, u ≠ t := by
                have h0 : (volume ({t} : Set ℝ)) = 0 := by simp
                filter_upwards [compl_mem_ae_iff.2 h0] with u hu
                simpa using hu
              filter_upwards [ae_restrict_mem hTm, ae_restrict_of_ae hne] with u hu hune
              exact hpt t ht u hu (Ne.symm hune))
      _ ≤ ∫ v in Set.Icc (-2 : ℝ) 2, outerEnvelope C Lc D ε |v| :=
          setIntegral_sub_le_of_subset
            (outerEnvelope_nonneg (Lc := Lc) hC (by linarith) hD hε0) hTsub (hTsub ht)
            (integrableOn_outerEnvelope (Lc := Lc) hC (by linarith) hD hε0 (-2 : ℝ) 2)
      _ ≤ 2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2 :=
          integral_outerEnvelope_le hC hLc hD hε0 hε1
  calc (∫ t in T, ∫ u in T,
        (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
              (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
      ≤ ∫ _t in T, (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => integral_nonneg fun u => hnn t u)
          (integrableOn_const hTfin)
          ((ae_restrict_iff' hTm).2 (Filter.Eventually.of_forall fun t ht => hinner t ht))
    _ = (volume T).toReal • (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) :=
        setIntegral_const _
    _ = (volume T).toReal * (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) :=
        smul_eq_mul _ _

theorem setIntegral_normSq_pair_far_envelope_le {Ω' : Type*} [MeasurableSpace Ω'] :
    ∃ K > 0, ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsSteinhausPrimeValues Y ν →
      ∀ (σ t u : ℝ) (N₁ M N₂ : ℕ) (Θ W Cst : ℝ) (A : Set Ω'),
      0 ≤ σ → 0 < |t - u| → |t - u| ≤ 1 →
      400 ≤ (N₁ : ℝ) → N₁ ≤ M → M ≤ N₂ →
      1 / |t - u| ≤ Real.log (N₁ : ℝ) → 1 ≤ 2 * σ * Real.log (M : ℝ) →
      0 ≤ Cst → Real.log (N₁ : ℝ) ≤ Θ →
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
            (shiftLine σ t) (shiftLine σ u) ν A).toReal
          ≤ Cst * Real.log (2 / |t - u|) ^ 2 / W ^ 2 →
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
            (shiftLine σ t) (shiftLine σ u) ν A).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ Cst * K * Θ ^ 2 * Real.log (2 * Θ) ^ 4
            * (Real.log (M : ℝ) ^ 2 / W ^ 2)
            * (1 / (|t - u| * Real.log (2 / |t - u|) ^ 2)) := by
  obtain ⟨K, hK, hfree⟩ := exists_integral_normSq_pair_full_shift_le (Ω := Ω')
  refine ⟨K, hK, ?_⟩
  intro Y ν hY σ t u N₁ M N₂ Θ W Cst A hσ htu htu1 hN₁ hNM hMN₂ hlg hM hCst hΘ hbar
  have hmom := hfree Y ν hY σ t u N₁ M N₂ hσ htu htu1 hN₁ hNM hMN₂ hlg hM
  have hE0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
        (N₂ + 1) (shiftLine σ t) ω‖ ^ 2
      * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
          (shiftLine σ u) ω‖ ^ 2 ∂ν := integral_nonneg fun ω => by positivity
  have hmom' : (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
          (shiftLine σ t) ω‖ ^ 2
        * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (N₂ + 1)
            (shiftLine σ u) ω‖ ^ 2 ∂ν)
      ≤ K * Real.log (N₁ : ℝ) ^ 4
          * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := hmom
  exact harper_far_collapse hCst hK.le htu htu1 hlg hΘ hE0 hbar hmom'

theorem exists_integral_normSq_high_shift_le :
    ∃ K > 0, ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (σ t u : ℝ) (N₁ M N₂ : ℕ), 0 ≤ σ → 0 < |t - u| → |t - u| ≤ 1 →
        400 ≤ (N₁ : ℝ) → N₁ ≤ M → M ≤ N₂ →
        1 / |t - u| ≤ Real.log (N₁ : ℝ) → 1 ≤ 2 * σ * Real.log (M : ℝ) →
        (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (N₁ + 1)
                (N₂ + 1) (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) (N₁ + 1)
                (N₂ + 1) (shiftLine σ u) ω‖ ^ 2 ∂μ)
          ≤ K * (Real.log (M : ℝ) / Real.log (N₁ : ℝ)) ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := exists_integral_normSq_high_le (Ω := Ω)
  refine ⟨K, hK, fun X μ hX σ t u N₁ M N₂ hσ htu htu1 hN₁ hNM hMN₂ hlg hM => ?_⟩
  have hσ' : (0 : ℝ) < 1 / 2 + σ := by linarith
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  rw [integral_normSq_ico_pair_shift hX (N₁ + 1) (N₂ + 1) hσ' t u, shiftLine_zero_height,
    shiftLine]
  have habs : |u - t| = |t - u| := abs_sub_comm u t
  exact hbound _ μ hf σ (u - t) N₁ M N₂ hσ (by rwa [habs]) (by rwa [habs]) hN₁ hNM hMN₂
    (by rwa [habs]) hM

lemma exp_envelope_splitIndex_sq_le {θ : ℝ} {m : ℕ} {t : ℝ} (hθ : 0 ≤ θ) (ht : 0 < |t|)
    (hsmall : Real.log 2 + 2 * θ + 2 ≤ Real.log (1 / |t|))
    (hm : Real.log (2 / |t|) ≤ 2 * (m : ℝ)) (a : ℝ) :
    Real.exp (a + (splitIndex θ m t : ℝ) + harperHf (splitIndex θ m t)) ^ 2
      ≤ (4 * Real.exp (a - θ)) ^ 2 * (1 / (|t| * Real.log (2 / |t|) ^ 2)) ^ 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : Real.log (2 / |t|) = Real.log 2 + Real.log (1 / |t|) := by
    rw [show (2 : ℝ) / |t| = 2 * (1 / |t|) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hlogpos : (0 : ℝ) < Real.log (2 / |t|) := by
    rw [hlogt]
    linarith
  
  have hfl : Real.log (1 / |t|) - θ - 1 ≤ (⌊Real.log (1 / |t|) - θ⌋₊ : ℝ) := by
    have hnn : (0 : ℝ) ≤ Real.log (1 / |t|) - θ := by linarith
    linarith [Nat.sub_one_lt_floor (Real.log (1 / |t|) - θ),
      Nat.floor_le hnn]
  have hmR : Real.log (2 / |t|) ≤ 2 * (m : ℝ) := hm
  have h2j : Real.log (2 / |t|) ≤ 2 * (splitIndex θ m t : ℝ) := by
    rw [splitIndex]
    rcases le_total (m : ℝ) ((⌊Real.log (1 / |t|) - θ⌋₊ : ℕ) : ℝ) with h | h
    · have : min m ⌊Real.log (1 / |t|) - θ⌋₊ = m := by
        refine Nat.min_eq_left ?_
        exact_mod_cast h
      rw [this]
      exact hmR
    · have : min m ⌊Real.log (1 / |t|) - θ⌋₊ = ⌊Real.log (1 / |t|) - θ⌋₊ := by
        refine Nat.min_eq_right ?_
        exact_mod_cast h
      rw [this, hlogt]
      linarith
  have hj1 : 1 ≤ splitIndex θ m t := by
    by_contra hc
    have hj0 : splitIndex θ m t = 0 := by omega
    rw [hj0] at h2j
    simp only [Nat.cast_zero, mul_zero] at h2j
    linarith
  have hjpos : (0 : ℝ) < (splitIndex θ m t : ℝ) := by exact_mod_cast hj1
  have hbase := exp_envelope_splitIndex_le hθ hj1 a
  have hmin : min (Real.exp (m : ℝ)) (Real.exp (-θ) / |t|) ≤ Real.exp (-θ) / |t| :=
    min_le_right _ _
  have hinvsq : 1 / (splitIndex θ m t : ℝ) ^ 2 ≤ 4 / Real.log (2 / |t|) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h2j, hlogpos.le, hjpos.le]
  have hstep : Real.exp (a + (splitIndex θ m t : ℝ) + harperHf (splitIndex θ m t))
      ≤ 4 * Real.exp (a - θ) * (1 / (|t| * Real.log (2 / |t|) ^ 2)) := by
    refine le_trans hbase ?_
    have hea : (0 : ℝ) < Real.exp a := Real.exp_pos a
    have hkey : Real.exp a * min (Real.exp (m : ℝ)) (Real.exp (-θ) / |t|)
        / (splitIndex θ m t : ℝ) ^ 2
        ≤ Real.exp a * (Real.exp (-θ) / |t|) * (4 / Real.log (2 / |t|) ^ 2) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul ?_ hinvsq (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hmin hea.le
    refine le_trans hkey (le_of_eq ?_)
    rw [Real.exp_sub, Real.exp_neg]
    field_simp
  have hnn : (0 : ℝ) ≤ Real.exp (a + (splitIndex θ m t : ℝ) + harperHf (splitIndex θ m t)) :=
    (Real.exp_pos _).le
  calc Real.exp (a + (splitIndex θ m t : ℝ) + harperHf (splitIndex θ m t)) ^ 2
      ≤ (4 * Real.exp (a - θ) * (1 / (|t| * Real.log (2 / |t|) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ hnn hstep 2
    _ = (4 * Real.exp (a - θ)) ^ 2 * (1 / (|t| * Real.log (2 / |t|) ^ 2)) ^ 2 := by ring

lemma harper_middle_collapse {E52 Pbar Q Pt P0 X Cst KQ CP K0 L W τ : ℝ}
    (hPbar : 0 ≤ Pbar) (hQ0 : 0 ≤ Q) (hPt0 : 0 ≤ Pt) (hP00 : 0 ≤ P0)
    (hCst : 0 ≤ Cst) (hKQ : 0 ≤ KQ) (hCP : 0 ≤ CP)
    (hτ0 : 0 < τ) (hlog : Real.log (2 / τ) ≠ 0) (hW : W ≠ 0)
    (h52 : E52 ≤ X ^ 2 * (1 / (τ * Real.log (2 / τ) ^ 2)) ^ 2)
    (hbar : Pbar ≤ Cst * Real.log (2 / τ) ^ 2 / W ^ 2)
    (hQ : Q ≤ KQ * (τ * L) ^ 2)
    (hPt : Pt ≤ CP * (1 / τ))
    (hP0 : P0 ≤ K0) :
    E52 * (Pbar * Q * Pt) * P0
      ≤ X ^ 2 * Cst * KQ * CP * K0 * L ^ 2 / W ^ 2 * (1 / (τ * Real.log (2 / τ) ^ 2)) := by
  have hX2 : (0 : ℝ) ≤ X ^ 2 := sq_nonneg X
  have hfac : (0 : ℝ) ≤ (1 / (τ * Real.log (2 / τ) ^ 2)) ^ 2 := sq_nonneg _
  have hbar0 : (0 : ℝ) ≤ Cst * Real.log (2 / τ) ^ 2 / W ^ 2 := by positivity
  have hQ0' : (0 : ℝ) ≤ KQ * (τ * L) ^ 2 := by positivity
  have hPt0' : (0 : ℝ) ≤ CP * (1 / τ) := by positivity
  have hprod : E52 * (Pbar * Q * Pt) * P0
      ≤ (X ^ 2 * (1 / (τ * Real.log (2 / τ) ^ 2)) ^ 2)
        * ((Cst * Real.log (2 / τ) ^ 2 / W ^ 2) * (KQ * (τ * L) ^ 2) * (CP * (1 / τ))) * K0 := by
    have h1 : Pbar * Q * Pt
        ≤ (Cst * Real.log (2 / τ) ^ 2 / W ^ 2) * (KQ * (τ * L) ^ 2) * (CP * (1 / τ)) :=
      mul_le_mul (mul_le_mul hbar hQ hQ0 hbar0) hPt hPt0 (by positivity)
    exact mul_le_mul (mul_le_mul h52 h1 (by positivity) (by positivity)) hP0 hP00
      (by positivity)
  refine le_trans hprod (le_of_eq ?_)
  field_simp

lemma le_outerEnvelope_of_cases {C Lc D ε Φ τ : ℝ} (hC : 0 ≤ C) (hLc : 0 ≤ Lc) (hD : 0 ≤ D)
    (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hcrude : τ ≤ ε → Φ ≤ C * min Lc (1 / τ))
    (hout : ε < τ → Φ ≤ D / (τ * Real.log (2 / τ) ^ 2)) :
    Φ ≤ outerEnvelope C Lc D ε τ := by
  have hmin0 : (0 : ℝ) ≤ C * min Lc (1 / τ) :=
    mul_nonneg hC (le_min hLc (by positivity))
  rw [outerEnvelope, abs_of_pos hτ]
  rcases le_or_gt τ ε with h | h
  · have hind : (0 : ℝ) ≤ Set.indicator (Set.Ioc ε 1)
        (fun v => D / (v * Real.log (2 / v) ^ 2)) τ := by
      refine Set.indicator_nonneg (fun v hv => ?_) τ
      have hv0 : 0 < v := lt_of_lt_of_le hε hv.1.le
      have : (0 : ℝ) ≤ Real.log (2 / v) :=
        Real.log_nonneg (by rw [le_div_iff₀ hv0]; linarith [hv.2])
      positivity
    linarith [hcrude h]
  · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h, hτ1⟩)]
    linarith [hout h]

theorem setIntegral_normSq_pair_middle_envelope_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N b k r n : ℕ} (hkb : k + 1 ≤ b) (hbN : b ≤ N)
    (hkr : k < r) (hrn : r + n ≤ N + 1) {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : ℕ → ℝ}
    (hAR : barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂
      ⊆ barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')
    {X Cst KQ CP K0 L W τ : ℝ} (hCst : 0 ≤ Cst) (hKQ : 0 ≤ KQ) (hCP : 0 ≤ CP)
    (hτ0 : 0 < τ) (hlog : Real.log (2 / τ) ≠ 0) (hW : W ≠ 0)
    (h52 : Real.exp (v₂ (k + 1)) ^ 2 ≤ X ^ 2 * (1 / (τ * Real.log (2 / τ) ^ 2)) ^ 2)
    (hbar : (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ s₂ ν
            (barrierEventPair (fun m => blockPair θ s₁ s₂ Y (m + r)) n u₁' v₁' u₂' v₂')).toReal
        ≤ Cst * Real.log (2 / τ) ^ 2 / W ^ 2)
    (hQ : (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
        ≤ KQ * (τ * L) ^ 2)
    (hPt : (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2 ∂ν)
        ≤ CP * (1 / τ))
    (hP0 : (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν) ≤ K0) :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      ≤ X ^ 2 * Cst * KQ * CP * K0 * L ^ 2 / W ^ 2
          * (1 / (τ * Real.log (2 / τ) ^ 2)) := by
  refine le_trans (setIntegral_normSq_pair_full_middle_le hY θ hs₁ hs₂ hkb hbN hkr hrn hAR) ?_
  exact harper_middle_collapse ENNReal.toReal_nonneg
    (integral_nonneg fun ω => by positivity) (integral_nonneg fun ω => by positivity)
    (integral_nonneg fun ω => by positivity) hCst hKQ hCP hτ0 hlog hW h52 hbar hQ hPt hP0

@[simp] lemma barrierEvent_zero {Ω'' : Type*} (X : ℕ → Ω'' → ℝ) (u v : ℕ → ℝ) :
    barrierEvent X 0 u v = Set.univ := by
  ext ω
  simp only [barrierEvent, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro j hj1 hj0
  exact absurd (le_trans hj1 hj0) (by norm_num)

@[simp] lemma barrierEventPair_zero {Ω'' : Type*} (Z : ℕ → Ω'' → ℝ × ℝ) (u₁ v₁ u₂ v₂ : ℕ → ℝ) :
    barrierEventPair Z 0 u₁ v₁ u₂ v₂ = Set.univ := by
  rw [barrierEventPair, barrierEvent_zero, barrierEvent_zero, Set.univ_inter]

theorem setIntegral_normSq_pair_crude_le {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (θ : ℝ)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re) {N b k : ℕ} (hkb : k + 1 ≤ b) (hbN : b ≤ N)
    {u₁ v₁ u₂ v₂ : ℕ → ℝ} {KQ CP K0 : ℝ} (hKQ : 0 ≤ KQ) (hCP : 0 ≤ CP)
    (hQ : (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ (k + 1)⌋₊ + 1) (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν) ≤ KQ)
    (hPt : (∫ ω, ‖randomEulerProductIco (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ (k + 1)⌋₊ + 1) s₁ ω‖ ^ 2 ∂ν) ≤ CP)
    (hP0 : (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ 0⌋₊ + 1) s₁ ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                (⌊blockScale θ 0⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν) ≤ K0) :
    (∫ ω in barrierEventPair (blockPair θ s₁ s₂ Y) b u₁ v₁ u₂ v₂,
        ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊blockScale θ (N + 1)⌋₊ + 1) s₁ ω‖ ^ 2
          * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
              (⌊blockScale θ (N + 1)⌋₊ + 1) s₂ ω‖ ^ 2 ∂ν)
      ≤ Real.exp (v₂ (k + 1)) ^ 2 * (KQ * CP) * K0 := by
  rw [setIntegral_normSq_pair_split_bottom hY θ hs₁ hs₂ N b hbN u₁ v₁ u₂ v₂]
  have h12 := setIntegral_normSq_pair_le_pullout hY θ hs₁ hs₂ hkb hbN (r := k + 1) (n := 0)
    (lt_add_one k) (by omega) (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
    (u₁' := u₁) (v₁' := v₁) (u₂' := u₂) (v₂' := v₂)
    (by simp)
  rw [barrierEventPair_zero] at h12
  simp only [Set.indicator_univ] at h12
  refine mul_le_mul (le_trans h12 ?_) hP0 (integral_nonneg fun ω => by positivity)
    (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hQ hPt (integral_nonneg fun ω => by positivity) hKQ)
    (by positivity)

lemma harper_outer_total_le {E L W Λ : ℝ} (hE : 0 ≤ E) (hΛ : 1 ≤ Λ) (hW : 0 < W)
    (hWΛ : W ^ 2 ≤ Λ) (hlogL : 1 + Real.log (2 * L) ≤ 3 * Λ) :
    2 * (E * L ^ 2 / Λ ^ 4) * (1 + Real.log (2 * L)) + 2 * (E * L ^ 2 / W ^ 2) / Real.log 2
      ≤ (6 + 2 / Real.log 2) * (E * L ^ 2 / W ^ 2) := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hEL : (0 : ℝ) ≤ E * L ^ 2 := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hkey : (E * L ^ 2 / Λ ^ 4) * (3 * Λ) = 3 * (E * L ^ 2 / Λ ^ 3) := by
    field_simp
  have h1 : 2 * (E * L ^ 2 / Λ ^ 4) * (1 + Real.log (2 * L)) ≤ 6 * (E * L ^ 2 / Λ ^ 3) := by
    have hX : (0 : ℝ) ≤ E * L ^ 2 / Λ ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlogL hX
    rw [hkey] at hmul
    linarith
  have hWΛ3 : W ^ 2 ≤ Λ ^ 3 := by nlinarith [sq_nonneg Λ]
  have h2 : E * L ^ 2 / Λ ^ 3 ≤ E * L ^ 2 / W ^ 2 :=
    div_le_div_of_nonneg_left hEL (by positivity) hWΛ3
  have h3 : 2 * (E * L ^ 2 / Λ ^ 4) * (1 + Real.log (2 * L))
        + 2 * (E * L ^ 2 / W ^ 2) / Real.log 2
      ≤ 6 * (E * L ^ 2 / W ^ 2) + 2 * (E * L ^ 2 / W ^ 2) / Real.log 2 := by
    linarith
  refine le_trans h3 (le_of_eq ?_)
  ring

theorem integral_sq_setIntegral_indicator_normSq_le_of_cases {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTm : MeasurableSet T)
    (hTsub : T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) {C Lc D ε : ℝ} (hC : 0 ≤ C) (hLc : 1 ≤ Lc)
    (hD : 0 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcrude : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → |t - u| ≤ ε →
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ C * min Lc (1 / |t - u|))
    (hout : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ε < |t - u| →
      (tiltedMeasure₂ (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) (shiftLine σ u) ν (L t ∩ L u)).toReal
          * (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                (shiftLine σ t) ω‖ ^ 2
              * ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
                  (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ D / (|t - u| * Real.log (2 / |t - u|) ^ 2)) :
    (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν)
      ≤ (volume T).toReal * (2 * C * (1 + Real.log (2 * Lc)) + 2 * D / Real.log 2) := by
  have hTsub' : T ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [(hTsub ht).1], by linarith [(hTsub ht).2]⟩
  refine integral_sq_setIntegral_indicator_normSq_le hY y hσ L hLmeas hSmeas hTm hTsub' hC hLc
    hD hε0 hε1 ?_
  intro t ht u hu htu
  have hτ0 : 0 < |t - u| := abs_pos.2 (sub_ne_zero.2 htu)
  have hτ1 : |t - u| ≤ 1 := by
    have h1 := hTsub ht
    have h2 := hTsub hu
    rw [abs_le]
    constructor
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  exact le_outerEnvelope_of_cases hC (by linarith) hD hε0 hτ0 hτ1
    (fun h => hcrude t ht u hu htu h) (fun h => hout t ht u hu htu h)

end RMF
end HarperUnit126
