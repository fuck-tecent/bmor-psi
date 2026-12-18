import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD05

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.FiniteTypeSubalgebra -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace finiteTypeSubalgebra
namespace NoncongruentCase
namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem powBoundInProof_1562 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : subMemSubmodule a (algebraMap K F z) (0, s) = resultantIffRoots s a := by simp [subMemSubmodule, evalEqZero_3]
  rw [hb] at hr hc hZImpl
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have hNa : maxCoordinateValuation (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ maxCoordinateValuation (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have valuationCondition_95 : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, evalEqZero_3, resultantIffRoots]
  obtain ⟨hSymbol_9, hValuation_5⟩ := algebraMapIdentity_603 D (S.w d) a z hz (0, true)
  rw [valuationCondition_95] at hSymbol_9 hValuation_5
  have haaImpl : existsFrameFlat (existsFrameFlat a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold ToMultisetCondition at hr
  rw [ite_eq_right hc] at hr
  obtain ⟨hSingleIdentityDivisibility, hnb, -, -⟩ := hr
  have hNDistinct : 0 < maxCoordinateValuation (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 hNa)
  cases s
  · simp only [resultantIffRoots, Bool.false_eq_true, ite_false] at hSingleIdentityDivisibility hnb hc hZImpl
    have maxInProof_113 := maxIdentity_174 (S.w d) a hNa hc
    have maxInProof_115 := maxIdentity_174 (S.w d) (existsFrameFlat a) (hSymbol_9 ▸ hNa)
      (by rw [hSingleIdentityDivisibility]; exact lt_irrefl 1)
    rw [hSymbol_9] at maxInProof_115
    refine powBoundInProof_1675 S a a (S.δ d) X hs.eq hs.ne hP0 h2 pairInProof_27 h1 e he d maxInProof_113
      maxInProof_115 ?_ hZImpl ?_ rfl rfl rfl hoff
    · unfold eighthPowerGapRatio eighthPowerDifference at hnb
      exact (div_lt_one₀ hNDistinct).mp hnb
    · unfold firstPairValuationRatio
      rw [maxInProof_113, div_self hNa]
  · simp only [resultantIffRoots, ite_true] at hSingleIdentityDivisibility hnb hc hZImpl
    rw [haaImpl] at hSingleIdentityDivisibility
    have maxInProof_113 := maxIdentity_174 (S.w d) a hNa (by rw [hSingleIdentityDivisibility]; exact lt_irrefl 1)
    have maxInProof_115 := maxIdentity_174 (S.w d) (existsFrameFlat a) (hSymbol_9 ▸ hNa) hc
    rw [hSymbol_9] at maxInProof_115
    refine powBoundInProof_1675 S a (existsFrameFlat a) (S.δ d) X hs.eq hs.ne hP0 h2 pairInProof_27 h1 e he d
      maxInProof_113 maxInProof_115 ?_ hZImpl ?_ ?_ ?_ hValuation_5 hoff
    · unfold eighthPowerGapRatio eighthPowerDifference at hnb
      rw [hSymbol_9] at hnb
      rw [← hd]
      exact (div_lt_one₀ hNDistinct).mp hnb
    · unfold firstPairValuationRatio
      rw [hSymbol_9]
      exact (congrArg (· / maxCoordinateValuation (S.w d) a) maxInProof_115).trans (div_self hNa)
    · unfold eighthPowerGapRatio eighthPowerDifference
      rw [hSymbol_9, ← hd]
      rfl
    · unfold pairedWronskianRatio
      rw [hSymbol_9, max_comm]
      rfl

theorem keyMapPowEq {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (h8Impl : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu hvImpl h
    by_contra hNeInProof
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hvImpl]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hvImpl] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact h8Impl)⟩
  · have eyImpl : w y = N := le_antisymm hy h
    exact ⟨key x y hx eyImpl h8Impl, eyImpl⟩

theorem powStrictBound_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : ToMultisetCondition D w δ b) (hc : ¬ firstPairValuationRatio w b < 1) :
    (∀ i, w (b i) = maxCoordinateValuation w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < maxCoordinateValuation w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hN
  have hac : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b :=
    univIdentity_73 _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold ToMultisetCondition at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold firstPairValuationRatio at hc h2
  unfold eighthPowerGapRatio eighthPowerDifference at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := keyMapPowEq w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, e3Impl⟩ := keyMapPowEq w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, e3Impl]

theorem powLeNonnegative_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = maxCoordinateValuation w b) (hN : maxCoordinateValuation w b ≠ 0) (h4 : w 4 < eighthPowerGapRatio w b)
    (hZImpl : maxNonnegative_3 D w δ b ≤ X ^ 2) :
    maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b ≤ X ^ 2 ∧ pairedWronskianRatio D w b * maxWronskianRatio D w b ≤ X := by
  have hem : firstPairValuationRatio w b = 1 := by
    unfold firstPairValuationRatio
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : eighthPowerGapRatio w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : weightedWronskianRatio D w b = maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b := by
    unfold weightedWronskianRatio
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := hZImpl
  unfold maxNonnegative_3 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem existsMemEqSupUnivEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (hNeInProof : ∀ i, a i ≠ 0) :
    ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.finsuppStrictBound (a k))
  intro i
  unfold maxCoordinateValuation
  rw [hm]
  exact finitePlaceMaximalIdealInjEq (by simpa using hNeInProof i) (by simpa using hNeInProof m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])

theorem powIdentity_736 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine smallZeroLtIffEq S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.finsuppStrictBound (a 2) ≤ maxCoordinateValuation S.finsuppStrictBound a := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem powBoundInProof_1279 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (X : Γ)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (hctr : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (hsmImpl : S.w d (a 0 ^ 8 - a 2 ^ 8) < maxCoordinateValuation (S.w d) a ^ 8)
    (hB : maxWronskianRatio D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (coordinateWronskian D a 0 2) / maxCoordinateValuation (S.w d) a ^ 2 * maxWronskianRatio D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hctr 0]; simpa using hs.ne 0
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : maxCoordinateValuation (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hMPos : 0 < maxCoordinateValuation (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have h8Impl : maxCoordinateValuation (S.w d) a ^ 8 = maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4 := by rw [← pow_add]
  have hCardLeR : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact powIdentity_736 S a inlInr h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    have := hsmImpl
    rw [hCardLeR, h8Impl, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have hLogIdentity_62 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
    have ePImpl : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have eQImpl : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 :=
        le_antisymm (hLogIdentity_62 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [ePImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 :=
        le_antisymm (hLogIdentity_62 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [eQImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2 ≤ maxWronskianRatio D (S.w d) a := fun i j => by
    unfold maxWronskianRatio
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4) ≤ maxWronskianRatio D (S.w d) a := by
    have l := powEqMul_120 S a e he 0 1 (by decide) (hctr 0) (hctr 1) d
    have u := powIdentity_687 S a hs.eq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have hIntegrableGtMul : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * maxWronskianRatio D (S.w d) a ≤ X := by
    have l := powEqMul_120 S a e he 0 2 (by decide) (hctr 0) (hctr 2) d
    have u := powIdentity_1201 S a hs.eq inlInr h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have htargetInProof : maxWronskianRatio D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4) := by
    rw [hCardLeR, h8Impl] at hB
    have := mul_le_mul_left hB (maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA hIntegrableGtMul htargetInProof ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at hIntegrableGtMul htargetInProof ⊢
  generalize maxWronskianRatio D (S.w d) a = p at hA hIntegrableGtMul htargetInProof
  generalize maxCoordinateValuation (S.w d) a ^ 4 = M at hA htargetInProof hMPos hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) htargetInProof
    have h3 := (le_div_iff₀ (mul_pos hMPos hMPos)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := hIntegrableGtMul

theorem powBoundInProof_1209 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (_pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (_hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := algebraMapIdentity_603 D (S.w d) a z hz (1, s)
  generalize hb : subMemSubmodule a (algebraMap K F z) (1, s) = b at hr hc hZImpl _hZN hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  have hkeyImpl : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, h1Impl, -, -⟩ | ⟨h0, h1Impl, -, -⟩ <;> rw [h0, h1Impl]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, h1Impl, h2, h3⟩ | ⟨h0, h1Impl, h2, h3⟩ <;> rw [h0, h1Impl, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have hb0Impl : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨hallImpl, hsmImpl⟩ := powStrictBound_136 D (S.w d) (S.δ d) b hb0Impl heq hr hc
  have htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a := by
    have e0 := hallImpl 0
    have e1 := hallImpl 1
    have e2 := hallImpl 2
    have e3Impl := hallImpl 3
    rw [hN] at e0 e1 e2 e3Impl
    rcases hbv with ⟨h0, h1Impl, h2, h3⟩ | ⟨h0, h1Impl, h2, h3⟩ <;> rw [h0] at e0 <;> rw [h1Impl] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at e3Impl <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, e3Impl, e2, e0, e3Impl, e1]
  have hctr := existsMemEqSupUnivEq_2 S a d htop hs.ne
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hctr 0]; simpa using hs.ne 0
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < eighthPowerGapRatio (S.w d) b := by
    unfold eighthPowerGapRatio eighthPowerDifference
    rw [hkeyImpl, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr hNdImpl) 8)]
    have h2 : S.finsuppStrictBound 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have hOrderBound : S.finsuppStrictBound 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right h2.le _
        _ = S.finsuppStrictBound 2 := mul_one _
        _ < 1 := h2
    have c : S.finsuppStrictBound (4 * a 0 ^ 8) < S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, hctr 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr inlInr) 8) hOrderBound
    have := mapZeroNotLtZeroLt_2 S c d
    rw [map_mul, map_pow, htop 0, ← powIdentity_736 S a inlInr h1.2.1 d] at this
    exact this
  obtain ⟨hZ1, hZ2⟩ := powLeNonnegative_5 D (S.w d) (S.δ d) b X hallImpl
    (by rw [hN]; exact hNdImpl) h4 hZImpl
  rw [hN] at hsmImpl
  rw [hkeyImpl] at hsmImpl
  refine powBoundInProof_1279 S a hs X h1 e he d htop hctr hsmImpl ?_ ?_ hoff
  · unfold eighthPowerGapRatio eighthPowerDifference at hZ1
    rwa [hE, hkeyImpl, hN] at hZ1
  · unfold pairedWronskianRatio at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, h1Impl, h2, h3⟩ | ⟨h0, h1Impl, h2, h3⟩
    · have ep' : coordinateWronskian D b 0 1 = coordinateWronskian D a 0 2 := by simp only [coordinateWronskian, h0, h1Impl]
      rw [ep']; exact le_max_left _ _
    · have ep' : coordinateWronskian D b 2 3 = coordinateWronskian D a 0 2 := by simp only [coordinateWronskian, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem ltTrichotomyExfalsoEq_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ h8Impl, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ h8Impl, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem maxEqN {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : maxCoordinateValuation w b = N) (inlInr : N ≠ 0) (h : ¬ firstPairValuationRatio w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [firstPairValuationRatio, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr inlInr)).mpr hlt

theorem valueNeZero_511 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem powBoundInProof_1598 (A M r maxWronskianRatio X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ maxWronskianRatio) (h2 : maxWronskianRatio ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem powBoundInProof_1275 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := oneIdentity_272 (S.w d) hz'
  have heq := hs.eq
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_511 S.finsuppStrictBound a (hs.ne 0)
  obtain ⟨hNBound_5, hEcImpl⟩ := algebraMapIdentity_603 D (S.w d) a z hz (2, s)
  have isIntegralInProof_183 : maxCoordinateValuation (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s))) = maxCoordinateValuation (S.w d) a := by
    cases s
    · exact (algebraMapIdentity_603 D (S.w d) a z hz (2, true)).1
    · have e : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, true)) = subMemSubmodule a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e]
      exact (algebraMapIdentity_603 D (S.w d) a z hz (2, false)).1
  obtain ⟨N, hXIdentity_2⟩ : ∃ N, maxCoordinateValuation (S.w d) a = N := ⟨_, rfl⟩
  rw [hXIdentity_2] at hNBound_5 isIntegralInProof_183 hoff
  have hNdImpl : N ≠ 0 := hXIdentity_2 ▸ valueNeZero_511 (S.w d) a (hs.ne 0)
  have hr' : firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s))) = 1 ∧
      eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold ToMultisetCondition at h
    rw [ite_eq_right hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := maxEqN (S.w d) _ N hNBound_5 hNdImpl hc
  have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) = 1 := by
    rw [firstPairValuationRatio, hNBound_5, hm1, div_self hNdImpl]
  have hm2Impl : max (S.w d (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s)) 0))
      (S.w d (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [firstPairValuationRatio, isIntegralInProof_183, div_eq_one_iff_eq hNdImpl] at h
    exact h
  have hchart : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : subMemSubmodule a (algebraMap K F z) (2, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e1 : subMemSubmodule a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e2 : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e3Impl : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, e3Impl, map_mul, hu, one_mul] at hm2Impl
      refine ⟨hm1, by rw [max_comm]; exact hm2Impl, ?_⟩
      rw [eighthPowerDifference, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : subMemSubmodule a (algebraMap K F z) (2, true) 0 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e1 : subMemSubmodule a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e2 : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e3Impl : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, e3Impl, map_mul, hu, one_mul] at hm2Impl
      refine ⟨hm2Impl, by rw [max_comm]; exact hm1, ?_⟩
      rw [eighthPowerDifference, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := hchart
  have hNatDegreeLeN_2 : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    powIdentity_791 S a heq inlInr h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hEquivPermIdentity_2 : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [eighthPowerGapRatio, hNBound_5, hbe, hNatDegreeLeN_2]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [hEquivPermIdentity_2, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl)), ← hNatDegreeLeN_2] at h
    exact h
  obtain ⟨lamInProof_83, h2InProof_3⟩ := ltTrichotomyExfalsoEq_3 (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, lamInProof_82⟩ :=
    ltTrichotomyExfalsoEq_3 (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have hallImpl : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, lamInProof_83, h2InProof_3, lamInProof_82]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [hNatDegreeLeN_2, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have hPle : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have factorialInProof_189 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have hNatDegreeLeN : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNeInProof
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne hPle hNeInProof
    have hInsertNotMem : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm factorialInProof_189 (not_lt.mp fun lastInProof_6 => hoff ⟨hPl, lastInProof_6, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hInsertNotMem]; exact hRs), hInsertNotMem]
      at hNeInProof
    exact hNeInProof rfl
  obtain ⟨⟨i, j, hij, hi0Impl, hj0⟩, -, -⟩ := maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ maxWronskianRatio D (S.w d) a := by
    have h := powEqMul_120 S a e he i j hIDistinct_2 hi0Impl hj0 d
    rw [map_mul, powIdentity_687 S a heq inlInr h1.1 i j hij d, hNatDegreeLeN, map_div₀, map_mul,
      hallImpl i, hallImpl j] at h
    rw [h, maxWronskianRatio, hXIdentity_2, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have lamInProof_97 : S.finsuppStrictBound 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right h2InProof_4.le _
      _ < 1 := by rw [mul_one]; exact h2InProof_4
  have hlt0 : S.finsuppStrictBound (4 * a 0 ^ 8) < S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.finsuppStrictBound 4 * S.finsuppStrictBound (a 0) ^ 8 ≤ S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < maxCoordinateValuation S.finsuppStrictBound a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) lamInProof_97
  have hlt := mapZeroNotLtZeroLt_2 S hlt0 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hLeTransIdentity_84 : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl))).mpr hlt.le
  have hNbNonneg : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ hNdImpl)
  have hZ2 : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := hZImpl
    unfold maxNonnegative_3 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [weightedWronskianRatio, hem, hEcImpl, hEquivPermIdentity_2, one_pow, one_pow, mul_one, one_mul, max_eq_left hLeTransIdentity_84,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ hNbNonneg, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := powBoundInProof_1598 (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (maxWronskianRatio D (S.w d) a) X _ _ (pow_ne_zero _ hNdImpl) hPle factorialInProof_189 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem leSupMemUnivEq_9 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordinateValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have finrankIdentity_2 : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = maxCoordinateValuation w a ^ n → w x = maxCoordinateValuation w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < maxCoordinateValuation w a ^ 4 → w x = maxCoordinateValuation w a → w y = maxCoordinateValuation w a := by
    intro x y h hx
    apply finrankIdentity_2 4 y (by norm_num)
    have hPowLeX_3 : w (x ^ 4) = maxCoordinateValuation w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [hPowLeX_3]; exact h), hPowLeX_3]
  have equivPerm : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < maxCoordinateValuation w a ^ 4 := by rw [equivPerm]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < maxCoordinateValuation w a ^ 4 := by rw [equivPerm]; exact hR
  have h0 : w (a 0) = maxCoordinateValuation w a := by
    by_contra h0
    have h1 : w (a 1) ≠ maxCoordinateValuation w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ maxCoordinateValuation w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : maxCoordinateValuation w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ maxCoordinateValuation w a → w (a i ^ 8) < maxCoordinateValuation w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have e3Impl : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < maxCoordinateValuation w a ^ 8 := by
        rw [e3Impl]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = maxCoordinateValuation w a := tr _ _ hP' h0
  have h2 : w (a 2) = maxCoordinateValuation w a := tr _ _ hR' h0
  have hN : maxCoordinateValuation w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = maxCoordinateValuation w a
    apply finrankIdentity_2 8 _ (by norm_num)
    have pointsInProof_14 : w (a 2 ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have e3Impl : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [e3Impl, Valuation.map_neg, map_mul, pointsInProof_14, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * maxCoordinateValuation w a ^ 4 := mul_le_mul' le_rfl hS
        _ < maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, pointsInProof_14]

theorem sizeUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  have e : ∀ i, S.finsuppStrictBound (a i) = S.finsuppStrictBound (a 0) := fun i =>
    finitePlaceMaximalIdealInjEq (by simpa using hNeInProof i) (by simpa using hNeInProof 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  intro i
  rw [e i]
  unfold maxCoordinateValuation
  exact le_antisymm (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem powIdentity_768 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (hNeInProof : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (coordinateWronskian D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (coordinateWronskian D a i j) = S.w d e * S.w d Y ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 := by
  have e1 : coordinateWronskian D a i j = coordinateWronskian D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (hNeInProof i) (hNeInProof j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem powLeX_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : SubMatrixRelEqCases D a) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hnx : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
  have hM : 0 < maxCoordinateValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hDetFinThree_33 := algebraMapIdentity_603 D (S.w d) a z hz (0, s)
  rw [hDetFinThree_33.2] at hnx
  have hPowIdentityIdentity_6 := powIdentity_768 S a e _ d 0 1 hNeInProof htop
    (powEqMul_120 S a e he 0 1 (by decide) (hallImpl 0) (hallImpl 1) d)
    (powIdentity_687 S a heq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_11 := powIdentity_768 S a e _ d 0 2 hNeInProof htop
    (powEqMul_120 S a e he 0 2 (by decide) (hallImpl 0) (hallImpl 2) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have valuationEqOne_74 := powIdentity_768 S a e _ d 1 2 hNeInProof htop
    (powEqMul_120 S a e he 1 2 (by decide) (hallImpl 1) (hallImpl 2) d)
    (powIdentity_791 S a heq inlInr h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (coordinateWronskian D a q.1 q.2) ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
    intro q
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (coordinateWronskian D a 0 1) ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) * maxCoordinateValuation (S.w d) a ^ 2 := by
    unfold pairedWronskianRatio
    rw [hDetFinThree_33.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]
  have hA := le_of_mul_le_mul_right (hPowIdentityIdentity_6 ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (hPowIdentityIdentity_11 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (valuationEqOne_74 ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ^ 2 * (maxWronskianRatio D (S.w d) a * maxWronskianRatio D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) * maxWronskianRatio D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem lamIdentity_134 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : eighthPowerDifference b ≠ 0) :
    equivPermLam_2 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : eighthPowerDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold eighthPowerDifference
    field_simp
    linear_combination heq
  have hSubEqMvPolynomial : eighthPowerDifference b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold equivPermLam_2 symbol
  rw [hg, hD, hSubEqMvPolynomial]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = primrecGtUnpair
  generalize δ (b 2 / b 3) = wittVector
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = hNLeT_2
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem powIdentity_814 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    scaledDifferentialMinor D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold scaledDifferentialMinor deletedCoordinateMinor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have e3Impl : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3Impl,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = primrecGtUnpair
  generalize δ (b 2 / b 3) = wittVector
  field_simp
  ring

theorem powEqLam_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : eighthPowerDifference b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (hrestImpl : w r < w ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 / b 3 ^ 3)) :
    w (equivPermLam_2 D δ b) * N ^ 3 = w (lam D b) * w (scaledDifferentialMinor D δ b 0) := by
  have inlInr : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self inlInr]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self inlInr]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, powIdentity_814 D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have mulBoundInProof_3 : (b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 := by
    field_simp
  rw [lamIdentity_134 D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ hrestImpl, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, mulBoundInProof_3, map_mul, map_pow, hB, one_pow, one_mul]

theorem subIdentity_196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a i j = - coordinateWronskian D a j i := by
  unfold coordinateWronskian
  ring

theorem maxBound_161 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (coordinateWronskian D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hPowIdentityIdentity_6 := powIdentity_768 S a e _ d 0 1 hNeInProof htop
    (powEqMul_120 S a e he 0 1 (by decide) (hallImpl 0) (hallImpl 1) d)
    (powIdentity_687 S a heq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_5 := powIdentity_768 S a e _ d 2 3 hNeInProof htop
    (powEqMul_120 S a e he 2 3 (by decide) (hallImpl 2) (hallImpl 3) d)
    (powIdentity_687 S a heq inlInr h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_11 := powIdentity_768 S a e _ d 0 2 hNeInProof htop
    (powEqMul_120 S a e he 0 2 (by decide) (hallImpl 0) (hallImpl 2) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_10 := powIdentity_768 S a e _ d 1 3 hNeInProof htop
    (powEqMul_120 S a e he 1 3 (by decide) (hallImpl 1) (hallImpl 3) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have valuationEqOne_74 := powIdentity_768 S a e _ d 1 2 hNeInProof htop
    (powEqMul_120 S a e he 1 2 (by decide) (hallImpl 1) (hallImpl 2) d)
    (powIdentity_791 S a heq inlInr h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_8 := powIdentity_768 S a e _ d 0 3 hNeInProof htop
    (powEqMul_120 S a e he 0 3 (by decide) (hallImpl 0) (hallImpl 3) d)
    (powIdentity_791 S a heq inlInr h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have equivPerm : ∀ i j, S.w d (coordinateWronskian D a i j) = S.w d (coordinateWronskian D a j i) := fun i j => by
    rw [subIdentity_196 D a i j, Valuation.map_neg]
  have matrixInProof_86 : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have hAckBound : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (coordinateWronskian D a 0 0) ≤ _; simp [coordinateWronskian])
    | (show S.w d (coordinateWronskian D a 0 1) ≤ _; rw [hPowIdentityIdentity_6]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 0 2) ≤ _; rw [hPowIdentityIdentity_11]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 0 3) ≤ _; rw [hPowIdentityIdentity_8]; exact bQ)
    | (show S.w d (coordinateWronskian D a 1 0) ≤ _; rw [equivPerm, hPowIdentityIdentity_6]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 1 1) ≤ _; simp [coordinateWronskian])
    | (show S.w d (coordinateWronskian D a 1 2) ≤ _; rw [valuationEqOne_74]; exact bQ)
    | (show S.w d (coordinateWronskian D a 1 3) ≤ _; rw [hPowIdentityIdentity_10]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 2 0) ≤ _; rw [equivPerm, hPowIdentityIdentity_11]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 2 1) ≤ _; rw [equivPerm, valuationEqOne_74]; exact bQ)
    | (show S.w d (coordinateWronskian D a 2 2) ≤ _; simp [coordinateWronskian])
    | (show S.w d (coordinateWronskian D a 2 3) ≤ _; rw [hPowIdentityIdentity_5]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 3 0) ≤ _; rw [equivPerm, hPowIdentityIdentity_8]; exact bQ)
    | (show S.w d (coordinateWronskian D a 3 1) ≤ _; rw [equivPerm, hPowIdentityIdentity_10]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 3 2) ≤ _; rw [equivPerm, hPowIdentityIdentity_5]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 3 3) ≤ _; simp [coordinateWronskian])

theorem powBoundInProof_1203 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (b : Fin 4 → F)
    (hb : b = subMemSubmodule a (algebraMap K F z) (0, s))
    (hnn : pairedWronskianRatio D (S.w d) b < maxWronskianRatio D (S.w d) b)
    (hmi : S.w d (scaledDifferentialMinor D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * maxCoordinateValuation (S.w d) a ^ 3)
    (hrestImpl : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (equivPermLam_2 D (S.δ d) b) := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
  have hM : 0 < maxCoordinateValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hDetFinThree_33 := algebraMapIdentity_603 D (S.w d) a z hz (0, s)
  rw [← hb] at hDetFinThree_33
  have hPowIdentity_350 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using heq
    · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, ite_true]
      simp
      linear_combination (-1 : F) * heq
  have isIntegralAdjoin_72 : ∀ i, S.w d (b i) = maxCoordinateValuation (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, htop]
  have hb0Impl : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hNeInProof]
  have hbe : eighthPowerDifference b ≠ 0 := by
    rw [hb]
    unfold eighthPowerDifference
    cases s
    · simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, sub_eq_zero] using hs.off.1
    · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, ite_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := powEqLam_4 D (S.δ d) (S.w d) b (maxCoordinateValuation (S.w d) a) hPowIdentity_350 (hb0Impl 1) (hb0Impl 3)
    hbe isIntegralAdjoin_72 _ rfl hrestImpl
  have hPowIdentityIdentity_6 := powIdentity_768 S a e _ d 0 1 hNeInProof htop
    (powEqMul_120 S a e he 0 1 (by decide) (hallImpl 0) (hallImpl 1) d)
    (powIdentity_687 S a heq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_10 := powIdentity_768 S a e _ d 1 3 hNeInProof htop
    (powEqMul_120 S a e he 1 3 (by decide) (hallImpl 1) (hallImpl 3) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hlam : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (coordinateWronskian D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (hb0Impl 1) (hb0Impl 3)), hb]
      cases s
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3]
        simp only [Bool.false_eq_true, ite_false, Matrix.cons_val_zero]
        rw [subIdentity_196, Valuation.map_neg]
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, ite_true]
        simp [coordinateWronskian]
    rw [isIntegralAdjoin_72, isIntegralAdjoin_72, ← sq, hPowIdentityIdentity_10] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have symbolInProof_6 : S.w d (equivPermLam_2 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [hlam, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := maxBound_161 S a hs inlInr h1 e he d hallImpl htop q
      rwa [hmax] at this
    have hNonnegativeEqPowLtPowLeft : S.w d (coordinateWronskian D a 0 1) ≤ pairedWronskianRatio D (S.w d) b * maxCoordinateValuation (S.w d) a ^ 2 := by
      unfold pairedWronskianRatio
      rw [hDetFinThree_33.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]
    rw [hPowIdentityIdentity_6] at hNonnegativeEqPowLtPowLeft
    rw [hDetFinThree_33.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep hNonnegativeEqPowLtPowLeft) hM) hnn
    exact lt_irrefl _ this
  rw [symbolInProof_6]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem addLeMul_50 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem powStrictBound_77 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (isIntegralAdjoin_72 : ∀ i, S.w d (b i) = N) (hb0Impl : ∀ i, b i ≠ 0)
    (hmainImpl : S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (isHomogeneousTotalDegree_4 : S.w d (2 * D (b 1 / b 3)) < S.w d T) (hbal : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (frameInProof_8 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [hmainImpl]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have inlInr : N ≠ 0 := by rw [← isIntegralAdjoin_72 0]; simpa using hb0Impl 0
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, isIntegralAdjoin_72, isIntegralAdjoin_72, div_self inlInr]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, isIntegralAdjoin_72, isIntegralAdjoin_72, div_self inlInr]
  have h2 : w 2 < 1 := oneStrictBound_41 S d
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' hEquivEqBy
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact hEquivEqBy
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have h4Impl : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt frameInProof_8 ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at h4Impl
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h4Impl
  have hIsIntegralEqBy_4 := (arithmeticAllDegreesForm K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have hE1 := addLeMul_50 w δ (S.ap d) (b 1) (b 3) (hb0Impl 3)
  have hE2Impl := addLeMul_50 w δ (S.ap d) (b 2) (b 3) (hb0Impl 3)
  rw [hh, isIntegralAdjoin_72 3, one_mul] at hE1
  rw [hB, isIntegralAdjoin_72 3, one_mul] at hE2Impl
  have hMulEqMapMul_5 : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact isHomogeneousTotalDegree_4
  have hDB' : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact hbal
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hIsIntegralEqBy_4 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) hMulEqMapMul_5
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ hMulEqMapMul_5
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, isIntegralAdjoin_72 3]
    rw [div_lt_iff₀ hNLeP]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have k1Impl : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hE2Impl
    have k2Impl : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hE1
    have hLeTransIdentity_84 : w 4 ≤ 1 := le_trans h4 hEquivEqBy
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' hLeTransIdentity_84
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := k2Impl
        _ < w T * N := mul_lt_mul_of_pos_right hDB' hNLeP
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' hLeTransIdentity_84
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := k1Impl
        _ < w T * N := mul_lt_mul_of_pos_right hMulEqMapMul_5 hNLeP
  have hDetFinThree_5 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hDetFinThree_5 hL)

theorem powBoundInProof_1221 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have heightLeFinrank : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [map_mul, map_pow, hallImpl, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h2InProof_4
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (heightLeFinrank 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hEquivIdentity : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (heightLeFinrank 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, hEquivIdentity, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem powBoundInProof_1392 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hT0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = subMemSubmodule a (algebraMap K F z) (0, s))
    (hnn : pairedWronskianRatio D (S.w d) b < maxWronskianRatio D (S.w d) b)
    (hmi : S.w d (scaledDifferentialMinor D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * maxCoordinateValuation (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (equivPermLam_2 D (S.δ d) b) := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
  have extInProof_11 : 0 < maxCoordinateValuation (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have isIntegralAdjoin_72 : ∀ i, S.w d (b i) = maxCoordinateValuation (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, htop]
  have hDetFinThree_6 : ∀ i, S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hallImpl]
  have hb0Impl : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hNeInProof]
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hChNonneg := algebraMapIdentity_603 D S.finsuppStrictBound a z hz (0, s)
  rw [← hb] at hChNonneg
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hT0Impl
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 inlInr (by rw [← h1.1, h, map_zero])
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 inlInr (by rw [← h1.2.1, h, map_zero])
  have hT : S.finsuppStrictBound (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have hAdjoinMembership_3 : ∀ i, D (b i / b 3) = coordinateWronskian D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold coordinateWronskian
    field_simp
  have hDrestrict : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hT, map_mul, hAdjoinMembership_3, map_div₀, map_pow, hDetFinThree_6]
    have hle : S.finsuppStrictBound (coordinateWronskian D b 3 i) / maxCoordinateValuation S.finsuppStrictBound a ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr)), ← hChNonneg.2, ← hChNonneg.1]
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hChNonneg.1]; exact inlInr))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.finsuppStrictBound 2 * (S.finsuppStrictBound (coordinateWronskian D b 3 i) / maxCoordinateValuation S.finsuppStrictBound a ^ 2) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a :=
          mul_le_mul' le_rfl hle
      _ < maxWronskianRatio D S.finsuppStrictBound a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hT0Impl) h2InProof_4
  have isHomogeneousTotalDegree_4 : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have hPowIdentityIdentity_10 := powIdentity_768 S a e _ d 1 3 hNeInProof htop
      (powEqMul_120 S a e he 1 3 (by decide) (hallImpl 1) (hallImpl 3) d)
      (powIdentity_1201 S a hs.eq inlInr h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (coordinateWronskian D b 3 1) = S.w d (coordinateWronskian D a 1 3) := by
      rw [hb]
      cases s
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3]
        simp only [Bool.false_eq_true, ite_false, Matrix.cons_val_zero]
        rw [subIdentity_196, Valuation.map_neg]
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, ite_true]
        simp [coordinateWronskian]
    rw [hAdjoinMembership_3, map_div₀, map_pow, isIntegralAdjoin_72, e1, hPowIdentityIdentity_10, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hPowIdentity_480 : S.w d ((b 2 / b 3) ^ 4 - 1) * maxCoordinateValuation (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← isIntegralAdjoin_72 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := hb0Impl 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) hR0Impl)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, isHomogeneousTotalDegree_4, ← mul_lt_mul_iff_of_pos_right extInProof_11]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          maxCoordinateValuation (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← hPowIdentity_480]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            maxCoordinateValuation (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * maxCoordinateValuation (S.w d) a ^ 4 := by
          simp only [map_mul]
  have frameInProof_8 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right extInProof_11, hPowIdentity_480, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have hmainImpl : S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, isIntegralAdjoin_72, isIntegralAdjoin_72, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, isIntegralAdjoin_72 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact powBoundInProof_1203 D S a z hz hs inlInr h1 e he d s hallImpl htop b hb hnn hmi
    (powStrictBound_77 arithmeticAllDegreesForm D S d b _ _ isIntegralAdjoin_72 hb0Impl hmainImpl (hDrestrict 1) (hDrestrict 2) hQ frameInProof_8)

theorem subEqMul_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ' c 0 - scaledDifferentialMinor D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * coordinateWronskian D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * coordinateWronskian D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * coordinateWronskian D c 1 2) := by
  have e3Impl : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold scaledDifferentialMinor deletedCoordinateMinor coordinateWronskian
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3Impl,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem powIdentity_1199 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (e g : F) (inlInr_2 hDetFinThree_10 : Γ)
    (inlInr : inlInr_2 ≠ 0) (hValueNeZero_27 : hDetFinThree_10 ≠ 0) (cardInProof_126 : ∀ i, S.finsuppStrictBound (c i) = inlInr_2) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.finsuppStrictBound (c 0 ^ 4 - c 1 ^ 4) = inlInr_2 ^ 4) (hR : S.finsuppStrictBound (c 0 ^ 4 - c 2 ^ 4) = inlInr_2 ^ 4)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ hDetFinThree_10 * inlInr_2 ^ 2)
    (he0 : S.finsuppStrictBound e * inlInr_2 ^ 8 = hDetFinThree_10)
    (detFinThree_24 : S.finsuppStrictBound (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < hDetFinThree_10)
    (algebraMapInProof_155 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * coordinateWronskian D c 1 3)) <
      hDetFinThree_10 * inlInr_2 ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (hCoeffLeN : S.finsuppStrictBound g ≤ inlInr_2 ^ 8)
    (d : S.Dir) :
    S.w d (scaledDifferentialMinor D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < hDetFinThree_10 * inlInr_2 ^ 7 := zero_lt_iff.mpr (mul_ne_zero hValueNeZero_27 (pow_ne_zero _ inlInr))
  have hInlInrEqZeroLtIff : 0 < inlInr_2 := zero_lt_iff.mpr inlInr
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.finsuppStrictBound (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.finsuppStrictBound 2 * inlInr_2 := fun i => by
    rw [← cardInProof_126 i]; exact hφ (c i)
  have ht1Impl : S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [subEqMul_15, map_mul, map_mul, hR]
    have htermImpl : ∀ i j k, S.finsuppStrictBound ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤
        S.finsuppStrictBound 2 * inlInr_2 * (hDetFinThree_10 * inlInr_2 ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (hplImpl j k)
    have hsum := Valuation.map_add_le S.finsuppStrictBound (Valuation.map_sub_le S.finsuppStrictBound (htermImpl 1 2 3) (htermImpl 2 1 3))
      (htermImpl 3 1 2)
    have h4 : S.finsuppStrictBound 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' h2InProof_4.le h2InProof_4.le
    calc S.finsuppStrictBound 4 * S.finsuppStrictBound ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * coordinateWronskian D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * coordinateWronskian D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * coordinateWronskian D c 1 2) * inlInr_2 ^ 4
        ≤ 1 * (S.finsuppStrictBound 2 * inlInr_2 * (hDetFinThree_10 * inlInr_2 ^ 2)) * inlInr_2 ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.finsuppStrictBound 2 * (hDetFinThree_10 * inlInr_2 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < hDetFinThree_10 * inlInr_2 ^ 7 := mul_lt_of_lt_one_left hpos h2InProof_4
  have addBound_7 : S.finsuppStrictBound ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, cardInProof_126, cardInProof_126, cardInProof_126]
    calc inlInr_2 ^ 4 * inlInr_2 * (inlInr_2 * inlInr_2) * S.finsuppStrictBound (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < inlInr_2 ^ 4 * inlInr_2 * (inlInr_2 * inlInr_2) * hDetFinThree_10 :=
          mul_lt_mul_of_pos_left detFinThree_24 (by
            exact zero_lt_iff.mpr (by simp [inlInr]))
      _ = hDetFinThree_10 * inlInr_2 ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have idealMembershipAddBound : S.finsuppStrictBound ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, cardInProof_126, cardInProof_126, cardInProof_126]
    calc inlInr_2 ^ 4 * (inlInr_2 * inlInr_2 * inlInr_2) * S.finsuppStrictBound e * (S.finsuppStrictBound 2 * S.finsuppStrictBound g)
        ≤ inlInr_2 ^ 4 * (inlInr_2 * inlInr_2 * inlInr_2) * S.finsuppStrictBound e * (S.finsuppStrictBound 2 * inlInr_2 ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hCoeffLeN)
      _ = S.finsuppStrictBound 2 * ((S.finsuppStrictBound e * inlInr_2 ^ 8) * inlInr_2 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < hDetFinThree_10 * inlInr_2 ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos h2InProof_4
  have hsplit : scaledDifferentialMinor D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (scaledDifferentialMinor D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * coordinateWronskian D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.finsuppStrictBound (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, cardInProof_126, cardInProof_126, cardInProof_126, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine subEqZeroMapZeroEq_2 S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ht1Impl algebraMapInProof_155)) addBound_7)) idealMembershipAddBound)

theorem powIdentity_972 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (powBoundInProof_1221 S a heq inlInr hP hallImpl d) ?_
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have heightLeFinrank : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [map_mul, map_pow, hallImpl, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h2InProof_4
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (heightLeFinrank 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hEquivIdentity : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (heightLeFinrank 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt hEquivIdentity zero_le zero_le))

theorem powIdentity_1153 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) :
    S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.finsuppStrictBound (a x ^ 4 + t * a y ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, hallImpl]
      · rcases ht with rfl | rfl <;> simp [hallImpl]
  have hs1 : S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, hallImpl, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h2InProof_4), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) * S.finsuppStrictBound (a 2 ^ 4 + a 3 ^ 4) =
      S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) * S.finsuppStrictBound (a 2 ^ 4 + a 3 ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ inlInr)))
  exact absurd prod (ne_of_lt this)

theorem powBoundInProof_1829 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNeInProof := hs.ne
  have htop := leSupMemUnivEq_9 (S.w d) a hs.eq hon.1 hon.2.1
  have hallImpl := sizeUnfoldEq S a hNeInProof d htop
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hallImpl 0]; simpa using hNeInProof 0
  have hem : 1 ≤ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold ToMultisetCondition at hR
  rw [ite_eq_right hc] at hR
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) <
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := hZImpl
  unfold maxNonnegative_3 at hZ'
  rw [ite_eq_left hnb] at hZ'
  have hnx : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have symbolInProof_6 : S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨powLeX_6 S a z hz X hs inlInr h1 e he d s hallImpl htop hnx, ?_⟩
  have hT0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (powBoundInProof_1392 arithmeticAllDegreesForm D S a z hz hs inlInr hT0Impl h1 e he d s hallImpl htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) symbolInProof_6
  · have algebraMapInProof_155 := NoncongruentCase.powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
      pairInProof_27 hX hjm hnuImpl hallImpl
    have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
    have hChNonneg := algebraMapIdentity_603 D S.finsuppStrictBound a z hz (0, s)
    have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (0, s)) i j) ≤
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
      rw [← hChNonneg.2, ← hChNonneg.1]
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hChNonneg.1]; exact inlInr))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.finsuppStrictBound (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have hCoeffLeN : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, hallImpl]
      · rw [map_pow, hallImpl]
      · rw [map_mul, map_pow, map_pow, hallImpl, hallImpl, ← pow_add]
    have hInsertNotMem : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have h0Impl : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 inlInr
      rw [← h1.2.1, h0Impl, map_zero]
    cases s
    · have hk : equivPermLam 0 a = subMemSubmodule a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have hm := powIdentity_1199 S (subMemSubmodule a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) inlInr hValueNeZero_27
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hallImpl])
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hNeInProof])
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using h1.1) (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using h1.2.1) hplImpl he.1
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using (he.2 1 3 (by decide) (hallImpl 1) (hallImpl 3)).2)
        (by rw [← hk]; exact ((algebraMapInProof_155 0).2))
        (by simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3]; simp; linear_combination hs.eq) hCoeffLeN d
      have e0 : subMemSubmodule a (algebraMap K F z) (0, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e1 : subMemSubmodule a (algebraMap K F z) (0, false) 1 = a 1 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e2 : subMemSubmodule a (algebraMap K F z) (0, false) 2 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e3Impl : subMemSubmodule a (algebraMap K F z) (0, false) 3 = a 3 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      rw [e0, e1, e2, e3Impl] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ hInsertNotMem
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : equivPermLam 2 a = subMemSubmodule a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have hm := powIdentity_1199 S (subMemSubmodule a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) inlInr hValueNeZero_27
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hallImpl])
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hNeInProof])
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat] using
          powIdentity_1153 S a hs.eq inlInr h1.1 hallImpl)
        (by
          have : S.finsuppStrictBound (a 2 ^ 4 - a 0 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat] using this) hplImpl he.1
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian] using (he.2 3 1 (by decide) (hallImpl 3) (hallImpl 1)).2)
        (by rw [← hk]; exact ((algebraMapInProof_155 2).2))
        (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; linear_combination hs.eq) hCoeffLeN d
      have hNatDegreeLeN := powIdentity_972 S a hs.eq inlInr h1.1 hallImpl d
      have hPowIdentity_132 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : subMemSubmodule a (algebraMap K F z) (0, true) 0 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e1 : subMemSubmodule a (algebraMap K F z) (0, true) 1 = a 3 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e2 : subMemSubmodule a (algebraMap K F z) (0, true) 2 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e3Impl : subMemSubmodule a (algebraMap K F z) (0, true) 3 = a 1 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e0, e1, e2, e3Impl] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, hNatDegreeLeN,
        hPowIdentity_132] at hm
      apply mul_right_cancel₀ hInsertNotMem
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact powBoundInProof_1221 S a hs.eq inlInr h1.1 hallImpl d
    · simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]

theorem leSupMemUnivEq_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordinateValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = maxCoordinateValuation w a ^ 4 → w (a i) = maxCoordinateValuation w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < maxCoordinateValuation w a ^ 4 → w (a i) = maxCoordinateValuation w a →
      w (a j) = maxCoordinateValuation w a := by
    intro i j hd hi
    apply h4
    have hMemIccIdentity : w (a i ^ 4) = maxCoordinateValuation w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [hMemIccIdentity]; exact hd), hMemIccIdentity]
  have hMulMemAdjoin : ∀ i j, w (a i ^ 4 - a j ^ 4) < maxCoordinateValuation w a ^ 4 → w (a j ^ 4 - a i ^ 4) < maxCoordinateValuation w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have hValuationIdentity_22 : ∀ i, w (a i) < maxCoordinateValuation w a → w (a i ^ 8) < maxCoordinateValuation w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨h01Impl, hAddSubgroupBound, h12⟩ := hon
  have h0 : w (a 0) = maxCoordinateValuation w a := by
    by_contra h0
    have analyticAtInProof := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (hMulMemAdjoin 0 1 h01Impl) h)
    have l2Impl := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (hMulMemAdjoin 0 2 hAddSubgroupBound) h)
    have expLeNorm : w (a 3) < maxCoordinateValuation w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < maxCoordinateValuation w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (hValuationIdentity_22 1 l1) (hValuationIdentity_22 2 l2Impl))) (hValuationIdentity_22 0 analyticAtInProof))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : maxCoordinateValuation w a = w (a t) := ht
    have hallImpl : ∀ t, w (a t) < maxCoordinateValuation w a := by intro t; fin_cases t <;> assumption
    have hlt := hallImpl t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 h01Impl h0
  have h2 := hp 0 2 hAddSubgroupBound h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < maxCoordinateValuation w a ^ 4 := lt_of_le_of_lt zero_le h01Impl
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < maxCoordinateValuation w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ maxCoordinateValuation w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * maxCoordinateValuation w a ^ 4 := mul_le_mul' le_rfl hy
        _ < maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 := mul_lt_mul_of_pos_right (hMulMemAdjoin 0 1 h01Impl) hpos
    have pointsInProof_14 : w (a 2 ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have coreCondition_54 : w (a 3) ^ 8 = maxCoordinateValuation w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [pointsInProof_14]; exact hP), pointsInProof_14]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp coreCondition_54.ge)

theorem nonnegativeEqMax_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    pairedWronskianRatio D w (subMemSubmodule a (algebraMap K F z) (1, s)) =
      max (w (coordinateWronskian D a 0 2)) (w (coordinateWronskian D a 1 3)) / maxCoordinateValuation w a ^ 2 := by
  have hA := (algebraMapIdentity_603 D w a z hz (1, s)).1
  unfold pairedWronskianRatio
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / maxCoordinateValuation w a ^ 2) (max_comm _ _)

theorem existsMemEqSupUnivEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (a k))
  intro i
  have hle : S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a t) := ht
  rw [ht'] at hlt
  have h := mapZeroNotLtZeroLt_2 S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h
end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3
end NoncongruentCase
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end
