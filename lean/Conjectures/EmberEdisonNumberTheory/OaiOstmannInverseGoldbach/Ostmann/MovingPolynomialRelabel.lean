import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicProductDomination
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GiantOuterFactors
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingFullSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/HarmonicHistorySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def harmonicHistorySupportSum (P : Finset ℕ) (S : Finset ℤ) (V n : ℕ)
    (Q : FrequencyTree S n → ℕ) [∀ t, NeZero (Q t)]
    (T : TreeLeafIndex n → Finset ℕ)
    (hunit : ∀ t, ∀ p : P, (p : ℕ).Coprime (Q t))
    (data : (t : FrequencyTree S n) → (ZMod (Q t))ˣ →
      List (ZMod (Q t))ˣ → Option (ArithmeticSplitData (Q t))) : ℝ :=
  ∑ t : FrequencyTree S n, frequencyLeafWeight (singleFrequencyLeaf S V) n t *
    (∑ x : TreeLeafIndex n → P, (∏ i, primeSubsetPrior P (T i) (x i)) *
      singleArithmeticLeafSupport n (data t)
        ((treeLeafTupleEquiv (ZMod (Q t))ˣ n).symm
          (fun i => ZMod.unitOfCoprime (x i : ℕ) (hunit t (x i)))))

theorem harmonic_history_support_le (P : Finset ℕ) (S : Finset ℤ) (N V n : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (Q : FrequencyTree S n → ℕ) [∀ t, NeZero (Q t)]
    (T : TreeLeafIndex n → Finset ℕ) (h J : TreeLeafIndex n → ℕ)
    (hunit : ∀ t, ∀ p : P, (p : ℕ).Coprime (Q t))
    (hsmall : ∀ t i, Q t ≤ 2 ^ h i)
    (hrange : ∀ i p, p ∈ T i → 2 ^ h i ≤ p ∧ p < 2 ^ (h i + J i))
    (data : (t : FrequencyTree S n) → (ZMod (Q t))ˣ →
      List (ZMod (Q t))ˣ → Option (ArithmeticSplitData (Q t)))
    (hmatch : ∀ t R past d, data t R past = some d →
      d.hasFrequencies (singleTreeNodeFrequencies S n t past.length)) :
    (∑ t : FrequencyTree S n, frequencyLeafWeight (singleFrequencyLeaf S V) n t *
      (∑ x : TreeLeafIndex n → P, (∏ i, primeSubsetPrior P (T i) (x i)) *
        singleArithmeticLeafSupport n (data t)
          ((treeLeafTupleEquiv (ZMod (Q t))ˣ n).symm
            (fun i => ZMod.unitOfCoprime (x i : ℕ) (hunit t (x i)))))) ≤
      (∏ i, (∑ p ∈ T i, (p : ℝ)⁻¹)⁻¹ * (3 * J i)) *
        ((4 * D ^ 3 * (1 + Real.log N)) ^ (2 ^ n - 1) *
          (2 * (V : ℝ)) ^ (2 ^ n)) := by
  let C := ∏ i, (∑ p ∈ T i, (p : ℝ)⁻¹)⁻¹ * (3 * J i)
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => by positivity
  have hlocal (t : FrequencyTree S n) := harmonic_leaf_residue_domination P (Q t) n T h J
    (hunit t) (hsmall t) hrange (singleArithmeticLeafSupport n (data t))
    (singleArithmeticLeafSupport_nonneg n (data t))
  calc
    _ ≤ ∑ t : FrequencyTree S n, frequencyLeafWeight (singleFrequencyLeaf S V) n t *
        (C * ((singleFrequencySplitList S n t).map (singleFrequencySupportBound D)).prod) := by
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (frequencyLeafWeight_nonneg _
        (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) n t)
      exact (hlocal t).trans (mul_le_mul_of_nonneg_left
        (single_arithmetic_leaf_average_le S N n D hD hS hdiv t (data t) (hmatch t)) hC)
    _ = C * ∑ t : FrequencyTree S n,
        frequencyTreeWeight (singleFrequencyKernel S D) (singleFrequencyLeaf S V) n t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [singleFrequencyTreeWeight_eq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_frequency_tree_sum_le S N V n D hD hS
      (gcd_frequency_divisor_bound S N D hS hdiv)) hC

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SampledHistoryEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem treeIntegerResidues_prime_sample (P : Finset ℕ) (Q n : ℕ)
    (hunit : ∀ p : P, (p : ℕ).Coprime Q) (x : TreeLeafTuple P n) :
    treeIntegerResidues Q n
      (treeLeafMap (fun p : P => ((p : ℕ) : ℤ)) n x)
      (treeLeafMap (fun p : P => ZMod.unitOfCoprime (p : ℕ) (hunit p)) n x) := by
  induction n with
  | zero =>
    simpa only [treeIntegerResidues, treeLeafMap, Int.cast_natCast] using
      ZMod.coe_unitOfCoprime (n := Q) (Subtype.val (show P from x)) (hunit x)
  | succ n ih => exact ⟨ih x.1, ih x.2⟩

noncomputable def sampledPrimeHistory (P : Finset ℕ) (Q n : ℕ)
    (hunit : ∀ p : P, (p : ℕ).Coprime Q) (x : TreeLeafIndex n → P)
    (pivots : Fin (2 ^ n - 1) → ℤ) : SampledPivotHistory n Q where
  bulk := treeLeafMap (fun p : P => ((p : ℕ) : ℤ)) n ((treeLeafTupleEquiv P n).symm x)
  residue := treeLeafMap (fun p : P => ZMod.unitOfCoprime (p : ℕ) (hunit p)) n
    ((treeLeafTupleEquiv P n).symm x)
  pivots := pivots
  compatible := treeIntegerResidues_prime_sample P Q n hunit _

theorem sampledPrimeHistory_residue (P : Finset ℕ) (Q n : ℕ)
    (hunit : ∀ p : P, (p : ℕ).Coprime Q) (x : TreeLeafIndex n → P)
    (pivots : Fin (2 ^ n - 1) → ℤ) :
    (sampledPrimeHistory P Q n hunit x pivots).residue =
      (treeLeafTupleEquiv (ZMod Q)ˣ n).symm (fun i => ZMod.unitOfCoprime (x i : ℕ) (hunit (x i))) := by
  apply (treeLeafTupleEquiv (ZMod Q)ˣ n).injective
  funext i
  simp only [sampledPrimeHistory, treeLeafTupleEquiv_map, Equiv.apply_symm_apply]


theorem sampled_history_square_sum_le (P : Finset ℕ) (S : Finset ℤ) (V n k : ℕ)
    (R : FrequencyTree S n → ℕ) [∀ t, NeZero (R t ^ (k + 2))]
    (D : FrequencyTree S n → PivotDependencyScheme (2 ^ n - 1))
    (hdepth : ∀ t i, (D t).depth i ≤ k)
    (hs : ∀ t i, ((D t).frequencies i).root ≠ 0)
    (hsR : ∀ t i, ((D t).frequencies i).root.natAbs ∣ R t)
    (T : TreeLeafIndex n → Finset ℕ)
    (hunit : ∀ t, ∀ p : P, (p : ℕ).Coprime (R t ^ (k + 2)))
    (pivots : FrequencyTree S n → (TreeLeafIndex n → P) → Fin (2 ^ n - 1) → ℤ)
    (W : FrequencyTree S n → (TreeLeafIndex n → P) → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hsize : ∀ t x, ‖W t x‖ ^ 2 ≤ B * frequencyLeafWeight (singleFrequencyLeaf S V) n t)
    (hvalid : ∀ t x, W t x ≠ 0 →
      (sampledPrimeHistory P (R t ^ (k + 2)) n (hunit t) x (pivots t x)).valid (D t)) :
    (∑ t, ∑ x, (∏ i, primeSubsetPrior P (T i) (x i)) * ‖W t x‖ ^ 2) ≤
      B * harmonicHistorySupportSum P S V n (fun t => R t ^ (k + 2)) T hunit
        (fun t => adaptivePivotData n (R t) k (D t) (hs t) (hsR t)) := by
  unfold harmonicHistorySupportSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hμ : 0 ≤ ∏ i, primeSubsetPrior P (T i) (x i) :=
    Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (T i) (x i))
  by_cases hw : W t x = 0
  · simp only [hw, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (mul_nonneg hB (frequencyLeafWeight_nonneg _
      (fun _ => by unfold singleFrequencyLeaf; split_ifs <;> norm_num) n t))
      (mul_nonneg hμ (singleArithmeticLeafSupport_nonneg n _ _))
  · have hp := adaptivePivotData_actual_support n (R t) k (D t) (hdepth t) (hs t) (hsR t)
      (sampledPrimeHistory P (R t ^ (k + 2)) n (hunit t) x (pivots t x)) (hvalid t x hw)
    rw [sampledPrimeHistory_residue] at hp
    rw [hp, mul_one]
    calc
      _ ≤ (∏ i, primeSubsetPrior P (T i) (x i)) *
          (B * frequencyLeafWeight (singleFrequencyLeaf S V) n t) :=
        mul_le_mul_of_nonneg_left (hsize t x) hμ
      _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators Classical ComplexConjugate SchwartzMap

noncomputable def giantOuterWeight (φ : ℝ → ℝ) (Jleft Jright : ℝ) (diagonal : Bool)
    (L R : ℝ) : ℂ :=
  (positiveLogCutoff φ Jleft L : ℂ) * (positiveLogCutoff φ Jright R : ℂ) *
    (if diagonal then ((Real.exp Jright / R : ℝ) : ℂ) else 1)

noncomputable def movingOuterKernel {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) (L R : ℝ) : ℂ :=
  movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G L R *
    giantOuterWeight φ Jleft Jright diagonal L R

theorem giantOuterWeight_polynomial (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (x : ℝ) :
    giantOuterWeight φ Jleft Jright diagonal (L.eval x) (R.eval x) =
      (giantOuterScalar diagonal : ℂ) *
        smoothPolynomialWeight (giantOuterFactors L R φ Jleft Jright B D hB hD hφ hlip diagonal) x :=
  (giantOuterFactors_value L R φ Jleft Jright B D hB hD hφ hlip hout diagonal x).symm

theorem giantOuterWeight_norm (φ : ℝ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (L R : ℝ) :
    ‖giantOuterWeight φ Jleft Jright diagonal L R‖ ≤
      giantOuterScalar diagonal * (2 * B + D * (Real.exp 2 - 1)) ^ 2 *
        (if diagonal then 1 + Real.exp 2 else 2) := by
  have hs : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  have hv := giantOuterWeight_polynomial (Polynomial.C L) (Polynomial.C R) φ Jleft Jright B D
    hB hD hφ hlip hout diagonal 0
  simp only [Polynomial.eval_C] at hv
  rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  have h := mul_le_mul_of_nonneg_left (smoothPolynomialWeight_norm
    (giantOuterFactors (Polynomial.C L) (Polynomial.C R) φ Jleft Jright B D hB hD hφ hlip diagonal) 0) hs
  rw [giantOuterFactors_budget] at h
  simpa only [mul_assoc] using h

theorem measurable_giantOuterWeight (φ : ℝ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) :
    Measurable (fun z : ℝ × ℝ => giantOuterWeight φ Jleft Jright diagonal z.1 z.2) := by
  have hc (J : ℝ) : Measurable (fun x => (positiveLogCutoff φ J x : ℂ)) := by
    have he (x : ℝ) := logCutoffPolynomialFactor_value Polynomial.X φ J B D hB hD hφ hlip hout x
    simp only [Polynomial.eval_X] at he
    exact ((logCutoffPolynomialFactor Polynomial.X φ J B D hB hD hφ hlip).continuous_value.congr he).measurable
  have hratio : Measurable (fun z : ℝ × ℝ => if diagonal then ((Real.exp Jright / z.2 : ℝ) : ℂ) else 1) := by
    cases diagonal
    · exact measurable_const
    · exact Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_snd)
  exact ((hc Jleft).comp measurable_fst |>.mul ((hc Jright).comp measurable_snd)).mul hratio

theorem measurable_movingOuterKernel {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) :
    Measurable (fun z : ℝ × ℝ => movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal z.1 z.2) :=
  (measurable_movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout).mul
    (measurable_giantOuterWeight φ Jleft Jright B D hB hD hφ hlip hout diagonal)

theorem movingOuterKernel_slice_polynomial {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal coord : Bool) (fixed z : ℝ) :
    let W := fun b => movingSmoothPolynomialFactors value (T b)
      (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    let O := giantOuterFactors (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      φ Jleft Jright B D hB hD hφ hlip diagonal
    movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
      (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) =
      ((giantOuterScalar diagonal : ℂ) *
        (movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed z) *
          conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed z)))) *
        smoothPolynomialWeight (Fin.append (pairedPolynomialFactors (W false) (W true)) O) z := by
  dsimp only
  unfold movingOuterKernel
  rw [movingRealKernelPair_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
  have hv := giantOuterWeight_polynomial (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
    φ Jleft Jright B D hB hD hφ hlip hout diagonal z
  rw [(movingCoordinate_eval coord fixed z).1, (movingCoordinate_eval coord fixed z).2] at hv
  rw [hv]
  simp only [smoothPolynomialWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportedOuterFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap

noncomputable def movingFullPairResidueCoefficient {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (a b : ℕ) : ℂ :=
  movingResidueSupportedWeight value outside (T false) a b
      (movingResidueCoefficient q value (F false) (E false) g (Dq false) S (T false) (nodes false) a b) *
    conj (movingResidueSupportedWeight value outside (T true) a b
      (movingResidueCoefficient q value (F true) (E true) g (Dq true) S (T true) (nodes true) a b))

noncomputable def movingOriginalSupportedOuterPair {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright : ℝ) (diagonal : Bool) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (t : Bool → FrequencyTree ℤ n) (XL XR : ℕ) : ℂ :=
  (movingSupportedWeight value outside (T false) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (F false) (E false) g (Dq false) S
        ψ X lo hi φ G (T false) (t false) XL XR) *
    conj (movingSupportedWeight value outside (T true) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (F true) (E true) g (Dq true) S
        ψ X lo hi φ G (T true) (t true) XL XR))) *
      giantOuterWeight φ Jleft Jright diagonal XL XR

theorem movingOriginalSupportedOuterPair_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (hT : ∀ b, (T b).Follows (t b)) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hlevels : ∀ b, (T b).Levels tier) (hcoh : ∀ b, (T b).RegularCoherent)
    (hc : ∀ b, (T b).CompensationPrimeData value)
    (hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR : ℕ) :
    let hv := fun i => (hprime i).ne_zero
    let M := movingFullPairModulus value hv outside childBound pivotBound T hf q S
    let nodes := fun b => (T b).formulaNodes value hv childBound pivotBound (hf b) (.prime false) (.prime true)
    let c := movingFullPairResidueCoefficient q value outside F E g Dq S T nodes
    movingOriginalSupportedOuterPair q value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
        Jleft Jright diagonal T t XL XR =
      if XL.Coprime XR then c (XL % M) (XR % M) *
        movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal XL XR else 0 := by
  dsimp only
  let hv := fun i => (hprime i).ne_zero
  let M := movingFullPairModulus value hv outside childBound pivotBound T hf q S
  have ht := movingFullPairModulus_tests value hv outside childBound pivotBound T hf q S
  have h := movingOriginalGiantWeight_supported_pair_factor q tier value hprime hdisjoint outside childBound pivotBound
    F E g hg Dq S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout T t hT hf hlevels hcoh hc hsmall hfmod
    XL XR (XL % M) (XR % M) M ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL M).symm)
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR M).symm)
  dsimp only [movingOriginalSupportedOuterPair]
  rw [h]
  by_cases hp : XL.Coprime XR
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact mul_assoc _ _ _
  · rw [ite_eq_right hp, ite_eq_right hp, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/GuardedRegularCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem regular_unit_tests_iff {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (XL XR : ℕ) :
    (∀ i, (XL : ZMod (p i)) ≠ 0 ∧ (XR : ZMod (p i)) ≠ 0) ↔
      XL.Coprime (∏ i, p i) ∧ XR.Coprime (∏ i, p i) := by
  simp only [← isUnit_iff_ne_zero, ZMod.isUnit_iff_coprime,
    Nat.coprime_prod_right_iff, Finset.mem_univ, forall_true_left, forall_and]

theorem guardedRegularMultiplier_eq_coprime {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ) (XL XR : ℕ) :
    guardedRegularMultiplier p active s other g XL XR =
      if XL.Coprime (∏ i, p i) ∧ XR.Coprime (∏ i, p i) then
        naturalRegularMultiplier p active s other g XL XR else 0 := by
  simp only [guardedRegularMultiplier, regular_unit_tests_iff]

theorem multiply_regular_after_support {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ) (XL XR : ℕ)
    (w c k : ℂ)
    (hw : w = if XL.Coprime XR ∧ XL.Coprime (∏ i, p i) ∧ XR.Coprime (∏ i, p i)
      then c * k else 0) :
    w * (naturalRegularMultiplier p active s other g XL XR : ℂ) =
      if XL.Coprime XR then (c * (guardedRegularMultiplier p active s other g XL XR : ℂ)) * k else 0 := by
  rw [hw, guardedRegularMultiplier_eq_coprime]
  by_cases hpair : XL.Coprime XR <;>
    by_cases hreg : XL.Coprime (∏ i, p i) ∧ XR.Coprime (∏ i, p i)
  · rw [ite_eq_left ⟨hpair, hreg⟩, ite_eq_left hreg, ite_eq_left hpair]
    ring
  · rw [ite_eq_right (fun h => hreg h.2), ite_eq_right hreg, ite_eq_left hpair]
    simp
  · rw [ite_eq_right (fun h => hpair h.1), ite_eq_right hpair]
    simp
  · rw [ite_eq_right (fun h => hpair h.1), ite_eq_right hpair]
    simp

theorem guardedRegularMultiplier_crt {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ℕ) [NeZero r] [NeZero ((∏ i, p i) * r)] (hcop : (∏ i, p i).Coprime r)
    (active : I → Bool) (s : ℤ) (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ)
    (z : ZMod ((∏ i, p i) * r) × (ZMod ((∏ i, p i) * r))ˣ) :
    guardedRegularMultiplier p active s other g z.1.val (z.2 : ZMod ((∏ i, p i) * r)).val =
      diagonalRegularMultiplier p active s other g
        (crtExternalPairEquiv p hc (crtSplitExternalEquiv (∏ i, p i) r hcop z).1) := by
  apply guardedRegularMultiplier_eq_diagonal
  · intro i
    change (z.1.val : ZMod (p i)) =
      ZMod.prodEquivPi p hc ((ZMod.chineseRemainder hcop) z.1).1 i
    have h := congrArg (fun x : ZMod ((∏ i, p i) * r) =>
      ZMod.prodEquivPi p hc ((ZMod.chineseRemainder hcop) x).1 i)
      (ZMod.natCast_zmod_val z.1)
    simpa only [map_natCast, Prod.fst_natCast, Pi.natCast_apply] using h
  · intro i
    change ((z.2 : ZMod ((∏ i, p i) * r)).val : ZMod (p i)) =
      ZMod.prodEquivPi p hc ((ZMod.chineseRemainder hcop) (z.2 : ZMod ((∏ i, p i) * r))).1 i
    have h := congrArg (fun x : ZMod ((∏ i, p i) * r) =>
      ZMod.prodEquivPi p hc ((ZMod.chineseRemainder hcop) x).1 i)
      (ZMod.natCast_zmod_val (z.2 : ZMod ((∏ i, p i) * r)))
    simpa only [map_natCast, Prod.fst_natCast, Pi.natCast_apply] using h


theorem guardedRegularMultiplier_average {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ℕ) [NeZero r] [NeZero ((∏ i, p i) * r)] (hcop : (∏ i, p i).Coprime r)
    (active : I → Bool) (s : ℤ) (other : ∀ i, ZMod (p i))
    (hs : ∀ i, (s : ZMod (p i)) ≠ 0) (ho : ∀ i, other i ≠ 0)
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) = p i)
    (F : ZMod r × (ZMod r)ˣ → ℂ) :
    (Fintype.card (ZMod ((∏ i, p i) * r) × (ZMod ((∏ i, p i) * r))ˣ) : ℂ)⁻¹ *
      (∑ z, (guardedRegularMultiplier p active s other g z.1.val
        (z.2 : ZMod ((∏ i, p i) * r)).val : ℂ) *
          F (crtSplitExternalEquiv (∏ i, p i) r hcop z).2) =
      ((∏ i, if active i then (1 : ℝ) else 1 - (p i : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ * ∑ z, F z) := by
  simp_rw [guardedRegularMultiplier_crt p hc r hcop active s other g]
  exact diagonalRegularMultiplier_crt p hc r hcop active s other hs ho g hg henergy F

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFieldSpectator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

@[simp] theorem MovingGiantTree.castConstant_fieldAmplitude {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) {n C E : ℕ} (h : C = E)
    (T : MovingGiantTree n C) (x y : ZMod q) (bulk : TreeLeafTuple (ZMod q)ˣ n) :
    movingFieldGiantAmplitude g D (T.castConstant h) x y bulk =
      movingFieldGiantAmplitude g D T x y bulk := by
  subst E
  rfl

theorem buildMovingSlotData_modular_spectator {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (x y : ZMod q)
    (z : TreeLeafTuple (ZMod q)ˣ n)
    (hz : TreeNaturalLift n (movingSlotValues value n bulk) z) :
    movingModularSpectator value q g D (buildMovingSlotData n t small bulk samples) x y =
      movingFieldGiantAmplitude g D
        (buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value)) x y z := by
  induction samples generalizing x y with
  | leaf =>
    change (MovingSlotReversal.naturalProduct value (show List σ from bulk) : ZMod q) =
      (show (ZMod q)ˣ from z) at hz
    simp only [buildMovingSlotData, movingModularSpectator, MovingSampleSlots.values,
      buildMovingGiantTree, movingFieldGiantAmplitude, movingSlotValues, treeLeafProduct,
      flattenMovingSlots, movingNaturalProduct_append, Nat.cast_mul, hz]
    congr 2
    ring
  | @node n samples left right ihL ihR =>
    change TreeNaturalLift n (movingSlotValues value n bulk.1) z.1 ∧
      TreeNaturalLift n (movingSlotValues value n bulk.2) z.2 at hz
    let u := movingCompensationSlots n samples
    let L := buildMovingSlotData n t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 left
    let R := buildMovingSlotData n t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 right
    let p := (MovingSlotData.step t.1
      (flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1)
      (flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2)
      (flattenMovingSlots n u) L R false).modularPivot value q x y
    have hp : p = reconstructedEntry (t.1 : ZMod q)
        ((frequencyRoot n t.2.1 : ℤ) : ZMod q) ((frequencyRoot n t.2.2 : ℤ) : ZMod q)
        (treeLeafProduct n (compensationLeafProducts n (movingCompensationValues value n samples)) : ℕ)
        (x * (treeLeafProduct n (movingSlotValues value n small.1) : ℕ) *
          (treeLeafProduct n z.1 : (ZMod q)ˣ))
        (y * (treeLeafProduct n (movingSlotValues value n small.2) : ℕ) *
          (treeLeafProduct n z.2 : (ZMod q)ˣ)) := by
      simp only [p, L, R, MovingSlotReversal.modularPivot, MovingSlotData.step,
        buildMovingSlotData_frequency, movingNaturalProduct_append, movingSlotValues_flatten,
        reconstructedEntry, Nat.cast_mul]
      rw [hz.1.product, hz.2.product, ← movingCompensationValues_product]
      congr 1
      ring
    have hL := ihL t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 p x z.1 hz.1
    have hR := ihR t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 p y z.2 hz.2
    change (if p = 0 then 0 else
      movingModularSpectator value q g D L p x * star (movingModularSpectator value q g D R p y)) = _
    rw [hL, hR]
    simp only [buildMovingGiantTree, MovingSampleSlots.values, movingSlotValues,
      movingFieldGiantAmplitude, MovingGiantTree.castConstant_frequency,
      buildMovingGiantTree_frequency, MovingGiantTree.castConstant_fieldAmplitude]
    rw [← hp]
    dsimp only [u]
    rw [movingSlotValues_append, movingSlotValues_append, movingCompensationValues_product]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFieldDiagram.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate


theorem buildMovingSlotData_field_diagram {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (n : ℕ) (t : FrequencyTree ℤ n)
    (small : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n)
    (hfreq : movingGiantFrequencyUnits q n t)
    (hsmall : ((treeLeafProduct n (movingSlotValues value n small) : ℕ) : ZMod q) ≠ 0)
    (hsamples : (samples.values value).UnitsAt q) :
    ∃ (U : (ZMod q)ˣ) (R : RationalTreeData (ZMod q)ˣ n U),
      ∀ (g : ZMod q → ℂ) (D A B : (ZMod q)ˣ)
        (bulk : TreeLeafTuple (List σ) n) (z : TreeLeafTuple (ZMod q)ˣ n),
        TreeNaturalLift n (movingSlotValues value n bulk) z →
        movingModularSpectator value q g D (buildMovingSlotData n t small bulk samples) A B =
          rationalTreeAmplitude g D R A B (transferConjugations n false) z := by
  let T := buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value)
  have hT : T.UnitsAt q := buildMovingGiantTree_units t _ _ hfreq hsmall hsamples
  obtain ⟨U, R, _, _, hR⟩ := T.exists_field_diagram hT
  refine ⟨U, R, ?_⟩
  intro g D A B bulk z hz
  rw [buildMovingSlotData_modular_spectator value g D n t small bulk samples A B z hz]
  exact hR g D A B z false

theorem moving_field_pair_diagrams {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (n : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ side, movingGiantFrequencyUnits q n (t side))
    (hsmall : ∀ side, ((treeLeafProduct n (movingSlotValues value n (small side)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ side, ((samples side).values value).UnitsAt q)
    (D A B : Bool → (ZMod q)ˣ) :
    ∃ d : Bool → SpectatorDiagram q n,
      (∀ side, (d side).conjugations = transferConjugations n false) ∧
      ∀ (g : ZMod q → ℂ) (bulk : Bool → TreeLeafTuple (List σ) n)
        (z : Bool → TreeLeafTuple (ZMod q)ˣ n),
        (∀ side, TreeNaturalLift n (movingSlotValues value n (bulk side)) (z side)) →
        (movingModularSpectator value q g (D false)
          (buildMovingSlotData n (t false) (small false) (bulk false) (samples false)) (A false) (B false) *
          conj (movingModularSpectator value q g (D true)
            (buildMovingSlotData n (t true) (small true) (bulk true) (samples true)) (A true) (B true))) =
          (d false).value g (z false) * conj ((d true).value g (z true)) := by
  have h side := buildMovingSlotData_field_diagram value n (t side) (small side) (samples side)
    (hfreq side) (hsmall side) (hsamples side)
  choose U R hR using h
  let d (side : Bool) : SpectatorDiagram q n :=
    ⟨D side, U side, R side, A side, B side, transferConjugations n false⟩
  refine ⟨d, fun _ => rfl, ?_⟩
  intro g bulk z hz
  rw [hR false g (D false) (A false) (B false) (bulk false) (z false) (hz false),
    hR true g (D true) (A true) (B true) (bulk true) (z true) (hz true)]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RealBulkKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def realValueFullSupport {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (X lo hi L R : ℝ) : Prop :=
  realValueNodeSupport value childBound pivotBound T L R ∧
    ∀ j, T.realValueLeafModuli value L R j / X ∈ Set.Icc lo hi

noncomputable def realValueSupportFlag {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (X lo hi L R : ℝ) : ℂ :=
  if realValueFullSupport value childBound pivotBound T X lo hi L R then 1 else 0

noncomputable def realValueKernel {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  realValueSupportFlag value childBound pivotBound T X lo hi L R *
    realValueSmoothWeight value T ψ X lo hi hlo hhi φ G L R

theorem realValueSupportFlag_norm {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (X lo hi L R : ℝ) : ‖realValueSupportFlag value childBound pivotBound T X lo hi L R‖ ≤ 1 := by
  unfold realValueSupportFlag
  split_ifs <;> norm_num

theorem realValueSupportFlag_nat {σ : Type*} (value : σ → ℕ) (hv : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (X lo hi L R : ℝ) :
    realValueSupportFlag (fun i => (value i : ℝ)) childBound pivotBound T X lo hi L R =
      movingRealGateWeight value T
        (T.formulaNodes value hv childBound pivotBound hf (.prime false) (.prime true))
        X lo hi (topGiantReal L R) := by
  have hn := realValueNodeSupport_nat value hv childBound pivotBound T hf
    (.prime false) (.prime true) (topGiantReal L R)
  simp only [HistoryFormula.realEval_prime, topGiantReal, Bool.false_eq_true, ite_false, ite_true] at hn
  simp only [realValueSupportFlag, realValueFullSupport, movingRealGateWeight,
    movingArchimedeanFlag, movingRealWindowFlag, MovingSlotData.realValueLeafModuli_nat,
    topGiantReal, Bool.false_eq_true, ite_false, ite_true]
  rw [hn]
  split_ifs <;> simp_all

theorem realValueKernel_nat {σ : Type*} (value : σ → ℕ) (hv : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) :
    realValueKernel (fun i => (value i : ℝ)) childBound pivotBound T ψ X lo hi hlo hhi φ G L R =
      movingRealKernel value T
        (T.formulaNodes value hv childBound pivotBound hf (.prime false) (.prime true))
        ψ X lo hi hlo hhi φ G L R := by
  rw [realValueKernel, realValueSupportFlag_nat value hv childBound pivotBound T hf,
    realValueSmoothWeight_nat]
  rfl

theorem MovingSlotReversal.continuous_bulkLogComposite {σ : Type*}
    (base : σ → ℝ) (S : Finset σ) (s : MovingSlotReversal σ)
    (L R : (σ → ℝ) → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => s.realCompositePivot (bulkLogValues base S x) (L x) (R x)) := by
  unfold realCompositePivot
  exact (((continuous_const.mul
    (continuous_realSlotProduct _ (continuous_bulkLogValues base S) s.rightSlots)).mul hR).sub
    ((continuous_const.mul
    (continuous_realSlotProduct _ (continuous_bulkLogValues base S) s.leftSlots)).mul hL)).div_const _

theorem isClosed_bulkLogNodeSupport {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : ∀ i ∈ S, T.CompensationAbsent i) (L R : (σ → ℝ) → ℝ)
    (hL : Continuous L) (hR : Continuous R) :
    IsClosed {x | realValueNodeSupport (bulkLogValues base S x) childBound pivotBound T (L x) (R x)} := by
  induction T generalizing L R with
  | leaf => simpa only [realValueNodeSupport, Set.ofPred_true] using isClosed_univ
  | @node n s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right false
    have hQ := step.continuous_bulkLogComposite base S L R hL hR
    have hp := step.continuous_bulkLogPivot base S (fun i hi => (hT i hi).1) L R hL hR
    have hgap := hR.mul (continuous_realSlotProduct _ (continuous_bulkLogValues base S) CR)
    exact (isClosed_le continuous_const hQ).inter
      ((isClosed_le hQ continuous_const).inter ((isClosed_le continuous_const hgap).inter
        ((ihL (fun i hi => (hT i hi).2.1) _ L hp hL).inter
          (ihR (fun i hi => (hT i hi).2.2) _ R hp hR))))

theorem isClosed_bulkLogFullSupport {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : ∀ i ∈ S, T.CompensationAbsent i) (X lo hi : ℝ) (L R : (σ → ℝ) → ℝ)
    (hL : Continuous L) (hR : Continuous R) :
    IsClosed {x | realValueFullSupport (bulkLogValues base S x) childBound pivotBound T X lo hi (L x) (R x)} := by
  have hw : IsClosed {x | ∀ j, T.realValueLeafModuli (bulkLogValues base S x) (L x) (R x) j / X ∈ Set.Icc lo hi} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    exact isClosed_Icc.preimage ((T.continuous_bulkLogLeafModuli base S hT L R hL hR j).div_const X)
  exact (isClosed_bulkLogNodeSupport base S childBound pivotBound T hT L R hL hR).inter hw

theorem measurable_bulkLogKernel {σ : Type*} [Fintype σ] (base : σ → ℝ) (S : Finset σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : ∀ i ∈ S, T.CompensationAbsent i) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (L R : ℝ) : Measurable (fun x => realValueKernel (bulkLogValues base S x)
      childBound pivotBound T ψ X lo hi hlo hhi φ G L R) := by
  have hg : Measurable (fun x => realValueSupportFlag (bulkLogValues base S x)
      childBound pivotBound T X lo hi L R) := by
    unfold realValueSupportFlag
    exact Measurable.ite
      (isClosed_bulkLogFullSupport base S childBound pivotBound T hT X lo hi
        (fun _ => L) (fun _ => R) continuous_const continuous_const).measurableSet
      measurable_const measurable_const
  exact hg.mul (continuous_bulkLogSmoothWeight base S T hT ψ X lo hi hlo hhi φ G B D hB hD
    hφ hlip hout (fun _ => L) (fun _ => R) continuous_const continuous_const).measurable

theorem realValueKernel_norm {σ : Type*} (value : σ → ℝ) (i : σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) :
    ‖realValueKernel value childBound pivotBound T ψ X lo hi hlo hhi φ G L R‖ ≤
      movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  rw [realValueKernel, norm_mul]
  have hb := realValueSmoothWeight_norm value i T hT ψ X lo hi V hlo hhi hV
    φ G B D hB hD hφ hlip hout L R
  exact (mul_le_mul_of_nonneg_right (realValueSupportFlag_norm _ _ _ _ _ _ _ _ _) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb)

noncomputable def bulkLogKernelIntegrand {σ : Type*} [Fintype σ]
    (base : σ → ℝ) (S : Finset σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : ∀ i ∈ S, T.CompensationAbsent i)
    (i : σ) (hiS : i ∈ S) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) : BulkIntegrand σ where
  toFun x := realValueKernel (bulkLogValues base S x) childBound pivotBound T ψ X lo hi hlo hhi φ G L R
  measurable := measurable_bulkLogKernel base S childBound pivotBound T hT ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout L R
  bounded := by
    let C := movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)
    have hb (x : σ → ℝ) := realValueKernel_norm (bulkLogValues base S x) i childBound pivotBound
      T (hT i hiS) ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout L R
    exact ⟨C, (norm_nonneg _).trans (hb base), hb⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkFullSupportPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def bulkFullSupportPolynomials {σ : Type*} (value : σ → ℝ) (i : σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (L R : Polynomial ℝ) (X lo hi : ℝ) :
    Fin (T.bulkNodeSupportPolynomials value i childBound pivotBound L R).length ⊕
      (TreeLeafIndex n × Bool) → Polynomial ℝ :=
  Sum.elim (fun j => (T.bulkNodeSupportPolynomials value i childBound pivotBound L R)[j])
    (fun j => let M := Polynomial.C X⁻¹ * T.bulkLeafPolynomials value i L R j.1
      if j.2 then Polynomial.C hi - M else M - Polynomial.C lo)

theorem bulkFullSupportPolynomials_eval {σ : Type*} (value : σ → ℝ) (i : σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : T.CompensationAbsent i) (L R : Polynomial ℝ) (X lo hi z : ℝ) :
    (∀ j, 0 ≤ (bulkFullSupportPolynomials value i childBound pivotBound T L R X lo hi j).eval z) ↔
      realValueFullSupport (Function.update value i z) childBound pivotBound T X lo hi (L.eval z) (R.eval z) := by
  have hn := T.bulkNodeSupportPolynomials_eval value i childBound pivotBound hT L R z
  rw [List.forall_mem_iff_get] at hn
  constructor
  · intro h
    refine ⟨hn.mp (fun j => h (.inl j)), ?_⟩
    intro j
    have hl := h (.inr (j, false))
    have hh := h (.inr (j, true))
    simp only [bulkFullSupportPolynomials, Sum.elim_inr, Bool.false_eq_true, ite_false,
      ite_true, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      T.bulkLeafPolynomials_eval value i hT L R z] at hl hh
    exact ⟨by simpa only [sub_nonneg, div_eq_mul_inv, mul_comm] using hl,
      by simpa only [sub_nonneg, div_eq_mul_inv, mul_comm] using hh⟩
  · rintro ⟨hnode, hwindow⟩ j
    cases j with
    | inl j => exact hn.mpr hnode j
    | inr j =>
      rcases j with ⟨j, b⟩
      have hj := hwindow j
      cases b
      · simpa only [bulkFullSupportPolynomials, Sum.elim_inr, Bool.false_eq_true, ite_false,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
          T.bulkLeafPolynomials_eval value i hT L R z, sub_nonneg, div_eq_mul_inv, mul_comm] using hj.1
      · simpa only [bulkFullSupportPolynomials, Sum.elim_inr, ite_true,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
          T.bulkLeafPolynomials_eval value i hT L R z, sub_nonneg, div_eq_mul_inv, mul_comm] using hj.2

theorem bulkFullSupportPolynomials_degree {σ : Type*} (value : σ → ℝ) (i : σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (L R : Polynomial ℝ) (X lo hi : ℝ) (d r e : ℕ)
    (hsize : T.SizeLE d) (hregular : T.RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    ∀ j, (bulkFullSupportPolynomials value i childBound pivotBound T L R X lo hi j).natDegree ≤
      2 * (n * d + e) + r := by
  intro j
  cases j with
  | inl j =>
    exact (T.bulkNodeSupportPolynomials_degree value i childBound pivotBound L R d e hsize hL hR
      _ (List.getElem_mem j.isLt)).trans (by omega)
  | inr j =>
    have hM : (Polynomial.C X⁻¹ * T.bulkLeafPolynomials value i L R j.1).natDegree ≤
        2 * (n * d + e) + r := by
      have ht := T.bulkLeafPolynomials_degree value i L R d r e hsize hregular hL hR j.1
      exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add] using ht)
    rcases j with ⟨j, b⟩
    cases b
    · exact (Polynomial.natDegree_sub_le _ _).trans (by
        simpa only [Polynomial.natDegree_C, max_zero] using hM)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by
        simpa only [Polynomial.natDegree_C, zero_max] using hM)


theorem bulkFullSupport_root_cuts {σ : Type*} (value : σ → ℝ) (i : σ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : T.CompensationAbsent i) (L R : Polynomial ℝ) (X lo hi : ℝ) (d r e : ℕ)
    (hsize : T.SizeLE d) (hregular : T.RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    ∃ S : Finset ℝ, S.card ≤ (3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * d + e) + r) ∧
      ∀ x y, rootCellCode S x = rootCellCode S y →
        realValueSupportFlag (Function.update value i x) childBound pivotBound T X lo hi (L.eval x) (R.eval x) =
        realValueSupportFlag (Function.update value i y) childBound pivotBound T X lo hi (L.eval y) (R.eval y) := by
  let J := Fin (T.bulkNodeSupportPolynomials value i childBound pivotBound L R).length ⊕
    (TreeLeafIndex n × Bool)
  let H := bulkFullSupportPolynomials value i childBound pivotBound T L R X lo hi
  let S := polynomialRootCuts H
  have hroot (j) (z) (hz : z ∈ (H j).roots) : z ∈ S :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr hz⟩
  refine ⟨S, ?_, ?_⟩
  · apply (polynomialRootCuts_card H).trans
    calc
      _ ≤ ∑ _j : J, (2 * (n * d + e) + r) := Finset.sum_le_sum (fun j _ =>
        bulkFullSupportPolynomials_degree value i childBound pivotBound T L R X lo hi d r e
          hsize hregular hL hR j)
      _ = _ := by
        simp only [J, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_prod, Fintype.card_bool, card_treeLeafIndex,
          MovingSlotData.bulkNodeSupportPolynomials_length, smul_eq_mul]
        ring
  · intro x y hxy
    have hp : (∀ j, 0 ≤ (H j).eval x) ↔ ∀ j, 0 ≤ (H j).eval y :=
      forall_congr' (fun j => polynomial_nonneg_iff_of_root_cell (H j) S (hroot j) hxy)
    have hx := bulkFullSupportPolynomials_eval value i childBound pivotBound T hT L R X lo hi x
    have hy := bulkFullSupportPolynomials_eval value i childBound pivotBound T hT L R X lo hi y
    have he := hx.symm.trans (hp.trans hy)
    exact if_congr he rfl rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkKernelPairComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def realValueKernelPair {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  realValueKernel value childBound pivotBound (T false) ψ X lo hi hlo hhi φ G L R *
    conj (realValueKernel value childBound pivotBound (T true) ψ X lo hi hlo hhi φ G L R)

noncomputable def bulkKernelPairComparisonBudget (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n d r e : ℕ) (B D : ℝ) : ℝ :=
  ((2 * (((2 ^ n + (2 ^ n - 1)) * (2 * (n * d + e) + r)) +
      ((3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * d + e) + r))) + 1 : ℕ) : ℝ) *
    (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2


theorem PublishedProgressionInput.bulk_kernel_pair_prime_comparison (P : PublishedProgressionInput)
    {σ : Type*} (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hT : ∀ b, (T b).CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r e : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    let H := fun y => realValueKernelPair (Function.update value i (Real.exp y)) childBound pivotBound T
      ψ X lo hi hlo hhi φ G (L.eval (Real.exp y)) (R.eval (Real.exp y))
    ‖complexPrimeInterval q a u v H -
      ∫ y in Set.Ioc u v, H y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        bulkKernelPairComparisonBudget ψ V lo hi n d r e B D * bulkPrimeErrorFactor P Q u := by
  dsimp only
  let F (b : Bool) := bulkSmoothFactors value i (T b) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  let W := movingFourierVariationBudget ψ V lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)
  let A := (2 ^ n + (2 ^ n - 1)) * (2 * (n * d + e) + r)
  let B' := (3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * d + e) + r)
  obtain ⟨S, hS, hrS⟩ := bulkSmoothFactors_root_cuts value i (T false) L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip d r e (hsize false) (hregular false) hL hR
  obtain ⟨U, hU, hrU⟩ := bulkSmoothFactors_root_cuts value i (T true) L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip d r e (hsize true) (hregular true) hL hR
  obtain ⟨S', hS', hcS⟩ := bulkFullSupport_root_cuts value i childBound pivotBound (T false)
    (hT false) L R X lo hi d r e (hsize false) (hregular false) hL hR
  obtain ⟨U', hU', hcU⟩ := bulkFullSupport_root_cuts value i childBound pivotBound (T true)
    (hT true) L R X lo hi d r e (hsize true) (hregular true) hL hR
  let V' := (S ∪ U) ∪ (S' ∪ U')
  have hcard : V'.card + 1 ≤ 2 * (A + B') + 1 := by
    simp only [MovingSlotData.bulkNodePolynomials_length] at hS hU
    have hsu := Finset.card_union_le S U
    have hsu' := Finset.card_union_le S' U'
    have hall := Finset.card_union_le (S ∪ U) (S' ∪ U')
    dsimp only [A, B', V']
    omega
  let w := fun z => realValueSupportFlag (Function.update value i z) childBound pivotBound
    (T false) X lo hi (L.eval z) (R.eval z) *
      conj (realValueSupportFlag (Function.update value i z) childBound pivotBound
        (T true) X lo hi (L.eval z) (R.eval z))
  have hw (z : ℝ) : ‖w z‖ ≤ 1 := by
    rw [show w z = _ * conj _ from rfl, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (realValueSupportFlag_norm _ _ _ _ _ _ _ _ _)
      (realValueSupportFlag_norm _ _ _ _ _ _ _ _ _) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hconst (x y : ℝ) (hxy : rootCellCode V' x = rootCellCode V' y) : w x = w y := by
    have hsxy := rootCellCode_eq_of_subset S' V'
      (Finset.subset_union_left.trans Finset.subset_union_right) x y hxy
    have huxy := rootCellCode_eq_of_subset U' V'
      (Finset.subset_union_right.trans Finset.subset_union_right) x y hxy
    change _ * conj _ = _ * conj _
    rw [hcS x y hsxy, hcU x y huxy]
  have hroots (j) (z) (hz : z ∈ ((pairedPolynomialFactors (F false) (F true)) j).polynomial.derivative.roots) : z ∈ V' :=
    Finset.mem_union_left _ (pairedPolynomialFactors_roots (F false) (F true) S U hrS hrU j z hz)
  have hbudget : smoothPolynomialBudget (pairedPolynomialFactors (F false) (F true)) ≤ W ^ 2 := by
    rw [pairedPolynomialFactors_budget, pow_two]
    have h0 := bulkSmoothFactors_budget value i (T false) L R ψ X lo hi V hlo hhi
      (hV false) φ G B D hB hD hφ hlip
    have h1 := bulkSmoothFactors_budget value i (T true) L R ψ X lo hi V hlo hhi
      (hV true) φ G B D hB hD hφ hlip
    exact mul_le_mul h0 h1 (smoothPolynomialBudget_nonneg _) ((smoothPolynomialBudget_nonneg _).trans h0)
  have he (z : ℝ) : w z * smoothPolynomialWeight (pairedPolynomialFactors (F false) (F true)) z =
      realValueKernelPair (Function.update value i z) childBound pivotBound T
        ψ X lo hi hlo hhi φ G (L.eval z) (R.eval z) := by
    rw [pairedPolynomialFactors_weight]
    simp only [F, bulkSmoothFactors_value value i (T false) (hT false) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z,
      bulkSmoothFactors_value value i (T true) (hT true) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z]
    simp only [w, realValueKernelPair, realValueKernel, map_mul]
    ring
  have h := P.gated_smooth_prime_all_roots hQ hq hqQ ha u v hu huv hshort
    (pairedPolynomialFactors (F false) (F true)) V' hroots w 1 (by norm_num) hw hconst
  simp only [he, one_mul] at h
  apply h.trans
  change (V'.card + 1 : ℕ) * smoothPolynomialBudget (pairedPolynomialFactors (F false) (F true)) *
      bulkPrimeErrorFactor P Q u ≤ ((2 * (A + B') + 1 : ℕ) : ℝ) * W ^ 2 * bulkPrimeErrorFactor P Q u
  apply mul_le_mul_of_nonneg_right _ (by
    dsimp only [bulkPrimeErrorFactor]
    have := P.errorConstant_nonneg
    positivity)
  exact mul_le_mul (by exact_mod_cast hcard) hbudget (smoothPolynomialBudget_nonneg _) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternKernelCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped SchwartzMap

theorem movingFourierVariationBudget_nonneg (ψ : 𝓢(ℝ, ℂ))
    (V lo hi : ℝ) (n : ℕ) (hV : 0 ≤ V) (hhi : lo ≤ hi) :
    0 ≤ movingFourierVariationBudget ψ V lo hi n := by
  have hB := (norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)
  have hD := schwartz_profile_lip_nonneg ψ
  have hW := sub_nonneg.mpr hhi
  unfold movingFourierVariationBudget
  positivity


theorem movingPatternKernelBudget_exp (ψ : 𝓢(ℝ, ℂ)) (n r₀ : ℕ)
    (A lo hi B D : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
        (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D ≤
      Real.exp (C * ((m : ℝ) + 1)) := by
  obtain ⟨C, hC, hV⟩ := movingFourierVariationBudget_exp ψ n A lo hi hA hhi
  let c := (2 ^ n + (2 ^ n - 1)) + (3 * (2 ^ n - 1) + 2 * 2 ^ n)
  let a := 2 * c * (2 * n + 1) * 2 ^ n
  let b := 2 * c * (2 * n * (2 ^ n * (r₀ + 4 * n + 4)) +
    2 ^ n * (r₀ + 4 * n)) + 1
  let K : ℝ := a + b
  let H : ℝ := ((2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hK : 0 < K := by dsimp only [K, b]; positivity
  have hH : 0 ≤ H := sq_nonneg _
  refine ⟨K + 2 * C + H, by positivity, ?_⟩
  intro m
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hcount :
      2 * (((2 ^ n + (2 ^ n - 1)) * (2 * (n * (2 ^ n * (r₀ + m + 4 * n + 4)) + 0) +
        2 ^ n * (r₀ + m + 4 * n))) +
        ((3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * (2 ^ n * (r₀ + m + 4 * n + 4)) + 0) +
        2 ^ n * (r₀ + m + 4 * n)))) + 1 = a * m + b := by
    dsimp only [a, b, c]
    ring
  have hroot : ((a * m + b : ℕ) : ℝ) ≤ Real.exp (K * ((m : ℝ) + 1)) := by
    have hab : ((a * m + b : ℕ) : ℝ) ≤ K * ((m : ℝ) + 1) := by
      push_cast
      dsimp only [K]
      nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hm]
    exact hab.trans (by linarith [Real.add_one_le_exp (K * ((m : ℝ) + 1))])
  have hv0 := movingFourierVariationBudget_nonneg ψ (Real.exp (A * m)) lo hi n
    (Real.exp_nonneg _) hhi
  have hv2 := pow_le_pow_left₀ hv0 (hV m hm) 2
  have hh : H ≤ Real.exp (H * ((m : ℝ) + 1)) := by
    have : H ≤ H * ((m : ℝ) + 1) := by nlinarith [mul_nonneg hH hm]
    exact this.trans (by linarith [Real.add_one_le_exp (H * ((m : ℝ) + 1))])
  unfold bulkKernelPairComparisonBudget
  rw [hcount, mul_pow]
  change ((a * m + b : ℕ) : ℝ) *
    (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n ^ 2 * H) ≤ _
  calc
    _ ≤ Real.exp (K * ((m : ℝ) + 1)) *
        ((Real.exp (C * ((m : ℝ) + 1))) ^ 2 * Real.exp (H * ((m : ℝ) + 1))) := by
      gcongr
    _ = Real.exp ((K + 2 * C + H) * ((m : ℝ) + 1)) := by
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      ring


theorem movingPatternKernelBudget_spectatorScale (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A lo hi B D : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let m := spectatorBulkCount k L
      bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
        (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D ≤
      Real.exp (C * L ^ 2) := by
  obtain ⟨C, hC, hb⟩ := movingPatternKernelBudget_exp ψ n r₀ A lo hi B D hA hhi
  refine ⟨C * ((k : ℝ) ^ 4 + 1) + 1, ?_, ?_⟩
  · have : 0 ≤ C * ((k : ℝ) ^ 4 + 1) := by positivity
    linarith
  intro L hL
  dsimp only
  apply (hb _).trans
  apply Real.exp_le_exp.mpr
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_upper k L hL0
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hscale : (spectatorBulkCount k L : ℝ) + 1 ≤ ((k : ℝ) ^ 4 + 1) * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLsq (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4)
    nlinarith
  have := mul_le_mul_of_nonneg_left hscale hC.le
  nlinarith [sq_nonneg L]

theorem movingPatternKernelBudget_exp_window (ψ : 𝓢(ℝ, ℂ)) (n r₀ : ℕ)
    (A H B D : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ lo hi : ℝ, lo ≤ hi →
      hi - lo ≤ Real.exp (H * m) →
      bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
        (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D ≤
      Real.exp (C * ((m : ℝ) + 1)) := by
  obtain ⟨C, hC, hV⟩ := movingFourierVariationBudget_exp_window ψ n A H hA hH
  let c := (2 ^ n + (2 ^ n - 1)) + (3 * (2 ^ n - 1) + 2 * 2 ^ n)
  let a := 2 * c * (2 * n + 1) * 2 ^ n
  let b := 2 * c * (2 * n * (2 ^ n * (r₀ + 4 * n + 4)) +
    2 ^ n * (r₀ + 4 * n)) + 1
  let K : ℝ := a + b
  let H : ℝ := ((2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hK : 0 < K := by dsimp only [K, b]; positivity
  have hH : 0 ≤ H := sq_nonneg _
  refine ⟨K + 2 * C + H, by positivity, ?_⟩
  intro m lo hi hhi hwidth
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hcount :
      2 * (((2 ^ n + (2 ^ n - 1)) * (2 * (n * (2 ^ n * (r₀ + m + 4 * n + 4)) + 0) +
        2 ^ n * (r₀ + m + 4 * n))) +
        ((3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * (2 ^ n * (r₀ + m + 4 * n + 4)) + 0) +
        2 ^ n * (r₀ + m + 4 * n)))) + 1 = a * m + b := by
    dsimp only [a, b, c]
    ring
  have hroot : ((a * m + b : ℕ) : ℝ) ≤ Real.exp (K * ((m : ℝ) + 1)) := by
    have hab : ((a * m + b : ℕ) : ℝ) ≤ K * ((m : ℝ) + 1) := by
      push_cast
      dsimp only [K]
      nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hm]
    exact hab.trans (by linarith [Real.add_one_le_exp (K * ((m : ℝ) + 1))])
  have hv0 := movingFourierVariationBudget_nonneg ψ (Real.exp (A * m)) lo hi n
    (Real.exp_nonneg _) hhi
  have hv2 := pow_le_pow_left₀ hv0 (hV m hm lo hi hhi hwidth) 2
  have hh : H ≤ Real.exp (H * ((m : ℝ) + 1)) := by
    have : H ≤ H * ((m : ℝ) + 1) := by nlinarith [mul_nonneg hH hm]
    exact this.trans (by linarith [Real.add_one_le_exp (H * ((m : ℝ) + 1))])
  unfold bulkKernelPairComparisonBudget
  rw [hcount, mul_pow]
  change ((a * m + b : ℕ) : ℝ) *
    (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n ^ 2 * H) ≤ _
  calc
    _ ≤ Real.exp (K * ((m : ℝ) + 1)) *
        ((Real.exp (C * ((m : ℝ) + 1))) ^ 2 * Real.exp (H * ((m : ℝ) + 1))) := by
      gcongr
    _ = Real.exp ((K + 2 * C + H) * ((m : ℝ) + 1)) := by
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      ring

theorem movingPatternKernelBudget_spectatorScale_window (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H B D : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let m := spectatorBulkCount k L
      ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ Real.exp (H * m) →
      bulkKernelPairComparisonBudget ψ (Real.exp (A * m)) lo hi n
        (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D ≤
      Real.exp (C * L ^ 2) := by
  obtain ⟨C, hC, hb⟩ := movingPatternKernelBudget_exp_window ψ n r₀ A H B D hA hH
  refine ⟨C * ((k : ℝ) ^ 4 + 1) + 1, ?_, ?_⟩
  · have : 0 ≤ C * ((k : ℝ) ^ 4 + 1) := by positivity
    linarith
  intro L hL
  dsimp only
  intro lo hi hhi hwidth
  apply (hb _ lo hi hhi hwidth).trans
  apply Real.exp_le_exp.mpr
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_upper k L hL0
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hscale : (spectatorBulkCount k L : ℝ) + 1 ≤ ((k : ℝ) ^ 4 + 1) * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLsq (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4)
    nlinarith
  have := mul_le_mul_of_nonneg_left hscale hC.le
  nlinarith [sq_nonneg L]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenRegularSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem prime_list_outside_pairwise_iff_nonbulk {σ : Type*} (value : σ → ℕ)
    (bulk : σ → Bool) (L : List σ) (outside : List ℕ)
    (hprime : ∀ i ∈ L, (value i).Prime) (hnodup : (L.filter bulk).Nodup)
    (hinj : ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j)
    (hcross : ∀ i ∈ L, ∀ j ∈ L, bulk i ≠ bulk j → value i ≠ value j)
    (hout : ∀ i ∈ L, bulk i = true → ∀ p ∈ outside, (value i).Coprime p) :
    (L.map value ++ outside).Pairwise Nat.Coprime ↔
      ((L.filter fun i => !(bulk i)).map value ++ outside).Pairwise Nat.Coprime := by
  rw [List.pairwise_append, List.pairwise_append,
    prime_list_pairwise_iff_nonbulk value bulk L hprime hnodup hinj hcross]
  constructor
  · rintro ⟨hl, ho, hc⟩
    refine ⟨hl, ho, ?_⟩
    intro v hv p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact hc _ (List.mem_map.mpr ⟨i, (List.mem_filter.mp hi).1, rfl⟩) p hp
  · rintro ⟨hl, ho, hc⟩
    refine ⟨hl, ho, ?_⟩
    intro v hv p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    cases hb : bulk i with
    | true => exact hout i hi hb p hp
    | false => exact hc _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simp [hb]⟩, rfl⟩) p hp

def MovingSlotData.regularLists {σ : Type*} : {n : ℕ} → MovingSlotData σ n → List (List σ)
  | _, .leaf _ regular => [regular]
  | _, .node _ CL CR _ left right => (CL ++ CR) :: (left.regularLists ++ right.regularLists)

theorem movingRegularOutsidePairwise_iff_lists {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) :
    movingRegularOutsidePairwise value outside T ↔
      ∀ L ∈ T.regularLists, (L.map value ++ outside).Pairwise Nat.Coprime := by
  induction T with
  | leaf => simp [movingRegularOutsidePairwise, MovingSlotData.regularLists, MovingSlotData.regularSlots]
  | node s CL CR U left right ihL ihR =>
    simp only [movingRegularOutsidePairwise, MovingSlotData.regularSlots,
      MovingSlotData.regularLists, List.mem_cons, List.mem_append, or_imp, forall_and,
      forall_eq, ihL, ihR]

def movingNonbulkOutsidePairwise {σ : Type*} (value : σ → ℕ) (bulk : σ → Bool)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) : Prop :=
  ∀ L ∈ T.regularLists, ((L.filter fun i => !(bulk i)).map value ++ outside).Pairwise Nat.Coprime

theorem movingRegularOutsidePairwise_iff_nonbulk {σ : Type*} (value : σ → ℕ)
    (bulk : σ → Bool) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hprime : ∀ L ∈ T.regularLists, ∀ i ∈ L, (value i).Prime)
    (hnodup : ∀ L ∈ T.regularLists, (L.filter bulk).Nodup)
    (hinj : ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j)
    (hcross : ∀ L ∈ T.regularLists, ∀ i ∈ L, ∀ j ∈ L,
      bulk i ≠ bulk j → value i ≠ value j)
    (hout : ∀ L ∈ T.regularLists, ∀ i ∈ L, bulk i = true →
      ∀ p ∈ outside, (value i).Coprime p) :
    movingRegularOutsidePairwise value outside T ↔ movingNonbulkOutsidePairwise value bulk outside T := by
  rw [movingRegularOutsidePairwise_iff_lists]
  exact forall_congr' fun L => forall_congr' fun hL =>
    prime_list_outside_pairwise_iff_nonbulk value bulk L outside (hprime L hL)
      (hnodup L hL) hinj (hcross L hL) (hout L hL)

theorem movingNonbulkOutsidePairwise_congr {σ : Type*} (v w : σ → ℕ)
    (bulk : σ → Bool) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hv : ∀ i, bulk i = false → v i = w i) :
    movingNonbulkOutsidePairwise v bulk outside T ↔ movingNonbulkOutsidePairwise w bulk outside T := by
  have he (L : List σ) : (L.filter fun i => !(bulk i)).map v =
      (L.filter fun i => !(bulk i)).map w := by
    apply List.map_congr_left
    intro i hi
    apply hv
    simpa using (List.mem_filter.mp hi).2
  unfold movingNonbulkOutsidePairwise
  simp_rw [he]

theorem movingRegularOutsidePairwise_frozen {σ : Type*} (value base : σ → ℕ)
    (bulk : σ → Bool) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hv : ∀ i, bulk i = false → value i = base i)
    (hprime : ∀ L ∈ T.regularLists, ∀ i ∈ L, (value i).Prime)
    (hnodup : ∀ L ∈ T.regularLists, (L.filter bulk).Nodup)
    (hinj : ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j)
    (hcross : ∀ L ∈ T.regularLists, ∀ i ∈ L, ∀ j ∈ L,
      bulk i ≠ bulk j → value i ≠ value j)
    (hout : ∀ L ∈ T.regularLists, ∀ i ∈ L, bulk i = true →
      ∀ p ∈ outside, (value i).Coprime p) :
    movingRegularOutsidePairwise value outside T ↔ movingNonbulkOutsidePairwise base bulk outside T :=
  (movingRegularOutsidePairwise_iff_nonbulk value bulk outside T hprime hnodup hinj hcross hout).trans
    (movingNonbulkOutsidePairwise_congr value base bulk outside T hv)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkNodup.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem MovingSlotData.regularLists_bulk_nodup {σ : Type*} (bulk : σ → Bool)
    {n : ℕ} (T : MovingSlotData σ n) :
    T.RegularCoherent →
    (∀ i, bulk i = true → T.CompensationAbsent i) →
    (T.regularSlots.filter bulk).Nodup →
    ∀ L ∈ T.regularLists, (L.filter bulk).Nodup := by
  induction T with
  | leaf s regular =>
    intro _ _ hn L hL
    simpa only [MovingSlotData.regularLists, MovingSlotData.regularSlots,
      List.mem_singleton.mp hL] using hn
  | node s CL CR U left right ihL ihR =>
    intro hc ha hn
    have hu : U.filter bulk = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      cases hb : bulk i with
      | false => simp
      | true => exact False.elim ((ha i hb).1 hi)
    have hn' : (CL.filter bulk ++ CR.filter bulk).Nodup := by
      simpa only [MovingSlotData.regularSlots, List.filter_append] using hn
    have hleft : (left.regularSlots.filter bulk).Nodup := by
      have hp := hc.1.filter bulk
      rw [List.filter_append, hu, List.nil_append] at hp
      exact hp.nodup_iff.mpr (List.nodup_append.mp hn').1
    have hright : (right.regularSlots.filter bulk).Nodup := by
      have hp := hc.2.1.filter bulk
      rw [List.filter_append, hu, List.nil_append] at hp
      exact hp.nodup_iff.mpr (List.nodup_append.mp hn').2.1
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hn
    · rcases List.mem_append.mp hL with hL | hL
      · exact ihL hc.2.2.1 (fun i hi => (ha i hi).2.1) hleft L hL
      · exact ihR hc.2.2.2 (fun i hi => (ha i hi).2.2) hright L hL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPolynomialRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def PolynomialGiantRows.rename {σ τ : Type*} (f : σ → τ)
    (T : PolynomialGiantRows σ) : PolynomialGiantRows τ :=
  ⟨⟨MvPolynomial.rename f T.rows.a, MvPolynomial.rename f T.rows.b,
    MvPolynomial.rename f T.rows.c, MvPolynomial.rename f T.rows.d⟩,
    MvPolynomial.rename f T.denominator⟩

noncomputable def PolynomialReversal.rename {σ τ : Type*} (f : σ → τ)
    (s : PolynomialReversal σ) : PolynomialReversal τ :=
  ⟨s.left, MvPolynomial.rename f s.v, MvPolynomial.rename f s.w, MvPolynomial.rename f s.u⟩

theorem PolynomialGiantRows.rename_movingReverse {σ τ : Type*} (f : σ → τ)
    (T : PolynomialGiantRows σ) (b : Bool) (v w u : MvPolynomial σ ℤ) :
    (T.movingReverse b v w u).rename f =
      (T.rename f).movingReverse b (MvPolynomial.rename f v)
        (MvPolynomial.rename f w) (MvPolynomial.rename f u) := by
  cases b <;> simp [rename, movingReverse, reverse, swap, GiantRows.swap]

theorem movingSlotCoefficient_rename {σ τ : Type*} (f : σ → τ)
    (s : ℤ) (slots : List σ) :
    MvPolynomial.rename f (movingSlotCoefficient s slots) =
      movingSlotCoefficient s (slots.map f) := by
  simp [movingSlotCoefficient, movingSlotProduct, map_list_prod, List.map_map, Function.comp_def]

theorem MovingSlotReversal.polynomial_map {σ τ : Type*} (f : σ → τ)
    (s : MovingSlotReversal σ) : (s.map f).polynomial = s.polynomial.rename f := by
  simp [polynomial, map, PolynomialReversal.rename, movingSlotCoefficient_rename]

theorem movingPolynomialAncestors_rename {σ τ : Type*} (f : σ → τ)
    (steps : List (PolynomialReversal σ)) :
    movingPolynomialAncestors (steps.map (PolynomialReversal.rename f)) =
      (movingPolynomialAncestors steps).rename f := by
  induction steps with
  | nil => simp [movingPolynomialAncestors, PolynomialGiantRows.identity,
      PolynomialGiantRows.rename, GiantRows.identity]
  | cons s steps ih =>
    simp only [List.map_cons, movingPolynomialAncestors, ih,
      PolynomialReversal.rename, PolynomialGiantRows.rename_movingReverse]


theorem movingSlotLine_map {σ τ : Type*} (f : σ → τ)
    (path : List (MovingSlotReversal σ)) (current : MovingSlotReversal σ) :
    let L := movingSlotLine path current
    let L' := movingSlotLine (path.map (MovingSlotReversal.map f)) (current.map f)
    L'.a = MvPolynomial.rename f L.a ∧
      L'.b = MvPolynomial.rename f L.b ∧
      L'.denominator = MvPolynomial.rename f L.denominator := by
  have hs : (path.map (MovingSlotReversal.map f)).map MovingSlotReversal.polynomial =
      (path.map MovingSlotReversal.polynomial).map (PolynomialReversal.rename f) := by
    simp only [List.map_map]
    congr 1
    funext s
    exact MovingSlotReversal.polynomial_map f s
  simp only [movingSlotLine, hs, movingPolynomialAncestors_rename, movingHistoryLine,
    MovingSlotReversal.polynomial_map, PolynomialReversal.rename]
  simp [PolynomialGiantRows.numeratorLine, PolynomialGiantRows.rename]

end Ostmann

end OAI

end
