import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.IntervalDensityTree
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WeightedIntervalMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def weightedCDF (P : Finset ℕ) (x μ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ P.filter (fun p => x p ≤ t), μ p

noncomputable def weightedIntervalMass (P : Finset ℕ) (x μ : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ p ∈ P.filter (fun p => a < x p ∧ x p ≤ b), μ p

theorem weightedCDF_mono (P : Finset ℕ) (x μ : ℕ → ℝ) (hμ : ∀ p ∈ P, 0 ≤ μ p) :
    Monotone (weightedCDF P x μ) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.trans hab⟩
  · intro p hp _
    exact hμ p (Finset.mem_filter.mp hp).1

theorem weightedCDF_sub (P : Finset ℕ) (x μ : ℕ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    weightedCDF P x μ b - weightedCDF P x μ a = weightedIntervalMass P x μ a b := by
  simp only [weightedCDF, weightedIntervalMass, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hpa : x p ≤ a
  · have hpb := hpa.trans hab
    simp [hpa, hpb, not_lt.mpr hpa]
  · by_cases hpb : x p ≤ b <;> simp [hpa, hpb, lt_of_not_ge hpa]


theorem intervalNodeDensity_weightedCDF {M : ℕ} (hM : 0 < M)
    (P : Finset ℕ) (x μ : ℕ → ℝ) (a L : ℝ) (hL : 0 < L) (w : List (Fin M)) :
    intervalNodeDensity (weightedCDF P x μ) a L w =
      weightedIntervalMass P x μ (intervalNode a L w).1
        ((intervalNode a L w).1 + (intervalNode a L w).2) / (intervalNode a L w).2 := by
  rw [intervalNodeDensity, weightedCDF_sub]
  exact le_add_of_nonneg_right (intervalNode_width_pos hM a L hL w).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkLogWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingBulkListLogWeight {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (cb cd : ℝ) (bulk : List σ) : ℝ :=
  logCellProfile ((bulk.map (fun a => Real.log (value a : ℝ))).sum - cb) *
    logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd)

noncomputable def movingBulkLeafLogWeight {σ : Type*} (value : σ → ℕ)
    (tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    {n : ℕ} (T : MovingSlotData σ n) : ℝ :=
  movingBulkListLogWeight value outside cb cd
    (T.regularSlots.filter (fun a => decide (tier a = k)))

noncomputable def movingBulkTreeLogWeight {σ : Type*} (value : σ → ℕ)
    (tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℝ
  | _, T@(.leaf _ _) => movingBulkLeafLogWeight value tier k outside cb cd T
  | _, .node _ _ _ _ left right =>
      movingBulkTreeLogWeight value tier k outside cb cd left *
        movingBulkTreeLogWeight value tier k outside cb cd right

theorem movingBulkListLogWeight_bounds {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (cb cd : ℝ) (bulk : List σ) :
    0 ≤ movingBulkListLogWeight value outside cb cd bulk ∧
      movingBulkListLogWeight value outside cb cd bulk ≤ 1 := by
  refine ⟨mul_nonneg (logCellProfile_nonneg _) (logCellProfile_nonneg _), ?_⟩
  exact (mul_le_mul (logCellProfile_le_one _) (logCellProfile_le_one _)
    (logCellProfile_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem movingBulkTreeLogWeight_bounds {σ : Type*} (value : σ → ℕ)
    (tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    {n : ℕ} (T : MovingSlotData σ n) :
    0 ≤ movingBulkTreeLogWeight value tier k outside cb cd T ∧
      movingBulkTreeLogWeight value tier k outside cb cd T ≤ 1 := by
  induction T with
  | leaf => exact movingBulkListLogWeight_bounds value outside cb cd _
  | node s CL CR U left right ihL ihR =>
    exact ⟨mul_nonneg ihL.1 ihR.1,
      (mul_le_mul ihL.2 ihR.2 ihR.1 zero_le_one).trans_eq (one_mul 1)⟩


theorem movingDataWeight_bulk_log {σ : Type*} (value : σ → ℕ) (tier : σ → ℕ)
    (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) :
    movingDataWeight (fun T s => (movingBulkLeafLogWeight value tier k outside cb cd T : ℂ) * F T s) E T =
      (movingBulkTreeLogWeight value tier k outside cb cd T : ℂ) * movingDataWeight F E T := by
  induction T with
  | leaf => rfl
  | node s CL CR U left right ihL ihR =>
    simp only [movingDataWeight, movingBulkTreeLogWeight, ihL, ihR, Complex.ofReal_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    ring


theorem movingBulkTreeLogWeight_sample {σ : Type*} (value : σ → ℕ) (tier : σ → ℕ)
    (k : ℕ) (outside : List ℕ) (cb cd : ℝ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (a : MovingSampleSlots σ n) (hn : n ≤ k)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, tier i = k)
    (ha : a.Levels tier) :
    movingBulkTreeLogWeight value tier k outside cb cd (buildMovingSlotData n t small bulk a) =
      treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) := by
  induction a with
  | leaf =>
    have hs : (small.filter (fun i => decide (tier i = k))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      simp [hsmall i hi]
    have hb : (bulk.filter (fun i => decide (tier i = k))) = bulk := by
      apply List.filter_eq_self.mpr
      intro i hi
      simp [hbulk i hi]
    simp only [buildMovingSlotData, movingBulkTreeLogWeight, movingBulkLeafLogWeight,
      MovingSlotData.regularSlots, flattenMovingSlots, List.filter_append, hs, hb, List.nil_append,
      treeLeafMap, treeLeafProduct]
  | @node n u left right ihL ihR =>
    have happ (b c : TreeLeafTuple (List σ) n)
        (hb : ∀ i ∈ flattenMovingSlots n b, tier i ≠ k)
        (hc : ∀ i ∈ flattenMovingSlots n c, tier i ≠ k) :
        ∀ i ∈ flattenMovingSlots n (appendMovingSlotLeaves n b c), tier i ≠ k := by
      intro i hi
      have hi' := (flattenMovingSlots_append_perm n b c).mem_iff.mp hi
      exact (List.mem_append.mp hi').elim (hb i) (hc i)
    have hu : ∀ i ∈ flattenMovingSlots n (movingCompensationSlots n u), tier i ≠ k := by
      intro i hi
      rw [ha.1 i hi]
      omega
    simp only [buildMovingSlotData, movingBulkTreeLogWeight, treeLeafMap, treeLeafProduct]
    rw [ihL _ _ _ (by omega) (happ _ _ hu (fun i hi => hsmall i (List.mem_append_left _ hi)))
      (fun i hi => hbulk i (List.mem_append_left _ hi)) ha.2.1,
      ihR _ _ _ (by omega) (happ _ _ hu (fun i hi => hsmall i (List.mem_append_right _ hi)))
      (fun i hi => hbulk i (List.mem_append_right _ hi)) ha.2.2]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkRecursiveWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate


theorem movingSlotWeight_bulk_log {σ : Type*} (value : σ → ℕ) (tier : σ → ℕ)
    (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (cutoff : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
        cutoff n ⟨n, T, XL, XR⟩ t =
      (movingBulkTreeLogWeight value tier k outside cb cd T : ℂ) *
        recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
          F cutoff n ⟨n, T, XL, XR⟩ t := by
  induction T generalizing XL XR with
  | leaf => rfl
  | @node n s CL CR U left right ihL ihR =>
    simp only [recursiveTransferWeight]
    split_ifs
    · simp only [movingSlotSystem, MovingSlotState.child, ite_true,
        Bool.false_eq_true, ite_false] at ihL ihR ⊢
      rw [ihL, ihR]
      simp only [movingBulkTreeLogWeight,
        Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    · exact (mul_zero _).symm


theorem movingCompensationPrior_levels {σ : Type*} (μ : σ → ℝ)
    (tier : σ → ℕ) (j : ℕ) (hμ : ∀ a, μ a ≠ 0 → tier a = j)
    (n : ℕ) (a : TreeLeafTuple (Fin 4 → σ) n)
    (ha : movingCompensationPrior μ n a ≠ 0) :
    ∀ i ∈ flattenMovingSlots n (movingCompensationSlots n a), tier i = j := by
  induction n with
  | zero =>
    intro i hi
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hi
    exact hμ _ (Finset.prod_ne_zero_iff.mp ha z (Finset.mem_univ z))
  | succ n ih =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ih a.1 (left_ne_zero_of_mul ha) i hi
    · exact ih a.2 (right_ne_zero_of_mul ha) i hi

theorem movingSamplesPrior_levels {σ : Type*} (μ : ℕ → σ → ℝ)
    (tier : σ → ℕ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    {n : ℕ} (a : MovingSampleSlots σ n) (ha : movingSamplesPrior μ a ≠ 0) :
    a.Levels tier := by
  induction a with
  | leaf => trivial
  | node u left right ihL ihR =>
    exact ⟨movingCompensationPrior_levels (μ _) tier _ (hμ _) _ u
      (left_ne_zero_of_mul (left_ne_zero_of_mul ha)),
      ihL (right_ne_zero_of_mul (left_ne_zero_of_mul ha)),
      ihR (right_ne_zero_of_mul ha)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingSupportedSampleTerm_bulk_log {σ : Type*}
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) (a : MovingSampleSlots σ n) :
    movingSupportedSampleTerm value outside childBound pivotBound
        (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
        E n t small bulk XL XR a =
      (movingBulkTreeLogWeight value tier k outside cb cd
        (buildMovingSlotData n t small bulk a) : ℂ) *
        movingSupportedSampleTerm value outside childBound pivotBound F E n t small bulk XL XR a := by
  unfold movingSupportedSampleTerm
  rw [movingSlotWeight_bulk_log]
  unfold movingSupportedWeight
  split_ifs
  · rfl
  · exact (mul_zero _).symm


theorem movingSupportedSampledWeight_bulk_log {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → σ → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, tier i = k) (XL XR : ℕ) :
    movingSupportedSampledWeight value outside μ childBound pivotBound
        (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
        E n t small bulk XL XR =
      ((treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) : ℝ) : ℂ) *
        movingSupportedSampledWeight value outside μ childBound pivotBound F E n t small bulk XL XR := by
  rw [movingSupportedSampledWeight_eq, movingSupportedSampledWeight_eq]
  unfold movingCompensatedAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : movingSamplesPrior μ a = 0
  · simp only [ha, mul_zero, Complex.ofReal_zero, zero_mul, mul_zero]
  · rw [movingSupportedSampleTerm_bulk_log,
      movingBulkTreeLogWeight_sample value tier k outside cb cd n t small bulk a hn
        hsmall hbulk (movingSamplesPrior_levels μ tier hμ a ha)]
    ring

theorem movingFrequencyCoefficient_bulk_log {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → σ → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) n)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, tier i = k) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
        (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
        φ G n s small bulk XL XR =
      ((treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) : ℝ) : ℂ) *
        movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s small bulk XL XR := by
  unfold movingFrequencyCoefficient
  simp only [movingSupportedSampledWeight_bulk_log value tier k outside cb cd μ hμ
    childBound pivotBound F _ n _ small bulk hn hsmall hbulk XL XR, Finset.mul_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkOriginalCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingBulkLeafProduct_bounds {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (cb cd : ℝ) (n : ℕ) (bulk : TreeLeafTuple (List σ) n) :
    0 ≤ treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) ∧
      treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) ≤ 1 := by
  induction n with
  | zero => exact movingBulkListLogWeight_bounds value outside cb cd bulk
  | succ n ih =>
    obtain ⟨hL, hL'⟩ := ih bulk.1
    obtain ⟨hR, hR'⟩ := ih bulk.2
    exact ⟨mul_nonneg hL hR, (mul_le_mul hL' hR' hR zero_le_one).trans_eq (one_mul 1)⟩

theorem movingOriginalLeaf_bulk_log {σ I : Type*}
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (x : MovingSlotState σ) (s : ℤ) :
    movingOriginalLeaf value q
        (fun T s => (movingBulkLeafLogWeight value tier k outside cb cd T : ℂ) * F T s)
        g Dq S ψ X lo hi x s =
      (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) *
        movingOriginalLeaf value q F g Dq S ψ X lo hi x s := by
  unfold movingOriginalLeaf movingWindowLeaf movingDataLeaf
  split_ifs <;> ring


theorem movingFrequencyCoefficient_original_bulk_log {σ I : Type} [Fintype σ]
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → σ → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (childBound pivotBound V : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (small bulk : TreeLeafTuple (List σ) n)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, tier i = k) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q
          (fun T s => (movingBulkLeafLogWeight value tier k outside cb cd T : ℂ) * F T s)
          g Dq S ψ X lo hi) φ G n s small bulk XL XR =
      ((treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n bulk) : ℝ) : ℂ) *
        movingFrequencyCoefficient value outside μ childBound pivotBound V
          (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small bulk XL XR := by
  have hF : movingOriginalLeaf value q
      (fun T s => (movingBulkLeafLogWeight value tier k outside cb cd T : ℂ) * F T s)
      g Dq S ψ X lo hi =
      fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) *
        movingOriginalLeaf value q F g Dq S ψ X lo hi x s := by
    funext x s
    exact movingOriginalLeaf_bulk_log value tier k outside cb cd q F g Dq S ψ X lo hi x s
  rw [hF]
  exact movingFrequencyCoefficient_bulk_log value tier k outside cb cd μ hμ childBound pivotBound V
    (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small bulk hn hsmall hbulk XL XR


theorem movingFrequencyCoefficient_original_bulk_log_norm_le {σ I : Type} [Fintype σ]
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → σ → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (childBound pivotBound V : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (small bulk : TreeLeafTuple (List σ) n)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, tier i = k) (XL XR : ℕ) :
    ‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q
          (fun T s => (movingBulkLeafLogWeight value tier k outside cb cd T : ℂ) * F T s)
          g Dq S ψ X lo hi) φ G n s small bulk XL XR‖ ≤
      ‖movingFrequencyCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small bulk XL XR‖ := by
  rw [movingFrequencyCoefficient_original_bulk_log value tier k outside cb cd μ hμ q F
    g Dq S ψ X lo hi childBound pivotBound V φ G n s small bulk hn hsmall hbulk XL XR,
    norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (movingBulkLeafProduct_bounds value outside cb cd n bulk).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (movingBulkLeafProduct_bounds value outside cb cd n bulk).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RangedPairNumericBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators
open Filter

noncomputable def rangedPairExponent (n : ℕ) (b d C S H : ℝ) : ℝ :=
  H + 2 * C * wordPeriodExponent n b +
    4 * Real.log 3 * (((3 * 2 ^ n + 3 * (2 ^ n - 1) : ℕ) : ℝ) + 4 * d) *
      b ^ (n + 1) + 2 * ((4 * S + 2 * C) * (2 ^ n : ℕ))

theorem rangedPairExponent_nonneg (n : ℕ) (b d C S H : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hC : 0 ≤ C) (hS : 0 ≤ S) (hH : 0 ≤ H) :
    0 ≤ rangedPairExponent n b d C S H := by
  unfold rangedPairExponent wordPeriodExponent
  positivity


theorem ranged_pair_numeric_costs {σ : Type*} {n : ℕ}
    (T T' : WordTransferTemplate σ n) (D D' : WordRangeDecoration σ n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (ht' : NonzeroInternalFrequencies n t')
    (B V E : ℕ) (f f' : WordFourierParameters n) (P Q : Finset ℕ)
    (b d C S H m : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (hm : 0 ≤ m)
    (hB : (B : ℝ) ≤ b * (1 + m))
    (hD : (D.count : ℝ) ≤ d * (1 + m)) (hD' : (D'.count : ℝ) ≤ d * (1 + m))
    (hV : (V : ℝ) ≤ Real.exp (C * (1 + m)))
    (hf : ∀ s ∈ allFrequencyList n t, s.natAbs ≤ V)
    (hf' : ∀ s ∈ allFrequencyList n t', s.natAbs ≤ V)
    (hs₀ : SchwartzMap.seminorm ℝ 0 0 f.profile ≤ S)
    (hs₁ : SchwartzMap.seminorm ℝ 0 1 f.profile ≤ S)
    (hs₀' : SchwartzMap.seminorm ℝ 0 0 f'.profile ≤ S)
    (hs₁' : SchwartzMap.seminorm ℝ 0 1 f'.profile ≤ S)
    (hr : ∀ i, f.upper i - f.lower i ≤ Real.exp (C * (1 + m)))
    (hr' : ∀ i, f'.upper i - f'.lower i ≤ Real.exp (C * (1 + m)))
    (hE : ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + m)))
    (hP : (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m)))
    (hQ : (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m))) :
    let K := Real.log 2 + 6 * rangedPairExponent n b d C S H
    2 * ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * (f.budget T t ht * f'.budget T' t' ht') ^ 2 ≤
      Real.exp (K * (1 + m) ^ (n + 2)) ∧
    2 * ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B : ℕ) *
        (3 ^ (2 * (((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)) +
          ((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)))) : ℕ) *
        (f.budget T t ht * f'.budget T' t' ht') ^ 2 ≤
      Real.exp (K * (1 + m) ^ (n + 2)) := by
  let W := wordPeriodExponent n b
  let R := (((3 * 2 ^ n + 3 * (2 ^ n - 1) : ℕ) : ℝ) + 4 * d) * b ^ (n + 1)
  let F := (4 * S + 2 * C) * (2 ^ n : ℕ)
  let K₀ := rangedPairExponent n b d C S H
  have hW : 0 ≤ W := by dsimp [W, wordPeriodExponent]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hK₀ : 0 ≤ K₀ := rangedPairExponent_nonneg n b d C S H hb hd hC (by linarith) hH
  have hpow : 1 + m ≤ (1 + m) ^ (n + 2) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + m)
      (show 1 ≤ n + 2 by omega)
  have hunit : 1 ≤ (1 + m) ^ (n + 2) := one_le_pow₀ (by linarith)
  have hKeq : K₀ = H + 2 * C * W + 4 * Real.log 3 * R + 2 * F := by
    dsimp [K₀, rangedPairExponent, W, R, F]
    ring
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hCW : 0 ≤ 2 * C * W := by positivity
  have hRR : 0 ≤ 4 * Real.log 3 * R := by positivity
  have hHK : H ≤ K₀ := by rw [hKeq]; linarith
  have hWK : 2 * C * W ≤ K₀ := by rw [hKeq]; linarith
  have hRK : 4 * Real.log 3 * R ≤ K₀ := by rw [hKeq]; linarith
  have hFK : 2 * F ≤ K₀ := by rw [hKeq]; linarith
  have hlift (a : ℝ) (ha : 0 ≤ a) (haK : a ≤ K₀) :
      a * (1 + m) ≤ K₀ * (1 + m) ^ (n + 2) :=
    (mul_le_mul_of_nonneg_left hpow ha).trans
      (mul_le_mul_of_nonneg_right haK (by positivity))
  have hfreq (s : ℤ) (hs : s.natAbs ≤ V) : |(s : ℝ)| ≤ Real.exp (C * (1 + m)) := by
    have hh : |(s : ℝ)| ≤ (V : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (show (s.natAbs : ℝ) ≤ (V : ℝ) from by exact_mod_cast hs)
    exact hh.trans hV
  have hbudget := f.budget_le_exp T t ht S C m hS hC hm hs₀ hs₁
    (fun s hs => hfreq s (hf s hs)) hr
  have hbudget' := f'.budget_le_exp T' t' ht' S C m hS hC hm hs₀' hs₁'
    (fun s hs => hfreq s (hf' s hs)) hr'
  have hBpair : f.budget T t ht * f'.budget T' t' ht' ≤
      Real.exp (K₀ * (1 + m) ^ (n + 2)) := by
    calc
      _ ≤ Real.exp (F * (1 + m)) * Real.exp (F * (1 + m)) :=
        mul_le_mul hbudget hbudget' (f'.budget_nonneg _ _ _) (Real.exp_nonneg _)
      _ = Real.exp ((2 * F) * (1 + m)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (hlift (2 * F) (by positivity) hFK)
  have hperiod : (wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B : ℝ) ≤
      Real.exp (K₀ * (1 + m) ^ (n + 2)) := by
    calc
      _ ≤ Real.exp (C * W * (1 + m) ^ (n + 2)) *
          Real.exp (C * W * (1 + m) ^ (n + 2)) :=
        mul_le_mul (wordTransferFullPeriod_le_exp n t B V b C m hC hm hB hV hf)
          (wordTransferFullPeriod_le_exp n t' B V b C m hC hm hB hV hf')
          (by positivity) (Real.exp_nonneg _)
      _ = Real.exp ((2 * C * W) * (1 + m) ^ (n + 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hWK (by positivity))
  have hpartition := ranged_boolean_partition_le D D' B R m
    (ranged_word_complexity_le D D' B b d m hd hm hB hD hD')
  have hpartition' := hpartition.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hRK (by positivity : 0 ≤ (1 + m) ^ (n + 2))))
  have hcost := dyadic_character_cost ((Nat.log 2 E + 1 : ℕ) : ℝ)
    (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹
    (wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B : ℕ)
    (3 ^ (2 * (((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)) +
      ((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)))) : ℕ)
    (f.budget T t ht * f'.budget T' t' ht') (K₀ * (1 + m) ^ (n + 2))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (mul_nonneg (f.budget_nonneg _ _ _) (f'.budget_nonneg _ _ _)) (by positivity)
    (hE.trans (Real.exp_le_exp.mpr (hlift H hH hHK)))
    (hP.trans (Real.exp_le_exp.mpr (hlift H hH hHK)))
    (hQ.trans (Real.exp_le_exp.mpr (hlift H hH hHK)))
    (by exact_mod_cast hperiod) hpartition' hBpair
  have hexp : Real.log 2 + 6 * (K₀ * (1 + m) ^ (n + 2)) ≤
      (Real.log 2 + 6 * K₀) * (1 + m) ^ (n + 2) := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  exact ⟨hcost.1.trans (Real.exp_le_exp.mpr hexp), hcost.2.trans (Real.exp_le_exp.mpr hexp)⟩


theorem dyadic_shell_linear_exponential (E : ℕ) (C m : ℝ)
    (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hE : (E : ℝ) ≤ Real.exp (Real.exp (C * (1 + m)))) :
    ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤
      Real.exp ((2 + 1 / Real.log 2 + C) * (1 + m)) := by
  let a : ℝ := 2 + 1 / Real.log 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hT : 1 ≤ Real.exp (C * (1 + m)) := Real.one_le_exp (by positivity)
  have hc := dyadic_shell_count_bound 1 (Real.exp (C * (1 + m)))
    (by norm_num) hT E (by simpa only [one_mul] using hE)
  have hea : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  push_cast
  calc
    _ ≤ a * Real.exp (C * (1 + m)) := hc
    _ ≤ Real.exp a * Real.exp (C * (1 + m)) :=
      mul_le_mul_of_nonneg_right hea (Real.exp_nonneg _)
    _ = Real.exp (a + C * (1 + m)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [a] at *; nlinarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RangedPairParameterDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators
open Filter


theorem eventual_ranged_pair_decay_from_data {σ : Type*} (n : ℕ)
    (b d C S H z α β γ c : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β) (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀
      (T T' : WordTransferTemplate σ n) (D D' : WordRangeDecoration σ n)
      (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
      (ht' : NonzeroInternalFrequencies n t')
      (B V A E : ℕ) (f f' : WordFourierParameters n) (P Q : Finset ℕ)
      (lower : ℝ) (Bq : ℕ) (m : ℝ),
      0 ≤ m → m ≤ z * L →
      (B : ℝ) ≤ b * (1 + m) →
      (D.count : ℝ) ≤ d * (1 + m) → (D'.count : ℝ) ≤ d * (1 + m) →
      (V : ℝ) ≤ Real.exp (C * (1 + m)) →
      (∀ s ∈ allFrequencyList n t, s.natAbs ≤ V) →
      (∀ s ∈ allFrequencyList n t', s.natAbs ≤ V) →
      SchwartzMap.seminorm ℝ 0 0 f.profile ≤ S →
      SchwartzMap.seminorm ℝ 0 1 f.profile ≤ S →
      SchwartzMap.seminorm ℝ 0 0 f'.profile ≤ S →
      SchwartzMap.seminorm ℝ 0 1 f'.profile ≤ S →
      (∀ i, f.upper i - f.lower i ≤ Real.exp (C * (1 + m))) →
      (∀ i, f'.upper i - f'.lower i ≤ Real.exp (C * (1 + m))) →
      ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + m)) →
      (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m)) →
      (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m)) →
      Real.exp (c * Real.exp (α * L)) ≤ lower →
      Real.exp (Real.exp (β * L)) ≤ (A : ℝ) →
      (Bq : ℝ) ≤ Real.exp (Real.exp (γ * L)) →
      rangedWordTransferPairBound T T' D D' t t' ht ht' B f f'
        A E P Q lower Bq ≤ (Real.exp (-(c / 4) * Real.exp (α * L))) ^ 2 := by
  let K := Real.log 2 + 6 * rangedPairExponent n b d C S H
  have hK : 0 ≤ K := by
    have hh := rangedPairExponent_nonneg n b d C S H hb hd hC (by linarith) hH
    dsimp [K]
    positivity
  filter_upwards [eventual_ranged_word_pair_decay K z α β γ c (n + 2)
    hK hz hα hαβ hγβ hc] with L hL
  intro T T' D D' t t' ht ht' B V A E f f' P Q lower Bq m
    hm hmL hB hD hD' hV hf hf' hs₀ hs₁ hs₀' hs₁' hr hr' hE hP hQ hlower hA hBq
  have hcost := ranged_pair_numeric_costs T T' D D' t t' ht ht' B V E f f' P Q
    b d C S H m hb hd hC hS hH hm hB hD hD' hV hf hf' hs₀ hs₁ hs₀' hs₁' hr hr'
    hE hP hQ
  exact hL T T' D D' t t' ht ht' B A E f f' P Q lower Bq m hm hmL hlower hA hBq
    hcost.1 hcost.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RangedPairUniformDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators

theorem eventual_ranged_word_pair_decay_uniform {n : ℕ}
    (K z α β γ c : ℝ) (d : ℕ)
    (hK : 0 ≤ K) (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β)
    (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u),
      ∀ (template template' : WordTransferTemplate σ n)
      (D D' : WordRangeDecoration σ n) (t t' : FrequencyTree ℤ n)
      (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
      (B A E : ℕ) (f f' : WordFourierParameters n) (P Q : Finset ℕ)
      (lower : ℝ) (Bq : ℕ) (m : ℝ),
      0 ≤ m → m ≤ z * L →
      Real.exp (c * Real.exp (α * L)) ≤ lower →
      Real.exp (Real.exp (β * L)) ≤ (A : ℝ) →
      (Bq : ℝ) ≤ Real.exp (Real.exp (γ * L)) →
      2 * ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ *
        (f.budget template t ht * f'.budget template' t' ht') ^ 2 ≤
          Real.exp (K * (1 + m) ^ d) →
      2 * ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B : ℕ) *
        (3 ^ (2 * (((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)) +
          ((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)))) : ℕ) *
        (f.budget template t ht * f'.budget template' t' ht') ^ 2 ≤
          Real.exp (K * (1 + m) ^ d) →
      rangedWordTransferPairBound template template' D D' t t' ht ht' B f f'
        A E P Q lower Bq ≤ (Real.exp (-(c / 4) * Real.exp (α * L))) ^ 2 := by
  filter_upwards [eventual_one_sided_squared_budget K z α β γ c d hK hz hα hαβ hγβ hc]
    with L hL σ template template' D D' t t' ht ht' B A E f f' P Q lower Bq m
      hm hmL hlower hA hBq hcost₁ hcost₂
  have hh := dyadic_character_numeric_bound
    ((Nat.log 2 E + 1 : ℕ) : ℝ) (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹
    (wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B : ℕ)
    (3 ^ (2 * (((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)) +
      ((3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)))) : ℕ)
    (f.budget template t ht * f'.budget template' t' ht') A lower Bq
    (Real.exp (K * (1 + m) ^ d)) α β γ c L
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hlower hA (Nat.cast_nonneg _) hBq hcost₁ hcost₂
  apply hh.trans
  apply (hL m hm hmL).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem eventual_ranged_pair_decay_from_data_uniform (n : ℕ)
    (b d C S H z α β γ c : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H)
    (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β) (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u), ∀
      (T T' : WordTransferTemplate σ n) (D D' : WordRangeDecoration σ n)
      (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
      (ht' : NonzeroInternalFrequencies n t')
      (B V A E : ℕ) (f f' : WordFourierParameters n) (P Q : Finset ℕ)
      (lower : ℝ) (Bq : ℕ) (m : ℝ),
      0 ≤ m → m ≤ z * L →
      (B : ℝ) ≤ b * (1 + m) →
      (D.count : ℝ) ≤ d * (1 + m) → (D'.count : ℝ) ≤ d * (1 + m) →
      (V : ℝ) ≤ Real.exp (C * (1 + m)) →
      (∀ s ∈ allFrequencyList n t, s.natAbs ≤ V) →
      (∀ s ∈ allFrequencyList n t', s.natAbs ≤ V) →
      SchwartzMap.seminorm ℝ 0 0 f.profile ≤ S →
      SchwartzMap.seminorm ℝ 0 1 f.profile ≤ S →
      SchwartzMap.seminorm ℝ 0 0 f'.profile ≤ S →
      SchwartzMap.seminorm ℝ 0 1 f'.profile ≤ S →
      (∀ i, f.upper i - f.lower i ≤ Real.exp (C * (1 + m))) →
      (∀ i, f'.upper i - f'.lower i ≤ Real.exp (C * (1 + m))) →
      ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + m)) →
      (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m)) →
      (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + m)) →
      Real.exp (c * Real.exp (α * L)) ≤ lower →
      Real.exp (Real.exp (β * L)) ≤ (A : ℝ) →
      (Bq : ℝ) ≤ Real.exp (Real.exp (γ * L)) →
      rangedWordTransferPairBound T T' D D' t t' ht ht' B f f'
        A E P Q lower Bq ≤ (Real.exp (-(c / 4) * Real.exp (α * L))) ^ 2 := by
  let K := Real.log 2 + 6 * rangedPairExponent n b d C S H
  have hK : 0 ≤ K := by
    have hh := rangedPairExponent_nonneg n b d C S H hb hd hC (by linarith) hH
    dsimp [K]
    positivity
  filter_upwards [eventual_ranged_word_pair_decay_uniform (n := n) K z α β γ c (n + 2)
    hK hz hα hαβ hγβ hc] with L hL
  intro σ T T' D D' t t' ht ht' B V A E f f' P Q lower Bq m
    hm hmL hB hD hD' hV hf hf' hs₀ hs₁ hs₀' hs₁' hr hr' hE hP hQ hlower hA hBq
  have hcost := ranged_pair_numeric_costs T T' D D' t t' ht ht' B V E f f' P Q
    b d C S H m hb hd hC hS hH hm hB hD hD' hV hf hf' hs₀ hs₁ hs₀' hs₁' hr hr'
    hE hP hQ
  exact hL σ T T' D D' t t' ht ht' B A E f f' P Q lower Bq m hm hmL hlower hA hBq
    hcost.1 hcost.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkLogFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def bulkLogCutoffWeight {σ : Type*} (value : σ → ℝ)
    (cb : ℝ) (slots : List σ) : ℝ :=
  positiveLogCutoff logCellProfile cb (realSlotProduct value slots)

theorem bulkLogCutoffWeight_bounds {σ : Type*} (value : σ → ℝ)
    (cb : ℝ) (slots : List σ) :
    0 ≤ bulkLogCutoffWeight value cb slots ∧ bulkLogCutoffWeight value cb slots ≤ 1 := by
  unfold bulkLogCutoffWeight positiveLogCutoff
  split_ifs
  · exact ⟨logCellProfile_nonneg _, logCellProfile_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩


theorem movingBulkListLogWeight_eq_cutoff {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ a, 0 < value a) (outside : List ℕ) (cb cd : ℝ) (slots : List σ) :
    movingBulkListLogWeight value outside cb cd slots =
      bulkLogCutoffWeight (fun a => (value a : ℝ)) cb slots *
        logCellProfile ((outside.map (fun p => Real.log (p : ℝ))).sum - cd) := by
  have hp : 0 < realSlotProduct (fun a => (value a : ℝ)) slots := by
    unfold realSlotProduct
    apply List.prod_pos
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast hvalue a
  have hl : Real.log (realSlotProduct (fun a => (value a : ℝ)) slots) =
      (slots.map (fun a => Real.log (value a : ℝ))).sum := by
    unfold realSlotProduct
    rw [Real.log_list_prod]
    · simp only [List.map_map, Function.comp_def]
    · intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hvalue a))
  simp only [movingBulkListLogWeight, bulkLogCutoffWeight, positiveLogCutoff,
    ite_eq_left hp, hl]

noncomputable def bulkLogCutoffFactors {σ : Type*} {t : ℕ}
    (value : σ → ℝ) (i : σ) (cb D : ℝ) (hD : 0 ≤ D)
    (hlip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ D * |x - y|)
    (slots : Fin t → List σ) : Fin t → ClippedPolynomialFactor := fun j =>
  logCutoffPolynomialFactor (bulkSlotProduct value i (slots j)) logCellProfile cb 1 D
    zero_le_one hD (fun x => by
      rw [abs_of_nonneg (logCellProfile_nonneg x)]
      exact logCellProfile_le_one x) hlip

theorem bulkLogCutoffFactors_weight {σ : Type*} {t : ℕ}
    (value : σ → ℝ) (i : σ) (cb D : ℝ) (hD : 0 ≤ D)
    (hlip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ D * |x - y|)
    (slots : Fin t → List σ) (z : ℝ) :
    smoothPolynomialWeight (bulkLogCutoffFactors value i cb D hD hlip slots) z =
      ((∏ j, bulkLogCutoffWeight (Function.update value i z) cb (slots j) : ℝ) : ℂ) := by
  simp only [smoothPolynomialWeight, bulkLogCutoffFactors, bulkLogCutoffWeight,
    Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [logCutoffPolynomialFactor_value (hout := logCellProfile_zero_outside),
    bulkSlotProduct_eval]

theorem bulkLogCutoffFactors_budget {σ : Type*} {t : ℕ}
    (value : σ → ℝ) (i : σ) (cb D : ℝ) (hD : 0 ≤ D)
    (hlip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ D * |x - y|)
    (slots : Fin t → List σ) :
    smoothPolynomialBudget (bulkLogCutoffFactors value i cb D hD hlip slots) =
      (2 + D * (Real.exp 2 - 1)) ^ t := by
  simp only [smoothPolynomialBudget, bulkLogCutoffFactors, logCutoffPolynomialFactor_budget,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]


theorem bulkLogCutoffFactors_roots {σ : Type*} {t : ℕ}
    (value : σ → ℝ) (i : σ) (cb D : ℝ) (hD : 0 ≤ D)
    (hlip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ D * |x - y|)
    (slots : Fin t → List σ) (r : ℕ) (hr : ∀ j, (slots j).length ≤ r) :
    ∃ S : Finset ℝ, S.card ≤ t * r ∧
      ∀ j z, z ∈ (bulkLogCutoffFactors value i cb D hD hlip slots j).polynomial.derivative.roots → z ∈ S := by
  let F := bulkLogCutoffFactors value i cb D hD hlip slots
  let S := polynomialRootCuts (fun j => (F j).polynomial.derivative)
  refine ⟨S, ?_, ?_⟩
  · apply (polynomialRootCuts_card _).trans
    calc
      _ ≤ ∑ _j : Fin t, r := Finset.sum_le_sum (fun j _ =>
        (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
          ((bulkSlotProduct_degree value i (slots j)).trans (hr j))))
      _ = _ := by simp
  · intro j z hz
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr hz⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLogWeightedKernelPairComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def bulkLogWeightedKernelPairBudget (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n d r e t rlog : ℕ) (B D Dlog : ℝ) : ℝ :=
  ((2 * (((2 ^ n + (2 ^ n - 1)) * (2 * (n * d + e) + r)) +
      ((3 * (2 ^ n - 1) + 2 * 2 ^ n) * (2 * (n * d + e) + r))) + t * rlog + 1 : ℕ) : ℝ) *
    ((movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 *
      (2 + Dlog * (Real.exp 2 - 1)) ^ t)


theorem PublishedProgressionInput.bulk_log_weighted_kernel_pair_prime_comparison (P : PublishedProgressionInput)
    {σ : Type*} (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hT : ∀ b, (T b).CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r e : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e)
    {t : ℕ} (slots : Fin t → List σ) (cb Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (rlog : ℕ) (hslots : ∀ j, (slots j).length ≤ rlog)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    let H := fun y => ((∏ j, bulkLogCutoffWeight
      (Function.update value i (Real.exp y)) cb (slots j) : ℝ) : ℂ) * realValueKernelPair (Function.update value i (Real.exp y)) childBound pivotBound T
      ψ X lo hi hlo hhi φ G (L.eval (Real.exp y)) (R.eval (Real.exp y))
    ‖complexPrimeInterval q a u v H -
      ∫ y in Set.Ioc u v, H y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        bulkLogWeightedKernelPairBudget ψ V lo hi n d r e t rlog B D Dlog * bulkPrimeErrorFactor P Q u := by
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
  let E := bulkLogCutoffFactors value i cb Dlog hDlog hloglip slots
  obtain ⟨Eroots, hEroots, hrE⟩ := bulkLogCutoffFactors_roots value i cb Dlog hDlog hloglip slots rlog hslots
  let V' := ((S ∪ U) ∪ (S' ∪ U')) ∪ Eroots
  have hcard : V'.card + 1 ≤ 2 * (A + B') + t * rlog + 1 := by
    simp only [MovingSlotData.bulkNodePolynomials_length] at hS hU
    have hsu := Finset.card_union_le S U
    have hsu' := Finset.card_union_le S' U'
    have hall := Finset.card_union_le (S ∪ U) (S' ∪ U')
    have hextra := Finset.card_union_le ((S ∪ U) ∪ (S' ∪ U')) Eroots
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
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)) x y hxy
    have huxy := rootCellCode_eq_of_subset U' V'
      (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)) x y hxy
    change _ * conj _ = _ * conj _
    rw [hcS x y hsxy, hcU x y huxy]
  have hroots (j) (z) (hz : z ∈ ((Fin.append
      (pairedPolynomialFactors (F false) (F true)) E) j).polynomial.derivative.roots) : z ∈ V' := by
    revert hz
    refine Fin.addCases ?_ ?_ j
    · intro j hj
      simp only [Fin.append_left] at hj
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (pairedPolynomialFactors_roots (F false) (F true) S U hrS hrU j z hj))
    · intro j hj
      simp only [Fin.append_right] at hj
      exact Finset.mem_union_right _ (hrE j z hj)
  have hbudget0 : smoothPolynomialBudget (pairedPolynomialFactors (F false) (F true)) ≤ W ^ 2 := by
    rw [pairedPolynomialFactors_budget, pow_two]
    have h0 := bulkSmoothFactors_budget value i (T false) L R ψ X lo hi V hlo hhi
      (hV false) φ G B D hB hD hφ hlip
    have h1 := bulkSmoothFactors_budget value i (T true) L R ψ X lo hi V hlo hhi
      (hV true) φ G B D hB hD hφ hlip
    exact mul_le_mul h0 h1 (smoothPolynomialBudget_nonneg _) ((smoothPolynomialBudget_nonneg _).trans h0)
  have hbudget : smoothPolynomialBudget (Fin.append
      (pairedPolynomialFactors (F false) (F true)) E) ≤
      W ^ 2 * (2 + Dlog * (Real.exp 2 - 1)) ^ t := by
    have happ : smoothPolynomialBudget (Fin.append
        (pairedPolynomialFactors (F false) (F true)) E) =
        smoothPolynomialBudget (pairedPolynomialFactors (F false) (F true)) *
          smoothPolynomialBudget E := by
      unfold smoothPolynomialBudget
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
    have hE : smoothPolynomialBudget E = (2 + Dlog * (Real.exp 2 - 1)) ^ t :=
      bulkLogCutoffFactors_budget value i cb Dlog hDlog hloglip slots
    rw [happ, ← hE]
    exact mul_le_mul_of_nonneg_right hbudget0 (smoothPolynomialBudget_nonneg E)
  have he (z : ℝ) : w z * smoothPolynomialWeight (Fin.append (pairedPolynomialFactors (F false) (F true)) E) z =
      ((∏ j, bulkLogCutoffWeight (Function.update value i z) cb (slots j) : ℝ) : ℂ) *
      realValueKernelPair (Function.update value i z) childBound pivotBound T
        ψ X lo hi hlo hhi φ G (L.eval z) (R.eval z) := by
    have happ : smoothPolynomialWeight (Fin.append (pairedPolynomialFactors (F false) (F true)) E) z =
        smoothPolynomialWeight (pairedPolynomialFactors (F false) (F true)) z * smoothPolynomialWeight E z := by
      simp only [smoothPolynomialWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    rw [happ, pairedPolynomialFactors_weight,
      show smoothPolynomialWeight E z = _ from bulkLogCutoffFactors_weight value i cb Dlog hDlog hloglip slots z]
    simp only [F, bulkSmoothFactors_value value i (T false) (hT false) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z,
      bulkSmoothFactors_value value i (T true) (hT true) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z]
    simp only [w, realValueKernelPair, realValueKernel, map_mul]
    ring
  have h := P.gated_smooth_prime_all_roots hQ hq hqQ ha u v hu huv hshort
    (Fin.append (pairedPolynomialFactors (F false) (F true)) E) V' hroots w 1 (by norm_num) hw hconst
  simp only [he, one_mul] at h
  apply h.trans
  change (V'.card + 1 : ℕ) * smoothPolynomialBudget (Fin.append (pairedPolynomialFactors (F false) (F true)) E) *
      bulkPrimeErrorFactor P Q u ≤ ((2 * (A + B') + t * rlog + 1 : ℕ) : ℝ) *
        (W ^ 2 * (2 + Dlog * (Real.exp 2 - 1)) ^ t) * bulkPrimeErrorFactor P Q u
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLogWeightedIntegrand.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem continuous_bulkLogCutoffWeight {σ A : Type*} [TopologicalSpace A]
    (value : A → σ → ℝ) (hvalue : ∀ i, Continuous (fun x => value x i))
    (cb : ℝ) (slots : List σ) :
    Continuous (fun x => (bulkLogCutoffWeight (value x) cb slots : ℂ)) := by
  obtain ⟨D, hD, hlip⟩ := logCellProfile_lipschitz
  let f := logCutoffPolynomialFactor Polynomial.X logCellProfile cb 1 D zero_le_one hD
    (fun x => by rw [abs_of_nonneg (logCellProfile_nonneg x)]; exact logCellProfile_le_one x) hlip
  have hf : Continuous (fun z => (positiveLogCutoff logCellProfile cb z : ℂ)) := by
    apply f.continuous_value.congr
    intro z
    simpa only [f, Polynomial.eval_X] using
      logCutoffPolynomialFactor_value Polynomial.X logCellProfile cb 1 D zero_le_one hD
        (fun x => by rw [abs_of_nonneg (logCellProfile_nonneg x)]; exact logCellProfile_le_one x)
        hlip logCellProfile_zero_outside z
  exact hf.comp (continuous_realSlotProduct value hvalue slots)

noncomputable def BulkIntegrand.withLogCutoffs {σ : Type*} [Fintype σ] {t : ℕ}
    (f : BulkIntegrand σ) (base : σ → ℝ) (S : Finset σ) (cb : ℝ)
    (slots : Fin t → List σ) : BulkIntegrand σ where
  toFun x := ((∏ j, bulkLogCutoffWeight (bulkLogValues base S x) cb (slots j) : ℝ) : ℂ) * f x
  measurable := by
    have hcont : Continuous (fun x =>
        ∏ j, (bulkLogCutoffWeight (bulkLogValues base S x) cb (slots j) : ℂ)) :=
      continuous_finsetProd _ (fun j _ => continuous_bulkLogCutoffWeight
        (bulkLogValues base S) (continuous_bulkLogValues base S) cb (slots j))
    convert hcont.measurable.mul f.measurable using 1
    ext x
    exact congrArg (fun z : ℂ => z * f x) (Complex.ofReal_prod _ _)
  bounded := by
    obtain ⟨C, hC, hf⟩ := f.bounded
    refine ⟨C, hC, fun x => ?_⟩
    have hnonneg : 0 ≤ ∏ j, bulkLogCutoffWeight (bulkLogValues base S x) cb (slots j) :=
      Finset.prod_nonneg (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
    have hle : (∏ j, bulkLogCutoffWeight (bulkLogValues base S x) cb (slots j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).1)
        (fun j _ => (bulkLogCutoffWeight_bounds _ _ _).2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hf x)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLogWeightedSlice.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.bulk_log_weighted_kernel_slice_comparison
    (P : PublishedProgressionInput) {σ : Type*} [Fintype σ]
    (base : σ → ℝ) (S : Finset σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (i : σ) (hiS : i ∈ S)
    (hT : ∀ b, (T b).CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (L R : ℝ) (f : BulkIntegrand σ)
    (hf : ∀ x, f x = realValueKernelPair (bulkLogValues base S x) childBound pivotBound T ψ X lo hi hlo hhi φ G L R)
    {t : ℕ} (slots : Fin t → List σ) (cb Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (rlog : ℕ) (hslots : ∀ j, (slots j).length ≤ rlog)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) (x : σ → ℝ) :
    letI := finite_primeGiantMeasure P Q q a u v (lt_of_lt_of_le zero_lt_one hu)
    ‖(f.withLogCutoffs base S cb slots).average (primeLogCellMeasure q a u v) i x -
        (f.withLogCutoffs base S cb slots).average (primeGiantMeasure P Q q a u v) i x‖ ≤
      bulkLogWeightedKernelPairBudget ψ V lo hi n d r 0 t rlog B D Dlog * bulkPrimeErrorFactor P Q u := by
  let _ := finite_primeGiantMeasure P Q q a u v (lt_of_lt_of_le zero_lt_one hu)
  let f' := f.withLogCutoffs base S cb slots
  let value := bulkLogValues base S x
  let H := fun y => ((∏ j, bulkLogCutoffWeight
    (Function.update value i (Real.exp y)) cb (slots j) : ℝ) : ℂ) * realValueKernelPair (Function.update value i (Real.exp y)) childBound pivotBound T
    ψ X lo hi hlo hhi φ G L R
  have hH (y : ℝ) : f' (Function.update x i y) = H y := by
    change ((∏ j, bulkLogCutoffWeight (bulkLogValues base S (Function.update x i y)) cb (slots j) : ℝ) : ℂ) *
      f (Function.update x i y) = H y
    rw [hf, bulkLogValues_update base S x i hiS]
  rw [f'.average_prime_eq_interval q a u v i x H hH,
    f'.average_page P Q q a u v (lt_of_lt_of_le zero_lt_one hu) i x]
  simp_rw [hH]
  have h := P.bulk_log_weighted_kernel_pair_prime_comparison value i childBound pivotBound T hT (Polynomial.C L) (Polynomial.C R)
    ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r 0 hsize hregular
    (by simp) (by simp) slots cb Dlog hDlog hloglip rlog hslots hQ hq hqQ ha u v hu huv hshort
  simpa only [Polynomial.eval_C] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/IndexedBulkLogComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.bulk_log_weighted_integral_comparison_indexed
    (P : PublishedProgressionInput) {σ J : Type*} [Fintype σ] [Fintype J] {n : ℕ}
    (base : σ → ℝ) (S : Finset σ) (e : J ↪ σ) (he : ∀ i, e i ∈ S)
    (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
    (hT : ∀ b i, (T b).CompensationAbsent (e i))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (L R : ℝ) (f : BulkIntegrand σ)
    (hf : ∀ x, f x = realValueKernelPair (bulkLogValues base S x)
      childBound pivotBound T ψ X lo hi hlo hhi φ G L R)
    {t : ℕ} (slots : Fin t → List σ) (cb Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (rlog : ℕ) (hslots : ∀ j, (slots j).length ≤ rlog)
    {Q : ℕ} (hQ : 2 ≤ Q) (q a : J → ℕ) (u v : J → ℝ)
    (hq : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q) (ha : ∀ i, (a i).Coprime (q i))
    (hu : ∀ i, 1 ≤ u i) (huv : ∀ i, u i ≤ v i) (hshort : ∀ i, v i ≤ u i + 1)
    (hmass : ∀ i, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
    let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
    ‖(∫ y, (f.withLogCutoffs base S cb slots) (bulkCoordinateInsert base e y) ∂Measure.pi μ) -
      ∫ y, (f.withLogCutoffs base S cb slots) (bulkCoordinateInsert base e y) ∂Measure.pi ν‖ ≤
      2 ^ Fintype.card J * ∑ i, bulkLogWeightedKernelPairBudget ψ V lo hi n d r 0 t rlog B D Dlog *
        bulkPrimeErrorFactor P Q (u i) := by
  let f' := f.withLogCutoffs base S cb slots
  let μ := fun i => primeLogCellMeasure (q i) (a i) (u i) (v i)
  let ν := fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i)
  let _ : ∀ i, IsFiniteMeasure (ν i) := fun i =>
    finite_primeGiantMeasure P Q _ _ _ _ (lt_of_lt_of_le zero_lt_one (hu i))
  have hs (i : J) (x : σ → ℝ) := P.bulk_log_weighted_kernel_slice_comparison
    base S childBound pivotBound T (e i) (he i) (fun b => hT b i)
    ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r hsize hregular L R f hf
    slots cb Dlog hDlog hloglip rlog hslots hQ (hq i) (hqQ i) (ha i) (u i) (v i) (hu i) (huv i) (hshort i) x
  have hμ (i : J) : (μ i).real Set.univ ≤ 2 := by
    rw [primeLogCellMeasure_mass]
    exact hmass i
  have hν (i : J) : (ν i).real Set.univ ≤ 2 :=
    primeGiantMeasure_mass_le_two P Q _ _ (hq i) _ _ (hu i) (huv i) (hshort i)
  apply (f'.pullBulk base e).integral_comparison_indexed μ ν hμ hν _
    (fun i => (norm_nonneg _).trans (hs i base))
  intro i y
  have h := hs i (bulkCoordinateInsert base e y)
  change ‖((f'.average (μ i) (e i)).pullBulk base e) y -
    ((f'.average (ν i) (e i)).pullBulk base e) y‖ ≤ _ at h
  simpa only [BulkIntegrand.pullBulk_average] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterSlices.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap

theorem smoothPolynomialBudget_append {n m : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (G : Fin m → ClippedPolynomialFactor) :
    smoothPolynomialBudget (Fin.append F G) = smoothPolynomialBudget F * smoothPolynomialBudget G := by
  unfold smoothPolynomialBudget
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

noncomputable def movingOuterPolynomialFactors {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (diagonal : Bool) :=
  Fin.append (pairedPolynomialFactors
    (movingSmoothPolynomialFactors value (T false) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
    (movingSmoothPolynomialFactors value (T true) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip))
    (giantOuterFactors L R φ Jleft Jright B D hB hD hφ hlip diagonal)

theorem movingOuterPolynomialFactors_budget {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (diagonal : Bool) :
    smoothPolynomialBudget (movingOuterPolynomialFactors value T L R ψ X lo hi hlo hhi φ G
      Jleft Jright B D hB hD hφ hlip diagonal) ≤
      (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 *
        ((2 * B + D * (Real.exp 2 - 1)) ^ 2 * (if diagonal then 1 + Real.exp 2 else 2)) := by
  have houter : 0 ≤ (2 * B + D * (Real.exp 2 - 1)) ^ 2 *
      (if diagonal then 1 + Real.exp 2 else 2) := by split <;> positivity
  rw [movingOuterPolynomialFactors, smoothPolynomialBudget_append, giantOuterFactors_budget]
  exact mul_le_mul_of_nonneg_right
    (movingPairedSmoothPolynomialFactors_budget value T L R ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip) houter

theorem giantOuterFactors_slice_no_roots (φ : ℝ → ℝ) (Jleft Jright B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (diagonal coord : Bool) (fixed : ℝ) (i : Fin 3) :
    ((giantOuterFactors (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      φ Jleft Jright B D hB hD hφ hlip diagonal i).polynomial.derivative).roots = 0 := by
  fin_cases i <;> cases coord <;> cases diagonal <;>
    simp [giantOuterFactors, movingCoordinateLeft, movingCoordinateRight,
      giantReciprocalFactor, reciprocalPolynomialFactor, logCutoffPolynomialFactor,
      Polynomial.derivative_mul, Polynomial.roots_C]

theorem movingOuterKernel_slice_roots {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (diagonal coord : Bool) (fixed : ℝ) :
    let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
    let W := movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
    ∃ S : Finset ℝ, S.card + 1 ≤ 2 * movingKernelRootBudget n ∧
      (∀ i r, r ∈ (W i).polynomial.derivative.roots → r ∈ S) ∧
      (∀ x y, rootCellCode S x = rootCellCode S y →
        (movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed x) *
          conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed x))) =
        (movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed y) *
          conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed y)))) := by
  dsimp only
  obtain ⟨S, hS, hroots, hconst⟩ := movingRealKernelPair_slice_root_data value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G B D hB hD hφ hlip coord fixed
  refine ⟨S, hS, ?_, hconst⟩
  intro i r
  refine Fin.addCases ?_ ?_ i
  · intro j hj
    apply hroots j r
    simpa only [movingOuterPolynomialFactors, Fin.append_left] using hj
  · intro j hj
    simp only [movingOuterPolynomialFactors, Fin.append_right,
      giantOuterFactors_slice_no_roots φ Jleft Jright B D hB hD hφ hlip diagonal coord fixed j,
      Multiset.notMem_zero] at hj

end Ostmann

end OAI

end
