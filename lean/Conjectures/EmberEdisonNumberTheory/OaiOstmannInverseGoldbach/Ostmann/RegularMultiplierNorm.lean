import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageResidueReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialMovingWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeRestorationDifference
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Mathlib.Data.Nat.GCD.BigOperators
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallMomentError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantHaarIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators Classical

theorem primeGiantMeasure_pair_haar_integral (P : PublishedProgressionInput) (Q q : ℕ) [NeZero q]
    (u v r s : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H)) (K : ℝ)
    (hK : ∀ x y, ‖H x y‖ ≤ K) (c : ℕ → ℕ → ℂ) :
    (∑ b ∈ reducedResidues q, ∑ a ∈ reducedResidues q,
      ∫ x, ∫ y, c a b * H x y ∂primeGiantMeasure P Q q b r s ∂primeGiantMeasure P Q q a u v) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
        H x y * correctedPrimePairAverage P Q q c x y / ((x : ℂ) * (y : ℂ)) := by
  rw [Finset.sum_comm, primeGiantMeasure_residue_integral P Q q (NeZero.pos q)
    (reducedResidues q) (reducedResidues q) u v r s hu hr H hH K hK c]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  simp only [restrictedPrimeGiantDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  rw [prime_pair_density_haar]
  ring

theorem mixedGiantMeasure_pair_haar_integral (P : PublishedProgressionInput) (Q q : ℕ) [NeZero q]
    (u v r s J : ℝ) (hr : 1 ≤ r)
    (H : ℝ → ℝ → ℂ) (hH : Measurable (Function.uncurry H)) (K : ℝ)
    (hK : ∀ x y, ‖H x y‖ ≤ K) (c : ℕ → ℕ → ℂ) :
    (∑ b ∈ reducedResidues q, ∑ a ∈ Finset.range q,
      ∫ x, ∫ y, c a b * H x y ∂primeGiantMeasure P Q q b r s ∂integerGiantMeasure q J u v) =
      ∫ x in Set.Ioc u v, ∫ y in Set.Ioc r s,
        H x y * (Real.exp (x - J) : ℂ) * correctedMixedPairAverage P Q q c y / (y : ℂ) := by
  rw [Finset.sum_comm, mixedGiantMeasure_residue_integral P Q q (NeZero.pos q)
    (Finset.range q) (reducedResidues q) u v r s J hr H hH K hK c]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  simp only [restrictedIntegerGiantDensity, restrictedPrimeGiantDensity,
    Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  rw [mixed_pair_density_haar]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingTreeWeight.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialMovingRealWeight {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) : ℝ :=
  (initialLogSumWeight value cb (fun i : Fin b => y ((), .inr (i.castAdd b))) *
    initialLogSumWeight value cd sl) *
  (initialLogSumWeight value cb (fun i : Fin b => y ((), .inr (Fin.natAdd b i))) *
    initialLogSumWeight value cd sr)

theorem initialMovingRealWeight_cast {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    (initialMovingRealWeight value b d r cb cd sl sr y : ℂ) =
      initialMovingCutoffWeight value b d r cb cd sl sr y := by
  exact Complex.ofReal_mul _ _

theorem initialMovingRealWeight_bounds {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    0 ≤ initialMovingRealWeight value b d r cb cd sl sr y ∧
      initialMovingRealWeight value b d r cb cd sl sr y ≤ 1 := by
  have h0 : 0 ≤ initialMovingRealWeight value b d r cb cd sl sr y := by
    unfold initialMovingRealWeight
    exact mul_nonneg (mul_nonneg (initialLogSumWeight_nonneg _ _ _) (initialLogSumWeight_nonneg _ _ _))
      (mul_nonneg (initialLogSumWeight_nonneg _ _ _) (initialLogSumWeight_nonneg _ _ _))
  refine ⟨h0, ?_⟩
  have h := initialMovingCutoffWeight_norm_le_one value b d r cb cd sl sr y
  rw [← initialMovingRealWeight_cast, Complex.norm_real, Real.norm_of_nonneg h0] at h
  exact h

noncomputable def initialMovingTreeWeight {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P) :
    {n : ℕ} → MovingSlotData P n → ℝ
  | _, T@(.leaf _ _) => initialMovingRealWeight value b d r cb cd sl sr
      (initialRegularFromList b r fallback T.regularSlots)
  | _, .node _ _ _ _ left right =>
      initialMovingTreeWeight value b d r cb cd sl sr fallback left *
        initialMovingTreeWeight value b d r cb cd sl sr fallback right

theorem initialMovingTreeWeight_bounds {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    {n : ℕ} (T : MovingSlotData P n) :
    0 ≤ initialMovingTreeWeight value b d r cb cd sl sr fallback T ∧
      initialMovingTreeWeight value b d r cb cd sl sr fallback T ≤ 1 := by
  induction T with
  | leaf => exact initialMovingRealWeight_bounds value b d r cb cd sl sr _
  | node s CL CR U l rr ihL ihR =>
    exact ⟨mul_nonneg ihL.1 ihR.1,
      (mul_le_mul ihL.2 ihR.2 ihR.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem initialMovingDataCutoff_factor {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    {n : ℕ} (T : MovingSlotData P n) (s : ℤ) :
    initialMovingDataCutoff value b d r cb cd sl sr fallback T s =
      (initialMovingRealWeight value b d r cb cd sl sr
        (initialRegularFromList b r fallback T.regularSlots) : ℂ) *
        (if s = 0 then 0 else 1) := by
  rw [initialMovingRealWeight_cast]
  unfold initialMovingDataCutoff
  split_ifs <;> simp only [mul_zero, mul_one]

theorem movingDataWeight_initial_factor {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (F : {n : ℕ} → MovingSlotData P n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData P n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData P n) :
    movingDataWeight (fun T s => initialMovingDataCutoff value b d r cb cd sl sr fallback T s * F T s) E T =
      (initialMovingTreeWeight value b d r cb cd sl sr fallback T : ℂ) *
        movingDataWeight (fun T s => (if s = 0 then 0 else 1) * F T s) E T := by
  induction T with
  | leaf s regular =>
    simp only [movingDataWeight, initialMovingTreeWeight, initialMovingDataCutoff_factor, mul_assoc]
  | node s CL CR U l rr ihL ihR =>
    simp only [movingDataWeight, initialMovingTreeWeight, ihL, ihR, Complex.ofReal_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    ring

theorem movingDataWeight_initial_norm_le {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (F : {n : ℕ} → MovingSlotData P n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData P n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData P n) :
    ‖movingDataWeight (fun T s => initialMovingDataCutoff value b d r cb cd sl sr fallback T s * F T s) E T‖ ≤
      ‖movingDataWeight (fun T s => (if s = 0 then 0 else 1) * F T s) E T‖ := by
  rw [movingDataWeight_initial_factor, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (initialMovingTreeWeight_bounds value b d r cb cd sl sr fallback T).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (initialMovingTreeWeight_bounds value b d r cb cd sl sr fallback T).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingBulkLists.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialRegularFromList_bulk {P : Type*} (b r : ℕ) (fallback : P)
    (small : List P) (hsmall : small.length = r + r)
    (bulk : Fin (b + b) → P) (i : Fin (b + b)) :
    initialRegularFromList b r fallback (small ++ List.ofFn bulk) ((), .inr i) = bulk i := by
  let y : MovingRegularSlot 0 (r + r) (b + b) → P :=
    fun j => Sum.elim (fun z => small.get (Fin.cast hsmall.symm z)) bulk j.2
  have hlist : (movingTemplateSlotList 0 (r + r) (b + b)).map y =
      small ++ List.ofFn bulk := by
    simp only [movingTemplateSlotList, movingTemplateSmall, bulkSlotLeaves,
      treeLeafTupleEquiv, Equiv.coe_fn_symm_mk, flattenMovingSlots, List.map_append,
      List.map_ofFn, Function.comp_def, y, movingTemplateBulk, Sum.elim_inl,
      ]
    congr 1
    exact (List.ofFn_congr hsmall small.get).symm.trans (List.ofFn_get small)
  have h := congrFun (initialRegularFromList_mapped b r fallback y) ((), .inr i)
  simpa only [hlist, y, Sum.elim_inr] using h

noncomputable def initialHalfBulkWeight {P : Type*} (value : P → ℕ)
    (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (bulk : Fin (b + b) → P) : ℝ :=
  (initialLogSumWeight value cb (fun i : Fin b => bulk (i.castAdd b)) *
    initialLogSumWeight value cd sl) *
  (initialLogSumWeight value cb (fun i : Fin b => bulk (Fin.natAdd b i)) *
    initialLogSumWeight value cd sr)

theorem initialMovingRealWeight_list {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (small : List P) (hsmall : small.length = r + r) (bulk : Fin (b + b) → P) :
    initialMovingRealWeight value b d r cb cd sl sr
      (initialRegularFromList b r fallback (small ++ List.ofFn bulk)) =
      initialHalfBulkWeight value b d cb cd sl sr bulk := by
  unfold initialMovingRealWeight initialHalfBulkWeight
  simp only [initialRegularFromList_bulk b r fallback small hsmall bulk]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingBulkTree.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

def MovingLeafLengthEq {P : Type*} : (n : ℕ) → TreeLeafTuple (List P) n → ℕ → Prop
  | 0, x, r => (show List P from x).length = r
  | n + 1, x, r => MovingLeafLengthEq n x.1 r ∧ MovingLeafLengthEq n x.2 r

theorem moving_append_length_eq {P : Type*} (n : ℕ)
    (x y : TreeLeafTuple (List P) n) (a b : ℕ)
    (hx : MovingLeafLengthEq n x a) (hy : MovingLeafLengthEq n y b) :
    MovingLeafLengthEq n (appendMovingSlotLeaves n x y) (a + b) := by
  induction n with
  | zero => exact (List.length_append).trans (congrArg₂ (· + ·) hx hy)
  | succ n ih => exact ⟨ih x.1 y.1 hx.1 hy.1, ih x.2 y.2 hx.2 hy.2⟩

theorem moving_compensation_length_eq {P : Type*} (n : ℕ)
    (samples : TreeLeafTuple (Fin 4 → P) n) :
    MovingLeafLengthEq n (movingCompensationSlots n samples) 4 := by
  induction n with
  | zero => exact List.length_ofFn
  | succ n ih => exact ⟨ih samples.1, ih samples.2⟩

noncomputable def initialHalfBulkProduct {P : Type*} (value : P → ℕ)
    (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) :
    (n : ℕ) → (TreeLeafIndex n × Fin (b + b) → P) → ℝ
  | 0, slot => initialHalfBulkWeight value b d cb cd sl sr (fun i => slot ((), i))
  | n + 1, slot =>
      initialHalfBulkProduct value b d cb cd sl sr n (fun j => slot (.inl j.1, j.2)) *
      initialHalfBulkProduct value b d cb cd sl sr n (fun j => slot (.inr j.1, j.2))

theorem initialMovingTreeWeight_sample {P : Type*} (value : P → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (n s : ℕ) (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List P) n)
    (slot : TreeLeafIndex n × Fin (b + b) → P) (a : MovingSampleSlots P n)
    (hsmall : MovingLeafLengthEq n small s) (hlen : s + 4 * n = r + r) :
    initialMovingTreeWeight value b d r cb cd sl sr fallback
      (buildMovingSlotData n t small (bulkSlotLeaves n (b + b) slot) a) =
      initialHalfBulkProduct value b d cb cd sl sr n slot := by
  induction a generalizing s with
  | leaf =>
    change initialMovingRealWeight value b d r cb cd sl sr
      (initialRegularFromList b r fallback ((show List P from small) ++ List.ofFn (fun i => slot ((), i)))) = _
    exact initialMovingRealWeight_list value b d r cb cd sl sr fallback small
      (hsmall.trans (by omega)) _
  | @node n samples left right ihL ihR =>
    have hl : 4 + s + 4 * n = r + r := by omega
    change initialMovingTreeWeight value b d r cb cd sl sr fallback
        (buildMovingSlotData n t.2.1
          (appendMovingSlotLeaves n (movingCompensationSlots n samples) small.1)
          (bulkSlotLeaves n (b + b) (fun j => slot (.inl j.1, j.2))) left) *
      initialMovingTreeWeight value b d r cb cd sl sr fallback
        (buildMovingSlotData n t.2.2
          (appendMovingSlotLeaves n (movingCompensationSlots n samples) small.2)
          (bulkSlotLeaves n (b + b) (fun j => slot (.inr j.1, j.2))) right) = _
    rw [ihL _ _ _ _ (moving_append_length_eq n _ _ 4 s
      (moving_compensation_length_eq n samples) hsmall.1) hl,
      ihR _ _ _ _ (moving_append_length_eq n _ _ 4 s
        (moving_compensation_length_eq n samples) hsmall.2) hl]
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingRecursiveWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate


theorem movingSlotWeight_initial_halves {σ : Type*} (value : σ → ℕ) (b d r : ℕ) (cb cd : ℝ)
    (sl sr : Fin d → σ) (fallback : σ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (cutoff : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => (initialMovingRealWeight value b d r cb cd sl sr
          (initialRegularFromList b r fallback x.data.regularSlots) : ℂ) * F x s)
        cutoff n ⟨n, T, XL, XR⟩ t =
      (initialMovingTreeWeight value b d r cb cd sl sr fallback T : ℂ) *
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
      simp only [initialMovingTreeWeight,
        Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    · exact (mul_zero _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingCoefficientFactor.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem movingSupportedSampleTerm_initial_halves {P : Type}
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (E : MovingSlotState P → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List P) n)
    (XL XR : ℕ) (a : MovingSampleSlots P n) :
    movingSupportedSampleTerm value outside childBound pivotBound
      (fun x s => (initialMovingRealWeight value b d r cb cd sl sr
        (initialRegularFromList b r fallback x.data.regularSlots) : ℂ) * F x s)
      E n t small bulk XL XR a =
    (initialMovingTreeWeight value b d r cb cd sl sr fallback
      (buildMovingSlotData n t small bulk a) : ℂ) *
      movingSupportedSampleTerm value outside childBound pivotBound F E n t small bulk XL XR a := by
  unfold movingSupportedSampleTerm
  rw [movingSlotWeight_initial_halves]
  unfold movingSupportedWeight
  split_ifs
  · rfl
  · exact (mul_zero _).symm

theorem movingSupportedSampledWeight_initial_halves {P : Type} [Fintype P]
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (E : MovingSlotState P → ℤ → ℤ → ℤ → ℝ)
    (n s : ℕ) (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List P) n)
    (slot : TreeLeafIndex n × Fin (b + b) → P)
    (hsmall : MovingLeafLengthEq n small s) (hlen : s + 4 * n = r + r)
    (XL XR : ℕ) :
    movingSupportedSampledWeight value outside μ childBound pivotBound
      (fun x s => (initialMovingRealWeight value b d r cb cd sl sr
        (initialRegularFromList b r fallback x.data.regularSlots) : ℂ) * F x s)
      E n t small (bulkSlotLeaves n (b + b) slot) XL XR =
    (initialHalfBulkProduct value b d cb cd sl sr n slot : ℂ) *
      movingSupportedSampledWeight value outside μ childBound pivotBound F E n t small
        (bulkSlotLeaves n (b + b) slot) XL XR := by
  rw [movingSupportedSampledWeight_eq, movingSupportedSampledWeight_eq]
  unfold movingCompensatedAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [movingSupportedSampleTerm_initial_halves,
    initialMovingTreeWeight_sample value b d r cb cd sl sr fallback n s t small slot a hsmall hlen]
  ring

theorem movingFrequencyCoefficient_initial_halves {P : Type} [Fintype P]
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n a : ℕ) (s : ℤ) (small : TreeLeafTuple (List P) n)
    (slot : TreeLeafIndex n × Fin (b + b) → P)
    (hsmall : MovingLeafLengthEq n small a) (hlen : a + 4 * n = r + r)
    (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (fun x s => (initialMovingRealWeight value b d r cb cd sl sr
        (initialRegularFromList b r fallback x.data.regularSlots) : ℂ) * F x s)
      φ G n s small (bulkSlotLeaves n (b + b) slot) XL XR =
    (initialHalfBulkProduct value b d cb cd sl sr n slot : ℂ) *
      movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s small
        (bulkSlotLeaves n (b + b) slot) XL XR := by
  unfold movingFrequencyCoefficient
  simp only [movingSupportedSampledWeight_initial_halves value b d r cb cd sl sr fallback
    outside μ childBound pivotBound F _ n a _ small slot hsmall hlen XL XR, Finset.mul_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeWordInitialAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem prime_word_fixed_bin_amplitude {B : Type*}
    (k nc : ℕ) (hk : 0 < k) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin k → Finset ℕ) (R : Fin nc → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ i, R i ⊆ P)
    (hQmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (hRmass : ∀ i, (∑ p ∈ R i, (p : ℝ)⁻¹) ≠ 0)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (t : ∀ p : ℕ, ZMod p) (E : Finset ℤ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (bin : (Fin k → P) → B) (b : B) (c ρ γ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hword : ∀ a ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((a : ZMod p) - t p)) bin b‖)
    (hcell : ∀ a ∈ E, ∀ i, γ ≤
      (∑ p : P, (primeSubsetPrior P (R i) p : ℂ) * χ p ((a : ZMod p) - t p)).re)
    (H U D : ℝ) (hU : 0 < U) (N : ℕ)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p ∈ P, H * U < p)
    (hupper : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, (∏ i, (x i : ℝ)) ≤ X * U)
    (hlower : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, X * Real.exp D ≤ ∏ i, (x i : ℝ))
    (hcut : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, H * (∏ i, (x i : ℕ)) ≤ N * X) :
    ((E.card : ℝ) * (c * ρ ^ 2 * γ ^ (2 * nc)) -
      Real.sqrt X * (‖𝓕 ψ 0‖ *
        (∏ i, (∑ p ∈ Fin.append (Fin.append Q R) (Fin.append Q R) i, (p : ℝ)⁻¹)⁻¹) *
        (((k + nc) + (k + nc) : ℕ) : ℝ) ^ ((k + nc) + (k + nc)) *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2))) / Real.sqrt X ≤
      ‖wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
        (fun j => primeSubsetPrior P (R j)) χ t ψ X N bin b‖ := by
  let : Nonempty (Fin ((k + nc) + (k + nc))) := ⟨⟨0, by omega⟩⟩
  have hs := prime_word_fixed_bin_statistic k nc P Q R hQ hR hQmass hRmass χ t E ψ X hX
    bin b c ρ γ hρ hγ hψ hreal hcE hword hcell
  have hr := word_character_repeat_removal P hP Q R χ hχ t ψ X H U D hX hU hsupp hsmall
    bin b hupper hlower
  have hp := wordGraphAmplitude_eq P hP (fun i => primeSubsetPrior P (Q i))
    (fun i => primeSubsetPrior P (R i)) χ hχ t ψ X H hX N hsupp bin b hcut
  exact initial_amplitude_lower _ _ _ X _ _ hX hs hr hp

theorem prime_word_fixed_bin_amplitude_norm {B : Type*}
    (k nc : ℕ) (hk : 0 < k) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin k → Finset ℕ) (R : Fin nc → Finset ℕ)
    (hQ : ∀ i, Q i ⊆ P) (hR : ∀ i, R i ⊆ P)
    (hQmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (hRmass : ∀ i, (∑ p ∈ R i, (p : ℝ)⁻¹) ≠ 0)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (t : ∀ p : ℕ, ZMod p) (E : Finset ℤ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (bin : (Fin k → P) → B) (b : B) (c ρ γ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hreal : ∀ x, (ψ x).im = 0)
    (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re)
    (hword : ∀ a ∈ E, ρ ≤ ‖binnedWordAverage (fun i => primeSubsetPrior P (Q i))
      (fun _ p => χ p ((a : ZMod p) - t p)) bin b‖)
    (hcell : ∀ a ∈ E, ∀ i, γ ≤
      ‖∑ p : P, (primeSubsetPrior P (R i) p : ℂ) * χ p ((a : ZMod p) - t p)‖)
    (H U D : ℝ) (hU : 0 < U) (N : ℕ)
    (hsupp : ∀ x : ℝ, H < |x| → 𝓕 ψ x = 0)
    (hsmall : ∀ p ∈ P, H * U < p)
    (hupper : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, (∏ i, (x i : ℝ)) ≤ X * U)
    (hlower : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, X * Real.exp D ≤ ∏ i, (x i : ℝ))
    (hcut : ∀ x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b, H * (∏ i, (x i : ℕ)) ≤ N * X) :
    ((E.card : ℝ) * (c * ρ ^ 2 * γ ^ (2 * nc)) -
      Real.sqrt X * (‖𝓕 ψ 0‖ *
        (∏ i, (∑ p ∈ Fin.append (Fin.append Q R) (Fin.append Q R) i, (p : ℝ)⁻¹)⁻¹) *
        (((k + nc) + (k + nc) : ℕ) : ℝ) ^ ((k + nc) + (k + nc)) *
        Real.exp ((∑ p : P, (p : ℝ)⁻¹) - D / 2))) / Real.sqrt X ≤
      ‖wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
        (fun j => primeSubsetPrior P (R j)) χ t ψ X N bin b‖ := by
  let : Nonempty (Fin ((k + nc) + (k + nc))) := ⟨⟨0, by omega⟩⟩
  have hs := prime_word_fixed_bin_statistic_norm k nc P Q R hQ hR hQmass hRmass χ t E ψ X hX
    bin b c ρ γ hρ hγ hψ hreal hcE hword hcell
  have hr := word_character_repeat_removal P hP Q R χ hχ t ψ X H U D hX hU hsupp hsmall
    bin b hupper hlower
  have hp := wordGraphAmplitude_eq P hP (fun i => primeSubsetPrior P (Q i))
    (fun i => primeSubsetPrior P (R i)) χ hχ t ψ X H hX N hsupp bin b hcut
  exact initial_amplitude_lower _ _ _ X _ _ hX hs hr hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedNaturalFinalContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform


theorem selected_natural_final_contradiction {I : Type u} [Fintype I]
    (role : I → CopyScheduleRole) (n Aw Kr : ℕ) (s C S H z α β γ c : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα : 0 < α) (hαβ : α < β) (hγβ : γ < β) (hc : 0 < c)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (B₁ Cfinal : ℝ) (hB₁ : 0 ≤ B₁)
    (hentropy : Cfinal + (d + 1) + 2 * B₁ + 1 ≤ (n : ℝ) * Real.log 2 - 1)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∃ M₀ : ℝ, ∀ᶠ L : ℝ in atTop,
    ∀ (size : I → ℕ) (Smax : ℕ) (_hSmax : 1 ≤ Smax) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hM₀ : M₀ ≤ M) (_hm : 0 ≤ M) (_hmL : M ≤ z * L) (_hSm : (Smax : ℝ) ≤ s * (1 + M)),
    let cutoff := naturalTransferCutoff (d * M) M
    ∀       (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (pivot : ℕ → (Σ i, Fin (size i)))
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (_hrange : ∀ j ≤ n + 1, ∀ r ∈ ranges j, r.atoms.length ≤ Aw)
      (_hcount : ∀ j ≤ n + 1, (ranges j).length ≤ Kr)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hX : 0 < X) (_hXlo : 1 < X * lo)
      (_hu : ∀ j < n + 1, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let FP := WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀ (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a))) (_hbulk : ∀ i, ρ (bulk i) = .word)
      (anchor : Fin (n + 1) → (Σ a, Fin (size a)))
      (_ha : ∀ j, ρ (anchor j) = .anchor j) (_hp : ∀ j < n + 1, ρ (pivot j) = .pivot j)
      (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
      (Q : (Σ i, Fin (size i)) → Finset ℕ) (_hQP : ∀ i, Q i ⊆ P)
      (_hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
      (A E Bq : ℕ) (_hA : 0 < A) (lower V R : ℝ)
      (_hlower : 0 < lower) (_hV : 0 < V) (_hR : 3 ≤ R)
      (_hsquare : ∀ j q, q ∈ Q (anchor j) → χ (anchor j) q ^ 2 ≠ 1)
      (_hanchor : ∀ j q, q ∈ Q (anchor j) → lower ≤ (q : ℝ) ∧ q ≤ Bq)
      (_hword : ∀ i p, p ∈ Q (bulk i) → 2 * A ≤ p ∧ p ≤ E)
      (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
      (_hVfreq : (cutoff (n + 1) : ℝ) ≤ Real.exp (C * M))
      (_hs₀ : SchwartzMap.seminorm ℝ 0 0 FP.profile ≤ S)
      (_hs₁ : SchwartzMap.seminorm ℝ 0 1 FP.profile ≤ S)
      (_hwidth : ∀ i, FP.upper i - FP.lower i ≤ Real.exp (C * (1 + M)))
      (_hE : ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hQinv : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)))
      (_hshort : Real.exp (c * Real.exp (α * L)) ≤ lower)
      (_hlong : Real.exp (Real.exp (β * L)) ≤ (A : ℝ))
      (_hBqscale : (Bq : ℝ) ≤ Real.exp (Real.exp (γ * L)))
      (_hmin : ∀ p ∈ P, Real.exp (c * Real.exp (α * L)) ≤ (p : ℝ))
      (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M)))
      (_hlarge : ∀ p ∈ P, cutoff (n + 1) < p)
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hlo₀ : Real.exp (d * M - C₀) ≤ lo)
      (h J : ℕ)
      (_hmod : cutoff (n + 1) ^ ((2 ^ (n + 2) - 1) * (n + 3)) ≤ 2 ^ h)
      (_hcellrange : ∀ p ∈ Q i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J))
      (a C₁ : ℝ) (_ha₀ : 0 < a) (_hL : 1 ≤ L)
      (_hcellmass : a ≤ ∑ p ∈ Q i, (p : ℝ)⁻¹) (_hJ : (J : ℝ) ≤ Real.exp (C₁ * L))
      (center : ∀ p : ℕ, ZMod p),
    ∀ (_hMm : M = (m : ℝ)) (_hLm : L ≤ (m : ℝ)) (_hC₁ : 0 ≤ C₁)
    (_hcost : C₁ + max (Real.log (3 / a)) 0 + ε ≤ Cfinal)
    (_hlower : Real.exp (-B₁ * (2 ^ (n + 1) : ℝ) * m) ≤ ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hprime Q
        childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
        (scheduledFrequencyHistory cutoff (n + 1)) center‖), False := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (eventual_selected_final_natural_energy_comparison n ψ C₀ K d ε hd hε hψ)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventual_rounded_frequency_card (n + 1) d hd)
  refine ⟨max M₀ R₀, ?_⟩
  filter_upwards [eventual_selected_final_pair_decay role n Aw Kr s C S H z α β γ c
    hs hC hS hH hz hα hαβ hγβ hc,
    eventual_scheduled_final_contradiction n B₁ (d + 1) Cfinal 1 z α (c / 32)
      hB₁ (by linarith) (by norm_num) hz hα (by positivity) hentropy] with L hdec hcontra
  intro size Smax hSmax hsize M hMlarge hm hmL hSm cutoff χ κ hκ pivot childBound pivotBound ranges
    hrange hcount X lo hi hlo hhi hX hXlo hu ρ FP m bulk hbulk anchor ha hp P hP hprime
    Q hQP hQmass A E Bq hA lower V R hlower hV hR hsquare hanchor hword hlowerP hupperP
    hVfreq hs₀ hs₁ hwidth hE hQinv hshort hlong hBqscale hmin hratio
    hlarge i hiword hlo₀ h J hmod hcellrange a C₁ ha₀ hL hcellmass hJ center hMm hLm hC₁ hcost hamp
  have hcutoff : Monotone cutoff := naturalTransferCutoff_monotone _ _ (mul_nonneg hd hm)
  have hfreq : (cutoff (n + 1) : ℝ) ≤ Real.exp (C * (1 + M)) := by
    apply hVfreq.trans
    apply Real.exp_le_exp.mpr
    nlinarith only [hC]
  have hpairs := hdec size Smax hSmax hsize M hm hmL hSm χ κ hκ pivot childBound pivotBound
    ranges hrange hcount ψ hreal X lo hi hlo hhi hX hXlo hu m bulk hbulk anchor ha hp P hP hprime
    Q hQP hQmass A E Bq hA lower V R hlower hV hR hsquare hanchor hword hlowerP hupperP
    cutoff hcutoff hfreq hs₀ hs₁ hwidth hE hQinv hshort hlong hBqscale hmin hratio
  have hupper := hM₀ M ((le_max_left _ _).trans hMlarge) role size χ κ hκ pivot childBound pivotBound ranges i hiword hu m bulk hbulk
    X lo hi P (fun p hp => ⟨hprime p hp, hlarge p hp⟩) Q
    hX hXlo hlo₀ hQP (fun i => ne_of_gt (hQmass i)) h J hmod hcellrange a C₁ L ha₀ hL
    hcellmass hJ center _ (Real.exp_nonneg _)
    (fun e f hef d d' hd => hpairs e f hef d d' hd hlarge center)

  have hcard₀ := hR₀ M ((le_max_right _ _).trans hMlarge) (n + 1) le_rfl
  have hcard : ((transferFrequencyRange (cutoff (n + 1))).card : ℝ) ≤
      Real.exp ((d + 1) * (2 ^ (n + 1) : ℝ) * m) := by
    apply hcard₀.trans
    apply Real.exp_le_exp.mpr
    have hp : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    rw [hMm]
    have hmul := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) m)
    nlinarith only [hmul]
  have he : (C₁ + max (Real.log (3 / a)) 0) * (2 ^ (n + 1) : ℕ) * L + ε * M ≤
      Cfinal * (2 ^ (n + 1) : ℝ) * m := by
    rw [hMm]
    have hh := selected_prime_energy_exponent_le n m L
      (C₁ + max (Real.log (3 / a)) 0) ε
      (add_nonneg hC₁ (le_max_right _ _)) hε.le hLm
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)))
      (Nat.cast_nonneg m))
  have hcompare := hupper.trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he)
      (Nat.cast_nonneg _)) le_rfl) (Nat.cast_nonneg _))
  have hlog : Real.log 2 < (1 : ℝ) := by
    exact (Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)).trans_le (by norm_num)
  have hmone : 1 ≤ (m : ℝ) := (le_trans (show (1 : ℝ) ≤ L from hL) hLm)
  have hmargin : Real.log 2 < 1 * (2 ^ (n + 1) : ℝ) * m := by
    have hp : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) m)
    nlinarith only [hlog, hmone, hmul]
  apply hcontra m cutoff _ hcutoff ?_ hcard hmargin hamp hcompare
  simpa only [hMm] using hmL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedBinEndpointRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_fixed_bin_endpoint_rate (nc : ℕ) (c γ A B : ℝ)
    (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ u ρ : ℝ,
      Real.exp (-A * m) ≤ u → Real.exp (-B * m) ≤ ρ →
      Real.exp (-(A + 2 * B + 1) * m) ≤ u * (c * ρ ^ 2 * γ ^ (2 * nc)) := by
  have hfixed : 0 < c * γ ^ (2 * nc) := by positivity
  have hsmall := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hfixed)
  filter_upwards [hsmall] with m hm u ρ hu hρ
  change Real.exp (-(m : ℝ)) ≤ c * γ ^ (2 * nc) at hm
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le.trans hρ
  have hu0 : 0 ≤ u := (Real.exp_pos _).le.trans hu
  calc
    _ = Real.exp (-A * m) * (Real.exp (-B * m)) ^ 2 * Real.exp (-(m : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ u * ρ ^ 2 * (c * γ ^ (2 * nc)) := by
      exact mul_le_mul (mul_le_mul hu (pow_le_pow_left₀ (Real.exp_pos _).le hρ 2)
        (sq_nonneg _) hu0) hm (Real.exp_nonneg _) (mul_nonneg hu0 (sq_nonneg _))
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantModulusCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem giant_interval_gt_modulus (L : ℝ) (hL : 0 < L) (M : ℕ) (hM : 0 < M)
    (hlog : Real.log (M : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L))
    (u v : ℝ) (hu : Real.exp ((49 / 1000 : ℝ) * L) ≤ u)
    (p : ℕ) (hp : p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊) : M < p := by
  have hgap : Real.exp ((12 / 1000 : ℝ) * L) < Real.exp ((49 / 1000 : ℝ) * L) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hlogp : Real.log (M : ℝ) < Real.log (p : ℝ) :=
    (hlog.trans_lt hgap).trans_le (hu.trans (log_mem_of_mem_exp_interval hp).1.le)
  have hp0 : (0 : ℝ) < p := (Real.exp_pos u).trans (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp).1)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have he := Real.exp_lt_exp.mpr hlogp
  rw [Real.exp_log hM0, Real.exp_log hp0] at he
  exact_mod_cast he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialPrimePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem initial_prime_prior_bound {J : Type*} [Fintype J]
    (P : Finset ℕ) (S D : J → Finset ℕ) (hSP : ∀ j, S j ⊆ P)
    (hnew : ∀ j, 0 < ∑ q ∈ S j \ D j, (q : ℝ)⁻¹)
    (F : (J → P) → ℂ) (B : ℝ) (hF : ∀ x, ‖F x‖ ≤ B) :
    let Z := fun j => (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹
    ‖∑ x, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) * F x‖ ≤
      ‖∑ x, ((∏ j, primeSubsetPrior P (S j \ D j) (x j) : ℝ) : ℂ) * F x‖ +
        B * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹)) - 1) := by
  intro Z
  let oldMass := fun j => ∑ q ∈ S j, (q : ℝ)⁻¹
  let newMass := fun j => ∑ q ∈ S j \ D j, (q : ℝ)⁻¹
  let ρ := fun j => newMass j / oldMass j
  let restored := fun j (q : P) => if (q : ℕ) ∈ S j then Z j * (q : ℝ)⁻¹ else 0
  have hmass (j) : newMass j ≤ oldMass j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; positivity)
  have hold (j) : 0 < oldMass j := (hnew j).trans_le (hmass j)
  have hρ0 (j) : 0 ≤ ρ j := div_nonneg (hnew j).le (hold j).le
  have hρ1 (j) : ρ j ≤ 1 := (div_le_one (hold j)).mpr (hmass j)
  have hprior (j) (q : P) : primeSubsetPrior P (S j) q = ρ j * restored j q := by
    by_cases hq : (q : ℕ) ∈ S j
    · simp only [primeSubsetPrior, hq, ite_true, restored]
      dsimp only [ρ, oldMass, newMass, Z]
      field_simp [(hnew j).ne', (hold j).ne']
    · simp only [primeSubsetPrior, hq, ite_false, restored, mul_zero]
  have heq :
      (∑ x : J → P, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) * F x) =
      ((∏ j, ρ j : ℝ) : ℂ) * ∑ x : J → P, ((∏ j, restored j (x j) : ℝ) : ℂ) * F x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [hprior]
    rw [Finset.prod_mul_distrib, Complex.ofReal_mul, mul_assoc]
  have hρprod : (∏ j, ρ j) ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun j (_ : j ∈ (Finset.univ : Finset J)) => hρ0 j) (fun j _ => hρ1 j)
  have hscale : ‖∑ x : J → P, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) * F x‖ ≤
      ‖∑ x : J → P, ((∏ j, restored j (x j) : ℝ) : ℂ) * F x‖ := by
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun j _ => hρ0 j)]
    exact mul_le_of_le_one_left (norm_nonneg _) hρprod
  have hd := original_prime_restoration_difference P S D hSP (fun j => (hnew j).ne') F B hF
  dsimp only at hd
  have ht := norm_le_norm_add_norm_sub
    (∑ x : J → P, ((∏ j, primeSubsetPrior P (S j \ D j) (x j) : ℝ) : ℂ) * F x)
    (∑ x : J → P, ((∏ j, restored j (x j) : ℝ) : ℂ) * F x)
  exact hscale.trans (ht.trans (add_le_add le_rfl hd))


theorem initial_prime_prior_deleted_cost {J : Type*} [Fintype J]
    (P : Finset ℕ) (S D : J → Finset ℕ) (hSP : ∀ j, S j ⊆ P)
    (hnew : ∀ j, 0 < ∑ q ∈ S j \ D j, (q : ℝ)⁻¹)
    (F : (J → P) → ℂ) (B H T K : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B)
    (hZ : ∀ j, (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp H)
    (hD : ∀ j, ((D j).card : ℝ) ≤ K)
    (hlow : ∀ j q, q ∈ S j → Real.exp T ≤ (q : ℝ))
    (hsmall : (Fintype.card J : ℝ) * K * Real.exp (H - T) ≤ 1) :
    ‖∑ x, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) * F x‖ ≤
      ‖∑ x, ((∏ j, primeSubsetPrior P (S j \ D j) (x j) : ℝ) : ℂ) * F x‖ +
        B * (2 * (Fintype.card J : ℝ) * K * Real.exp (H - T)) := by
  apply (initial_prime_prior_bound P S D hSP hnew F B hF).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  exact bulk_deleted_product_cost S D _ H T K
    (fun j => inv_nonneg.mpr (hnew j).le) hZ hD hlow hsmall


theorem initial_prime_prior_three_errors {J : Type*} [Fintype J]
    (P : Finset ℕ) (S D : J → Finset ℕ) (hSP : ∀ j, S j ⊆ P)
    (hnew : ∀ j, 0 < ∑ q ∈ S j \ D j, (q : ℝ)⁻¹)
    (F : (J → P) → ℂ) (B main error tail : ℝ) (hF : ∀ x, ‖F x‖ ≤ B)
    (hmean : ‖∑ x, ((∏ j, primeSubsetPrior P (S j \ D j) (x j) : ℝ) : ℂ) * F x‖ ≤
      main + error + tail)
    (herror : B * ((∏ j, (1 + (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹ *
      ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹)) - 1) ≤ tail) :
    ‖∑ x, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) * F x‖ ≤
      main + error + 2 * tail := by
  apply (initial_prime_prior_bound P S D hSP hnew F B hF).trans
  exact (add_le_add hmean herror).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/NestedPrimePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem nested_prime_prior_bound {J : Type*} [Fintype J]
    (P : Finset ℕ) (S initial D : J → Finset ℕ) (hSP : ∀ j, S j ⊆ P)
    (hsub : ∀ j, initial j ⊆ S j) (hretain : ∀ j, S j \ D j ⊆ initial j)
    (hnew : ∀ j, 0 < ∑ q ∈ S j \ D j, (q : ℝ)⁻¹)
    (F : (J → P) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖∑ x, ((∏ j, primeSubsetPrior P (initial j) (x j) : ℝ) : ℂ) * F x‖ ≤
      ‖∑ x, ((∏ j, primeSubsetPrior P (S j \ D j) (x j) : ℝ) : ℂ) * F x‖ +
        B * ((∏ j, (1 + (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹ *
          ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹)) - 1) := by
  have heq (j) : initial j \ D j = S j \ D j := by
    ext q
    constructor
    · intro hq
      exact Finset.mem_sdiff.mpr ⟨hsub j (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩
    · intro hq
      exact Finset.mem_sdiff.mpr ⟨hretain j hq, (Finset.mem_sdiff.mp hq).2⟩
  have hb := initial_prime_prior_bound P initial D (fun j => (hsub j).trans (hSP j))
    (fun j => by simpa only [heq] using hnew j) F B hF
  dsimp only at hb
  simp_rw [heq] at hb
  apply hb.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  apply sub_le_sub_right
  apply Finset.prod_le_prod₀
  · intro j _
    have hmass : 0 ≤ ∑ q ∈ initial j ∩ D j, (q : ℝ)⁻¹ :=
      Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg q)
    positivity
  · intro j _
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hnew j).le)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Finset.mem_inter.mpr ⟨hsub j (Finset.mem_inter.mp hq).1, (Finset.mem_inter.mp hq).2⟩
    · intros
      positivity


theorem nested_prime_prior_three_errors {J : Type*} [Fintype J]
    (P : Finset ℕ) (S initial D : J → Finset ℕ) (hSP : ∀ j, S j ⊆ P)
    (hsub : ∀ j, initial j ⊆ S j) (hretain : ∀ j, S j \ D j ⊆ initial j)
    (hnew : ∀ j, 0 < ∑ q ∈ S j \ D j, (q : ℝ)⁻¹)
    (F : (J → P) → ℂ) (B main error tail : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B)
    (hmean : ‖∑ x, ((∏ j, primeSubsetPrior P (S j \ D j) (x j) : ℝ) : ℂ) * F x‖ ≤
      main + error + tail)
    (herror : B * ((∏ j, (1 + (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹ *
      ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹)) - 1) ≤ tail) :
    ‖∑ x, ((∏ j, primeSubsetPrior P (initial j) (x j) : ℝ) : ℂ) * F x‖ ≤
      main + error + 2 * tail := by
  apply (nested_prime_prior_bound P S initial D hSP hsub hretain hnew F B hB hF).trans
  exact (add_le_add hmean herror).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmallPrimeSubset.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def amplificationPrimeCount (T : ℝ) (z : ℕ) : ℕ :=
  ⌊T / (50 * Real.log (2 * (z : ℝ)))⌋₊

theorem primeSet_prod_le_exp (Q : Finset ℕ) (z : ℕ) (T : ℝ)
    (hz : 0 < z) (hQ : ∀ p ∈ Q, p ≤ 2 * z)
    (hlog : (Q.card : ℝ) * Real.log (2 * (z : ℝ)) ≤ T) :
    (Q.toList.prod : ℝ) ≤ Real.exp T := by
  have hp := Finset.prod_le_pow_card Q (fun p : ℕ => p) (2 * z) hQ
  have hpR : (Q.toList.prod : ℝ) ≤ (2 * (z : ℝ)) ^ Q.card := by
    have hh : Q.toList.prod = ∏ p ∈ Q, p := by simp
    rw [hh]
    exact_mod_cast hp
  apply hpR.trans
  have hzR : 0 < 2 * (z : ℝ) := by positivity
  rw [← Real.exp_log hzR, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hlog

theorem two_le_primeSet_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hne : Q.Nonempty) :
    2 ≤ Q.toList.prod := by
  have hp := Finset.pow_card_le_prod Q (fun p : ℕ => p) 2 (fun p hp => (hQ p hp).two_le)
  have he : Q.toList.prod = ∏ p ∈ Q, p := by simp
  rw [he]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hne.card_pos).trans hp

theorem exists_amplification_prime_subset (P : Finset ℕ) (z : ℕ) (T : ℝ)
    (hz : 2 ≤ z) (hT : 0 ≤ T) (hP : ∀ p ∈ P, p.Prime)
    (hrange : ∀ p ∈ P, p < 2 * z)
    (hcount : amplificationPrimeCount T z ≤ P.card)
    (hK : 1 ≤ amplificationPrimeCount T z) :
    ∃ Q ⊆ P, Q.card = amplificationPrimeCount T z ∧
      (∀ p ∈ Q, p.Prime) ∧ 2 ≤ Q.toList.prod ∧
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) := by
  obtain ⟨Q, hQP, hcard⟩ := Finset.exists_subset_card_eq hcount
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => hP p (hQP hp)
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨Q, hQP, hcard, hQ, two_le_primeSet_prod Q hQ hne, ?_⟩
  apply primeSet_prod_le_exp Q z (T / 50) (by omega)
    (fun p hp => (hrange p (hQP hp)).le)
  have hlog : 0 < Real.log (2 * (z : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * z))
  have hfloor : (amplificationPrimeCount T z : ℝ) ≤ T / (50 * Real.log (2 * (z : ℝ))) :=
    Nat.floor_le (div_nonneg hT (by positivity))
  rw [hcard]
  have hh := (le_div_iff₀ (show 0 < 50 * Real.log (2 * (z : ℝ)) by positivity)).mp hfloor
  linarith

theorem separated_prime_products_coprime (Q P : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hP : ∀ p ∈ P, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ P, p < q) (k M : ℕ) (hM : M ∈ primeSubsetProducts P k) :
    Q.toList.prod.Coprime M := by
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hM
  have hRP := (Finset.mem_powersetCard.mp hR).1
  have he : Q.toList.prod = ∏ p ∈ Q, p := by simp
  rw [he]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes (hQ p hp) (hP q (hRP hq))).mpr (ne_of_lt (hsep p hp q (hRP hq)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteBiasPopulation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem finite_bias_population {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ≤ 1)
    (hsum : (S.card : ℝ) * c ≤ ∑ i ∈ S, f i) :
    (S.card : ℝ) * c / 2 ≤ ((S.filter fun i => c / 2 ≤ f i).card : ℝ) := by
  have hpoint (i : ι) (hi : i ∈ S) : f i ≤ c / 2 + if c / 2 ≤ f i then 1 else 0 := by
    split_ifs with h
    · linarith [hf i hi]
    · linarith
  have hh := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_filter, mul_one] at hh
  linarith

noncomputable def orientedPrimeMean (P : Finset ℕ) (ε : ℕ → ℝ) (t : ℕ → ℤ) (x : ℤ) : ℝ :=
  (∑ p ∈ P, orientedQuadraticValue ε t x p) / P.card

theorem orientedPrimeMean_le_one (P : Finset ℕ) (ε : ℕ → ℝ) (t : ℕ → ℤ)
    (x : ℤ) (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1) : orientedPrimeMean P ε t x ≤ 1 := by
  by_cases hP : P.Nonempty
  · have hcard : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
    apply (div_le_one hcard).mpr
    have hh : (∑ p ∈ P, orientedQuadraticValue ε t x p) ≤ ∑ _p ∈ P, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rcases orientedQuadraticValue_ternary ε t x p (hε p hp) with h | h | h <;> rw [h] <;> norm_num
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hh
  · simp only [orientedPrimeMean, Finset.not_nonempty_iff_eq_empty.mp hP,
      Finset.sum_empty, Finset.card_empty, Nat.cast_zero, div_zero, zero_le_one]

theorem orientedPrimeMean_sum_lower (P : Finset ℕ) (S : Finset ℤ)
    (ε : ℕ → ℝ) (t : ℕ → ℤ) (c : ℝ) (hP : 0 < P.card)
    (hmean : ∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ x ∈ S, orientedQuadraticValue ε t x p) :
    (S.card : ℝ) * c ≤ ∑ x ∈ S, orientedPrimeMean P ε t x := by
  have hcard : (0 : ℝ) < P.card := by exact_mod_cast hP
  have hh := Finset.sum_le_sum hmean
  simp only [Finset.sum_const, nsmul_eq_mul] at hh
  simp only [orientedPrimeMean, ← Finset.sum_div]
  apply (le_div_iff₀ hcard).mpr
  rw [Finset.sum_comm]
  nlinarith only [hh]

theorem commonCenter_biased_population (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℤ) (ε : ℕ → ℝ) (t : ℕ → ℤ) (m : ℕ) (h : ℤ) (c : ℝ)
    (hc : 0 ≤ c) (hm : 0 < m) (hcard : 0 < P.card)
    (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1) (hmp : ∀ p ∈ P, m < p)
    (ht : ∀ (p : ℕ) (hp : p ∈ P), let _ : Fact p.Prime := ⟨hP p hp⟩
      (t p : ZMod p) = (h : ZMod p) / (m : ZMod p))
    (hmean : ∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ x ∈ S, orientedQuadraticValue ε t x p) :
    ∃ U ⊆ S, (S.card : ℝ) * c / 2 ≤ (U.card : ℝ) ∧
      ∀ x ∈ U, c / 2 ≤ ‖quadraticPrimeMean P (commonCenterOrientation ε m) ((m : ℤ) * x - h)‖ := by
  let U := S.filter fun x => c / 2 ≤ orientedPrimeMean P ε t x
  refine ⟨U, Finset.filter_subset _ _, ?_, ?_⟩
  · exact finite_bias_population S _ c hc
      (fun x _ => orientedPrimeMean_le_one P ε t x hε)
      (orientedPrimeMean_sum_lower P S ε t c hcard hmean)
  · intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    rw [quadraticPrimeMean_commonCenter P hP ε t m h x hm hmp ht, Complex.norm_real]
    exact hh.trans (le_abs_self _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeBlockLogBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem primeBlock_log_bounds (P : Finset ℕ) (z : ℕ) (T : ℝ)
    (hz : 2 ≤ z) (hne : P.Nonempty) (hP : P ⊆ logPrimeBand T)
    (hrange : ∀ p ∈ P, z ≤ p ∧ p < 2 * z) :
    T - Real.log 2 < Real.log (z : ℝ) ∧ Real.log (z : ℝ) ≤ 2 * T := by
  obtain ⟨p, hp⟩ := hne
  have hb := logPrimeBand_mem (hP hp)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hb.1.pos
  have hlow := Real.log_le_log hz0 (show (z : ℝ) ≤ p by exact_mod_cast (hrange p hp).1)
  have hhigh := Real.log_lt_log hp0 (show (p : ℝ) < 2 * z by exact_mod_cast (hrange p hp).2)
  rw [Real.log_mul (by norm_num) hz0.ne'] at hhigh
  constructor <;> linarith [hb.2.1, hb.2.2]

theorem small_primeBlock_log_bounds (T V : ℝ) (z : ℕ) (hT : 0 < T)
    (hVlo : T / 2 ≤ V) (hVhi : V ≤ 2 * T)
    (hU : Real.log 2 ≤ T ^ (1 / 10000000 : ℝ))
    (hz : 0 < z)
    (hlo : T ^ (1 / 10000000 : ℝ) - Real.log 2 < Real.log (z : ℝ))
    (hhi : Real.log (z : ℝ) ≤ 2 * T ^ (1 / 10000000 : ℝ)) :
    V ^ (1 / 10000000 : ℝ) / 2 ≤ Real.log (2 * (z : ℝ)) ∧
      Real.log (2 * (z : ℝ)) ≤ 8 * V ^ (1 / 10000000 : ℝ) := by
  have hV : 0 < V := by linarith
  have hγ : (0 : ℝ) ≤ 1 / 10000000 := by norm_num
  have h2 : (2 : ℝ) ^ (1 / 10000000 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show (1 / 10000000 : ℝ) ≤ 1 by norm_num)
  have hv : V ^ (1 / 10000000 : ℝ) ≤ 2 * T ^ (1 / 10000000 : ℝ) := by
    calc
      _ ≤ (2 * T) ^ (1 / 10000000 : ℝ) := Real.rpow_le_rpow hV.le hVhi hγ
      _ = (2 : ℝ) ^ (1 / 10000000 : ℝ) * T ^ (1 / 10000000 : ℝ) := Real.mul_rpow (by norm_num) hT.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hT.le _)
  have ht : T ^ (1 / 10000000 : ℝ) ≤ 2 * V ^ (1 / 10000000 : ℝ) := by
    calc
      _ ≤ (2 * V) ^ (1 / 10000000 : ℝ) := Real.rpow_le_rpow hT.le (by linarith) hγ
      _ = (2 : ℝ) ^ (1 / 10000000 : ℝ) * V ^ (1 / 10000000 : ℝ) := Real.mul_rpow (by norm_num) hV.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hV.le _)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  rw [Real.log_mul (by norm_num) hz0.ne']
  constructor <;> nlinarith [Real.rpow_nonneg hV.le (1 / 10000000 : ℝ)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RegularMultiplierNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem guardedRegularMultiplier_le_prime_product {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (active : I → Bool) (s : ℤ)
    (other : ∀ i, ZMod (p i)) (g : ∀ i, ZMod (p i) → ℂ)
    (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) = p i) (a b : ℕ) :
    0 ≤ guardedRegularMultiplier p active s other g a b ∧
      guardedRegularMultiplier p active s other g a b ≤ ∏ i, (p i : ℝ) := by
  have hlocal (i) (x : ZMod (p i)) : ‖g i x‖ ^ 2 ≤ (p i : ℝ) := by
    rw [← henergy i]
    exact Finset.single_le_sum (fun y _ => sq_nonneg ‖g i y‖) (Finset.mem_univ x)
  unfold guardedRegularMultiplier naturalRegularMultiplier
  split_ifs
  · constructor
    · exact Finset.prod_nonneg fun i _ => by split <;> positivity
    · apply Finset.prod_le_prod₀
      · intro i _
        split <;> positivity
      · intro i _
        cases active i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact_mod_cast (Fact.out : (p i).Prime).one_le
        · exact hlocal i _
  · exact ⟨le_rfl, Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)⟩

theorem movingReducedPair_with_regular_norm {σ I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (reg : J → ℕ) [∀ j, Fact (reg j).Prime]
    (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i z, ‖g i z‖ ≤ p i)
    (Dq : Bool → ∀ i, (ZMod (p i))ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (hweight : ∀ b, ‖movingDataWeight (F b) (E b) (T b)‖ ≤ 1)
    (active : J → Bool) (s : ℤ) (other : ∀ j, ZMod (reg j))
    (greg : ∀ j, ZMod (reg j) → ℂ)
    (henergy : ∀ j, (∑ x : ZMod (reg j), ‖greg j x‖ ^ 2) = reg j) (a b : ℕ) :
    ‖movingReducedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes a b *
      (guardedRegularMultiplier reg active s other greg a b : ℂ)‖ ≤
        (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 * ∏ j, (reg j : ℝ) := by
  have hc := movingReducedPairResidueCoefficient_norm p value outside F E g Dq Finset.univ
    (fun i => (p i : ℝ)) (fun i _ => Nat.cast_nonneg _) (fun i _ => hg i) T nodes a b
  have hr := guardedRegularMultiplier_le_prime_product reg active s other greg henergy a b
  have hprod : 0 ≤ ∏ i, (p i : ℝ) ^ (2 ^ n) := by positivity
  have hcs : ‖movingReducedPairResidueCoefficient p value outside F E g Dq Finset.univ T nodes a b‖ ≤
      (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 := by
    apply hc.trans
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hweight false) hprod)
      (mul_le_mul_of_nonneg_right (hweight true) hprod) (by positivity) (by positivity)
    simpa only [one_mul, pow_two] using hh
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact mul_le_mul hcs hr.2 hr.1 (sq_nonneg _)

end Ostmann

end OAI

end
