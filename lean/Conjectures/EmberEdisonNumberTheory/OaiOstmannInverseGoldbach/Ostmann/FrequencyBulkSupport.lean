import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverageNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenFrequencyAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem extend_eq_of_eq_off_range {σ J A : Type*} (e : J ↪ σ) (f : J → A)
    (v w : σ → A) (h : ∀ i ∉ Set.range e, v i = w i) :
    Function.extend e f v = Function.extend e f w := by
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [e.injective.extend_apply, e.injective.extend_apply]
  · rw [Function.extend_apply' _ v i hi, Function.extend_apply' _ w i hi, h i hi]

noncomputable def movingFrequencyCorePageAverage {σ : Type*} (value : σ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R : ℤ)
    (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) : ℂ :=
  (Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ *
    ∑ z : ZMod r × (ZMod r)ˣ,
      movingFrequencyCore value F E T R z.1.val z.2.val.val *
        pageGiantWeight input Q r z.2.val.val y

theorem movingFrequencyPageAverage_core {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyPageAverage value outside F E T nodes R r input Q y =
      (if ∀ b, movingRegularOutsidePairwise value outside (T b) ∧
        (∀ f ∈ nodes b, f.guard.frequencyBounds) then (1 : ℂ) else 0) *
      movingFrequencyCorePageAverage value F E T R r input Q y := by
  simp only [movingFrequencyPageAverage, movingFrequencyPairFactor_core,
    movingFrequencyCorePageAverage, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem movingFrequencyCorePageAverage_bulk_residues {σ J : Type*}
    (base value : σ → ℕ) (e : J ↪ σ) (hv : ∀ i ∉ Set.range e, value i = base i)
    (r : ℕ) [NeZero r] (a : J → (ZMod r)ˣ)
    (ha : ∀ j, (value (e j) : ZMod r) = (a j : ZMod r))
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R : ℤ)
    (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hT : ∀ b j, (T b).CompensationAbsent (e j))
    (hR : ∀ b, (T b).frequencyProduct ∣ R) (hr : R ^ (n + 1) ∣ (r : ℤ))
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyCorePageAverage value F E T R r input Q y =
      movingFrequencyCorePageAverage (Function.extend e (fun j => (a j).val.val) base)
        F E T R r input Q y := by
  unfold movingFrequencyCorePageAverage
  apply congrArg ((Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro z _
  rw [movingFrequencyCore_bulk_residues value e r a ha F E T R hf hT hR hr,
    extend_eq_of_eq_off_range e _ value base hv]

theorem movingFrequencyCorePageAverage_norm_le {σ : Type*} (value : σ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R : ℤ)
    (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ)
    (y : ℝ) (hy : 0 ≤ y) :
    ‖movingFrequencyCorePageAverage value F E T R r input Q y‖ ≤
      2 * (‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) := by
  let B := 2 * (‖movingDataWeight (F false) (E false) (T false)‖ *
    ‖movingDataWeight (F true) (E true) (T true)‖)
  have hb (z : ZMod r × (ZMod r)ˣ) :
      ‖movingFrequencyCore value F E T R z.1.val z.2.val.val *
        pageGiantWeight input Q r z.2.val.val y‖ ≤ B := by
    unfold movingFrequencyCore
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left (pageGiantWeight_norm_le_two input Q r _ y hy)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)
    · simpa only [zero_mul, norm_zero] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hc : (Fintype.card (ZMod r × (ZMod r)ˣ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ZMod r × (ZMod r)ˣ) ≠ 0)
  rw [movingFrequencyCorePageAverage, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (ZMod r × (ZMod r)ˣ) : ℝ)⁻¹ * ∑ _z : ZMod r × (ZMod r)ˣ, B :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hb z))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenFrequencySupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingFrequencyPageAverage_nonbulk {σ : Type*}
    (value base : σ → ℕ) (bulk : σ → Bool) (outside : List ℕ)
    (hv : ∀ i, bulk i = false → value i = base i)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (hprime : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, (value i).Prime)
    (hnodup : ∀ b, ∀ L ∈ (T b).regularLists, (L.filter bulk).Nodup)
    (hinj : ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j)
    (hcross : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, ∀ j ∈ L,
      bulk i ≠ bulk j → value i ≠ value j)
    (hout : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, bulk i = true →
      ∀ p ∈ outside, (value i).Coprime p)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyPageAverage value outside F E T nodes R r input Q y =
      (if ∀ b, movingNonbulkOutsidePairwise base bulk outside (T b) ∧
        (∀ f ∈ nodes b, f.guard.frequencyBounds) then (1 : ℂ) else 0) *
      movingFrequencyCorePageAverage value F E T R r input Q y := by
  have hsupport : (∀ b, movingRegularOutsidePairwise value outside (T b) ∧
      (∀ f ∈ nodes b, f.guard.frequencyBounds)) ↔
      (∀ b, movingNonbulkOutsidePairwise base bulk outside (T b) ∧
        (∀ f ∈ nodes b, f.guard.frequencyBounds)) := by
    apply forall_congr'
    intro b
    exact and_congr (movingRegularOutsidePairwise_frozen value base bulk outside (T b)
      hv (hprime b) (hnodup b) hinj (hcross b) (hout b)) Iff.rfl
  rw [movingFrequencyPageAverage_core]
  simp only [hsupport]


theorem movingFrequencyPageAverage_actual_nonbulk {σ : Type*}
    (value base : σ → ℕ) (bulk : σ → Bool) (outside : List ℕ)
    (hv : ∀ i, bulk i = false → value i = base i)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hprime : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, (value i).Prime)
    (hnodup : ∀ b, ∀ L ∈ (T b).regularLists, (L.filter bulk).Nodup)
    (hinj : ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j)
    (hcross : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, ∀ j ∈ L,
      bulk i ≠ bulk j → value i ≠ value j)
    (hout : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, bulk i = true →
      ∀ p ∈ outside, (value i).Coprime p)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyPageAverage value outside F E T
      (fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b)
        (.prime false) (.prime true)) R r input Q y =
      (if ∀ b, movingNonbulkOutsidePairwise base bulk outside (T b) ∧
        (T b).FrequencyBounds childBound then (1 : ℂ) else 0) *
      movingFrequencyCorePageAverage value F E T R r input Q y := by
  rw [movingFrequencyPageAverage_nonbulk value base bulk outside hv F E T _
    hprime hnodup hinj hcross hout]
  have he : (∀ b, movingNonbulkOutsidePairwise base bulk outside (T b) ∧
      ∀ f ∈ (T b).formulaNodes value hvalue childBound pivotBound (hf b)
        (.prime false) (.prime true), f.guard.frequencyBounds) ↔
      (∀ b, movingNonbulkOutsidePairwise base bulk outside (T b) ∧
        (T b).FrequencyBounds childBound) := by
    apply forall_congr'
    intro b
    exact and_congr Iff.rfl ((T b).formulaNodes_frequencyBounds value hvalue childBound
      pivotBound (hf b) (.prime false) (.prime true))
  simp only [he]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRecursiveCompensation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingCompensatedExtra {σ : Type*} (value : σ → ℕ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) : ℝ :=
  (x.compensation value : ℝ) * E x s v w

theorem movingSlotCutoff_compensated {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) :
    movingSlotCutoff value childBound pivotBound (movingCompensatedExtra value E) x s v w =
      (x.compensation value : ℝ) * movingSlotCutoff value childBound pivotBound E x s v w := by
  unfold movingSlotCutoff movingCompensatedExtra
  split_ifs <;> simp only [mul_zero]

theorem MovingSlotState.compensation_rootData {σ : Type*} (value : σ → ℕ)
    (x : MovingSlotState σ) :
    (⟨x.depth, x.data.rootData, x.leftGiant, x.rightGiant⟩ : MovingSlotState σ).compensation value =
      x.compensation value := by
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> rfl

theorem movingLocalExtra_compensated {σ : Type*} (value : σ → ℕ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ) :
    movingLocalExtra (movingCompensatedExtra value E) =
      movingCompensatedExtra value (movingLocalExtra E) := by
  funext x s v w
  simp only [movingLocalExtra, movingCompensatedExtra, MovingSlotState.compensation_rootData]


theorem movingRecursiveWeight_compensated {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (a : MovingSampleSlots σ n) (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingCompensatedExtra value E)) n
      ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t =
        (movingSampleProduct value a : ℂ) *
          recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
            (movingSlotCutoff value childBound pivotBound E) n
            ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t := by
  let sys := movingSlotSystem value childBound pivotBound
  let cut := movingSlotCutoff value childBound pivotBound E
  let cutc := movingSlotCutoff value childBound pivotBound (movingCompensatedExtra value E)
  induction a generalizing XL XR with
  | leaf => simp only [movingSampleProduct, Nat.cast_one, one_mul, recursiveTransferWeight]
  | @node n a l r hl hr =>
    let x : MovingSlotState σ :=
      ⟨n + 1, buildMovingSlotData (n + 1) t small bulk (.node a l r), XL, XR⟩
    let P := historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    by_cases hv : ValidTransferNode sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
    · rw [recursiveTransferWeight_node sys F cutc n x t P hv,
        recursiveTransferWeight_node sys F cut n x t P hv]
      change (cutc x t.1 _ _ : ℂ) *
        recursiveTransferWeight sys F cutc n ⟨n, _, _, _⟩ t.2.1 *
        star (recursiveTransferWeight sys F cutc n ⟨n, _, _, _⟩ t.2.2) = _
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [hl, hr]
      have hc : cutc x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) =
          (x.compensation value : ℝ) * cut x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) :=
        movingSlotCutoff_compensated value childBound pivotBound E x _ _ _
      rw [hc]
      simp only [movingSampleProduct, Complex.ofReal_mul, Complex.ofReal_natCast,
        Nat.cast_mul, star_mul, star_natCast]
      change _ = (x.compensation value : ℂ) * _ * _ * _
      simp only [sys, movingSlotSystem, MovingSlotState.child, x, buildMovingSlotData,
        ite_true, Bool.false_eq_true, ite_false]
      ring
    · have hz₁ : recursiveTransferWeight sys F cutc (n + 1) x t = 0 := by
        simp only [recursiveTransferWeight, P, hv, ite_false]
      have hz₂ : recursiveTransferWeight sys F cut (n + 1) x t = 0 := by
        simp only [recursiveTransferWeight, P, hv, ite_false]
      rw [hz₁, hz₂, mul_zero]

theorem movingSupportedWeight_mul {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) (c z : ℂ) :
    movingSupportedWeight value outside T XL XR (c * z) =
      c * movingSupportedWeight value outside T XL XR z := by
  unfold movingSupportedWeight
  split_ifs <;> simp only [mul_zero]


theorem movingSampledWeight_compensated_supported {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) :
    movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F)
      (movingGuardedExtra value outside (movingLocalExtra (movingCompensatedExtra value E)))
      n t small bulk XL XR =
      ∑ a : MovingSampleSlots σ n,
        (((movingSampleProduct value a : ℝ) * movingSamplesPrior μ a : ℝ) : ℂ) *
          movingSupportedWeight value outside (buildMovingSlotData n t small bulk a) XL XR
            (recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
              (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) n
              ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t) := by
  rw [movingSampledWeight_supported]
  apply Finset.sum_congr rfl
  intro a _
  rw [movingLocalExtra_compensated, movingRecursiveWeight_compensated,
    movingSupportedWeight_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSamplePairExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingCompensatedAverage {A : Type*} [Fintype A]
    (μ : ℕ → A → ℝ) (value : A → ℕ) (n : ℕ) (H : MovingSampleSlots A n → ℂ) : ℂ :=
  ∑ a, (((movingSampleProduct value a : ℝ) * movingSamplesPrior μ a : ℝ) : ℂ) * H a

theorem movingCompensatedAverage_pair {A : Type*} [Fintype A]
    (μ : ℕ → A → ℝ) (value : A → ℕ) (n : ℕ) (H K : MovingSampleSlots A n → ℂ) :
    movingCompensatedAverage μ value n H * star (movingCompensatedAverage μ value n K) =
      ∑ a, ∑ b, (movingPairCompensatedMass μ value (a, b) : ℂ) * H a * star (K b) := by
  unfold movingCompensatedAverage
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [movingPairCompensatedMass, Complex.ofReal_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring


theorem movingCompensatedAverage_pair_patterns {A : Type*} [Fintype A]
    (μ : ℕ → A → ℝ) (value : A → ℕ) (n : ℕ) (H K : MovingSampleSlots A n → ℂ) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    movingCompensatedAverage μ value n H * star (movingCompensatedAverage μ value n K) =
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ x : {x : Quotient s → A // Function.Injective x},
          let a := (movingSamplePairCoordinates A n).symm (fun i => x.val (Quotient.mk'' i))
          (internalPatternWeight (fun i => Quotient.mk'' i)
            (fun i => μ (movingSampleTier i.2)) value x.val : ℂ) * H a.1 * star (K a.2) := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  rw [movingCompensatedAverage_pair, sum_movingSamplePair_patterns]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  have h := movingPairCompensatedMass_pattern μ value n
    (fun i : Bool × MovingSampleIndex n => (Quotient.mk'' i : Quotient s)) x.val
  dsimp only [Function.comp_def] at h
  rw [h]

noncomputable def movingSupportedSampleTerm {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) (a : MovingSampleSlots σ n) : ℂ :=
  movingSupportedWeight value outside (buildMovingSlotData n t small bulk a) XL XR
    (recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingLocalExtra E)) n
      ⟨n, buildMovingSlotData n t small bulk a, XL, XR⟩ t)

noncomputable def movingSupportedSampledWeight {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) : ℂ :=
  movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F)
    (movingGuardedExtra value outside (movingLocalExtra (movingCompensatedExtra value E)))
    n t small bulk XL XR

theorem movingSupportedSampledWeight_eq {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) :
    movingSupportedSampledWeight value outside μ childBound pivotBound F E n t small bulk XL XR =
      movingCompensatedAverage μ value n
        (movingSupportedSampleTerm value outside childBound pivotBound F E n t small bulk XL XR) :=
  movingSampledWeight_compensated_supported value outside μ childBound pivotBound F E n t small bulk XL XR


theorem movingSupportedSampledWeight_pair_patterns {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    let W := movingSupportedSampledWeight value outside μ childBound pivotBound F E n t small bulk XL XR
    let H := movingSupportedSampleTerm value outside childBound pivotBound F E n t small bulk XL XR
    W * star W = ∑ s : Setoid (Bool × MovingSampleIndex n),
      ∑ x : {x : Quotient s → σ // Function.Injective x},
        let a := (movingSamplePairCoordinates σ n).symm (fun i => x.val (Quotient.mk'' i))
        (internalPatternWeight (fun i => Quotient.mk'' i)
          (fun i => μ (movingSampleTier i.2)) value x.val : ℂ) * H a.1 * star (H a.2) := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  dsimp only
  rw [movingSupportedSampledWeight_eq]
  exact movingCompensatedAverage_pair_patterns μ value n _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalSampleExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingOriginalLeaf {σ I : Type*} (value : σ → ℕ) (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (x : MovingSlotState σ) (s : ℤ) : ℂ :=
  (movingWindowLeaf value X lo hi (movingDataLeaf F) x s * movingFourierLeaf value ψ X x s) *
    ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (Dq i) x s

noncomputable def movingOriginalNode {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ) :
    MovingSlotState σ → ℤ → ℤ → ℤ → ℝ :=
  movingPhiExtra value childBound pivotBound (fun _ _ _ _ => 1) φ G

theorem movingOriginalNode_local {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ) :
    movingLocalExtra (movingOriginalNode value childBound pivotBound φ G) =
      movingOriginalNode value childBound pivotBound φ G := by
  funext x s v w
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> rfl

theorem movingOriginalNode_compensated {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ) :
    movingCompensatedExtra value (movingOriginalNode value childBound pivotBound φ G) =
      movingPhiExtra value childBound pivotBound (movingDataExtra (movingCompensationExtra value)) φ G := by
  funext x s v w
  rcases x with ⟨n, T, XL, XR⟩
  cases T <;> simp only [movingCompensatedExtra, movingOriginalNode, movingPhiExtra,
    movingDataExtra, movingCompensationExtra, MovingSlotState.compensation, Nat.cast_one, one_mul]


noncomputable def movingOriginalSampleAverage {σ I : Type*} [Fintype σ]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) : ℂ :=
  ∑ a : MovingSampleSlots σ n, (movingSamplesPrior μ a : ℂ) *
    movingSupportedWeight value outside (buildMovingSlotData n t small bulk a) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound F (movingCompensationExtra value)
        g Dq S ψ X lo hi φ G (buildMovingSlotData n t small bulk a) t XL XR)


theorem movingOriginalSampleAverage_eq {σ I : Type*} [Fintype σ]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) :
    movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi φ G
      n t small bulk XL XR =
    movingSupportedSampledWeight value outside μ childBound pivotBound
      (movingOriginalLeaf value q F g Dq S ψ X lo hi)
      (movingOriginalNode value childBound pivotBound φ G) n t small bulk XL XR := by
  unfold movingSupportedSampledWeight
  rw [movingSampledWeight_supported, movingLocalExtra_compensated, movingOriginalNode_local,
    movingOriginalNode_compensated]
  rfl


theorem movingSupportedSampleTerm_original {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ)
    (a : MovingSampleSlots σ n) :
    movingSupportedSampleTerm value outside childBound pivotBound
      (movingOriginalLeaf value q F g Dq S ψ X lo hi)
      (movingOriginalNode value childBound pivotBound φ G) n t small bulk XL XR a =
    movingSupportedWeight value outside (buildMovingSlotData n t small bulk a) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound F (fun _ _ _ _ => 1)
        g Dq S ψ X lo hi φ G (buildMovingSlotData n t small bulk a) t XL XR) := by
  unfold movingSupportedSampleTerm
  rw [movingOriginalNode_local]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRootReconstruction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem reconstructedPivot_compensation (I : Finset ℕ) (N s : ℤ) (U : ℕ)
    (h : validTransferredPivot I N (s * U)) :
    reconstructedPivot N s = reconstructedPivot N (s * U) * U := by
  have hs : s ≠ 0 := left_ne_zero_of_mul h.1
  have he := validTransferredPivot_equation I N (s * U) h
  apply reconstructedPivot_of_eq N s hs
  push_cast
  calc
    N = (s * U) * reconstructedPivot N (s * U) := he
    _ = _ := by ring

theorem reconstructedGiant_eq_div (I : Finset ℕ) (N s : ℤ) (U : ℕ)
    (hU : 0 < U) (h : validTransferredPivot I N (s * U)) :
    reconstructedPivot N s / U = reconstructedPivot N (s * U) := by
  rw [reconstructedPivot_compensation I N s U h, Nat.mul_div_left _ hU]


theorem validTransferredGiant_of_composite (I : Finset ℕ)
    (N s : ℤ) (P U : ℕ) (hs : s ≠ 0) (hP : 0 < P) (hU : 0 < U)
    (hdiv : U ∣ P) (hI : P / U ∈ I) (hrel : N = s * P) :
    validTransferredPivot I N (s * U) := by
  have he : P / U * U = P := Nat.div_mul_cancel hdiv
  have hp : 0 < P / U := by
    by_contra hn
    have hz : P / U = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, zero_mul] at he
    omega
  apply validTransferredPivot_of_eq I N (s * U)
    (mul_ne_zero hs (by exact_mod_cast hU.ne')) (P / U) hp hI
  calc
    N = s * (P : ℤ) := hrel
    _ = s * (((P / U) * U : ℕ) : ℤ) := by rw [he]
    _ = (s * (U : ℤ)) * ((P / U : ℕ) : ℤ) := by rw [Nat.cast_mul]; ring


theorem movingOriginalNode_reconstructed {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p)
    (x : MovingSlotState σ) (s v w : ℤ)
    (hU : 0 < x.compensation value)
    (h : validTransferredPivot I
      (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ))
      (s * x.compensation value)) :
    movingSlotCutoff value childBound pivotBound
      (movingCompensatedExtra value (movingOriginalNode value childBound pivotBound φ G))
        x s v w =
      (x.compensation value : ℝ) * φ
        (Real.log (reconstructedPivot
          (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ))
          (s * x.compensation value)) - G x.depth) := by
  let N := v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)
  let U := x.compensation value
  let p := reconstructedPivot N (s * U)
  have hP : historyPivot (movingSlotSystem value childBound pivotBound) x s v w = p * U :=
    reconstructedPivot_compensation I N s U h
  have hdiv : U ∣ historyPivot (movingSlotSystem value childBound pivotBound) x s v w := by
    rw [hP]
    exact dvd_mul_left U p
  have hquot : historyPivot (movingSlotSystem value childBound pivotBound) x s v w / U = p := by
    rw [hP, Nat.mul_div_left _ hU]
  have hp : 0 < (p : ℝ) := by exact_mod_cast hI p h.2.2.2
  unfold movingSlotCutoff
  rw [ite_eq_left ⟨hU, hdiv⟩]
  change (U : ℝ) * (1 * positiveLogCutoff φ (G x.depth)
    (historyPivot (movingSlotSystem value childBound pivotBound) x s v w / U : ℕ)) = _
  rw [hquot, one_mul, positiveLogCutoff, ite_eq_left hp]


theorem movingSampleRootFactor_reconstructed {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ)
    (t : FrequencyTree ℤ (n + 1)) (CL CR u : List σ) (XL XR : ℕ) :
    let x := movingRootState n t CL CR u XL XR
    let sys := movingSlotSystem value childBound pivotBound
    let v := frequencyRoot n t.2.1
    let w := frequencyRoot n t.2.2
    let U := x.compensation value
    let p := reconstructedPivot (v * (x.rightProduct value : ℤ) -
      w * (x.leftProduct value : ℤ)) (t.1 * U)
    movingSampleRootFactor value childBound pivotBound
      (movingCompensatedExtra value (movingOriginalNode value childBound pivotBound φ G))
        n t CL CR u XL XR =
      if ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U then
        ((U : ℝ) * φ (Real.log p - G (n + 1)) : ℂ) else 0 := by
  dsimp only
  let x := movingRootState n t CL CR u XL XR
  let sys := movingSlotSystem value childBound pivotBound
  let v := frequencyRoot n t.2.1
  let w := frequencyRoot n t.2.2
  let U := x.compensation value
  let N := v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)
  let p := reconstructedPivot N (t.1 * U)
  let P := historyPivot sys x t.1 v w
  change (if ValidTransferNode sys x t.1 v w P then
    (movingSlotCutoff value childBound pivotBound
      (movingCompensatedExtra value (movingOriginalNode value childBound pivotBound φ G))
      x t.1 v w : ℂ) else 0) =
    if ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U then
      ((U : ℝ) * φ (Real.log p - G (n + 1)) : ℂ) else 0
  by_cases h : ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U
  · have hP : P = p * U := h.1.historyPivot_eq
    have hp : 0 < p := Nat.pos_of_mul_pos_right h.1.pivot_pos
    have he : N = (t.1 * (U : ℤ)) * p := by
      have hh := h.1.relation
      change N = t.1 * ((p * U : ℕ) : ℤ) at hh
      rw [Nat.cast_mul] at hh
      calc
        N = t.1 * ((p : ℤ) * U) := hh
        _ = _ := by ring
    have hvalid : validTransferredPivot {p} N (t.1 * U) :=
      validTransferredPivot_of_eq {p} N (t.1 * U)
        (mul_ne_zero h.1.root_ne_zero (by exact_mod_cast h.2.ne')) p hp (by simp) he
    have hcut := movingOriginalNode_reconstructed value childBound pivotBound φ G
      {p} (fun q hq => by simpa only [Finset.mem_singleton.mp hq] using hp)
      x t.1 v w h.2 hvalid
    rw [ite_eq_left h, hP, ite_eq_left h.1, hcut]
    simp only [Complex.ofReal_mul]
    rfl

  · rw [ite_eq_right h]
    by_cases hv : ValidTransferNode sys x t.1 v w P
    · rw [ite_eq_left hv]
      have hdiv : ¬(0 < U ∧ U ∣ P) := by
        rintro ⟨hU, hd⟩
        have hh := validTransferredGiant_of_composite {P / U} N t.1 P U
          hv.root_ne_zero hv.pivot_pos hU hd (by simp) hv.relation
        have he : P / U = p := (reconstructedGiant_eq_div {P / U} N t.1 U hU hh)
        have hPU : P = p * U := by rw [← he]; exact (Nat.div_mul_cancel hd).symm
        exact h ⟨hPU ▸ hv, hU⟩
      change ((if 0 < U ∧ U ∣ P then _ else 0 : ℝ) : ℂ) = 0
      rw [ite_eq_right hdiv, Complex.ofReal_zero]
    · rw [ite_eq_right hv]


theorem movingSampleRootFactor_guarded {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ) (n : ℕ)
    (t : FrequencyTree ℤ (n + 1)) (CL CR u : List σ) (XL XR : ℕ) :
    movingSampleRootFactor value childBound pivotBound (movingGuardedExtra value outside E)
      n t CL CR u XL XR =
      if movingLocalSupport value outside (movingRootState n t CL CR u XL XR) then
        movingSampleRootFactor value childBound pivotBound E n t CL CR u XL XR else 0 := by
  unfold movingSampleRootFactor
  dsimp only
  rw [movingSlotCutoff_guarded]
  split_ifs <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingDirectRecursion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingSampledWeight_direct_node {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ) :
    let E := movingCompensatedExtra value (movingOriginalNode value childBound pivotBound φ G)
    movingSampledWeight value μ childBound pivotBound F E (n + 1) t small bulk XL XR =
      ∑ a : TreeLeafTuple (Fin 4 → σ) n,
        let u := movingCompensationSlots n a
        let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
        let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
        let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
        let U := x.compensation value
        let v := frequencyRoot n t.2.1
        let w := frequencyRoot n t.2.2
        let p := reconstructedPivot
          (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)) (t.1 * U)
        (movingCompensationPrior (μ n) n a : ℂ) *
          if ValidTransferNode (movingSlotSystem value childBound pivotBound) x t.1 v w (p * U) ∧
              0 < U then
            (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
              movingSampledWeight value μ childBound pivotBound F E n t.2.1
                (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
              star (movingSampledWeight value μ childBound pivotBound F E n t.2.2
                (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
          else 0 := by
  intro E
  rw [movingSampledWeight_node]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  let u := movingCompensationSlots n a
  let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
  let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
  let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
  let U := x.compensation value
  let sys := movingSlotSystem value childBound pivotBound
  let v := frequencyRoot n t.2.1
  let w := frequencyRoot n t.2.2
  let P := historyPivot sys x t.1 v w
  let p := reconstructedPivot (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)) (t.1 * U)
  have hroot := movingSampleRootFactor_reconstructed value childBound pivotBound φ G n t
    CL CR (flattenMovingSlots n u) XL XR
  dsimp only at hroot
  simp only [← Complex.ofReal_mul] at hroot
  change movingSampleRootFactor value childBound pivotBound E n t CL CR
      (flattenMovingSlots n u) XL XR =
    if ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U then
      (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) else 0 at hroot
  change (movingCompensationPrior (μ n) n a : ℂ) *
      movingSampleRootFactor value childBound pivotBound E n t CL CR
        (flattenMovingSlots n u) XL XR *
      movingSampledWeight value μ childBound pivotBound F E n t.2.1
        (appendMovingSlotLeaves n u small.1) bulk.1 (P / U) XL *
      star (movingSampledWeight value μ childBound pivotBound F E n t.2.2
        (appendMovingSlotLeaves n u small.2) bulk.2 (P / U) XR) =
    (movingCompensationPrior (μ n) n a : ℂ) *
      (if ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U then
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
          movingSampledWeight value μ childBound pivotBound F E n t.2.1
            (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
          star (movingSampledWeight value μ childBound pivotBound F E n t.2.2
            (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
        else 0)
  rw [hroot]
  by_cases h : ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U
  · have hP : P = p * U := h.1.historyPivot_eq
    have hp : P / U = p := by rw [hP, Nat.mul_div_left _ h.2]
    rw [ite_eq_left h, ite_eq_left h, hp]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [mul_zero, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGuardedDirectRecursion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingSampledWeight_guarded_direct_node {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ) :
    let E := movingCompensatedExtra value (movingOriginalNode value childBound pivotBound φ G)
    movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) (n + 1) t small bulk XL XR =
      ∑ a : TreeLeafTuple (Fin 4 → σ) n,
        let u := movingCompensationSlots n a
        let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
        let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
        let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
        let U := x.compensation value
        let v := frequencyRoot n t.2.1
        let w := frequencyRoot n t.2.2
        let p := reconstructedPivot
          (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)) (t.1 * U)
        (movingCompensationPrior (μ n) n a : ℂ) *
          if movingLocalSupport value outside x ∧
              (ValidTransferNode (movingSlotSystem value childBound pivotBound) x t.1 v w (p * U) ∧
                0 < U) then
            (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
              movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) n t.2.1
                (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
              star (movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) n t.2.2
                (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
          else 0 := by
  intro E
  rw [movingSampledWeight_node]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  let u := movingCompensationSlots n a
  let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
  let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
  let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
  let U := x.compensation value
  let sys := movingSlotSystem value childBound pivotBound
  let v := frequencyRoot n t.2.1
  let w := frequencyRoot n t.2.2
  let P := historyPivot sys x t.1 v w
  let p := reconstructedPivot (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)) (t.1 * U)
  have hbase := movingSampleRootFactor_reconstructed value childBound pivotBound φ G n t
    CL CR (flattenMovingSlots n u) XL XR
  dsimp only at hbase
  simp only [← Complex.ofReal_mul] at hbase
  have hguard := movingSampleRootFactor_guarded value outside childBound pivotBound E n t
    CL CR (flattenMovingSlots n u) XL XR
  rw [hbase] at hguard
  change movingSampleRootFactor value childBound pivotBound
      (movingGuardedExtra value outside E) n t CL CR (flattenMovingSlots n u) XL XR =
    (if movingLocalSupport value outside x then
      (if ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U then
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) else 0) else 0) at hguard
  have hroot : movingSampleRootFactor value childBound pivotBound
      (movingGuardedExtra value outside E) n t CL CR (flattenMovingSlots n u) XL XR =
      if movingLocalSupport value outside x ∧
          (ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U) then
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) else 0 := by
    rw [hguard]
    by_cases hl : movingLocalSupport value outside x
    · simp only [hl, true_and, ite_true]
    · simp only [hl, false_and, ite_false]
  change (movingCompensationPrior (μ n) n a : ℂ) *
      movingSampleRootFactor value childBound pivotBound (movingGuardedExtra value outside E) n t CL CR
        (flattenMovingSlots n u) XL XR *
      movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) n t.2.1
        (appendMovingSlotLeaves n u small.1) bulk.1 (P / U) XL *
      star (movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) n t.2.2
        (appendMovingSlotLeaves n u small.2) bulk.2 (P / U) XR) =
    (movingCompensationPrior (μ n) n a : ℂ) *
      (if movingLocalSupport value outside x ∧
          (ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U) then
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
          movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) n t.2.1
            (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
          star (movingSampledWeight value μ childBound pivotBound (movingGuardedLeaf value outside F) (movingGuardedExtra value outside E) n t.2.2
            (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
        else 0)
  rw [hroot]
  by_cases h : movingLocalSupport value outside x ∧
      (ValidTransferNode sys x t.1 v w (p * U) ∧ 0 < U)
  · have hP : P = p * U := h.2.1.historyPivot_eq
    have hp : P / U = p := by rw [hP, Nat.mul_div_left _ h.2.2]
    rw [ite_eq_left h, ite_eq_left h, hp]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [mul_zero, zero_mul]


theorem movingSupportedSampledWeight_direct_node {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ) :
    let E := movingOriginalNode value childBound pivotBound φ G
    movingSupportedSampledWeight value outside μ childBound pivotBound F E (n + 1) t small bulk XL XR =
      ∑ a : TreeLeafTuple (Fin 4 → σ) n,
        let u := movingCompensationSlots n a
        let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
        let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
        let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
        let U := x.compensation value
        let v := frequencyRoot n t.2.1
        let w := frequencyRoot n t.2.2
        let p := reconstructedPivot
          (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)) (t.1 * U)
        (movingCompensationPrior (μ n) n a : ℂ) *
          if movingLocalSupport value outside x ∧
              (ValidTransferNode (movingSlotSystem value childBound pivotBound) x t.1 v w (p * U) ∧
                0 < U) then
            (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
              movingSupportedSampledWeight value outside μ childBound pivotBound F E n t.2.1
                (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
              star (movingSupportedSampledWeight value outside μ childBound pivotBound F E n t.2.2
                (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
          else 0 := by
  dsimp only
  simpa only [movingSupportedSampledWeight, movingLocalExtra_compensated,
    movingOriginalNode_local] using
    movingSampledWeight_guarded_direct_node value outside μ childBound pivotBound F φ G
      n t small bulk XL XR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


def MovingDescendantFrequencyIndex (V : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n

instance movingDescendantFrequencyIndexFintype (V : ℕ → ℕ) (n : ℕ) :
    Fintype (MovingDescendantFrequencyIndex V n) := by
  cases n <;> dsimp only [MovingDescendantFrequencyIndex] <;> infer_instance

noncomputable def movingRootedFrequencyTree (V : ℕ → ℕ) :
    (n : ℕ) → ℤ → MovingDescendantFrequencyIndex V n → FrequencyTree ℤ n
  | 0, s, _ => s
  | n + 1, s, t => (s, scheduledFrequencyHistory V n t.1, scheduledFrequencyHistory V n t.2)

def scheduledFrequencyRootEquiv (V : ℕ → ℕ) (n : ℕ) :
    ScheduledFrequencyIndex V n ≃ transferFrequencyRange (V n) × MovingDescendantFrequencyIndex V n := by
  cases n with
  | zero => exact (Equiv.prodUnique _ Unit).symm
  | succ n => exact Equiv.refl _

theorem scheduledFrequencyRootEquiv_history (V : ℕ → ℕ) (n : ℕ)
    (t : ScheduledFrequencyIndex V n) :
    scheduledFrequencyHistory V n t =
      movingRootedFrequencyTree V n (scheduledFrequencyRootEquiv V n t).1.val
        (scheduledFrequencyRootEquiv V n t).2 := by
  cases n <;> rfl

theorem scheduledFrequency_sum_rooted (V : ℕ → ℕ) (n : ℕ)
    (f : FrequencyTree ℤ n → ℂ) :
    (∑ t : ScheduledFrequencyIndex V n, f (scheduledFrequencyHistory V n t)) =
      ∑ s : transferFrequencyRange (V n), ∑ t : MovingDescendantFrequencyIndex V n,
        f (movingRootedFrequencyTree V n s.val t) := by
  have he := (scheduledFrequencyRootEquiv V n).sum_comp
    (fun t => f (movingRootedFrequencyTree V n t.1.val t.2))
  simp_rw [← scheduledFrequencyRootEquiv_history] at he
  rw [Fintype.sum_prod_type] at he
  exact he


noncomputable def movingFrequencyCoefficient {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) : ℂ :=
  ∑ t : MovingDescendantFrequencyIndex V n,
    movingSupportedSampledWeight value outside μ childBound pivotBound F
      (movingOriginalNode value childBound pivotBound φ G) n
      (movingRootedFrequencyTree V n s t) small bulk XL XR


theorem movingFrequencyCoefficient_node {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      (n + 1) s small bulk XL XR =
      ∑ l : ScheduledFrequencyIndex V n, ∑ r : ScheduledFrequencyIndex V n,
        ∑ a : TreeLeafTuple (Fin 4 → σ) n,
          let u := movingCompensationSlots n a
          let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
          let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
          let t := (s, scheduledFrequencyHistory V n l, scheduledFrequencyHistory V n r)
          let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
          let U := x.compensation value
          let v := frequencyRoot n t.2.1
          let w := frequencyRoot n t.2.2
          let p := reconstructedPivot
            (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ)) (s * U)
          (movingCompensationPrior (μ n) n a : ℂ) *
            if movingLocalSupport value outside x ∧
                (ValidTransferNode (movingSlotSystem value childBound pivotBound) x s v w (p * U) ∧
                  0 < U) then
              (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
                movingSupportedSampledWeight value outside μ childBound pivotBound F
                  (movingOriginalNode value childBound pivotBound φ G) n t.2.1
                  (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
                star (movingSupportedSampledWeight value outside μ childBound pivotBound F
                  (movingOriginalNode value childBound pivotBound φ G) n t.2.2
                  (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
            else 0 := by
  unfold movingFrequencyCoefficient
  change (∑ t : ScheduledFrequencyIndex V n × ScheduledFrequencyIndex V n, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  exact movingSupportedSampledWeight_direct_node value outside μ childBound pivotBound F φ G n
    (s, scheduledFrequencyHistory V n l, scheduledFrequencyHistory V n r) small bulk XL XR


theorem movingFrequencyCoefficient_original {σ I : Type} [Fintype σ]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (μ : ℕ → σ → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : SchwartzMap ℝ ℂ) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (s : ℤ) (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s small bulk XL XR =
      ∑ t : MovingDescendantFrequencyIndex V n,
        movingOriginalSampleAverage q value outside μ childBound pivotBound F g Dq S ψ X lo hi φ G
          n (movingRootedFrequencyTree V n s t) small bulk XL XR := by
  simp only [movingFrequencyCoefficient, movingOriginalSampleAverage_eq]


theorem movingFrequencyCoefficient_square {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) :
    ‖movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      n s small bulk XL XR‖ ^ 2 =
      (∑ t : MovingDescendantFrequencyIndex V n, ∑ u : MovingDescendantFrequencyIndex V n,
        movingSupportedSampledWeight value outside μ childBound pivotBound F
          (movingOriginalNode value childBound pivotBound φ G) n
          (movingRootedFrequencyTree V n s t) small bulk XL XR *
        star (movingSupportedSampledWeight value outside μ childBound pivotBound F
          (movingOriginalNode value childBound pivotBound φ G) n
          (movingRootedFrequencyTree V n s u) small bulk XL XR)).re := by
  rw [movingFrequencyCoefficient]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Complex.star_def]
  rw [← map_sum (starRingEnd ℂ), Complex.mul_conj']
  norm_cast

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRootedSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingRootedFrequencyTree_root (V : ℕ → ℕ) (n : ℕ) (s : ℤ)
    (a : MovingDescendantFrequencyIndex V n) :
    frequencyRoot n (movingRootedFrequencyTree V n s a) = s := by
  cases n <;> rfl

theorem scheduledFrequencyIndex_sum_split (V : ℕ → ℕ) (n : ℕ)
    (f : ScheduledFrequencyIndex V n → ℂ) :
    (∑ a, f a) = ∑ s : transferFrequencyRange (V n),
      ∑ b : MovingDescendantFrequencyIndex V n,
        f ((scheduledFrequencyRootEquiv V n).symm (s, b)) := by
  simpa only [Fintype.sum_prod_type] using
    ((scheduledFrequencyRootEquiv V n).symm.sum_comp f).symm

theorem scheduledFrequencyHistory_from_root (V : ℕ → ℕ) (n : ℕ)
    (s : transferFrequencyRange (V n)) (a : MovingDescendantFrequencyIndex V n) :
    scheduledFrequencyHistory V n ((scheduledFrequencyRootEquiv V n).symm (s, a)) =
      movingRootedFrequencyTree V n s.val a := by
  rw [scheduledFrequencyRootEquiv_history, Equiv.apply_symm_apply]


theorem scheduledFrequency_bilinear_sum (V : ℕ → ℕ) (n : ℕ)
    (W : ℤ → ℤ → ℂ)
    (L R : ℤ → ℤ → FrequencyTree ℤ n → ℂ) :
    (∑ l : ScheduledFrequencyIndex V n, ∑ r : ScheduledFrequencyIndex V n,
      W (frequencyRoot n (scheduledFrequencyHistory V n l))
          (frequencyRoot n (scheduledFrequencyHistory V n r)) *
        L (frequencyRoot n (scheduledFrequencyHistory V n l))
          (frequencyRoot n (scheduledFrequencyHistory V n r)) (scheduledFrequencyHistory V n l) *
        star (R (frequencyRoot n (scheduledFrequencyHistory V n l))
          (frequencyRoot n (scheduledFrequencyHistory V n r)) (scheduledFrequencyHistory V n r))) =
      ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
        W v.val w.val *
          (∑ a : MovingDescendantFrequencyIndex V n,
            L v.val w.val (movingRootedFrequencyTree V n v.val a)) *
          star (∑ b : MovingDescendantFrequencyIndex V n,
            R v.val w.val (movingRootedFrequencyTree V n w.val b)) := by
  rw [scheduledFrequencyIndex_sum_split V n]
  simp_rw [scheduledFrequencyIndex_sum_split V n,
    scheduledFrequencyHistory_from_root, movingRootedFrequencyTree_root]
  simp only [star_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSpectatorNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

def bulkBlockProductHom {L G : Type*} [Fintype L] [CommGroup G] (m : ℕ) :
    (L × Fin m → G) →* (L → G) where
  toFun := bulkBlockProduct
  map_one' := by ext; simp [bulkBlockProduct]
  map_mul' x y := by ext; simp [bulkBlockProduct, Finset.prod_mul_distrib]

theorem bulkBlockProductHom_surjective {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (hm : 0 < m) : Function.Surjective (bulkBlockProductHom (L := L) (G := G) m) := by
  intro y
  let j₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun s => if s.2 = j₀ then y s.1 else 1, ?_⟩
  ext l
  simp [bulkBlockProductHom, bulkBlockProduct]


theorem bulkBlockProduct_average {L G : Type*} [Fintype L] [CommGroup G] [Fintype G]
    {m : ℕ} (hm : 0 < m) (F : (L → G) → ℝ) :
    (Fintype.card (L × Fin m → G) : ℝ)⁻¹ * ∑ x : L × Fin m → G, F (bulkBlockProduct x) =
      (Fintype.card (L → G) : ℝ)⁻¹ * ∑ y, F y :=
  surjective_group_average (bulkBlockProductHom m) (bulkBlockProductHom_surjective hm) F

theorem SpectatorDiagram.bulk_l2_bound {p n m : ℕ} [Fact p.Prime]
    (d : SpectatorDiagram p n) (hp : 3 ≤ p) (hm : 0 < m)
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : ∑ x : ZMod p, ‖g x‖ ^ 2 ≤ (p : ℝ)) :
    (∑ x : TreeLeafIndex n × Fin m → (ZMod p)ˣ, ‖d.bulkValue g x‖ ^ 2) /
      (Fintype.card (TreeLeafIndex n × Fin m → (ZMod p)ˣ) : ℝ) ≤ (3 : ℝ) ^ (2 ^ n) := by
  change (∑ x, ‖indexedRationalAmplitude g d.D d.tree d.XL d.XR d.conjugations
    (bulkBlockProduct x)‖ ^ 2) / _ ≤ _
  have h := bulkBlockProduct_average (L := TreeLeafIndex n) (G := (ZMod p)ˣ) (m := m) hm
    (fun x => ‖indexedRationalAmplitude g d.D d.tree d.XL d.XR d.conjugations x‖ ^ 2)
  have hb := indexedRationalAmplitude_l2_bound hp g hg henergy d.D d.tree d.XL d.XR d.conjugations
  simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at h hb ⊢
  rw [div_eq_mul_inv, mul_comm]
  calc
    _ = _ := h
    _ ≤ _ := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact hb

theorem spectator_bulk_absolute_le {p n m : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hm : 0 < m) (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : ∑ x : ZMod p, ‖g x‖ ^ 2 ≤ (p : ℝ))
    (d₁ d₂ : SpectatorDiagram p n) (e : Equiv.Perm (TreeLeafIndex n × Fin m)) :
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod p)ˣ) : ℝ)⁻¹ *
      ∑ x, ‖d₁.bulkValue g x * conj (d₂.bulkValue g (x ∘ e.symm))‖ ≤ (3 : ℝ) ^ (2 ^ n) := by
  let E : (TreeLeafIndex n × Fin m → (ZMod p)ˣ) ≃
      (TreeLeafIndex n × Fin m → (ZMod p)ˣ) :=
    { toFun := fun x => x ∘ e.symm
      invFun := fun x => x ∘ e
      left_inv := by intro x; ext j; simp
      right_inv := by intro x; ext j; simp }
  have hsum := E.sum_comp (fun x => ‖d₂.bulkValue g x‖ ^ 2)
  have h₂ := d₂.bulk_l2_bound hp hm g hg henergy
  rw [← hsum] at h₂
  have h := uniform_absolute_pair_le
    (fun x => d₁.bulkValue g x) (fun x => d₂.bulkValue g (x ∘ e.symm))
    ((3 : ℝ) ^ (2 ^ n)) (d₁.bulk_l2_bound hp hm g hg henergy) h₂
  simpa only [div_eq_mul_inv, mul_comm, starRingEnd_apply] using h


theorem spectator_bulk_product_absolute_le {I : Type*} [Fintype I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] (n m : ℕ) (hm : 0 < m)
    (hp : ∀ i, 3 ≤ p i) (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, ∑ x : ZMod (p i), ‖g i x‖ ^ 2 ≤ (p i : ℝ))
    (d₁ d₂ : ∀ i, SpectatorDiagram (p i) n)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) :
    (Fintype.card (∀ i, TreeLeafIndex n × Fin m → (ZMod (p i))ˣ) : ℝ)⁻¹ *
      (∑ x : ∀ i, TreeLeafIndex n × Fin m → (ZMod (p i))ˣ, ∏ i, ‖(d₁ i).bulkValue (g i) (x i) *
        conj ((d₂ i).bulkValue (g i) (x i ∘ e.symm))‖) ≤
      (3 : ℝ) ^ (2 ^ n * Fintype.card I) := by
  have h := product_uniform_mean_le
    (fun i x => ‖(d₁ i).bulkValue (g i) x * conj ((d₂ i).bulkValue (g i) (x ∘ e.symm))‖)
    (fun _ _ => norm_nonneg _) (fun _ => (3 : ℝ) ^ (2 ^ n))
    (fun i => spectator_bulk_absolute_le (hp i) hm (g i) (hg i) (henergy i) (d₁ i) (d₂ i) e)
  simpa only [Finset.prod_const, Finset.card_univ, ← pow_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyBulkSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem treeIntegerResidues_of_naturalLift {Q : ℕ} (n : ℕ)
    (a : TreeLeafTuple ℕ n) (z : TreeLeafTuple (ZMod Q)ˣ n)
    (h : TreeNaturalLift n a z) :
    treeIntegerResidues Q n (treeLeafMap (fun q : ℕ => (q : ℤ)) n a) z := by
  induction n with
  | zero => simpa only [treeIntegerResidues, treeLeafMap, Int.cast_natCast] using h.symm
  | succ n ih => exact ⟨ih a.1 z.1 h.1, ih a.2 z.2 h.2⟩

theorem bulkUnitRepresentative_coprime {σ J : Type*} (base : σ → ℕ) (slot : J ↪ σ)
    (R Q : ℕ) [NeZero Q] (hRQ : R ∣ Q)
    (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
    (z : J → (ZMod Q)ˣ) (i : σ) :
    IsCoprime ((Function.extend slot (fun j => (z j).val.val) base i : ℕ) : ℤ) (R : ℤ) := by
  by_cases hi : ∃ j, slot j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [slot.injective.extend_apply]
    have hc : IsCoprime ((z j).val.val : ℤ) (Q : ℤ) := by
      apply IsCoprime.symm
      apply (ZMod.coe_int_isUnit_iff_isCoprime _ Q).mp
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using (z j).isUnit
    exact hc.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hRQ)
  · rw [Function.extend_apply' _ base i hi]
    exact hbase i hi


theorem frequencyModelBulkCore_norm_support {σ : Type*}
    (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
    [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n)
    (hslot : ∀ j, n ≤ tier (slot j))
    (hsmall : ∀ b i, i ∈ flattenMovingSlots n (small b) → i ∉ Set.range slot)
    (ha : ∀ b, (a b).Levels tier)
    (hbase : ∀ i ∉ Set.range slot, IsCoprime (base i : ℤ) (R : ℤ))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    (x y : ℤ) (z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) :
    let value := Function.extend slot (fun j => (z j).val.val) base
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)
    let Z := (treeLeafTupleEquiv (ZMod (R ^ (n - 1 + 2)))ˣ n).symm (bulkBlockProduct z)
    ‖movingFrequencyCore value F E T R x y‖ ≤
      (‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) *
      arithmeticLeafSupport n (frequencyModelPairData base S n R t hS hR small a x y) Z := by
  intro value T Z
  have hfixed (b : Bool) := frozenMoving_nonbulk_values tier base value slot n hslot
    (fun i hi => Function.extend_apply' _ base i hi) (small b) (a b) (hsmall b) (ha b)
  have hdata := frequencyModelPairData_congr value base S n R t hS hR small a x y
    (fun b => (hfixed b).1) (fun b => (hfixed b).2)
  have hunit := bulkUnitRepresentative_coprime base slot R (R ^ (n - 1 + 2))
    (dvd_pow_self R (by omega)) hbase z
  have hz : treeIntegerResidues (R ^ (n - 1 + 2)) n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n (bulkSlotLeaves n m slot))) Z :=
    treeIntegerResidues_of_naturalLift n _ _ (bulkSlotLeaves_naturalLift value n m slot z
      (fun j => by
        change ((Function.extend slot (fun j => (z j).val.val) base (slot j) : ℕ) : ZMod (R ^ (n - 1 + 2))) = _
        rw [slot.injective.extend_apply, ZMod.natCast_zmod_val]))
  by_cases hg : ∀ b, movingFrequencyGate value R (T b) x y
  · have hs := frequencyModelPairData_support value S n R t hS hR small
      (bulkSlotLeaves n m slot) a x y hunit Z hz hg
    rw [hdata] at hs
    rw [hs, mul_one]
    rw [movingFrequencyCore, ite_eq_left hg, norm_mul, Complex.norm_conj]
  · rw [movingFrequencyCore, ite_eq_right hg, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (arithmeticLeafSupport_nonneg n _ Z)


theorem arithmeticLeafSupport_bulk_average {Q : ℕ} [NeZero Q] (n m : ℕ) (hm : 0 < m)
    (data : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q × ArithmeticSplitData Q)) :
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod Q)ˣ) : ℝ)⁻¹ *
      (∑ z : TreeLeafIndex n × Fin m → (ZMod Q)ˣ, arithmeticLeafSupport n data
        ((treeLeafTupleEquiv (ZMod Q)ˣ n).symm (bulkBlockProduct z))) =
      (Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
        ∑ z : TreeLeafTuple (ZMod Q)ˣ n, arithmeticLeafSupport n data z := by
  have h := bulkBlockProduct_average (L := TreeLeafIndex n) (G := (ZMod Q)ˣ) (m := m) hm
    (fun z => arithmeticLeafSupport n data ((treeLeafTupleEquiv (ZMod Q)ˣ n).symm z))
  let e := treeLeafTupleEquiv (ZMod Q)ˣ n
  have he := e.symm.sum_comp (arithmeticLeafSupport n data)
  have hc := Fintype.card_congr e
  simp only [finite_univ_canonical, Fintype.card_eq_nat_card] at h he hc ⊢
  rw [← hc, he] at h
  exact h

end Ostmann

end OAI

end
