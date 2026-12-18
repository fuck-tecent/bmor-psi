import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingTemplatePair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RangedComplexityBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingTemplateCoefficient {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (y : MovingRegularSlot n r m → σ) (XL XR : ℕ) : ℂ :=
  movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s
    (treeLeafMap (List.map y) n (movingTemplateSmall n r m))
    (treeLeafMap (List.map y) n (bulkSlotLeaves n m (movingTemplateBulk n r m))) XL XR

theorem movingTemplateCompensationEquiv_restore {σ : Type*} (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → σ) n) :
    (treeLeafTupleEquiv (Fin 4 → σ) n).symm
      (fun j i => movingTemplateCompensationEquiv σ n a (j, i)) = a := by
  change (treeLeafTupleEquiv (Fin 4 → σ) n).symm
    (treeLeafTupleEquiv (Fin 4 → σ) n a) = a
  exact Equiv.symm_apply_apply _ _

theorem movingTemplateCoefficient_restored {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (a : TreeLeafTuple (Fin 4 → σ) n) (y : MovingRegularSlot n r m → σ) (XL XR : ℕ) :
    movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m s
      (movingRestoreSample n r m (movingTemplateCompensationEquiv σ n a) y) XL XR =
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s
      (appendMovingSlotLeaves n (movingCompensationSlots n a)
        (treeLeafMap (List.map y) n (movingTemplateSmall n r m)))
      (treeLeafMap (List.map y) n (bulkSlotLeaves n m (movingTemplateBulk n r m))) XL XR := by
  unfold movingTemplateCoefficient
  rw [movingRestoreSample_small_leaves, movingRestoreSample_bulk_leaves,
    movingTemplateCompensationEquiv_restore]


theorem movingTemplateCoefficient_prime_node {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (hs : s ≠ 0) (hsV : s.natAbs ≤ V (n + 1))
    (left right : MovingRegularSlot n r m → σ) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR) :
    movingTemplateCoefficient value outside μ childBound pivotBound V F φ G (n + 1) r m s
      (movingTemplatePairSample n r m left right) XL XR =
    ∑ a : TreeLeafTuple (Fin 4 → σ) n, (movingCompensationPrior (μ n) n a : ℂ) *
      ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
        let CL := flattenMovingSlots n (treeLeafMap (List.map left) n (movingTemplateSmall n r m)) ++
          flattenMovingSlots n (treeLeafMap (List.map left) n (bulkSlotLeaves n m (movingTemplateBulk n r m)))
        let CR := flattenMovingSlots n (treeLeafMap (List.map right) n (movingTemplateSmall n r m)) ++
          flattenMovingSlots n (treeLeafMap (List.map right) n (bulkSlotLeaves n m (movingTemplateBulk n r m)))
        let u := flattenMovingSlots n (movingCompensationSlots n a)
        let p := movingTopPivot value CL CR u XL XR s v.val w.val
        movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR u XL XR s v.val w.val *
          movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m v.val
            (movingRestoreSample n r m (movingTemplateCompensationEquiv σ n a) left) p XL *
          star (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m w.val
            (movingRestoreSample n r m (movingTemplateCompensationEquiv σ n a) right) p XR) := by
  rw [movingTemplateCoefficient, movingTemplatePairSample_small, movingTemplatePairSample_bulk]
  rw [movingFrequencyCoefficient_prime_node value outside μ childBound pivotBound V hV F hF
    φ G n s hs hsV _ _ XL XR hXL hXR hVL hVR]
  simp only [movingTemplateCoefficient_restored]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInitialCoefficient.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingFrequencyCoefficient_levelZero_sample (σ : Type) [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ) (small bulk : List σ) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G 0 s
      small bulk XL XR =
    movingSupportedSampledWeight value outside μ childBound pivotBound F
      (movingOriginalNode value childBound pivotBound φ G) 0 s small bulk XL XR := by
  unfold movingFrequencyCoefficient
  change (∑ t : Unit, _) = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem movingFrequencyCoefficient_levelZero (σ : Type) [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ) (small bulk : List σ) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G 0 s
      small bulk XL XR =
    movingGuardedLeaf value outside F ⟨0, .leaf s (small ++ bulk), XL, XR⟩ s := by
  unfold movingFrequencyCoefficient
  change (∑ t : Unit, _) = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  unfold movingSupportedSampledWeight movingSampledWeight
  rw [← (movingSampleZeroEquiv σ).sum_comp]
  rw [Finset.univ_unique, Finset.sum_singleton]
  simp [movingSampleZeroEquiv, movingSamplesPrior, recursiveTransferWeight,
    buildMovingSlotData, frequencyRoot, flattenMovingSlots, movingRootedFrequencyTree]

theorem movingFrequencyCoefficient_levelZero_support (σ : Type) [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ) (small bulk : List σ) (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G 0 s
      small bulk XL XR ≠ 0) :
    F ⟨0, .leaf s (small ++ bulk), XL, XR⟩ s ≠ 0 := by
  rw [movingFrequencyCoefficient_levelZero] at h
  unfold movingGuardedLeaf at h
  split_ifs at h
  · exact h
  · exact (h rfl).elim

theorem movingOriginalLeaf_window {σ I : Type*}
    (value : σ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (x : MovingSlotState σ) (s : ℤ)
    (h : movingOriginalLeaf value q F g Dq S ψ X lo hi x s ≠ 0) :
    (movingSlotModulus value x : ℝ) / X ∈ Set.Icc lo hi := by
  have hw : movingWindowLeaf value X lo hi (movingDataLeaf F) x s ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul h)
  unfold movingWindowLeaf at hw
  split_ifs at hw with hc
  · exact hc
  · exact (hw rfl).elim

theorem movingFrequencyCoefficient_initial_window {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ) (small bulk : List σ) (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G 0 s small bulk XL XR ≠ 0) :
    X * lo ≤ (XL * XR * MovingSlotReversal.naturalProduct value (small ++ bulk) : ℕ) ∧
      ((XL * XR * MovingSlotReversal.naturalProduct value (small ++ bulk) : ℕ) : ℝ) ≤ X * hi := by
  have hw := movingOriginalLeaf_window value q F g Dq S ψ X lo hi
    ⟨0, .leaf s (small ++ bulk), XL, XR⟩ s
    (movingFrequencyCoefficient_levelZero_support σ value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G s small bulk XL XR h)
  change lo ≤ _ / X ∧ _ / X ≤ hi at hw
  constructor
  · have ht := (le_div_iff₀ hX).mp hw.1
    simpa only [movingSlotModulus, mul_comm] using ht
  · have ht := (div_le_iff₀ hX).mp hw.2
    simpa only [movingSlotModulus, mul_comm] using ht


theorem movingFrequencyCoefficient_initial_retained_bound {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi lower : ℝ) (hX : 0 < X)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ)
    (comp small bulk : List σ) (p XR H : ℕ)
    (hp : 0 < p) (hcomp : 0 < MovingSlotReversal.naturalProduct value comp)
    (hlower : lower ≤ (p * MovingSlotReversal.naturalProduct value comp : ℕ))
    (hcap : X * hi ≤ lower * H)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G 0 s (comp ++ small) bulk p XR ≠ 0) :
    XR * MovingSlotReversal.naturalProduct value (small ++ bulk) ≤ H := by
  have hu := (movingFrequencyCoefficient_initial_window value outside μ childBound pivotBound V
    q F g Dq S ψ X lo hi hX φ G s (comp ++ small) bulk p XR h).2
  have hproduct : p * XR * MovingSlotReversal.naturalProduct value ((comp ++ small) ++ bulk) =
      (p * MovingSlotReversal.naturalProduct value comp) *
        (XR * MovingSlotReversal.naturalProduct value (small ++ bulk)) := by
    simp only [MovingSlotReversal.naturalProduct, List.map_append, List.prod_append]
    ring
  rw [hproduct, Nat.cast_mul] at hu
  have htot := hu.trans (hcap.trans (mul_le_mul_of_nonneg_right hlower (Nat.cast_nonneg H)))
  have hpositive : (0 : ℝ) < (p * MovingSlotReversal.naturalProduct value comp : ℕ) := by
    exact_mod_cast Nat.mul_pos hp hcomp
  exact_mod_cast (mul_le_mul_iff_right₀ hpositive).mp htot

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFirstExtendedWindows.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem movingFrequencyCoefficient_one_extended_children {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ)
    (small bulk : List σ × List σ) (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      1 s small bulk XL XR ≠ 0) :
    ∃ (a : Fin 4 → σ) (v w : transferFrequencyRange (V 0)),
      let u := List.ofFn a
      let p := movingTopPivot value (small.1 ++ bulk.1) (small.2 ++ bulk.2)
        u XL XR s v.val w.val
      movingCompensationPrior (μ 0) 0 a ≠ 0 ∧ 0 < p ∧
      0 < MovingSlotReversal.naturalProduct value u ∧
      φ (Real.log p - G 1) ≠ 0 ∧
      movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G 0 v.val
        (u ++ small.1) bulk.1 p XL ≠ 0 ∧
      movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G 0 w.val
        (u ++ small.2) bulk.2 p XR ≠ 0 := by
  rw [movingFrequencyCoefficient_node value outside μ childBound pivotBound V F φ G
    0 s small bulk XL XR] at h
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  dsimp only at ha
  have hm : movingCompensationPrior (μ 0) 0 a ≠ 0 := by
    intro hz
    exact ha (by rw [hz, Complex.ofReal_zero, zero_mul])
  have hb := right_ne_zero_of_mul ha
  split_ifs at hb with hg
  · have hpos := hg.2.1.pivot_pos
    have hp : 0 < movingTopPivot value (small.1 ++ bulk.1) (small.2 ++ bulk.2)
        (List.ofFn a) XL XR s v.val w.val := Nat.pos_of_mul_pos_right hpos
    have hphi : φ (Real.log (movingTopPivot value (small.1 ++ bulk.1)
        (small.2 ++ bulk.2) (List.ofFn a) XL XR s v.val w.val) - G 1) ≠ 0 := by
      intro hz
      apply left_ne_zero_of_mul (left_ne_zero_of_mul hb)
      change (((MovingSlotReversal.naturalProduct value (List.ofFn a) : ℝ) *
        φ (Real.log (movingTopPivot value (small.1 ++ bulk.1) (small.2 ++ bulk.2)
          (List.ofFn a) XL XR s v.val w.val) - G 1) : ℝ) : ℂ) = 0
      rw [hz, mul_zero, Complex.ofReal_zero]
    refine ⟨a, v, w, hm, hp, hg.2.2, hphi, ?_, ?_⟩
    · rw [movingFrequencyCoefficient_levelZero_sample]
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hb)
    · rw [movingFrequencyCoefficient_levelZero_sample]
      exact star_ne_zero.mp (right_ne_zero_of_mul hb)
  · exact (hb rfl).elim

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFirstProductBound.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem movingFrequencyCoefficient_one_product_bound {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi lower : ℝ) (hX : 0 < X)
    (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (hmin : ∀ a : Fin 4 → σ, movingCompensationPrior (μ 0) 0 a ≠ 0 →
      ∀ p : ℕ, 0 < p → φ (Real.log p - G 1) ≠ 0 →
        lower ≤ (p * MovingSlotReversal.naturalProduct value (List.ofFn a) : ℕ))
    (H : ℕ) (hcap : X * hi ≤ lower * H)
    (s : ℤ)
    (small bulk : List σ × List σ) (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G 1 s small bulk XL XR ≠ 0) :
    (XL * MovingSlotReversal.naturalProduct value (small.1 ++ bulk.1)) *
      (XR * MovingSlotReversal.naturalProduct value (small.2 ++ bulk.2)) ≤ H ^ 2 := by
  obtain ⟨a, v, w, hm, hp, hU, hphi, hl, hr⟩ :=
    movingFrequencyCoefficient_one_extended_children value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G s small bulk XL XR h
  let p := movingTopPivot value (small.1 ++ bulk.1) (small.2 ++ bulk.2)
    (List.ofFn a) XL XR s v.val w.val
  have hlow := hmin a hm p hp hphi
  have hleft := movingFrequencyCoefficient_initial_retained_bound value outside μ
    childBound pivotBound V q F g Dq S ψ X lo hi lower hX φ G v.val (List.ofFn a)
    small.1 bulk.1 p XL H hp hU hlow hcap hl
  have hright := movingFrequencyCoefficient_initial_retained_bound value outside μ
    childBound pivotBound V q F g Dq S ψ X lo hi lower hX φ G w.val (List.ofFn a)
    small.2 bulk.2 p XR H hp hU hlow hcap hr
  simpa only [pow_two] using Nat.mul_le_mul hleft hright

theorem movingFrequencyCoefficient_one_retained_bound {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi lower : ℝ) (hX : 0 < X)
    (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (hmin : ∀ a : Fin 4 → σ, movingCompensationPrior (μ 0) 0 a ≠ 0 →
      ∀ p : ℕ, 0 < p → φ (Real.log p - G 1) ≠ 0 →
        lower ≤ (p * MovingSlotReversal.naturalProduct value (List.ofFn a) : ℕ))
    (H : ℕ) (hcap : X * hi ≤ lower * H)
    (s : ℤ)
    (comp small bulk : List σ × List σ) (XL XR K : ℕ)
    (hp : 0 < XL)
    (hcomp : 0 < MovingSlotReversal.naturalProduct value (comp.1 ++ comp.2))
    (outerLower : ℝ)
    (houter : outerLower ≤ (XL * MovingSlotReversal.naturalProduct value (comp.1 ++ comp.2) : ℕ))
    (hK : ((H ^ 2 : ℕ) : ℝ) ≤ outerLower * K)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G 1 s (comp.1 ++ small.1, comp.2 ++ small.2) bulk XL XR ≠ 0) :
    XR * MovingSlotReversal.naturalProduct value
      ((small.1 ++ bulk.1) ++ (small.2 ++ bulk.2)) ≤ K := by
  have hb := movingFrequencyCoefficient_one_product_bound value outside μ childBound pivotBound V
    q F g Dq S ψ X lo hi lower hX φ G hmin H hcap s
    (comp.1 ++ small.1, comp.2 ++ small.2) bulk XL XR h
  have hid :
      (XL * MovingSlotReversal.naturalProduct value ((comp.1 ++ small.1) ++ bulk.1)) *
        (XR * MovingSlotReversal.naturalProduct value ((comp.2 ++ small.2) ++ bulk.2)) =
      (XL * MovingSlotReversal.naturalProduct value (comp.1 ++ comp.2)) *
        (XR * MovingSlotReversal.naturalProduct value
          ((small.1 ++ bulk.1) ++ (small.2 ++ bulk.2))) := by
    simp only [movingNaturalProduct_append]
    ring
  change (XL * MovingSlotReversal.naturalProduct value ((comp.1 ++ small.1) ++ bulk.1)) *
    (XR * MovingSlotReversal.naturalProduct value ((comp.2 ++ small.2) ++ bulk.2)) ≤ H ^ 2 at hb
  rw [hid] at hb
  have hbR : ((XL * MovingSlotReversal.naturalProduct value (comp.1 ++ comp.2) : ℕ) : ℝ) *
      (XR * MovingSlotReversal.naturalProduct value
        ((small.1 ++ bulk.1) ++ (small.2 ++ bulk.2)) : ℕ) ≤ ((H ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hb
  have hcR : (0 : ℝ) < (XL * MovingSlotReversal.naturalProduct value (comp.1 ++ comp.2) : ℕ) := by
    exact_mod_cast Nat.mul_pos hp hcomp
  have ht := hbR.trans (hK.trans (mul_le_mul_of_nonneg_right houter (Nat.cast_nonneg K)))
  exact_mod_cast (mul_le_mul_iff_right₀ hcR).mp ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingNormalizedStatistic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingPrimeCore {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (s : ℤ) (y : B → σ) (x z : ℝ) : ℂ :=
  (movingGiantPhase value outside small (bulkSlotLeaves n m slot) ggiant favorable s y x z *
    movingExternalRegularFactor value outside small (bulkSlotLeaves n m slot) greg s y x z) *
  movingFrequencyCoefficient value outside μ childBound pivotBound V
    (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G n s
    (treeLeafMap (List.map y) n small) (treeLeafMap (List.map y) n (bulkSlotLeaves n m slot))
    ⌊Real.exp x⌋₊ ⌊Real.exp z⌋₊


theorem movingPrimeCore_interval_eq {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (gLeft gRight u v r w : ℝ) :
    primeExternalAverage ν (V n) u v r w (fun s y x z =>
      (φ (x - gLeft) : ℂ) * (φ (z - gRight) : ℂ) *
        movingPrimeCore q value outside μ childBound pivotBound V f g Dq S ψ X lo hi φ G
          n m small slot greg ggiant favorable
          s y (Real.log ⌊Real.exp x⌋₊) (Real.log ⌊Real.exp z⌋₊)) =
      movingOriginalPrimeStatistic q value outside μ ν childBound pivotBound V f g Dq S
        ψ X lo hi φ G n m small slot greg ggiant favorable gLeft gRight false u v r w := by
  unfold movingOriginalPrimeStatistic
  refine primeExternalAverage_congr_primes ν (V n) u v r w _ _ ?_
  intro s y p r hp hr
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  simp only [movingPrimeCore, Real.exp_log hp', Real.exp_log hr', Nat.floor_natCast,
    giantOuterWeight, Bool.false_eq_true, ite_false, mul_one, positiveLogCutoff,
    hp', hr', ite_true]
  ring


theorem movingPrimeCore_normalized_eq {σ I B : Type}
    [Fintype σ] [Fintype B] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ) (ν : B → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (f : ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n m : ℕ) (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool)
    (gLeft gRight : ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0) :
    smoothGiantExternalAverage ν (V n) φ gLeft gRight (fun s y p r =>
      movingPrimeCore q value outside μ childBound pivotBound V f g Dq S ψ X lo hi φ G
        n m small slot greg ggiant favorable s y (Real.log p) (Real.log r)) =
      (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange gLeft) φ gLeft +
        smoothGiantLogNormalizer (smoothGiantPrimeRange gRight) φ gRight) : ℂ) *
      movingOriginalPrimeStatistic q value outside μ ν childBound pivotBound V f g Dq S
        ψ X lo hi φ G n m small slot greg ggiant favorable gLeft gRight false
        (gLeft - 1) (gLeft + 1) (gRight - 1) (gRight + 1) := by
  rw [smoothGiantExternalAverage_log_cutoff ν (V n) φ gLeft gRight hout]
  apply congrArg (fun z : ℂ =>
    (Real.exp (smoothGiantLogNormalizer (smoothGiantPrimeRange gLeft) φ gLeft +
      smoothGiantLogNormalizer (smoothGiantPrimeRange gRight) φ gRight) : ℂ) * z)
  unfold movingOriginalPrimeStatistic
  refine primeExternalAverage_congr_primes ν (V n) (gLeft - 1) (gLeft + 1) (gRight - 1) (gRight + 1) _ _ ?_
  intro s y p r hp hr
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  simp only [Real.exp_log hp', Real.exp_log hr', Nat.floor_natCast,
    movingPrimeCore, giantOuterWeight, Bool.false_eq_true, ite_false, mul_one]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeNodeSubstitution.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPrimeNodeFactor_valid {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (CL CR u : List σ)
    (XL XR : ℕ) (s v w : ℤ) (I : Finset ℕ)
    (hI : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hf : movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR u XL XR s v w ≠ 0) :
    validTransferredPivot I
      (v * (XR * MovingSlotReversal.naturalProduct value CR : ℕ) -
        w * (XL * MovingSlotReversal.naturalProduct value CL : ℕ))
      (s * MovingSlotReversal.naturalProduct value u) := by
  let U := MovingSlotReversal.naturalProduct value u
  let p := movingTopPivot value CL CR u XL XR s v w
  unfold movingPrimeNodeFactor at hf
  dsimp only at hf
  split_ifs at hf with hguard
  · rcases hguard with ⟨_, hnode, hU⟩
    rcases hnode with ⟨hs, _, hrel, hpU, _, _, _, _, _⟩
    change (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) ≠ 0 at hf
    have hp : 0 < p := Nat.pos_of_mul_pos_right hpU
    have hφ : φ (Real.log p - G (n + 1)) ≠ 0 := by
      intro hz
      exact hf (by simp only [hz, mul_zero, Complex.ofReal_zero])
    apply validTransferredPivot_of_eq I _ _ (mul_ne_zero hs (by exact_mod_cast hU.ne'))
      p hp (hI p hp hφ)
    change _ = (s * (U : ℤ)) * (p : ℤ)
    calc
      _ = s * (p * U : ℕ) := hrel
      _ = _ := by rw [Nat.cast_mul]; ring
  · exact (hf rfl).elim


theorem movingPrimeNodeFactor_valid_cell {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (φ : ℝ → ℝ) (hout : ∀ x, 1 ≤ |x| → φ x = 0) (G : ℕ → ℝ)
    (n : ℕ) (CL CR u : List σ) (XL XR : ℕ) (s v w : ℤ)
    (hf : movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR u XL XR s v w ≠ 0) :
    validTransferredPivot
      (Finset.Ioc ⌊Real.exp (G (n + 1) - 1)⌋₊ ⌊Real.exp (G (n + 1) + 1)⌋₊)
      (v * (XR * MovingSlotReversal.naturalProduct value CR : ℕ) -
        w * (XL * MovingSlotReversal.naturalProduct value CL : ℕ))
      (s * MovingSlotReversal.naturalProduct value u) :=
  movingPrimeNodeFactor_valid value outside childBound pivotBound φ G n CL CR u XL XR s v w _
    (fun p hp hφ => smoothGiant_nonzero_in_log_cell φ (G (n + 1)) hout p hp hφ) hf


theorem movingPrimeNodeFactor_substitution {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ)
    (u : TreeLeafTuple (List σ) n) (small bulk : TreeLeafTuple (List σ) (n + 1))
    (XL XR : ℕ) (s v w : ℤ) (I : Finset ℕ)
    (hI : ∀ p ∈ I, 0 < p)
    (hφ : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hsV : s.natAbs ≤ V (n + 1))
    (hv : v.natAbs ≤ childBound (n + 1)) (hw : w.natAbs ≤ childBound (n + 1)) :
    let U := MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)
    let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
    let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
    let LH := XL * MovingSlotReversal.naturalProduct value CL
    let RH := XR * MovingSlotReversal.naturalProduct value CR
    let p := movingTopPivot value CL CR (flattenMovingSlots n u) XL XR s v w
    let A := movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n v
      (appendMovingSlotLeaves n u small.1) bulk.1 p XL
    let B := movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n w
      (appendMovingSlotLeaves n u small.2) bulk.2 p XR
    (∀ p ∈ I, p * U ≤ pivotBound (n + 1)) →
    2 * pivotBound (n + 1) * childBound (n + 1) < RH →
    (∀ q, q.Prime → q ∣ RH → V (n + 1) < q) →
    (∀ q, q.Prime → q ∣ U → childBound (n + 1) < q) →
    movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR
      (flattenMovingSlots n u) XL XR s v w * A * star B =
      if validTransferredPivot I (v * RH - w * LH) (s * U) then
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) * A * star B else 0 := by
  intro U CL CR LH RH p A B hbound hgap hRH hU
  by_cases h : validTransferredPivot I (v * RH - w * LH) (s * U)
  · rw [ite_eq_left h]
    exact movingPrimeNodeFactor_transfer_product value outside μ childBound pivotBound V F hF φ G n
      u small bulk XL XR s v w I hI hsV hv hw h hbound hgap hRH hU
  · rw [ite_eq_right h]
    have hz : movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR
        (flattenMovingSlots n u) XL XR s v w = 0 := by
      by_contra hf
      exact h (movingPrimeNodeFactor_valid value outside childBound pivotBound φ G n CL CR
        (flattenMovingSlots n u) XL XR s v w I hφ hf)
    rw [hz, zero_mul, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeOffDiagonalCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPrimeOffDiagonalCoefficient {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ) (I : Finset ℕ) : ℂ :=
  ∑ a : TreeLeafTuple (Fin 4 → σ) n, (movingCompensationPrior (μ n) n a : ℂ) *
    ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
      let u := movingCompensationSlots n a
      let U := MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)
      let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
      let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
      let p := movingTopPivot value CL CR (flattenMovingSlots n u) XL XR s v.val w.val
      if validTransferredPivot I
          (v.val * (XR * MovingSlotReversal.naturalProduct value CR : ℕ) -
            w.val * (XL * MovingSlotReversal.naturalProduct value CL : ℕ)) (s * U) then
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) *
          movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n v.val
            (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
          star (movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n w.val
            (appendMovingSlotLeaves n u small.2) bulk.2 p XR)
      else 0


theorem movingFrequencyCoefficient_eq_offDiagonal {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (hs : s ≠ 0) (hsV : s.natAbs ≤ V (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR)
    (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p)
    (hφ : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hchild : V n ≤ childBound (n + 1)) :
    let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
    let RH := XR * MovingSlotReversal.naturalProduct value CR
    2 * pivotBound (n + 1) * childBound (n + 1) < RH →
    (∀ q, q.Prime → q ∣ RH → V (n + 1) < q) →
    (∀ a : TreeLeafTuple (Fin 4 → σ) n, movingCompensationPrior (μ n) n a ≠ 0 →
      let U := MovingSlotReversal.naturalProduct value (flattenMovingSlots n (movingCompensationSlots n a))
      (∀ p ∈ I, p * U ≤ pivotBound (n + 1)) ∧
      (∀ q, q.Prime → q ∣ U → childBound (n + 1) < q)) →
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G (n + 1) s small bulk XL XR =
      movingPrimeOffDiagonalCoefficient value outside μ childBound pivotBound V F φ G n s small bulk XL XR I := by
  intro CR RH hgap hRH hU
  rw [movingFrequencyCoefficient_prime_node value outside μ childBound pivotBound V hV F hF
    φ G n s hs hsV small bulk XL XR hXL hXR hVL hVR]
  unfold movingPrimeOffDiagonalCoefficient
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : movingCompensationPrior (μ n) n a = 0
  · simp only [ha, Complex.ofReal_zero, zero_mul]
  · apply congrArg (fun z : ℂ => (movingCompensationPrior (μ n) n a : ℂ) * z)
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    exact movingPrimeNodeFactor_substitution value outside μ childBound pivotBound V F hF φ G n
      (movingCompensationSlots n a) small bulk XL XR s v.val w.val I hI hφ hsV
      (((mem_transferFrequencyRange _ _).mp v.property).trans hchild)
      (((mem_transferFrequencyRange _ _).mp w.property).trans hchild)
      (hU a ha).1 hgap hRH (hU a ha).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateIntegerNode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingTemplateMapped_product {σ : Type*} (value : σ → ℕ) (n r m : ℕ)
    (y : MovingRegularSlot n r m → σ) :
    MovingSlotReversal.naturalProduct value
      (flattenMovingSlots n (treeLeafMap (List.map y) n (movingTemplateSmall n r m)) ++
        flattenMovingSlots n (treeLeafMap (List.map y) n
          (bulkSlotLeaves n m (movingTemplateBulk n r m)))) = ∏ i, value (y i) := by
  simpa only [flattenMovingSlots_map, MovingSlotReversal.naturalProduct,
    List.map_append, List.map_map, Function.comp_def] using movingTemplate_product value n r m y

theorem movingTemplateCompensationEquiv_product {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → σ) n) :
    MovingSlotReversal.naturalProduct value (flattenMovingSlots n (movingCompensationSlots n a)) =
      ∏ i, value (movingTemplateCompensationEquiv σ n a i) := by
  rw [movingCompensationProduct_indexed, Fintype.prod_prod_type]
  rfl


theorem movingTemplateCoefficient_integer_node {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (hsV : s.natAbs ≤ V (n + 1))
    (left right : MovingRegularSlot n r m → σ) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR)
    (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p)
    (hφ : ∀ p : ℕ, 0 < p → φ (Real.log p - G (n + 1)) ≠ 0 → p ∈ I)
    (hchild : V n ≤ childBound (n + 1))
    (hgap : 2 * pivotBound (n + 1) * childBound (n + 1) < XR * ∏ i, value (right i))
    (hRH : ∀ q, q.Prime → q ∣ XR * (∏ i, value (right i)) → V (n + 1) < q)
    (hcomp : ∀ u : TreeLeafIndex n × Fin 4 → σ, (∏ i, μ n (u i)) ≠ 0 →
      (∀ p ∈ I, p * (∏ i, value (u i)) ≤ pivotBound (n + 1)) ∧
      (∀ q, q.Prime → q ∣ ∏ i, value (u i) → childBound (n + 1) < q)) :
    movingTemplateCoefficient value outside μ childBound pivotBound V F φ G (n + 1) r m s
      (movingTemplatePairSample n r m left right) XL XR =
    ∑ u : TreeLeafIndex n × Fin 4 → σ,
      (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ) *
      ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
        let LH := XL * ∏ i, value (left i)
        let RH := XR * ∏ i, value (right i)
        let p := reconstructedPivot (v.val * RH - w.val * LH) (s * ∏ i, value (u i))
        if validTransferredPivot I (v.val * RH - w.val * LH) (s * ∏ i, value (u i)) then
          (φ (Real.log p - G (n + 1)) : ℂ) *
            movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m v.val
              (movingRestoreSample n r m u left) p XL *
            star (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m w.val
              (movingRestoreSample n r m u right) p XR)
        else 0 := by
  by_cases hs : s = 0
  · subst s
    change movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      (n + 1) 0 _ _ XL XR = _
    rw [movingFrequencyCoefficient_zero value outside μ childBound pivotBound V F hF φ G]
    simp only [zero_mul, validTransferredPivot, ne_eq, not_true_eq_false, false_and,
      ite_false, Finset.sum_const_zero, mul_zero]
  ·
    let K := fun u : TreeLeafIndex n × Fin 4 → σ =>
      (((∏ i, μ n (u i)) * ((∏ i, value (u i)) : ℝ) : ℝ) : ℂ) *
        ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
          let LH := XL * ∏ i, value (left i)
          let RH := XR * ∏ i, value (right i)
          let p := reconstructedPivot (v.val * RH - w.val * LH) (s * ∏ i, value (u i))
          if validTransferredPivot I (v.val * RH - w.val * LH) (s * ∏ i, value (u i)) then
            (φ (Real.log p - G (n + 1)) : ℂ) *
              movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m v.val
                (movingRestoreSample n r m u left) p XL *
              star (movingTemplateCoefficient value outside μ childBound pivotBound V F φ G n (4 + r) m w.val
                (movingRestoreSample n r m u right) p XR)
          else 0
    change _ = ∑ u, K u
    rw [← (movingTemplateCompensationEquiv σ n).sum_comp K]
    rw [movingTemplateCoefficient_prime_node value outside μ childBound pivotBound V hV F hF
      φ G n r m s hs hsV left right XL XR hXL hXR hVL hVR]
    apply Finset.sum_congr rfl
    intro a _
    have hpμ := movingTemplateCompensationEquiv_prior (μ n) n a
    have hU := movingTemplateCompensationEquiv_product value n a
    by_cases ha : movingCompensationPrior (μ n) n a = 0
    · simp only [K, hpμ, ha, Complex.ofReal_zero, zero_mul]
    · have hc := hcomp (movingTemplateCompensationEquiv σ n a) (hpμ ▸ ha)
      dsimp only [K]
      rw [hpμ, Complex.ofReal_mul, mul_assoc]
      apply congrArg (fun z : ℂ => (movingCompensationPrior (μ n) n a : ℂ) * z)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      let small := (treeLeafMap (List.map left) n (movingTemplateSmall n r m),
        treeLeafMap (List.map right) n (movingTemplateSmall n r m))
      let bulk := (treeLeafMap (List.map left) n (bulkSlotLeaves n m (movingTemplateBulk n r m)),
        treeLeafMap (List.map right) n (bulkSlotLeaves n m (movingTemplateBulk n r m)))
      have ht := movingPrimeNodeFactor_substitution value outside μ childBound pivotBound V F hF
        φ G n (movingCompensationSlots n a) small bulk XL XR s v.val w.val I hI hφ hsV
        (((mem_transferFrequencyRange _ _).mp v.property).trans hchild)
        (((mem_transferFrequencyRange _ _).mp w.property).trans hchild)
      dsimp only [small, bulk] at ht
      have hCL := movingTemplateMapped_product value n r m left
      have hCR := movingTemplateMapped_product value n r m right
      simp only [hU, hCL, hCR] at ht
      specialize ht hc.1 hgap hRH hc.2
      simp only [movingTemplateCoefficient_restored]
      dsimp only [movingTopPivot] at ht ⊢
      simp only [hU, hCL, hCR, Complex.ofReal_mul, Nat.cast_prod] at ht ⊢
      split_ifs at ht ⊢ <;> simpa only [mul_assoc, mul_zero] using ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLogProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplateCoefficient_bulk_log_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (y : MovingRegularSlot n r m → σ) (hn : n ≤ k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n r m s y XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ j : TreeLeafIndex n × Fin m, value (y (j.1, .inr j.2)) : ℕ) : ℝ) := by
  have hs : ∀ i ∈ flattenMovingSlots n
      (treeLeafMap (List.map y) n (movingTemplateSmall n r m)), tier i ≠ k := by
    intro i hi
    rw [flattenMovingSlots_map] at hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n r _ a).mp ha
    exact hsmall j
  have hb : ∀ i ∈ flattenMovingSlots n
      (bulkSlotLeaves n m (y ∘ movingTemplateBulk n r m)), tier i = k := by
    intro i hi
    obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n m _ i).mp hi
    exact hbulk j
  unfold movingTemplateCoefficient at h
  rw [bulkSlotLeaves_map] at h
  have hlow := movingFrequencyCoefficient_log_product_lower value tier hvalue k outside cb cd μ hμ
    childBound pivotBound V F φ G n m s _ (y ∘ movingTemplateBulk n r m) hn hs hb XL XR h
  exact hlow


theorem movingTemplateCoefficient_log_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (y : MovingRegularSlot n r m → σ) (hn : n ≤ k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n r m s y XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ i, value (y i) : ℕ) : ℝ) := by
  have hlow := movingTemplateCoefficient_bulk_log_product_lower value tier hvalue k outside cb cd
    μ hμ childBound pivotBound V F φ G n r m s y hn hsmall hbulk XL XR h
  have hsmallprod : 1 ≤ ∏ j : TreeLeafIndex n × Fin r, value (y (j.1, .inl j.2)) :=
    Finset.one_le_prod (fun j _ => hvalue _)
  have he : (∏ i, value (y i)) =
      (∏ j : TreeLeafIndex n × Fin r, value (y (j.1, .inl j.2))) *
      (∏ j : TreeLeafIndex n × Fin m, value (y (j.1, .inr j.2))) := by
    simp only [MovingRegularSlot, Fintype.prod_prod_type, Fintype.prod_sum_type,
      Finset.prod_mul_distrib]
  apply hlow.trans
  rw [he]
  exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) hsmallprod

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRestoredLogProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplateCoefficient_restored_log_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n (4 + r) m s (movingRestoreSample n r m u y) XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ i, value (y i) : ℕ) : ℝ) := by
  have hut i : tier (u i) = n :=
    hμ n (u i) ((Finset.prod_ne_zero_iff.mp hu) i (Finset.mem_univ i))
  have hs : ∀ j : TreeLeafIndex n × Fin (4 + r),
      tier (movingRestoreSample n r m u y (j.1, .inl j.2)) ≠ k := by
    rintro ⟨j, i⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · dsimp only
      rw [movingRestoreSample_compensation n r m u y (j, i), hut]
      exact hn.ne
    · dsimp only
      rw [movingRestoreSample_small]
      exact hsmall (j, i)
  have hb : ∀ j : TreeLeafIndex n × Fin m,
      tier (movingRestoreSample n r m u y (j.1, .inr j.2)) = k := by
    intro j
    change tier (movingRestoreSample n r m u y (movingTemplateBulk n (4 + r) m j)) = k
    rw [movingRestoreSample_bulk]
    exact hbulk j
  have hlow := movingTemplateCoefficient_bulk_log_product_lower value tier hvalue k outside cb cd
    μ hμ childBound pivotBound V F φ G n (4 + r) m s (movingRestoreSample n r m u y)
    hn.le hs hb XL XR h
  have heq : (∏ j : TreeLeafIndex n × Fin m,
      value (movingRestoreSample n r m u y (j.1, .inr j.2))) =
      ∏ j : TreeLeafIndex n × Fin m, value (y (j.1, .inr j.2)) := by
    apply Finset.prod_congr rfl
    intro j _
    change value (movingRestoreSample n r m u y (movingTemplateBulk n (4 + r) m j)) = _
    rw [movingRestoreSample_bulk]
    rfl
  rw [heq] at hlow
  apply hlow.trans
  have hsmallprod : 1 ≤ ∏ j : TreeLeafIndex n × Fin r, value (y (j.1, .inl j.2)) :=
    Finset.one_le_prod (fun j _ => hvalue _)
  have he : (∏ i, value (y i)) =
      (∏ j : TreeLeafIndex n × Fin r, value (y (j.1, .inl j.2))) *
      (∏ j : TreeLeafIndex n × Fin m, value (y (j.1, .inr j.2))) := by
    simp only [MovingRegularSlot, Fintype.prod_prod_type, Fintype.prod_sum_type,
      Finset.prod_mul_distrib]
  rw [he]
  exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) hsmallprod

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSmallProductLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingTemplate_small_product_lower {A : Type*} (value : A → ℕ)
    (n r m : ℕ) (y : MovingRegularSlot n r m → A)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ)) :
    Real.exp (∑ j, lower j) ≤
      ((∏ j : TreeLeafIndex n × Fin r, value (y (j.1, .inl j.2)) : ℕ) : ℝ) := by
  rw [Real.exp_sum, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun j _ => Real.exp_nonneg _) (fun j _ => hlower j)

theorem movingTemplateCoefficient_restored_bulk_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n (4 + r) m s (movingRestoreSample n r m u y) XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤
      ((∏ j : TreeLeafIndex n × Fin m, value (y (j.1, .inr j.2)) : ℕ) : ℝ) := by
  have hut i : tier (u i) = n :=
    hμ n (u i) ((Finset.prod_ne_zero_iff.mp hu) i (Finset.mem_univ i))
  have hs : ∀ j : TreeLeafIndex n × Fin (4 + r),
      tier (movingRestoreSample n r m u y (j.1, .inl j.2)) ≠ k := by
    rintro ⟨j, i⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · dsimp only
      rw [movingRestoreSample_compensation n r m u y (j, i), hut]
      exact hn.ne
    · dsimp only
      rw [movingRestoreSample_small]
      exact hsmall (j, i)
  have hb : ∀ j : TreeLeafIndex n × Fin m,
      tier (movingRestoreSample n r m u y (j.1, .inr j.2)) = k := by
    intro j
    change tier (movingRestoreSample n r m u y (movingTemplateBulk n (4 + r) m j)) = k
    rw [movingRestoreSample_bulk]
    exact hbulk j
  have hlow := movingTemplateCoefficient_bulk_log_product_lower value tier hvalue k outside cb cd
    μ hμ childBound pivotBound V F φ G n (4 + r) m s (movingRestoreSample n r m u y)
    hn.le hs hb XL XR h
  convert hlow using 1
  congr 2

theorem movingTemplateCoefficient_restored_full_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n r m : ℕ) (s : ℤ)
    (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (y : MovingRegularSlot n r m → σ) (hn : n < k)
    (hsmall : ∀ j : TreeLeafIndex n × Fin r, tier (y (j.1, .inl j.2)) ≠ k)
    (hbulk : ∀ j : TreeLeafIndex n × Fin m, tier (y (j.1, .inr j.2)) = k)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j, Real.exp (lower j) ≤ (value (y (j.1, .inl j.2)) : ℝ))
    (XL XR : ℕ)
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n (4 + r) m s (movingRestoreSample n r m u y) XL XR ≠ 0) :
    Real.exp ((∑ j, lower j) + (2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ i, value (y i) : ℕ) : ℝ) := by
  have hs := movingTemplate_small_product_lower value n r m y lower hlower
  have hb := movingTemplateCoefficient_restored_bulk_product_lower value tier hvalue k outside cb cd
    μ hμ childBound pivotBound V F φ G n r m s u hu y hn hsmall hbulk XL XR h
  rw [Real.exp_add]
  convert mul_le_mul hs hb (Real.exp_nonneg _) (Nat.cast_nonneg _) using 1
  rw [← Nat.cast_mul]
  congr 1
  simp only [MovingRegularSlot, Fintype.prod_prod_type, Fintype.prod_sum_type,
    Finset.prod_mul_distrib]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkHalfLogBudgetComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped SchwartzMap

theorem bulkHalfLogWeightedKernelPairBudget_le
    (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ) (n d r e t rlog : ℕ) (B D Dlog : ℝ)
    (hDlog : 0 ≤ Dlog) (ht : t ≤ 4 * 2 ^ n) (hr : rlog ≤ r) :
    bulkLogWeightedKernelPairBudget ψ V lo hi n d r e t rlog B D Dlog ≤
      (2 * (2 + Dlog * (Real.exp 2 - 1)) ^ t) *
        bulkKernelPairComparisonBudget ψ V lo hi n d r e B D := by
  let H := 2 * (n * d + e) + r
  let A := (2 ^ n + (2 ^ n - 1)) * H
  let B' := (3 * (2 ^ n - 1) + 2 * 2 ^ n) * H
  have htr : t * rlog ≤ 2 * B' := by
    calc
      _ ≤ (4 * 2 ^ n) * r := Nat.mul_le_mul ht hr
      _ = 2 * ((2 * 2 ^ n) * r) := by ring
      _ ≤ 2 * B' := Nat.mul_le_mul_left 2
        (Nat.mul_le_mul (by omega)
          (show r ≤ H by dsimp only [H]; omega))
  have hcount : 2 * (A + B') + t * rlog + 1 ≤ 2 * (2 * (A + B') + 1) := by omega
  have hcountR : ((2 * (A + B') + t * rlog + 1 : ℕ) : ℝ) ≤
      2 * ((2 * (A + B') + 1 : ℕ) : ℝ) := by exact_mod_cast hcount
  have hexp : 0 ≤ Real.exp 2 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hfactor : 0 ≤ (2 + Dlog * (Real.exp 2 - 1)) ^ t :=
    pow_nonneg (add_nonneg (by norm_num) (mul_nonneg hDlog hexp)) _
  have h := mul_le_mul_of_nonneg_right hcountR
    (mul_nonneg (sq_nonneg
      (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1))) hfactor)
  change ((2 * (A + B') + t * rlog + 1 : ℕ) : ℝ) *
      ((movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 *
        (2 + Dlog * (Real.exp 2 - 1)) ^ t) ≤ _
  exact h.trans_eq (by dsimp only [bulkKernelPairComparisonBudget, A, B', H]; ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogKernelCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped SchwartzMap


theorem movingPatternHalfLogKernelBudget_spectatorScale_window
    (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ) (A H B D Dlog : ℝ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hDlog : 0 ≤ Dlog) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let m := spectatorBulkCount k L
      ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ Real.exp (H * m) →
      ∀ t rlog : ℕ, t ≤ 4 * 2 ^ n → rlog ≤ 2 ^ n * (r₀ + m + 4 * n) →
      bulkLogWeightedKernelPairBudget ψ (Real.exp (A * m)) lo hi n
        (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 t rlog B D Dlog ≤
      Real.exp (C * L ^ 2) := by
  obtain ⟨C₀, hC₀, hb⟩ :=
    movingPatternKernelBudget_spectatorScale_window ψ n r₀ k A H B D hA hH
  let a := 2 + Dlog * (Real.exp 2 - 1)
  let K := 2 * a ^ (4 * 2 ^ n)
  have ha : 1 ≤ a := by
    have he : 0 ≤ Real.exp 2 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    dsimp only [a]
    nlinarith [mul_nonneg hDlog he]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨C₀ + K, by linarith, ?_⟩
  intro L hL
  dsimp only
  intro lo hi hhi hwindow t rlog ht hrlog
  have hbudget := bulkHalfLogWeightedKernelPairBudget_le ψ (Real.exp (A * spectatorBulkCount k L))
    lo hi n (2 ^ n * (r₀ + spectatorBulkCount k L + 4 * n + 4))
    (2 ^ n * (r₀ + spectatorBulkCount k L + 4 * n)) 0 t rlog B D Dlog hDlog ht hrlog
  have hfactor : 2 * a ^ t ≤ K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha ht) (by norm_num)
  have hbase := bulkKernelPairComparisonBudget_nonneg ψ
    (Real.exp (A * spectatorBulkCount k L)) lo hi n
    (2 ^ n * (r₀ + spectatorBulkCount k L + 4 * n + 4))
    (2 ^ n * (r₀ + spectatorBulkCount k L + 4 * n)) 0 B D
  apply hbudget.trans
  calc
    _ ≤ K * Real.exp (C₀ * L ^ 2) := mul_le_mul hfactor (hb L hL lo hi hhi hwindow) hbase hK
    _ ≤ Real.exp K * Real.exp (C₀ * L ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) (Real.exp_nonneg _)
    _ = Real.exp (K + C₀ * L ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C₀ + K) * L ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : 1 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hK]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLogIntegrand.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap

section
variable {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (base : Fin (N + 1) → ℝ) (childBound pivotBound : ℕ → ℕ)
    (j₀ : TreeLeafIndex n × Fin m)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)
    {tlog : ℕ} (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ)

noncomputable def movingPatternLogIntegrand : BulkIntegrand (TreeLeafIndex n × Fin m) :=
  (bulkLogKernelPairIntegrand base (selectedBulkSet (movingPatternBulkEmbedding e slot))
    childBound pivotBound (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternBulkSet_compensationAbsent e tierB tierC t small slot perm pattern hB htier)
    (movingPatternBulkEmbedding e slot j₀) ((mem_selectedBulkSet _ _).mpr ⟨j₀, rfl⟩)
    ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L U).withLogCutoffs base
      (selectedBulkSet (movingPatternBulkEmbedding e slot)) cb logSlots |>.pullBulk base (movingPatternBulkEmbedding e slot)

theorem movingPatternLogIntegrand_norm_le (z : (TreeLeafIndex n × Fin m) → ℝ) :
    ‖movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb z‖ ≤
    ‖movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U z‖ :=
  BulkIntegrand.withLogCutoffs_norm_le _ base
    (selectedBulkSet (movingPatternBulkEmbedding e slot)) cb logSlots
    (bulkCoordinateInsert base (movingPatternBulkEmbedding e slot) z)

theorem movingPatternLogIntegrand_norm (z : (TreeLeafIndex n × Fin m) → ℝ) :
    ‖movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb z‖ ≤
    (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 := by
  apply le_trans (BulkIntegrand.withLogCutoffs_norm_le _ base
    (selectedBulkSet (movingPatternBulkEmbedding e slot)) cb logSlots
    (bulkCoordinateInsert base (movingPatternBulkEmbedding e slot) z))
  exact movingPatternBulkIntegrand_norm e tierB tierC t small slot perm pattern hB htier base
    childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U z

theorem movingPatternLogIntegrand_norm_window (z : (TreeLeafIndex n × Fin m) → ℝ) :
    ‖movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb z‖ ≤
      ((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) * Bφ ^ (2 ^ n - 1)) ^ 2 :=
  (movingPatternLogIntegrand_norm_le e tierB tierC t small slot perm pattern hB htier base
    childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb z).trans
      (movingPatternBulkIntegrand_norm_window e tierB tierC t small slot perm pattern hB htier base
        childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U z)

theorem movingPatternLogIntegrand_nat
    (base₀ value : Fin (N + 1) → ℕ)
    (hv : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), value i = base₀ i)
    (hvalue : ∀ i, value i ≠ 0)
    (hf : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier
      (fun i => (base₀ i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
      φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb
      (fun j => Real.log (value (movingPatternBulkEmbedding e slot j) : ℝ)) =
    ((∏ j, bulkLogCutoffWeight (fun i => (value i : ℝ)) cb (logSlots j) : ℝ) : ℂ) *
      movingRealKernelPair value T
        (fun b => (T b).formulaNodes value hvalue childBound pivotBound
          (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hf b)
          (.prime false) (.prime true)) ψ X lo hi hlo hhi φ G L U := by
  dsimp only
  change ((_ : ℝ) : ℂ) * realValueKernelPair _ childBound pivotBound _
    ψ X lo hi hlo hhi φ G L U = _
  rw [selectedBulkLogValues_nat base₀ value (movingPatternBulkEmbedding e slot) hv
    (fun j => Nat.pos_of_ne_zero (hvalue _))]
  rw [realValueKernelPair_nat value hvalue childBound pivotBound _
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hf)]

theorem PublishedProgressionInput.movingPatternLogIntegrand_comparison
    (P : PublishedProgressionInput) {r₀ : ℕ}
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r₀)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (rlog : ℕ) (hslots : ∀ j, (logSlots j).length ≤ rlog)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q a : TreeLeafIndex n × Fin m → ℕ) (u v : TreeLeafIndex n × Fin m → ℝ)
    (hq : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q) (ha : ∀ i, (a i).Coprime (q i))
    (hu : ∀ i, 1 ≤ u i) (huv : ∀ i, u i ≤ v i) (hshort : ∀ i, v i ≤ u i + 1)
    (hmass : ∀ i, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let K := movingPatternLogIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U logSlots cb
    ‖(∫ z, K z ∂Measure.pi (fun i => primeLogCellMeasure (q i) (a i) (u i) (v i))) -
      ∫ z, K z ∂Measure.pi (fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i))‖ ≤
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ i,
        bulkLogWeightedKernelPairBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0
          tlog rlog Bφ Dφ Dlog * bulkPrimeErrorFactor P Q (u i) := by
  let f := bulkLogKernelPairIntegrand base (selectedBulkSet (movingPatternBulkEmbedding e slot))
    childBound pivotBound (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternBulkSet_compensationAbsent e tierB tierC t small slot perm pattern hB htier)
    (movingPatternBulkEmbedding e slot j₀)
    ((mem_selectedBulkSet _ _).mpr ⟨j₀, rfl⟩) ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
  exact P.bulk_log_weighted_integral_comparison_indexed base
    (selectedBulkSet (movingPatternBulkEmbedding e slot)) (movingPatternBulkEmbedding e slot)
    (fun j => (mem_selectedBulkSet _ _).mpr ⟨j, rfl⟩) childBound pivotBound
    (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternFinBulkData_compensationAbsent e tierB tierC n m t small slot perm pattern hB htier)
    ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout _ _
    (movingPatternFinBulkData_size e t small slot perm pattern hsmall)
    (movingPatternFinBulkData_regular_length e t small slot perm pattern hsmall)
    L U f (fun _ => rfl) logSlots cb Dlog hDlog hloglip rlog hslots
    hQ q a u v hq hqQ ha hu huv hshort hmass

end
end Ostmann

end OAI

end
