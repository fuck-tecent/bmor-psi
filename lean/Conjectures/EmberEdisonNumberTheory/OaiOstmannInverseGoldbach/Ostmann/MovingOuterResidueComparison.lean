import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScaledWordLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalSupportCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAmplitudeEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TotientSqrtBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrozenSpectatorAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimeWordCellGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem primeLogIndex_eq_iff (p h : ℕ) (hp : p.Prime) :
    primeLogIndex p = h ↔ (h : ℝ) < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ (h : ℝ) + 1 := by
  constructor
  · intro heq
    simpa only [heq] using primeLogIndex_bounds p hp
  · intro hh
    have hi := primeLogIndex_bounds p hp
    by_contra heq
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hb : (primeLogIndex p : ℝ) + 1 ≤ h := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hb : (h : ℝ) + 1 ≤ primeLogIndex p := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith


theorem primeLogIndex_filter_shell (a b : ℝ) (D : Finset ℕ) (h : ℕ) :
    ((primeLogCellSet 1 0 a b \ D).filter (fun p => primeLogIndex p = h)) =
      primeLogCellSet 1 0 (max a (h : ℝ)) (min b ((h : ℝ) + 1)) \ D := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff, mem_primeLogCellSet_iff,
    Nat.modEq_one, true_and, Set.mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hp, hlo, hhi⟩, hD⟩, hi⟩
    have hh := (primeLogIndex_eq_iff p h hp).mp hi
    exact ⟨⟨hp, ⟨hlo, hh.1⟩, hhi, hh.2⟩, hD⟩
  · rintro ⟨⟨hp, ⟨hlo, hhl⟩, hhi, hhh⟩, hD⟩
    exact ⟨⟨⟨hp, hlo, hhi⟩, hD⟩, (primeLogIndex_eq_iff p h hp).mpr ⟨hhl, hhh⟩⟩


theorem primeCellWordPrior_lift (P Q : Finset ℕ) (hQP : Q ⊆ P) (h : ℕ) (p : Q) :
    primeSubsetPrior P (Q.filter (fun q => primeLogIndex q = h)) ⟨p, hQP p.property⟩ =
      primeCellWordPrior Q h p := by
  simp only [primeSubsetPrior, Finset.mem_filter, p.property, true_and,
    primeCellWordPrior, finiteCellMass]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReducedFrequencyEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def unitFrequencyEnergy {q : ℕ} [NeZero q] {ι : Type*}
    (A : Finset ι) (a : ι → ZMod q) : ℝ :=
  ∑ u : (ZMod q)ˣ, ‖(A.card : ℂ)⁻¹ * ∑ x ∈ A,
    ZMod.stdAddChar ((u : ZMod q) * a x)‖ ^ 2

theorem unitFrequencyEnergy_nonneg {q : ℕ} [NeZero q] {ι : Type*}
    (A : Finset ι) (a : ι → ZMod q) : 0 ≤ unitFrequencyEnergy A a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem unitFrequencyEnergy_kernel {q : ℕ} [NeZero q] {ι : Type*}
    (A : Finset ι) (a : ι → ZMod q) :
    (unitFrequencyEnergy A a : ℂ) =
      (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ *
        ∑ x ∈ A, ∑ y ∈ A, unitRamanujanKernel q (a x - a y) := by
  have hp (u : (ZMod q)ˣ) :
      ((‖(A.card : ℂ)⁻¹ * ∑ x ∈ A, ZMod.stdAddChar ((u : ZMod q) * a x)‖ ^ 2 : ℝ) : ℂ) =
        (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * ∑ x ∈ A, ∑ y ∈ A,
          ZMod.stdAddChar ((u : ZMod q) * (a x - a y)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_mul, map_inv₀, map_natCast, map_sum, stdAddChar_conj]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [show (u : ZMod q) * (a x - a y) =
      (u : ZMod q) * a x + -((u : ZMod q) * a y) by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [unitFrequencyEnergy, Complex.ofReal_sum]
  simp_rw [hp]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := A)]
  rfl

theorem sum_reducedNumerators_eq_units {q : ℕ} [NeZero q]
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ h ∈ reducedNumerators q, f h) = ∑ u : (ZMod q)ˣ, f (u : ZMod q).val := by
  change (∑ h ∈ reducedResidues q, f h) = _
  rw [← Finset.sum_coe_sort]
  exact ((unitReducedResidueEquiv q).sum_comp (fun a => f a.val)).symm

theorem intervalSetReducedEnergy_eq_unitFrequencyEnergy {M q : ℕ} [NeZero q]
    (A : Finset (Fin M)) (J : ℤ) :
    intervalSetReducedEnergy A J q =
      unitFrequencyEnergy A (fun n => ((J + (n.val : ℤ) : ℤ) : ZMod q)) := by
  unfold intervalSetReducedEnergy unitFrequencyEnergy
  rw [sum_reducedNumerators_eq_units]
  apply Finset.sum_congr rfl
  intro u _
  simp only [intervalSetExponentialSum, sieveAdditivePhase_eq_stdAddChar,
    ZMod.natCast_zmod_val]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/NodeBulkProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

theorem treeLeafProduct_indexed {G : Type*} [CommMonoid G]
    (n : ℕ) (x : TreeLeafIndex n → G) :
    treeLeafProduct n ((treeLeafTupleEquiv G n).symm x) = ∏ i, x i := by
  induction n with
  | zero =>
    change Unit → G at x
    change x () = ∏ i : Unit, x i
    exact (Fintype.prod_subsingleton x ()).symm
  | succ n ih =>
    change (TreeLeafIndex n ⊕ TreeLeafIndex n) → G at x
    change treeLeafProduct n ((treeLeafTupleEquiv G n).symm (fun i => x (.inl i))) *
      treeLeafProduct n ((treeLeafTupleEquiv G n).symm (fun i => x (.inr i))) = _
    rw [ih, ih]
    change _ = ∏ i : TreeLeafIndex n ⊕ TreeLeafIndex n, x i
    exact (Fintype.prod_sum_type x).symm

def childProductsAtPath {G : Type*} [CommMonoid G] :
    (n : ℕ) → TreeLeafTuple G n → List Bool → G × G
  | 0, _, _ => (1, 1)
  | n + 1, x, [] => (treeLeafProduct n x.1, treeLeafProduct n x.2)
  | n + 1, x, b :: path =>
      if b then childProductsAtPath n x.2 path else childProductsAtPath n x.1 path

theorem actualChildProducts_get_path {G : Type*} [CommMonoid G]
    (n : ℕ) (x : TreeLeafTuple G n) (path : List Bool) (hp : path.length < n) :
    (actualChildProducts n x).getD (nodePathIndex n path) (1, 1) =
      childProductsAtPath n x path := by
  induction n generalizing path with
  | zero => simp at hp
  | succ n ih =>
    cases path with
    | nil => rfl
    | cons b path =>
      have hp' : path.length < n := by simpa using hp
      have hidx := nodePathIndex_lt n path hp'
      have hpow := Nat.one_le_two_pow (n := n)
      cases b
      · simp only [nodePathIndex, Bool.false_eq_true, ite_false, actualChildProducts]
        rw [show 1 + nodePathIndex n path = nodePathIndex n path + 1 by omega,
          List.getD_cons_succ, List.getD_append _ _ _ _ (by
            rw [actualChildProducts_length]; exact hidx)]
        exact ih _ path hp'
      · simp only [nodePathIndex, ite_true, actualChildProducts]
        rw [show 2 ^ n + nodePathIndex n path = (2 ^ n - 1 + nodePathIndex n path) + 1 by omega,
          List.getD_cons_succ, List.getD_append_right _ _ _ _ (by
            rw [actualChildProducts_length]; omega), actualChildProducts_length]
        rw [show 2 ^ n - 1 + nodePathIndex n path - (2 ^ n - 1) = nodePathIndex n path by omega]
        exact ih _ path hp'

theorem childProductsAtPath_descend {G : Type*} [CommMonoid G]
    (n : ℕ) (path : List Bool) (x : TreeLeafIndex (n + 1 + path.length) → G) :
    childProductsAtPath (n + 1 + path.length)
      ((treeLeafTupleEquiv G (n + 1 + path.length)).symm x) path =
        (∏ i : TreeLeafIndex n, descendLeafValues path.length (n + 1) (reversePathOfList path) x (.inl i),
         ∏ i : TreeLeafIndex n, descendLeafValues path.length (n + 1) (reversePathOfList path) x (.inr i)) := by
  induction path with
  | nil =>
    change (treeLeafProduct n ((treeLeafTupleEquiv G n).symm (fun i => x (.inl i))),
      treeLeafProduct n ((treeLeafTupleEquiv G n).symm (fun i => x (.inr i)))) = _
    rw [treeLeafProduct_indexed, treeLeafProduct_indexed]
    rfl
  | cons b path ih =>
    cases b
    · change childProductsAtPath (n + 1 + path.length)
        ((treeLeafTupleEquiv G (n + 1 + path.length)).symm (fun i => x (.inl i))) path = _
      rw [ih]
      rfl
    · change childProductsAtPath (n + 1 + path.length)
        ((treeLeafTupleEquiv G (n + 1 + path.length)).symm (fun i => x (.inr i))) path = _
      rw [ih]
      rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem naturalProduct_bulkSlotLeaves {A : Type*} (value : A → ℕ) (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → A) :
    MovingSlotReversal.naturalProduct value (flattenMovingSlots n (bulkSlotLeaves n m slot)) =
      ∏ i, value (slot i) := by
  rw [movingSlotValues_flatten]
  have h : movingSlotValues value n (bulkSlotLeaves n m slot) =
      (treeLeafTupleEquiv ℕ n).symm (fun j => ∏ i : Fin m, value (slot (j, i))) := by
    apply (treeLeafTupleEquiv ℕ n).injective
    funext j
    rw [movingSlotValues_indexed, Equiv.apply_symm_apply]
    simp only [bulkSlotLeaves, Equiv.apply_symm_apply, MovingSlotReversal.naturalProduct,
      List.map_ofFn, List.prod_ofFn]
    rfl
  rw [h, treeLeafProduct_indexed, Fintype.prod_prod_type]

theorem movingTemplate_product {A : Type*} (value : A → ℕ) (n r m : ℕ)
    (y : MovingRegularSlot n r m → A) :
    MovingSlotReversal.naturalProduct (value ∘ y)
      (flattenMovingSlots n (movingTemplateSmall n r m) ++
        flattenMovingSlots n (bulkSlotLeaves n m (movingTemplateBulk n r m))) =
      ∏ i, value (y i) := by
  rw [movingNaturalProduct_append]
  unfold movingTemplateSmall
  rw [naturalProduct_bulkSlotLeaves, naturalProduct_bulkSlotLeaves]
  simp only [MovingRegularSlot, Fintype.prod_prod_type, Fintype.prod_sum_type,
    Function.comp_apply, movingTemplateBulk]
  rw [Finset.prod_mul_distrib]
  rfl


theorem movingRestoreSample_product {A : Type*} (value : A → ℕ) (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) :
    (∏ i, value (movingRestoreSample n r m u y i)) =
      (∏ i, value (u i)) * ∏ i, value (y i) := by
  have h := (movingReverseTemplate n r m).prod_comp
    (fun i => value (movingRestoreSample n r m u y i))
  rw [Fintype.prod_sum_type] at h
  simpa only [movingRestoreSample, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr] using h.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkLogProductLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingBulkListLogWeight_product_lower {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ a, 0 < value a) (outside : List ℕ) (cb cd : ℝ) (bulk : List σ)
    (h : movingBulkListLogWeight value outside cb cd bulk ≠ 0) :
    Real.exp (cb - 1) ≤ (MovingSlotReversal.naturalProduct value bulk : ℝ) := by
  have hw : logCellProfile ((bulk.map (fun a => Real.log (value a : ℝ))).sum - cb) ≠ 0 :=
    left_ne_zero_of_mul h
  have habs : |(bulk.map (fun a => Real.log (value a : ℝ))).sum - cb| < 1 := by
    by_contra hn
    exact hw (logCellProfile_zero_outside _ (not_lt.mp hn))
  have hp : 0 < (MovingSlotReversal.naturalProduct value bulk : ℝ) := by
    exact_mod_cast List.prod_pos (fun p hp => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact hvalue a)
  have hl : Real.log (MovingSlotReversal.naturalProduct value bulk : ℝ) =
      (bulk.map (fun a => Real.log (value a : ℝ))).sum := by
    unfold MovingSlotReversal.naturalProduct
    rw [Nat.cast_list_prod, Real.log_list_prod]
    · simp only [List.map_map, Function.comp_def]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
      exact_mod_cast (hvalue a).ne'
  have hlog : cb - 1 ≤ Real.log (MovingSlotReversal.naturalProduct value bulk : ℝ) := by
    rw [hl]
    linarith [(abs_lt.mp habs).1]
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hp)


theorem movingBulkTreeLogWeight_product_lower {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ a, 0 < value a) (outside : List ℕ) (cb cd : ℝ)
    (n m : ℕ) (slot : TreeLeafIndex n × Fin m → σ)
    (h : treeLeafProduct n (treeLeafMap (movingBulkListLogWeight value outside cb cd) n
      (bulkSlotLeaves n m slot)) ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ i, value (slot i) : ℕ) : ℝ) := by
  have hw : (∏ j : TreeLeafIndex n,
      movingBulkListLogWeight value outside cb cd (List.ofFn (fun i => slot (j, i)))) ≠ 0 := by
    have he : treeLeafMap (movingBulkListLogWeight value outside cb cd) n
        (bulkSlotLeaves n m slot) = (treeLeafTupleEquiv ℝ n).symm
          (fun j => movingBulkListLogWeight value outside cb cd (List.ofFn (fun i => slot (j, i)))) := by
      apply (treeLeafTupleEquiv ℝ n).injective
      funext j
      simp only [treeLeafTupleEquiv_map, bulkSlotLeaves, Equiv.apply_symm_apply]
    rwa [he, treeLeafProduct_indexed] at h
  have hleaf (j : TreeLeafIndex n) : Real.exp (cb - 1) ≤
      ((∏ i : Fin m, value (slot (j, i)) : ℕ) : ℝ) := by
    have hh := movingBulkListLogWeight_product_lower value hvalue outside cb cd
      (List.ofFn (fun i => slot (j, i))) (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
    simpa only [MovingSlotReversal.naturalProduct, List.map_ofFn, List.prod_ofFn, Function.comp_def] using hh
  have hp := Finset.prod_le_prod₀ (fun j (_ : j ∈ (Finset.univ : Finset (TreeLeafIndex n))) =>
    (Real.exp_nonneg (cb - 1))) (fun j _ => hleaf j)
  simpa only [Finset.prod_const, Finset.card_univ, card_treeLeafIndex, ← Real.exp_nat_mul,
    Fintype.prod_prod_type, Nat.cast_prod, Nat.cast_pow] using hp


theorem movingFrequencyCoefficient_log_product_lower {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (hvalue : ∀ a, 0 < value a) (k : ℕ)
    (outside : List ℕ) (cb cd : ℝ) (μ : ℕ → σ → ℝ)
    (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n m : ℕ) (s : ℤ)
    (small : TreeLeafTuple (List σ) n) (slot : TreeLeafIndex n × Fin m → σ)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n (bulkSlotLeaves n m slot), tier i = k)
    (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n s small (bulkSlotLeaves n m slot) XL XR ≠ 0) :
    Real.exp ((2 ^ n : ℕ) * (cb - 1)) ≤ ((∏ i, value (slot i) : ℕ) : ℝ) := by
  rw [movingFrequencyCoefficient_bulk_log value tier k outside cb cd μ hμ childBound
    pivotBound V F φ G n s small (bulkSlotLeaves n m slot) hn hsmall hbulk XL XR] at h
  apply movingBulkTreeLogWeight_product_lower value hvalue outside cb cd n m slot
  exact_mod_cast left_ne_zero_of_mul h


theorem movingFrequencyCoefficient_bulk_log_norm_le {σ : Type} [Fintype σ]
    (value tier : σ → ℕ) (k : ℕ) (outside : List ℕ) (cb cd : ℝ)
    (μ : ℕ → σ → ℝ) (hμ : ∀ j a, μ j a ≠ 0 → tier a = j)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) n)
    (hn : n ≤ k) (hsmall : ∀ i ∈ flattenMovingSlots n small, tier i ≠ k)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, tier i = k) (XL XR : ℕ) :
    ‖movingFrequencyCoefficient value outside μ childBound pivotBound V
      (fun x s => (movingBulkLeafLogWeight value tier k outside cb cd x.data : ℂ) * F x s)
      φ G n s small bulk XL XR‖ ≤
    ‖movingFrequencyCoefficient value outside μ childBound pivotBound V F
      φ G n s small bulk XL XR‖ := by
  rw [movingFrequencyCoefficient_bulk_log value tier k outside cb cd μ hμ
    childBound pivotBound V F φ G n s small bulk hn hsmall hbulk XL XR,
    norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (movingBulkLeafProduct_bounds value outside cb cd n bulk).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (movingBulkLeafProduct_bounds value outside cb cd n bulk).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FiniteRootFibres.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

noncomputable def rootFibreSum {D R : Type*} [Fintype D]
    (root : D → R) (s : R) (F : D → ℂ) : ℂ :=
  ∑ d, if root d = s then F d else 0

theorem sum_rootFibreSum {D R : Type*} [Fintype D] [Fintype R]
    (root : D → R) (F : D → ℂ) :
    (∑ s, rootFibreSum root s F) = ∑ d, F d := by
  unfold rootFibreSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp

theorem rootFibreSum_energy {D R : Type*} [Fintype D] [Fintype R]
    (root : D → R) (F : D → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hF : ∀ d, ‖F d‖ ^ 2 ≤ E) :
    (∑ s, ‖rootFibreSum root s F‖ ^ 2) ≤ (Fintype.card D : ℝ) ^ 2 * E := by
  let c : R → ℝ := fun s => ((Finset.univ.filter fun d => root d = s).card : ℝ)
  have hc (s : R) : 0 ≤ c s := Nat.cast_nonneg _
  have hnorm (s : R) : ‖rootFibreSum root s F‖ ≤ c s * Real.sqrt E := by
    unfold rootFibreSum
    rw [← Finset.sum_filter]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _d ∈ Finset.univ.filter (fun d => root d = s), Real.sqrt E :=
        Finset.sum_le_sum (fun d _ => Real.le_sqrt_of_sq_le (hF d))
      _ = _ := by simp [c]
  have hcount : ∑ s, c s = (Fintype.card D : ℝ) := by
    simp only [c, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [Finset.sum_comm]
    simp
  calc
    _ ≤ ∑ s, (c s * Real.sqrt E) ^ 2 :=
      Finset.sum_le_sum (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm s) 2)
    _ = (∑ s, c s ^ 2) * E := by
      simp only [mul_pow, Real.sq_sqrt hE, Finset.sum_mul]
    _ ≤ (∑ s, c s) ^ 2 * E :=
      mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg (fun s _ => hc s)) hE
    _ = _ := by rw [hcount]

theorem rootFibreSum_pair {D K R : Type*} [Fintype D] [Fintype K] [Fintype R]
    (root : D → R) (root' : K → R) (F : D → ℂ) (G : K → ℂ) :
    (∑ s, rootFibreSum root s F * conj (rootFibreSum root' s G)) =
      ∑ d, ∑ k, if root d = root' k then F d * conj (G k) else 0 := by
  unfold rootFibreSum
  simp only [map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : root d = root' k
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false, map_zero, mul_zero]

theorem rootFibreSum_weighted_pair {D K R X : Type*}
    [Fintype D] [Fintype K] [Fintype R] [Fintype X]
    (root : D → R) (root' : K → R) (μ : X → ℝ)
    (F : D → X → ℂ) (G : K → X → ℂ) :
    (∑ s, ∑ x, (μ x : ℂ) *
      (rootFibreSum root s (fun d => F d x) * conj (rootFibreSum root' s (fun k => G k x)))) =
      ∑ d, ∑ k, if root d = root' k then ∑ x, (μ x : ℂ) * (F d x * conj (G k x)) else 0 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, rootFibreSum_pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : root d = root' k <;> simp only [h, ite_true, ite_false, mul_zero,
    Finset.sum_const_zero]

theorem rootFibreSum_pair_bound {D K R X : Type*}
    [Fintype D] [Fintype K] [Fintype R] [Fintype X]
    (root : D → R) (root' : K → R) (μ : X → ℝ)
    (F : D → X → ℂ) (G : K → X → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hpair : ∀ d k, root d = root' k →
      ‖∑ x, (μ x : ℂ) * (F d x * conj (G k x))‖ ≤ E) :
    ‖∑ s, ∑ x, (μ x : ℂ) *
      (rootFibreSum root s (fun d => F d x) * conj (rootFibreSum root' s (fun k => G k x)))‖ ≤
        (Fintype.card D : ℝ) * Fintype.card K * E := by
  rw [rootFibreSum_weighted_pair]
  calc
    _ ≤ ∑ d, ∑ k, ‖if root d = root' k then
          ∑ x, (μ x : ℂ) * (F d x * conj (G k x)) else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => norm_sum_le _ _)
    _ ≤ ∑ _d : D, ∑ _k : K, E := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro k _
      by_cases h : root d = root' k
      · simpa only [h, ite_true] using hpair d k h
      · simpa only [h, ite_false, norm_zero] using hE
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterKernelRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u
open Filter MeasureTheory
open scoped BigOperators Classical ComplexConjugate SchwartzMap

theorem PublishedProgressionInput.moving_outer_kernel_prime_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
      (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
      (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
      (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal coord : Bool) (fixed : ℝ)
      (Q q a : ℕ), 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v : ℝ, Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 → ∀ c : ℂ,
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      let W := movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
        ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
      2 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget W ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexPrimeInterval q a u v (fun y => c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G
          Jleft Jright diagonal (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
        ∫ y in Set.Ioc u v, (c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
          (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤ Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [P.root_integral_prime_rate C d (2 * movingKernelRootBudget n)] with L hL
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal coord fixed Q q a hQ hq hqQ ha hlog u v hu huv hshort c
  dsimp only
  intro hbudget
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let W := movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
    ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
  let gate := fun x => movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed x) *
    conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed x))
  let w := fun x => c * (giantOuterScalar diagonal : ℂ) * gate x
  have hscalar : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  obtain ⟨S, hS, hroots, hconst⟩ := movingOuterKernel_slice_roots value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal coord fixed
  have hw (x : ℝ) : ‖w x‖ ≤ ‖c‖ * giantOuterScalar diagonal := by
    have hg : ‖gate x‖ ≤ 1 := by
      dsimp only [gate]
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (movingRealGateWeight_norm value (T false) (nodes false) X lo hi _)
        (movingRealGateWeight_norm value (T true) (nodes true) X lo hi _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscalar]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hscalar) hg
  have hc (x y : ℝ) (hcode : rootCellCode S x = rootCellCode S y) : w x = w y :=
    congrArg (c * (giantOuterScalar diagonal : ℂ) * ·) (hconst x y hcode)
  have he (z : ℝ) : w z * smoothPolynomialWeight W z =
      c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
        (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) := by
    rw [movingOuterKernel_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G
      Jleft Jright B D hB hD hφ hlip hout diagonal coord fixed z]
    dsimp only [w, W, gate, movingOuterPolynomialFactors]
    ring
  have h := hL Q q a hQ hq hqQ ha hlog u v hu huv hshort _ W S hS hroots w
    (‖c‖ * giantOuterScalar diagonal) (mul_nonneg (norm_nonneg _) hscalar) hw hc hbudget
  simpa only [he] using h

theorem moving_outer_kernel_integer_bound {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal coord : Bool) (fixed : ℝ)
    (q a : ℕ) (hq : 0 < q) (u v J : ℝ) (huv : u ≤ v) (c : ℂ) :
    let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
    let W := movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
      ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
    ‖complexIntegerInterval q a u v J (fun y => c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G
        Jleft Jright diagonal (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
      ∫ y in Set.Ioc u v, (c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
        (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
        (integerLogDensity q J y : ℂ)‖ ≤
      4 * ((2 * movingKernelRootBudget n : ℕ) : ℝ) * (‖c‖ * giantOuterScalar diagonal) *
        smoothPolynomialBudget W * Real.exp (-J) := by
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let W := movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
    ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
  let gate := fun x => movingRealGateWeight value (T false) (nodes false) X lo hi (movingRealPair coord fixed x) *
    conj (movingRealGateWeight value (T true) (nodes true) X lo hi (movingRealPair coord fixed x))
  let w := fun x => c * (giantOuterScalar diagonal : ℂ) * gate x
  have hscalar : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  obtain ⟨S, hS, hroots, hconst⟩ := movingOuterKernel_slice_roots value hvalue childBound pivotBound
    T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal coord fixed
  have hw (x : ℝ) : ‖w x‖ ≤ ‖c‖ * giantOuterScalar diagonal := by
    have hg : ‖gate x‖ ≤ 1 := by
      dsimp only [gate]
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (movingRealGateWeight_norm value (T false) (nodes false) X lo hi _)
        (movingRealGateWeight_norm value (T true) (nodes true) X lo hi _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscalar]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hscalar) hg
  have hc (x y : ℝ) (hcode : rootCellCode S x = rootCellCode S y) : w x = w y :=
    congrArg (c * (giantOuterScalar diagonal : ℂ) * ·) (hconst x y hcode)
  have he (z : ℝ) : w z * smoothPolynomialWeight W z =
      c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
        (movingRealPair coord fixed z false) (movingRealPair coord fixed z true) := by
    rw [movingOuterKernel_slice_polynomial value T nodes ψ X lo hi hlo hhi φ G
      Jleft Jright B D hB hD hφ hlip hout diagonal coord fixed z]
    dsimp only [w, W, gate, movingOuterPolynomialFactors]
    ring
  have h := root_integral_integer_bound q a hq u v J huv W S hroots w
    (‖c‖ * giantOuterScalar diagonal) (mul_nonneg (norm_nonneg _) hscalar) hw hc
  simp only [he] at h
  apply h.trans
  have hK : ((S.card + 1 : ℕ) : ℝ) ≤ ((2 * movingKernelRootBudget n : ℕ) : ℝ) := by exact_mod_cast hS
  have hn : 0 ≤ 4 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget W * Real.exp (-J) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) hscalar))
      (smoothPolynomialBudget_nonneg W)) (Real.exp_pos _).le
  calc
    _ = ((S.card + 1 : ℕ) : ℝ) *
        (4 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget W * Real.exp (-J)) := by ring
    _ ≤ ((2 * movingKernelRootBudget n : ℕ) : ℝ) *
        (4 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget W * Real.exp (-J)) :=
      mul_le_mul_of_nonneg_right hK hn
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterIntegerRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u
open Filter MeasureTheory
open scoped Classical SchwartzMap

theorem moving_outer_kernel_integer_rate (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
      (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal coord : Bool) (fixed : ℝ)
      (q a : ℕ), 0 < q → ∀ u v J : ℝ, u ≤ v →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → ∀ c : ℂ,
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      let W := movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed)
        (movingCoordinateRight coord fixed) ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal
      2 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget W ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      ‖complexIntegerInterval q a u v J (fun y => c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) -
        ∫ y in Set.Ioc u v, (c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal
          (movingRealPair coord fixed (Real.exp y) false) (movingRealPair coord fixed (Real.exp y) true)) *
          (integerLogDensity q J y : ℂ)‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) := by
  filter_upwards [moving_pair_integer_error_rate n C d] with L hL
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal coord fixed q a hq u v J huv hJ c
  dsimp only
  intro hbudget
  apply (moving_outer_kernel_integer_bound value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi
    φ G Jleft Jright B D hB hD hφ hlip hout diagonal coord fixed q a hq u v J huv c).trans
  convert hL J _ hJ hbudget using 1
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkAbsoluteIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_absolute_integral_bound {J : Type*} [Fintype J]
    (P : PublishedProgressionInput) (Q M : ℕ) [NeZero M]
    (u v : J → ℝ) (hu : ∀ j, 0 < u j)
    (K : BulkIntegrand J) (a : (J → (ZMod M)ˣ) → ℂ) (W A : ℝ)
    (hW : 0 ≤ W) (hK : ∀ y, ‖K y‖ ≤ W)
    (hA : ∀ y : J → ℝ, (∀ j, y j ∈ Set.Ioc (u j) (v j)) →
      (Fintype.card (J → (ZMod M)ˣ) : ℝ)⁻¹ *
        ∑ z, ‖a z * ∏ j, pageGiantWeight P Q M (z j).val.val (y j)‖ ≤ A) :
    ‖∑ z : J → (ZMod M)ˣ, ∫ y, (K.constMul (a z)) y ∂Measure.pi (fun j =>
      primeGiantMeasure P Q M (z j).val.val (u j) (v j))‖ ≤
      (W * A) * ∏ j, ∫ x in Set.Ioc (u j) (v j), (x : ℝ)⁻¹ := by
  let μ : J → Measure ℝ := fun j => volume.restrict (Set.Ioc (u j) (v j))
  have hi (j : J) : Integrable (fun x : ℝ => x⁻¹) (μ j) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (u j) (v j)) :=
      continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le (hu j) hx.1))
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp : Integrable (fun y : J → ℝ => ∏ j, (y j)⁻¹) (Measure.pi μ) :=
    Integrable.fintype_prod hi
  rw [bulk_page_residue_integral P Q (fun _ => M) (fun z j => (z j).val.val) u v hu (fun z => K.constMul (a z))]
  have hb : ∀ᵐ y ∂Measure.pi μ,
      ‖∑ z, (K.constMul (a z)) y *
        ∏ j, (selectedPrimeLogDensity P Q M (z j).val.val (y j) : ℂ)‖ ≤
      (W * A) * ∏ j, (y j)⁻¹ := by
    have hm : ∀ᵐ y ∂Measure.pi μ, ∀ j, y j ∈ Set.Ioc (u j) (v j) :=
      Filter.eventually_all.mpr (fun j =>
        (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [hm] with y hy
    have hny (j : J) : 0 < y j := (hu j).trans (hy j).1
    have he : (∑ z, (K.constMul (a z)) y *
        ∏ j, (selectedPrimeLogDensity P Q M (z j).val.val (y j) : ℂ)) =
        K y * ∑ z, a z * ∏ j, (selectedPrimeLogDensity P Q M (z j).val.val (y j) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change (a z * K y) * _ = _
      ring
    rw [he, bulk_prime_density_haar P Q M y a, norm_mul, norm_mul]
    have hmean : ‖(Fintype.card (J → (ZMod M)ˣ) : ℂ)⁻¹ *
        ∑ z, a z * ∏ j, pageGiantWeight P Q M (z j).val.val (y j)‖ ≤ A := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans (hA y hy)
    have hprod : ‖∏ j, (y j : ℂ)⁻¹‖ = ∏ j, (y j)⁻¹ := by
      rw [norm_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hny j).le]
    rw [hprod, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hK y) hmean (norm_nonneg _) hW)
      (Finset.prod_nonneg fun j _ => inv_nonneg.mpr (hny j).le)
  have hn := norm_integral_le_of_norm_le (hp.const_mul (W * A)) hb
  simpa only [integral_const_mul, integral_fintype_prod_eq_prod] using hn

theorem bulk_absolute_mixture_bound {J C : Type*} [Fintype J] [Fintype C]
    (P : PublishedProgressionInput) (Q M : ℕ) [NeZero M]
    (u v : J → C → ℝ) (hu : ∀ j c, 0 < u j c)
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hmass : ∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2)
    (K : BulkIntegrand J) (a : (J → (ZMod M)ˣ) → ℂ) (W A : ℝ)
    (hW : 0 ≤ W) (hA0 : 0 ≤ A) (hK : ∀ y, ‖K y‖ ≤ W)
    (hA : ∀ y : J → ℝ, (∀ j, 0 ≤ y j) →
      (Fintype.card (J → (ZMod M)ˣ) : ℝ)⁻¹ *
        ∑ z, ‖a z * ∏ j, pageGiantWeight P Q M (z j).val.val (y j)‖ ≤ A) :
    ‖∑ z : J → (ZMod M)ˣ, ∫ y, (K.constMul (a z)) y ∂Measure.pi (fun j =>
      bulkCellMixture (Z j) (fun c => primeGiantMeasure P Q M (z j).val.val (u j c) (v j c)))‖ ≤
      (W * A) * 2 ^ Fintype.card J := by
  let μ := fun (z : J → (ZMod M)ˣ) j c =>
    primeGiantMeasure P Q M (z j).val.val (u j c) (v j c)
  let _ : ∀ z j c, IsFiniteMeasure (μ z j c) := fun z j c =>
    finite_primeGiantMeasure P Q _ _ _ _ (hu j c)
  change ‖∑ z, ∫ y, (K.constMul (a z)) y ∂Measure.pi (fun j => bulkCellMixture (Z j) (μ z j))‖ ≤ _
  rw [bulk_residue_mixture_integral Z hZ μ (fun z => K.constMul (a z))]
  let H := fun j c => ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹
  have hH (j : J) (c : C) : 0 ≤ H j c := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr ((hu j c).trans hx.1).le
  apply bulk_box_sum_bound Z hZ H hH hmass (W * A) (mul_nonneg hW hA0)
  intro c
  exact bulk_absolute_integral_bound P Q M (fun j => u j (c j)) (fun j => v j (c j))
    (fun j => hu j (c j)) K a W A hW hK (fun y hy => hA y (fun j => ((hu j (c j)).trans (hy j).1).le))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenSpectatorNorm.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem movingFieldGiantAmplitude_norm_le {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ℂ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ x, ‖g x‖ ≤ K)
    (D : (ZMod q)ˣ) {n C : ℕ} (T : MovingGiantTree n C)
    (x y : ZMod q) (z : TreeLeafTuple (ZMod q)ˣ n) :
    ‖movingFieldGiantAmplitude g D T x y z‖ ≤ K ^ (2 ^ n) := by
  induction T generalizing x y with
  | leaf s C =>
    simpa only [movingFieldGiantAmplitude, pow_zero, pow_one] using hg _
  | @node n s CL CR u left right ihL ihR =>
    simp only [movingFieldGiantAmplitude]
    split_ifs
    · simpa only [norm_zero] using pow_nonneg hK (2 ^ (n + 1))
    · rw [norm_mul, Complex.norm_conj]
      calc
        _ ≤ K ^ (2 ^ n) * K ^ (2 ^ n) :=
          mul_le_mul (ihL _ _ _) (ihR _ _ _) (norm_nonneg _) (pow_nonneg hK _)
        _ = K ^ (2 ^ (n + 1)) := by
          rw [← pow_add, pow_succ]
          congr 1
          omega

theorem frozenBulkSpectatorPair_norm_le {σ : Type*} {q : ℕ} [Fact q.Prime]
    (base : σ → ℕ) (n m : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (D : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (g : ZMod q → ℂ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ x, ‖g x‖ ≤ K)
    (a : (ZMod q)ˣ × (ZMod q)ˣ) (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ) :
    ‖frozenBulkSpectatorPair base n m t small samples D e g a z‖ ≤ K ^ (2 ^ (n + 1)) := by
  rw [frozenBulkSpectatorPair, norm_mul, Complex.norm_conj]
  calc
    _ ≤ K ^ (2 ^ n) * K ^ (2 ^ n) :=
      mul_le_mul (movingFieldGiantAmplitude_norm_le g K hK hg _ _ _ _ _)
        (movingFieldGiantAmplitude_norm_le g K hK hg _ _ _ _ _) (norm_nonneg _) (pow_nonneg hK _)
    _ = K ^ (2 ^ (n + 1)) := by rw [← pow_add, pow_succ]; congr 1; omega


theorem frozenBulkSpectatorHaar_norm_le {σ : Type*} {q : ℕ} [Fact q.Prime]
    (base : σ → ℕ) (n m : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (D : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (g : ZMod q → ℂ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ x, ‖g x‖ ≤ K)
    (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ) :
    ‖frozenBulkSpectatorHaar base n m t small samples D e g z‖ ≤ K ^ (2 ^ (n + 1)) := by
  let A := (ZMod q)ˣ × (ZMod q)ˣ
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : ‖(Fintype.card A : ℂ)⁻¹ * ∑ a : A,
      frozenBulkSpectatorPair base n m t small samples D e g a z‖ ≤ K ^ (2 ^ (n + 1)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _a : A, K ^ (2 ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          frozenBulkSpectatorPair_norm_le base n m t small samples D e g K hK hg a z))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = K ^ (2 ^ (n + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have hr : ‖(Fintype.card (ZMod q)ˣ : ℂ) / (q : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_one (by exact_mod_cast (Fact.out : q.Prime).pos)).mpr
    exact_mod_cast (ZMod.card_units q ▸ Nat.sub_le q 1)
  rw [frozenBulkSpectatorHaar, norm_mul]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (pow_nonneg hK (2 ^ (n + 1))))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingKernelTransport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical SchwartzMap

theorem measurable_exp_pair_mul (K : ℝ → ℝ → ℂ)
    (hK : Measurable (Function.uncurry K)) (c : ℂ) :
    Measurable (Function.uncurry (fun x y => c * K (Real.exp x) (Real.exp y))) := by
  have he : Measurable (fun z : ℝ × ℝ => (Real.exp z.1, Real.exp z.2)) :=
    (Real.continuous_exp.comp continuous_fst).measurable.prodMk
      (Real.continuous_exp.comp continuous_snd).measurable
  exact measurable_const.mul (hK.comp he)

theorem moving_kernel_pair_transport {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (c : ℂ) (q a b : ℕ) (u v r s : ℝ) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (δ ε : ℝ)
    (hleft : ∀ y, ‖complexPrimeInterval q a u v (fun x =>
      c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y)) -
      ∫ x, c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y) ∂μ‖ ≤ δ)
    (hright : ∀ x, ‖complexPrimeInterval q b r s (fun y =>
      c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y)) -
      ∫ y, c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y) ∂ν‖ ≤ ε) :
    ‖complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v (fun x =>
        c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y))) -
      ∫ x, ∫ y, c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y) ∂ν ∂μ‖ ≤
      δ * reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) + ε * μ.real Set.univ := by
  let H := fun x y => c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y)
  have hbase := measurable_movingRealKernel value T nodes ψ X lo hi hlo hhi φ G B D
    hB hD hφ hlip hout
  have hmeas : Measurable (Function.uncurry H) :=
    measurable_exp_pair_mul (movingRealKernel value T nodes ψ X lo hi hlo hhi φ G) hbase c
  have hnorm (x y : ℝ) : ‖H x y‖ ≤ ‖c‖ *
      ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) := by
    dsimp only [H]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (movingRealKernel_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ _ _) (norm_nonneg _)
  exact prime_pair_integral_transport q a b u v r s μ ν H hmeas _ hnorm δ ε hleft hright

theorem moving_kernel_mixed_transport {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hφ : ∀ x, |φ x| ≤ B)
    (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (c : ℂ) (q a b : ℕ) (u v r s J : ℝ) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (δ ε : ℝ)
    (hleft : ∀ y, ‖complexIntegerInterval q a u v J (fun x =>
      c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y)) -
      ∫ x, c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y) ∂μ‖ ≤ δ)
    (hright : ∀ x, ‖complexPrimeInterval q b r s (fun y =>
      c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y)) -
      ∫ y, c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y) ∂ν‖ ≤ ε) :
    ‖complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v J (fun x =>
        c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y))) -
      ∫ x, ∫ y, c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y) ∂ν ∂μ‖ ≤
      δ * reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) + ε * μ.real Set.univ := by
  let H := fun x y => c * movingRealKernel value T nodes ψ X lo hi hlo hhi φ G (Real.exp x) (Real.exp y)
  have hbase := measurable_movingRealKernel value T nodes ψ X lo hi hlo hhi φ G B D
    hB hD hφ hlip hout
  have hmeas : Measurable (Function.uncurry H) :=
    measurable_exp_pair_mul (movingRealKernel value T nodes ψ X lo hi hlo hhi φ G) hbase c
  have hnorm (x y : ℝ) : ‖H x y‖ ≤ ‖c‖ *
      ((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) := by
    dsimp only [H]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (movingRealKernel_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ _ _) (norm_nonneg _)
  exact mixed_pair_integral_transport q a b u v r s J μ ν H hmeas _ hnorm δ ε hleft hright

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterJointComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

noncomputable def movingOuterVariationBudget (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ) (n : ℕ)
    (B D : ℝ) (diagonal : Bool) : ℝ :=
  (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 *
    ((2 * B + D * (Real.exp 2 - 1)) ^ 2 * (if diagonal then 1 + Real.exp 2 else 2))

theorem PublishedProgressionInput.moving_outer_joint_prime_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
      (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
      (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ),
      (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q a b : ℕ, 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q → b.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 → ∀ c : ℂ,
      2 * (‖c‖ * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v (fun x =>
          c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y))) -
        ∫ x, ∫ y, c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
          ∂primeGiantMeasure P Q q b r s ∂primeGiantMeasure P Q q a u v‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) *
          (reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) + 2) := by
  filter_upwards [P.moving_outer_kernel_prime_rate n C d, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal V hV Q q a b hQ hq hqQ ha hb hlog u v r s hu huv hshort hr hrs hrshort c hbudget
  have hL := hL σ
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let H := fun x y => c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
  let μ := primeGiantMeasure P Q q a u v
  let ν := primeGiantMeasure P Q q b r s
  let err := Real.exp (-Real.exp ((125 / 10000 : ℝ) * L))
  have hu1 : 1 ≤ u := (Real.one_le_exp (by positivity)).trans hu
  have hr1 : 1 ≤ r := (Real.one_le_exp (by positivity)).trans hr
  have : IsFiniteMeasure μ := finite_primeGiantMeasure P Q q a u v (by linarith)
  have : IsFiniteMeasure ν := finite_primeGiantMeasure P Q q b r s (by linarith)
  have hscalar : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  have hsmall (coord : Bool) (fixed : ℝ) :
      2 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget
        (movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
          ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal) ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) :=
    (mul_le_mul_of_nonneg_left (movingOuterPolynomialFactors_budget value T _ _ ψ X lo hi V hlo hhi hV
      φ G Jleft Jright B D hB hD hφ hlip diagonal) (by positivity)).trans hbudget
  have hleft (y : ℝ) : ‖complexPrimeInterval q a u v (fun x => H x y) - ∫ x, H x y ∂μ‖ ≤ err := by
    have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
      diagonal false (Real.exp y) Q q a hQ hq hqQ ha hlog u v hu huv hshort c (hsmall false (Real.exp y))
    rw [primeGiantMeasure_integral P Q q a u v (by linarith)]
    simpa only [H, err, movingRealPair, Bool.false_eq_true, ite_false, topGiantReal, ite_true] using h
  have hright (x : ℝ) : ‖complexPrimeInterval q b r s (H x) - ∫ y, H x y ∂ν‖ ≤ err := by
    have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
      diagonal true (Real.exp x) Q q b hQ hq hqQ hb hlog r s hr hrs hrshort c (hsmall true (Real.exp x))
    rw [primeGiantMeasure_integral P Q q b r s (by linarith)]
    simpa only [H, err, movingRealPair, Bool.false_eq_true, ite_false, topGiantReal, ite_true] using h
  have hmeas := measurable_exp_pair_mul
    (movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal)
    (measurable_movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal) c
  have hnorm (x y : ℝ) : ‖H x y‖ ≤ ‖c‖ *
      (((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 *
        (giantOuterScalar diagonal * (2 * B + D * (Real.exp 2 - 1)) ^ 2 * (if diagonal then 1 + Real.exp 2 else 2))) := by
    dsimp only [H, movingOuterKernel]
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    exact mul_le_mul (movingRealKernelPair_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ _ _)
      (giantOuterWeight_norm φ Jleft Jright B D hB hD hφ hlip hout diagonal _ _) (norm_nonneg _) (by positivity)
  have hpair := prime_pair_integral_transport q a b u v r s μ ν H hmeas _ hnorm err err hleft hright
  have hmass : μ.real Set.univ ≤ 2 := primeGiantMeasure_mass_le_two P Q q a hq u v hu1 huv hshort
  apply hpair.trans
  have hmul := mul_le_mul_of_nonneg_left hmass (Real.exp_pos (-Real.exp ((125 / 10000 : ℝ) * L))).le
  dsimp only [err] at *
  nlinarith

theorem PublishedProgressionInput.moving_outer_joint_mixed_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n)
      (hf : ∀ b, (T b).Frequencies (· ≠ 0)) (ψ : 𝓢(ℝ, ℂ))
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
      (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ),
      (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q a b : ℕ, 2 ≤ Q → 1 ≤ q → q ≤ Q → b.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 → ∀ c : ℂ,
      2 * (‖c‖ * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v J (fun x =>
          c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y))) -
        ∫ x, ∫ y, c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
          ∂primeGiantMeasure P Q q b r s ∂integerGiantMeasure q J u v‖ ≤
        Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) *
          (reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) + Real.exp (v - J)) := by
  filter_upwards [P.moving_outer_kernel_prime_rate n C d, moving_outer_kernel_integer_rate n C d,
    eventually_ge_atTop (0 : ℝ)] with L hL hI hL0
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
    diagonal V hV Q q a b hQ hq hqQ hb hlog u v r s J hJ huv hshort hr hrs hrshort c hbudget
  have hL := hL σ
  have hI := hI σ
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let H := fun x y => c * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
  let μ := integerGiantMeasure q J u v
  let ν := primeGiantMeasure P Q q b r s
  let err := Real.exp (-Real.exp ((125 / 10000 : ℝ) * L))
  have hr1 : 1 ≤ r := (Real.one_le_exp (by positivity)).trans hr
  have : IsFiniteMeasure μ := finite_integerGiantMeasure q J u v
  have : IsFiniteMeasure ν := finite_primeGiantMeasure P Q q b r s (by linarith)
  have hscalar : 0 ≤ giantOuterScalar diagonal := by cases diagonal <;> simp [giantOuterScalar, (Real.exp_pos _).le]
  have hsmall (coord : Bool) (fixed : ℝ) :
      2 * (‖c‖ * giantOuterScalar diagonal) * smoothPolynomialBudget
        (movingOuterPolynomialFactors value T (movingCoordinateLeft coord fixed) (movingCoordinateRight coord fixed)
          ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip diagonal) ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L)) :=
    (mul_le_mul_of_nonneg_left (movingOuterPolynomialFactors_budget value T _ _ ψ X lo hi V hlo hhi hV
      φ G Jleft Jright B D hB hD hφ hlip diagonal) (by positivity)).trans hbudget
  have hleft (y : ℝ) : ‖complexIntegerInterval q a u v J (fun x => H x y) - ∫ x, H x y ∂μ‖ ≤ err := by
    have h := hI value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
      diagonal false (Real.exp y) q a (by omega) u v J huv hJ c (hsmall false (Real.exp y))
    rw [integerGiantMeasure_integral q J u v]
    simpa only [H, err, movingRealPair, Bool.false_eq_true, ite_false, topGiantReal, ite_true] using h
  have hright (x : ℝ) : ‖complexPrimeInterval q b r s (H x) - ∫ y, H x y ∂ν‖ ≤ err := by
    have h := hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout
      diagonal true (Real.exp x) Q q b hQ hq hqQ hb hlog r s hr hrs hrshort c (hsmall true (Real.exp x))
    rw [primeGiantMeasure_integral P Q q b r s (by linarith)]
    simpa only [H, err, movingRealPair, Bool.false_eq_true, ite_false, topGiantReal, ite_true] using h
  have hmeas := measurable_exp_pair_mul
    (movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal)
    (measurable_movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal) c
  have hnorm (x y : ℝ) : ‖H x y‖ ≤ ‖c‖ *
      (((SchwartzMap.seminorm ℝ 0 0 ψ) ^ (2 ^ n) * B ^ (2 ^ n - 1)) ^ 2 *
        (giantOuterScalar diagonal * (2 * B + D * (Real.exp 2 - 1)) ^ 2 * (if diagonal then 1 + Real.exp 2 else 2))) := by
    dsimp only [H, movingOuterKernel]
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    exact mul_le_mul (movingRealKernelPair_norm value T nodes ψ X lo hi hlo hhi φ G B hB hφ _ _)
      (giantOuterWeight_norm φ Jleft Jright B D hB hD hφ hlip hout diagonal _ _) (norm_nonneg _) (by positivity)
  have hpair := mixed_pair_integral_transport q a b u v r s J μ ν H hmeas _ hnorm err err hleft hright
  have hmass : μ.real Set.univ ≤ Real.exp (v - J) :=
    integerGiantMeasure_mass_le q (by omega) J u v huv hshort
  apply hpair.trans
  have hmul := mul_le_mul_of_nonneg_left hmass (Real.exp_pos (-Real.exp ((125 / 10000 : ℝ) * L))).le
  dsimp only [err] at *
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterResidueComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
universe u
open Filter MeasureTheory
open scoped BigOperators Classical SchwartzMap

theorem PublishedProgressionInput.moving_outer_prime_residue_sum_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q : ℕ, 2 ≤ Q → 1 ≤ q → q ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ u → u ≤ v → v ≤ u + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ c : ℕ → ℕ → ℂ,
      (∀ a ∈ reducedResidues q, ∀ b ∈ reducedResidues q,
      2 * (‖c a b‖ * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L))) →
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖(∑ b ∈ reducedResidues q, ∑ a ∈ reducedResidues q,
          complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v (fun x =>
            c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)))) -
        (∑ b ∈ reducedResidues q, ∑ a ∈ reducedResidues q,
          ∫ x, ∫ y, c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
            ∂primeGiantMeasure P Q q b r s ∂primeGiantMeasure P Q q a u v)‖ ≤
        Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_joint_prime_rate n C d,
    giant_residue_sum_error_rate (Real.exp 1 + 2) (by positivity)] with L hL hR
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal V hV
    Q q hQ hq hqQ hlog u v r s hu huv hshort hr hrs hrshort hqlog c hbudget
  have hL := hL σ
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let err := Real.exp (-Real.exp ((125 / 10000 : ℝ) * L))
  have hm (b : ℕ) : reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) ≤ Real.exp 1 :=
    (reciprocalPrimeInterval_le_exp q b r s).trans (Real.exp_le_exp.mpr (by linarith))
  have hpoint (b : ℕ) (hb : b ∈ reducedResidues q) (a : ℕ) (ha : a ∈ reducedResidues q) :
      ‖complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v (fun x =>
          c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y))) -
        ∫ x, ∫ y, c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
          ∂primeGiantMeasure P Q q b r s ∂primeGiantMeasure P Q q a u v‖ ≤ err * (Real.exp 1 + 2) := by
    exact (hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal V hV
      Q q a b hQ hq hqQ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hlog
      u v r s hu huv hshort hr hrs hrshort (c a b) (hbudget a ha b hb)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hm b]) (Real.exp_pos _).le)
  apply (finite_pair_comparison (reducedResidues q) (reducedResidues q) _ _ _ hpoint).trans
  have hc : ((reducedResidues q).card : ℝ) ≤ q := Nat.cast_le.mpr (reducedResidues_card_le q)
  calc
    _ ≤ (q : ℝ) * q * (err * (Real.exp 1 + 2)) := by gcongr
    _ = (q : ℝ) ^ 2 * (Real.exp 1 + 2) * err := by ring
    _ ≤ _ := hR q (by omega) hqlog

theorem PublishedProgressionInput.moving_outer_mixed_residue_sum_rate (P : PublishedProgressionInput)
    (n : ℕ) (C : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type u) (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
      (childBound pivotBound : ℕ → ℕ) (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
      (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
      (_hφ : ∀ x, |φ x| ≤ B) (_hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
      (_hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool) (V : ℝ), (∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) →
      ∀ Q q : ℕ, 2 ≤ Q → 1 ≤ q → q ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ u v r s J : ℝ,
      Real.exp ((49 / 1000 : ℝ) * L) ≤ J → u ≤ v → v ≤ u + 1 → v ≤ J + 1 →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ r → r ≤ s → s ≤ r + 1 →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      ∀ c : ℕ → ℕ → ℂ,
      (∀ a ∈ Finset.range q, ∀ b ∈ reducedResidues q,
      2 * (‖c a b‖ * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ d + C * L * Real.exp ((12 / 1000 : ℝ) * L))) →
      let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
      ‖(∑ b ∈ reducedResidues q, ∑ a ∈ Finset.range q,
          complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v J (fun x =>
            c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)))) -
        (∑ b ∈ reducedResidues q, ∑ a ∈ Finset.range q,
          ∫ x, ∫ y, c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
            ∂primeGiantMeasure P Q q b r s ∂integerGiantMeasure q J u v)‖ ≤
        Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  filter_upwards [P.moving_outer_joint_mixed_rate n C d,
    giant_residue_sum_error_rate (2 * Real.exp 1) (by positivity)] with L hL hR
  intro σ value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal V hV
    Q q hQ hq hqQ hlog u v r s J hJ huv hshort hvJ hr hrs hrshort hqlog c hbudget
  have hL := hL σ
  dsimp only
  let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
  let err := Real.exp (-Real.exp ((125 / 10000 : ℝ) * L))
  have hm (b : ℕ) : reciprocalPrimeInterval q b (Real.exp r) (Real.exp s) ≤ Real.exp 1 :=
    (reciprocalPrimeInterval_le_exp q b r s).trans (Real.exp_le_exp.mpr (by linarith))
  have hpoint (b : ℕ) (hb : b ∈ reducedResidues q) (a : ℕ) (ha : a ∈ Finset.range q) :
      ‖complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v J (fun x =>
          c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y))) -
        ∫ x, ∫ y, c a b * movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal (Real.exp x) (Real.exp y)
          ∂primeGiantMeasure P Q q b r s ∂integerGiantMeasure q J u v‖ ≤ err * (2 * Real.exp 1) := by
    exact (hL value hvalue childBound pivotBound T hf ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal V hV
      Q q a b hQ hq hqQ (Finset.mem_filter.mp hb).2 hlog
      u v r s J hJ huv hshort hr hrs hrshort (c a b) (hbudget a ha b hb)).trans
      (mul_le_mul_of_nonneg_left (by
        have hmass : Real.exp (v - J) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        linarith [hm b]) (Real.exp_pos _).le)
  apply (finite_pair_comparison (reducedResidues q) (Finset.range q) _ _ _ hpoint).trans
  have hc : ((reducedResidues q).card : ℝ) ≤ q := Nat.cast_le.mpr (reducedResidues_card_le q)
  calc
    _ ≤ (q : ℝ) * q * (err * (2 * Real.exp 1)) := by
      simp only [Finset.card_range]
      gcongr
    _ = (q : ℝ) ^ 2 * (2 * Real.exp 1) * err := by ring
    _ ≤ _ := hR q (by omega) hqlog

end Ostmann

end OAI

end
