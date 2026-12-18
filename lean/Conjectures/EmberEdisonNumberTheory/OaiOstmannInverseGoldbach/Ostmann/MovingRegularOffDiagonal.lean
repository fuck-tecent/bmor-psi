import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeRestorationDifference
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialIntervalZero
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTransfer
import Mathlib.Analysis.Real.Sqrt
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DyadicCharacterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkDeletionCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem bulk_deleted_reciprocal_mass_le (S D : Finset ℕ) (T : ℝ)
    (hlow : ∀ q ∈ S, Real.exp T ≤ (q : ℝ)) :
    (∑ q ∈ S ∩ D, (q : ℝ)⁻¹) ≤ (D.card : ℝ) * Real.exp (-T) := by
  calc
    _ ≤ ∑ _q ∈ S ∩ D, Real.exp (-T) := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [Real.exp_neg] using inv_anti₀ (Real.exp_pos T)
        (hlow q (Finset.mem_inter.mp hq).1)
    _ = ((S ∩ D).card : ℝ) * Real.exp (-T) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
      (Real.exp_nonneg _)


theorem bulk_deleted_product_cost {J : Type*} [Fintype J]
    (S D : J → Finset ℕ) (Z : J → ℝ) (H T K : ℝ)
    (hZ0 : ∀ j, 0 ≤ Z j) (hZ : ∀ j, Z j ≤ Real.exp H)
    (hcard : ∀ j, (D j).card ≤ K)
    (hlow : ∀ j q, q ∈ S j → Real.exp T ≤ (q : ℝ))
    (hsmall : (Fintype.card J : ℝ) * K * Real.exp (H - T) ≤ 1) :
    (∏ j, (1 + Z j * ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹)) - 1 ≤
      2 * (Fintype.card J : ℝ) * K * Real.exp (H - T) := by
  let x := fun j => Z j * ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹
  have hx0 (j) : 0 ≤ x j := mul_nonneg (hZ0 j) (Finset.sum_nonneg fun _ _ => by positivity)
  have hx (j) : x j ≤ K * Real.exp (H - T) := by
    have hm := bulk_deleted_reciprocal_mass_le (S j) (D j) T (hlow j)
    have hk : 0 ≤ K := (Nat.cast_nonneg _).trans (hcard j)
    calc
      _ ≤ Real.exp H * ((D j).card * Real.exp (-T)) :=
        mul_le_mul (hZ j) hm (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_nonneg _)
      _ ≤ Real.exp H * (K * Real.exp (-T)) := by gcongr; exact hcard j
      _ = K * Real.exp (H - T) := by rw [Real.exp_sub, Real.exp_neg]; ring
  have hs0 : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => hx0 j
  have hs : (∑ j, x j) ≤ (Fintype.card J : ℝ) * K * Real.exp (H - T) := by
    calc
      _ ≤ ∑ _j : J, K * Real.exp (H - T) := Finset.sum_le_sum fun j _ => hx j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have he := Real.abs_exp_sub_one_le (show |∑ j, x j| ≤ 1 by
    rw [abs_of_nonneg hs0]; exact hs.trans hsmall)
  have hp := Real.prod_one_add_le_exp_sum Finset.univ hx0
  change (∏ j, (1 + x j)) - 1 ≤ _
  have he' : Real.exp (∑ j, x j) - 1 ≤ 2 * ∑ j, x j := by
    rw [abs_of_nonneg hs0] at he
    exact (le_abs_self _).trans he
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplatePrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingRestoreSample {A : Type*} (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) :
    MovingRegularSlot n (4 + r) m → A :=
  Sum.elim u y ∘ (movingReverseTemplate n r m).symm

@[simp] theorem movingRestoreSample_compensation {A : Type*} (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A)
    (i : TreeLeafIndex n × Fin 4) :
    movingRestoreSample n r m u y (i.1, .inl (Fin.castAdd r i.2)) = u i := by
  change Sum.elim u y ((movingReverseTemplate n r m).symm
    (movingReverseTemplate n r m (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem movingRestoreSample_small {A : Type*} (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A)
    (j : TreeLeafIndex n) (i : Fin r) :
    movingRestoreSample n r m u y (j, .inl (Fin.natAdd 4 i)) = y (j, .inl i) := by
  change Sum.elim u y ((movingReverseTemplate n r m).symm
    (movingReverseTemplate n r m (.inr (j, .inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem movingRestoreSample_bulk {A : Type*} (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A)
    (i : TreeLeafIndex n × Fin m) :
    movingRestoreSample n r m u y (movingTemplateBulk n (4 + r) m i) =
      y (movingTemplateBulk n r m i) := by
  rw [← movingReverseTemplate_bulk n r m i]
  change Sum.elim u y ((movingReverseTemplate n r m).symm
    (movingReverseTemplate n r m (.inr (movingTemplateBulk n r m i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl


theorem movingReverseTemplate_average {A : Type*} [Fintype A] (n r m : ℕ)
    (ν : MovingRegularSlot n (4 + r) m → A → ℝ)
    (F : (MovingRegularSlot n (4 + r) m → A) → ℂ) :
    (∑ x, ((∏ i, ν i (x i) : ℝ) : ℂ) * F x) =
      ∑ u : TreeLeafIndex n × Fin 4 → A,
        ((∏ i, ν (movingReverseTemplate n r m (.inl i)) (u i) : ℝ) : ℂ) *
        ∑ y : MovingRegularSlot n r m → A,
          ((∏ i, ν (movingReverseTemplate n r m (.inr i)) (y i) : ℝ) : ℂ) *
          F (movingRestoreSample n r m u y) := by
  have hr := finite_prior_reindex (movingReverseTemplate n r m) ν F
  simp only [finite_univ_canonical] at hr ⊢
  rw [← hr]
  let e := Equiv.sumArrowEquivProdArrow (TreeLeafIndex n × Fin 4) (MovingRegularSlot n r m) A
  have he := e.symm.sum_comp (fun x =>
    ((∏ i, ν (movingReverseTemplate n r m i) (x i) : ℝ) : ℂ) *
      F (x ∘ (movingReverseTemplate n r m).symm))
  simp only [finite_univ_canonical] at he ⊢
  rw [← he]
  have hs := Fintype.sum_prod_type (fun x :
      (TreeLeafIndex n × Fin 4 → A) × (MovingRegularSlot n r m → A) =>
    ((∏ i, ν (movingReverseTemplate n r m i) (e.symm x i) : ℝ) : ℂ) *
      F (e.symm x ∘ (movingReverseTemplate n r m).symm))
  simp only [finite_univ_canonical] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hp := Fintype.prod_sum_type (fun i :
      (TreeLeafIndex n × Fin 4) ⊕ MovingRegularSlot n r m =>
    ν (movingReverseTemplate n r m i) (e.symm (u, y) i))
  simp only [finite_univ_canonical] at hp
  rw [hp]
  simp only [e, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, Complex.ofReal_mul]
  change _ * F (movingRestoreSample n r m u y) = _
  ring


def movingTemplateCompensationEquiv (A : Type*) (n : ℕ) :
    TreeLeafTuple (Fin 4 → A) n ≃ (TreeLeafIndex n × Fin 4 → A) :=
  (treeLeafTupleEquiv (Fin 4 → A) n).trans (Equiv.curry (TreeLeafIndex n) (Fin 4) A).symm

theorem movingTemplateCompensationEquiv_prior {A : Type*}
    (μ : A → ℝ) (n : ℕ) (a : TreeLeafTuple (Fin 4 → A) n) :
    (∏ i, μ (movingTemplateCompensationEquiv A n a i)) = movingCompensationPrior μ n a := by
  rw [movingCompensationPrior_indexed, Fintype.prod_prod_type]
  rfl

theorem movingReverseTemplate_compensation_average {A : Type*} [Fintype A] (n r m : ℕ)
    (ν : MovingRegularSlot n (4 + r) m → A → ℝ) (μ : A → ℝ)
    (hμ : ∀ i a, ν (movingReverseTemplate n r m (.inl i)) a = μ a)
    (F : (MovingRegularSlot n (4 + r) m → A) → ℂ) :
    (∑ x, ((∏ i, ν i (x i) : ℝ) : ℂ) * F x) =
      ∑ a : TreeLeafTuple (Fin 4 → A) n, (movingCompensationPrior μ n a : ℂ) *
        ∑ y : MovingRegularSlot n r m → A,
          ((∏ i, ν (movingReverseTemplate n r m (.inr i)) (y i) : ℝ) : ℂ) *
            F (movingRestoreSample n r m (movingTemplateCompensationEquiv A n a) y) := by
  rw [movingReverseTemplate_average]
  simp_rw [hμ]
  have he := (movingTemplateCompensationEquiv A n).sum_comp (fun u =>
    ((∏ i, μ (u i) : ℝ) : ℂ) *
      ∑ y : MovingRegularSlot n r m → A,
        ((∏ i, ν (movingReverseTemplate n r m (.inr i)) (y i) : ℝ) : ℂ) *
          F (movingRestoreSample n r m u y))
  simp only [finite_univ_canonical] at he ⊢
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  have hp := movingTemplateCompensationEquiv_prior μ n a
  simp only [finite_univ_canonical] at hp
  rw [hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateLeaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem treeLeafTupleEquiv_append_slots {A : Type*} (n : ℕ)
    (x y : TreeLeafTuple (List A) n) (j : TreeLeafIndex n) :
    treeLeafTupleEquiv (List A) n (appendMovingSlotLeaves n x y) j =
      treeLeafTupleEquiv (List A) n x j ++ treeLeafTupleEquiv (List A) n y j := by
  induction n with
  | zero => rfl
  | succ n ih => cases j with
    | inl j => exact ih x.1 y.1 j
    | inr j => exact ih x.2 y.2 j

theorem treeLeafTupleEquiv_compensation_slots {A : Type*} (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → A) n) (j : TreeLeafIndex n) :
    treeLeafTupleEquiv (List A) n (movingCompensationSlots n a) j =
      List.ofFn (treeLeafTupleEquiv (Fin 4 → A) n a j) := by
  induction n with
  | zero => rfl
  | succ n ih => cases j with
    | inl j => exact ih a.1 j
    | inr j => exact ih a.2 j


theorem movingRestoreSample_small_leaves {A : Type*} (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) :
    treeLeafMap (List.map (movingRestoreSample n r m u y)) n (movingTemplateSmall n (4 + r) m) =
      appendMovingSlotLeaves n
        (movingCompensationSlots n ((treeLeafTupleEquiv (Fin 4 → A) n).symm
          (fun j i => u (j, i))))
        (treeLeafMap (List.map y) n (movingTemplateSmall n r m)) := by
  apply (treeLeafTupleEquiv (List A) n).injective
  funext j
  rw [treeLeafTupleEquiv_map, treeLeafTupleEquiv_append_slots,
    treeLeafTupleEquiv_compensation_slots, Equiv.apply_symm_apply,
    treeLeafTupleEquiv_map]
  simp only [movingTemplateSmall, bulkSlotLeaves, Equiv.apply_symm_apply, List.map_ofFn]
  rw [List.ofFn_add]
  change (List.ofFn (fun i : Fin 4 =>
      movingRestoreSample n r m u y (j, .inl (Fin.castAdd r i)))) ++
    (List.ofFn (fun i : Fin r =>
      movingRestoreSample n r m u y (j, .inl (Fin.natAdd 4 i)))) = _
  simp only [movingRestoreSample_small]
  rfl

theorem movingRestoreSample_bulk_leaves {A : Type*} (n r m : ℕ)
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) :
    treeLeafMap (List.map (movingRestoreSample n r m u y)) n
        (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m)) =
      treeLeafMap (List.map y) n (bulkSlotLeaves n m (movingTemplateBulk n r m)) := by
  rw [bulkSlotLeaves_map, bulkSlotLeaves_map]
  congr 1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTransferSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem moving_reconstructed_node_valid {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (x : MovingSlotState σ) (I : Finset ℕ) (s v w : ℤ) (V : ℕ)
    (hI : ∀ p ∈ I, 0 < p)
    (h : validTransferredPivot I
      (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ))
      (s * x.compensation value))
    (hV : s.natAbs ≤ V)
    (hlarge : ∀ q, q.Prime → q ∣ x.rightProduct value → V < q)
    (hpivot : ∀ p ∈ I, p * x.compensation value ≤ pivotBound x.depth)
    (hv : v.natAbs ≤ childBound x.depth) (hw : w.natAbs ≤ childBound x.depth)
    (hgap : 2 * pivotBound x.depth * childBound x.depth < x.rightProduct value)
    (hunit : ∀ p ∈ I, (p * x.compensation value).Coprime w.natAbs) :
    let p := reconstructedPivot
      (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ))
      (s * x.compensation value)
    ValidTransferNode (movingSlotSystem value childBound pivotBound) x s v w
      (p * x.compensation value) ∧ 0 < x.compensation value := by
  dsimp only
  let p := reconstructedPivot
    (v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ))
    (s * x.compensation value)
  have hs : s ≠ 0 := left_ne_zero_of_mul h.1
  have hU : 0 < x.compensation value := Nat.pos_of_ne_zero (by
    intro hz
    exact h.1 (by simp only [hz, Nat.cast_zero, mul_zero]))
  have hR := large_prime_factors_coprime_frequency (x.rightProduct value) s hs
    (fun q hq hd => hV.trans_lt (hlarge q hq hd))
  have hRu : IsCoprime s (x.rightProduct value : ℤ) := by
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
      using hR.symm
  have he := validTransferredPivot_equation I _ _ h
  refine ⟨⟨hs, hRu, ?_, Nat.mul_pos (hI p h.2.2.2) hU,
    hpivot p h.2.2.2, hv, hw, hgap, hunit p h.2.2.2⟩, hU⟩
  change v * (x.rightProduct value : ℤ) - w * (x.leftProduct value : ℤ) =
    s * ((p * x.compensation value : ℕ) : ℤ)
  rw [Nat.cast_mul]
  calc
    _ = (s * (x.compensation value : ℤ)) * (p : ℤ) := he
    _ = _ := by ring


theorem pairwise_coprime_merge_shared (A B Y : List ℕ)
    (hA : (A ++ Y).Pairwise Nat.Coprime)
    (hB : (B ++ Y).Pairwise Nat.Coprime) (hAB : A.prod.Coprime B.prod) :
    (A ++ B ++ Y).Pairwise Nat.Coprime := by
  obtain ⟨hAA, hYY, hAY⟩ := List.pairwise_append.mp hA
  obtain ⟨hBB, _, hBY⟩ := List.pairwise_append.mp hB
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨hAA, hBB, ?_⟩, hYY, ?_⟩
  · intro a ha b hb
    exact (Nat.coprime_list_prod_right_iff.mp
      (Nat.coprime_list_prod_left_iff.mp hAB a ha)) b hb
  · intro a ha y hy
    rcases List.mem_append.mp ha with ha | ha
    · exact hAY a ha y hy
    · exact hBY a ha y hy


theorem moving_transferred_current_pairwise {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ}
    (s : ℤ) (CL CR u : List σ) (l r : MovingSlotData σ n) (XL XR P : ℕ)
    (hs : s ≠ 0) (v w : ℤ)
    (hrel : v * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
      w * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ) = s * P)
    (hleft : ((XL :: CL.map value) ++ outside).Pairwise Nat.Coprime)
    (hright : ((XR :: CR.map value) ++ outside).Pairwise Nat.Coprime)
    (hsmall : ∀ q, q.Prime → q ∣ XL * MovingSlotReversal.naturalProduct value CL →
      q ∣ XR * MovingSlotReversal.naturalProduct value CR → s.natAbs < q)
    (hunit : (XL * MovingSlotReversal.naturalProduct value CL).Coprime P) :
    ((MovingSlotData.node s CL CR u l r).currentSlots value XL XR ++ outside).Pairwise
      Nat.Coprime := by
  have hLR := transferred_products_coprime
    (XL * MovingSlotReversal.naturalProduct value CL)
    (XR * MovingSlotReversal.naturalProduct value CR) v w s P hs hrel hsmall
    (common_prime_pivot_unit P _ _ hunit)
  have hp := pairwise_coprime_merge_shared (XL :: CL.map value) (XR :: CR.map value)
    outside hleft hright (by simpa only [List.prod_cons, MovingSlotReversal.naturalProduct]
      using hLR)
  have he : ((XL :: CL.map value) ++ (XR :: CR.map value) ++ outside).Perm
      ((MovingSlotData.node s CL CR u l r).currentSlots value XL XR ++ outside) := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [MovingSlotData.currentSlots, MovingSlotData.regularSlots, List.map_append,
      List.count_cons, List.count_append]
    omega
  exact (he.pairwise_iff (R := Nat.Coprime) (fun h => h.symm)).mp hp


theorem moving_local_support_of_large {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (XL XR : ℕ)
    (hp : (T.currentSlots value XL XR ++ outside).Pairwise Nat.Coprime)
    (hf : T.Frequencies (fun s => s ≠ 0 ∧
      ∀ q, q.Prime → q ∣ XL * XR → s.natAbs < q)) :
    movingLocalSupport value outside ⟨n, T, XL, XR⟩ := by
  have cast_coprime {a b : ℕ} (h : a.Coprime b) : IsCoprime (a : ℤ) (b : ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa only [Int.gcd_natCast_natCast] using h)
  have giant_frequency (X : ℕ) (hX : X ∣ XL * XR) :
      IsCoprime (X : ℤ) T.frequencyProduct := by
    apply (T.frequencies_isCoprime (X : ℤ)).mp
    apply hf.mono
    intro s hs
    have hu := large_prime_factors_coprime_frequency X s hs.1
      (fun q hq hqd => hs.2 q hq (hqd.trans hX))
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using hu
  have hXL := giant_frequency XL (dvd_mul_right XL XR)
  have hXR := giant_frequency XR (dvd_mul_left XR XL)
  have hpair := hp
  change (XL :: XR :: (T.regularSlots.map value ++ outside)).Pairwise Nat.Coprime at hpair
  obtain ⟨hL, htail⟩ := List.pairwise_cons.mp hpair
  obtain ⟨hR, _⟩ := List.pairwise_cons.mp htail
  have hLreg : XL.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro a ha
    exact hL a (List.mem_cons_of_mem XR (List.mem_append_left outside ha))
  have hRreg : XR.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro a ha
    exact hR a (List.mem_append_left outside ha)
  have hLout : XL.Coprime outside.prod := Nat.coprime_list_prod_right_iff.mpr
    (fun a ha => hL a (List.mem_cons_of_mem XR (List.mem_append_right _ ha)))
  have hRout : XR.Coprime outside.prod := Nat.coprime_list_prod_right_iff.mpr
    (fun a ha => hR a (List.mem_append_right _ ha))
  exact ⟨hp, hXL, hXR, cast_coprime hLreg, cast_coprime hRreg,
    cast_coprime hLout, cast_coprime hRout⟩


theorem moving_local_support_prime_giants {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (XL XR V : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime) (hVL : V < XL) (hVR : V < XR)
    (hp : (T.currentSlots value XL XR ++ outside).Pairwise Nat.Coprime)
    (hf : T.Frequencies (fun s => s ≠ 0 ∧ s.natAbs ≤ V)) :
    movingLocalSupport value outside ⟨n, T, XL, XR⟩ := by
  apply moving_local_support_of_large value outside T XL XR hp
  apply hf.mono
  intro s hs
  refine ⟨hs.1, ?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · have he : q = XL := ((Nat.dvd_prime hXL).mp hd).resolve_left hq.ne_one
    exact he ▸ hs.2.trans_lt hVL
  · have he : q = XR := ((Nat.dvd_prime hXR).mp hd).resolve_left hq.ne_one
    exact he ▸ hs.2.trans_lt hVR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeRootGuard.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem MovingSlotData.Follows.frequencies {σ : Type*} {n : ℕ}
    {T : MovingSlotData σ n} {t : FrequencyTree ℤ n} (hT : T.Follows t)
    (P : ℤ → Prop) (h : ∀ s ∈ allFrequencyList n t, P s) : T.Frequencies P := by
  induction T with
  | leaf s regular => exact h s (by simpa only [allFrequencyList, hT, List.mem_singleton])
  | node s CL CR U left right ihL ihR =>
    refine ⟨h s (by simp only [allFrequencyList, List.mem_cons, hT.1, true_or]), ?_, ?_⟩
    · exact ihL hT.2.1 (fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
    · exact ihR hT.2.2 (fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))

theorem movingFrequencySkeleton_follows (σ : Type*) (n : ℕ) (t : FrequencyTree ℤ n) :
    (movingFrequencySkeleton σ n t).Follows t := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨rfl, ih t.2.1, ih t.2.2⟩

theorem movingRootState_prime_support_iff {σ : Type*}
    (value : σ → ℕ) (outside : List ℕ) (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (CL CR U : List σ) (XL XR V : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime) (hVL : V < XL) (hVR : V < XR)
    (hf : ∀ s ∈ allFrequencyList (n + 1) t, s ≠ 0 ∧ s.natAbs ≤ V) :
    movingLocalSupport value outside (movingRootState n t CL CR U XL XR) ↔
      (XL :: XR :: ((CL ++ CR).map value ++ outside)).Pairwise Nat.Coprime := by
  constructor
  · exact fun h => h.1
  · intro hp
    apply moving_local_support_prime_giants value outside
      (movingRootState n t CL CR U XL XR).data XL XR V hXL hXR hVL hVR hp
    apply MovingSlotData.Follows.frequencies
      (T := (movingRootState n t CL CR U XL XR).data) (t := t) _ _ hf
    exact ⟨rfl, movingFrequencySkeleton_follows σ n t.2.1,
      movingFrequencySkeleton_follows σ n t.2.2⟩


theorem movingRootState_prime_guard_product {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (hs : s ≠ 0) (hsV : s.natAbs ≤ V (n + 1))
    (l r : ScheduledFrequencyIndex V n)
    (small bulk : TreeLeafTuple (List σ) (n + 1))
    (a : TreeLeafTuple (Fin 4 → σ) n) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR) (C : ℂ) (guard : Prop) :
    let u := movingCompensationSlots n a
    let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
    let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
    let t := (s, scheduledFrequencyHistory V n l, scheduledFrequencyHistory V n r)
    let x := movingRootState n t CL CR (flattenMovingSlots n u) XL XR
    let p := reconstructedPivot
      (frequencyRoot n t.2.1 * (x.rightProduct value : ℤ) -
        frequencyRoot n t.2.2 * (x.leftProduct value : ℤ)) (s * x.compensation value)
    let L := movingSupportedSampledWeight value outside μ childBound pivotBound F
      (movingOriginalNode value childBound pivotBound φ G) n t.2.1
      (appendMovingSlotLeaves n u small.1) bulk.1 p XL
    let R := movingSupportedSampledWeight value outside μ childBound pivotBound F
      (movingOriginalNode value childBound pivotBound φ G) n t.2.2
      (appendMovingSlotLeaves n u small.2) bulk.2 p XR
    (if movingLocalSupport value outside x ∧ guard then C * L * star R else 0) =
      (if (XL :: XR :: ((CL ++ CR).map value ++ outside)).Pairwise Nat.Coprime ∧ guard
        then C * L * star R else 0) := by
  dsimp only
  by_cases hl : ∀ z ∈ allFrequencyList n (scheduledFrequencyHistory V n l), z ≠ 0
  · by_cases hr : ∀ z ∈ allFrequencyList n (scheduledFrequencyHistory V n r), z ≠ 0
    · have hf : ∀ z ∈ allFrequencyList (n + 1)
          (s, scheduledFrequencyHistory V n l, scheduledFrequencyHistory V n r),
          z ≠ 0 ∧ z.natAbs ≤ V (n + 1) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hs, hsV⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact ⟨hl z hz, (scheduledFrequencyHistory_all_bound V hV n l z hz).trans
              (hV (Nat.le_succ n))⟩
          · exact ⟨hr z hz, (scheduledFrequencyHistory_all_bound V hV n r z hz).trans
              (hV (Nat.le_succ n))⟩
      rw [movingRootState_prime_support_iff value outside n _ _ _ _ XL XR (V (n + 1))
        hXL hXR hVL hVR hf]
      split_ifs <;> rfl
    · simp only [movingSupportedSampledWeight_zero_frequency value outside μ childBound
        pivotBound F _ hF n _ _ _ _ _ hr, star_zero, mul_zero, ite_self]
  · simp only [movingSupportedSampledWeight_zero_frequency value outside μ childBound
      pivotBound F _ hF n _ _ _ _ _ hl, mul_zero, zero_mul, ite_self]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeNodeFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingNodeArithmeticGuard (N B LH RH : ℕ) (s v w : ℤ) (P : ℕ) : Prop :=
  s ≠ 0 ∧ IsCoprime s (RH : ℤ) ∧ v * RH - w * LH = s * P ∧
    0 < P ∧ P ≤ B ∧ v.natAbs ≤ N ∧ w.natAbs ≤ N ∧
    2 * B * N < RH ∧ P.Coprime w.natAbs

theorem movingRootState_arithmetic_guard {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1)) (CL CR u : List σ)
    (XL XR P : ℕ) (s v w : ℤ) :
    ValidTransferNode (movingSlotSystem value childBound pivotBound)
      (movingRootState n t CL CR u XL XR) s v w P ↔
    movingNodeArithmeticGuard (childBound (n + 1)) (pivotBound (n + 1))
      (XL * MovingSlotReversal.naturalProduct value CL)
      (XR * MovingSlotReversal.naturalProduct value CR) s v w P := by
  constructor
  · intro h
    exact ⟨h.root_ne_zero, h.root_unit, h.relation, h.pivot_pos, h.pivot_bound,
      h.left_bound, h.right_bound, h.range_gap, h.pivot_unit⟩
  · rintro ⟨hs, hu, he, hp, hB, hv, hw, hgap, hunit⟩
    exact ⟨hs, hu, he, hp, hB, hv, hw, hgap, hunit⟩

noncomputable def movingTopPivot {σ : Type*} (value : σ → ℕ)
    (CL CR u : List σ) (XL XR : ℕ) (s v w : ℤ) : ℕ :=
  reconstructedPivot
    (v * (XR * MovingSlotReversal.naturalProduct value CR : ℕ) -
      w * (XL * MovingSlotReversal.naturalProduct value CL : ℕ))
    (s * MovingSlotReversal.naturalProduct value u)


noncomputable def movingPrimeNodeFactor {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (CL CR u : List σ) (XL XR : ℕ) (s v w : ℤ) : ℂ :=
  let U := MovingSlotReversal.naturalProduct value u
  let p := movingTopPivot value CL CR u XL XR s v w
  if (XL :: XR :: ((CL ++ CR).map value ++ outside)).Pairwise Nat.Coprime ∧
      (movingNodeArithmeticGuard (childBound (n + 1)) (pivotBound (n + 1))
        (XL * MovingSlotReversal.naturalProduct value CL)
        (XR * MovingSlotReversal.naturalProduct value CR) s v w (p * U) ∧ 0 < U)
    then ((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) else 0


theorem movingPrimeNodeFactor_term {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (hs : s ≠ 0) (hsV : s.natAbs ≤ V (n + 1))
    (l r : ScheduledFrequencyIndex V n)
    (small bulk : TreeLeafTuple (List σ) (n + 1))
    (a : TreeLeafTuple (Fin 4 → σ) n) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR) :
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
    let L := movingSupportedSampledWeight value outside μ childBound pivotBound F
      (movingOriginalNode value childBound pivotBound φ G) n t.2.1
      (appendMovingSlotLeaves n u small.1) bulk.1 p XL
    let R := movingSupportedSampledWeight value outside μ childBound pivotBound F
      (movingOriginalNode value childBound pivotBound φ G) n t.2.2
      (appendMovingSlotLeaves n u small.2) bulk.2 p XR
    (if movingLocalSupport value outside x ∧
        (ValidTransferNode (movingSlotSystem value childBound pivotBound) x s v w (p * U) ∧
          0 < U) then (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) * L * star R else 0) =
      movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR
        (flattenMovingSlots n u) XL XR s v w * L * star R := by
  intro u CL CR t x U v w p L R
  have h := movingRootState_prime_guard_product value outside μ childBound pivotBound V hV F hF
    φ G n s hs hsV l r small bulk a XL XR hXL hXR hVL hVR
    ((((U : ℝ) * φ (Real.log p - G (n + 1))) : ℝ) : ℂ)
    (ValidTransferNode (movingSlotSystem value childBound pivotBound) x s v w (p * U) ∧ 0 < U)
  calc
    _ = (if (XL :: XR :: ((CL ++ CR).map value ++ outside)).Pairwise Nat.Coprime ∧
        (ValidTransferNode (movingSlotSystem value childBound pivotBound) x s v w (p * U) ∧
          0 < U) then ((((U : ℝ) * φ (Real.log p - G (n + 1))) : ℝ) : ℂ) * L * star R
        else 0) := by
      convert h using 1 <;> split_ifs <;> rfl
    _ = _ := by
      simp only [x, movingRootState_arithmetic_guard]
      unfold movingPrimeNodeFactor movingTopPivot
      dsimp only [x, U, p, v, w, t, movingRootState, MovingSlotState.compensation,
        MovingSlotState.leftProduct, MovingSlotState.rightProduct]
      simp only [ite_mul, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeCoefficientNode.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingFrequencyCoefficient_zero {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ)
    (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      n 0 small bulk XL XR = 0 := by
  unfold movingFrequencyCoefficient
  apply Finset.sum_eq_zero
  intro t _
  apply movingSupportedSampledWeight_zero_frequency value outside μ childBound pivotBound
    F _ hF n _ small bulk XL XR
  intro h
  apply h 0
  · cases n with
    | zero => exact List.mem_singleton_self _
    | succ n => exact List.mem_cons_self
  · rfl


theorem movingFrequencyCoefficient_prime_node {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (hV : Monotone V)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (hs : s ≠ 0) (hsV : s.natAbs ≤ V (n + 1))
    (small bulk : TreeLeafTuple (List σ) (n + 1)) (XL XR : ℕ)
    (hXL : XL.Prime) (hXR : XR.Prime)
    (hVL : V (n + 1) < XL) (hVR : V (n + 1) < XR) :
    movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      (n + 1) s small bulk XL XR =
      ∑ a : TreeLeafTuple (Fin 4 → σ) n, (movingCompensationPrior (μ n) n a : ℂ) *
        ∑ v : transferFrequencyRange (V n), ∑ w : transferFrequencyRange (V n),
          let u := movingCompensationSlots n a
          let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
          let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
          let p := movingTopPivot value CL CR (flattenMovingSlots n u) XL XR s v.val w.val
          movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR
              (flattenMovingSlots n u) XL XR s v.val w.val *
            movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n v.val
              (appendMovingSlotLeaves n u small.1) bulk.1 p XL *
            star (movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n w.val
              (appendMovingSlotLeaves n u small.2) bulk.2 p XR) := by
  rw [movingFrequencyCoefficient_node]
  simp_rw [movingPrimeNodeFactor_term value outside μ childBound pivotBound V hV F hF
    φ G n s hs hsV _ _ small bulk _ XL XR hXL hXR hVL hVR]
  conv_lhs =>
    arg 2
    ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← Finset.mul_sum]
  let u := movingCompensationSlots n a
  let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
  let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
  let P := fun v w : ℤ => movingTopPivot value CL CR (flattenMovingSlots n u) XL XR s v w
  let W := fun v w : ℤ => movingPrimeNodeFactor value outside childBound pivotBound φ G n
    CL CR (flattenMovingSlots n u) XL XR s v w
  let L := fun v w t => movingSupportedSampledWeight value outside μ childBound pivotBound F
    (movingOriginalNode value childBound pivotBound φ G) n t
    (appendMovingSlotLeaves n u small.1) bulk.1 (P v w) XL
  let R := fun v w t => movingSupportedSampledWeight value outside μ childBound pivotBound F
    (movingOriginalNode value childBound pivotBound φ G) n t
    (appendMovingSlotLeaves n u small.2) bulk.2 (P v w) XR
  have h := scheduledFrequency_bilinear_sum V n W L R
  unfold movingFrequencyCoefficient
  apply congrArg (fun z : ℂ => (movingCompensationPrior (μ n) n a : ℂ) * z)
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCoefficientSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingFullSupport_local {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ)
    (h : movingFullSupport value outside T XL XR) :
    movingLocalSupport value outside ⟨n, T, XL, XR⟩ := by
  cases T with
  | leaf => exact h
  | node => exact ⟨h.1.1, h.2.1⟩


theorem movingSupportedSampledWeight_nonzero_support {σ : Type*} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (E : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (XL XR : ℕ)
    (h : movingSupportedSampledWeight value outside μ childBound pivotBound F E
      n t small bulk XL XR ≠ 0) :
    ∃ a : MovingSampleSlots σ n,
      movingFullSupport value outside (buildMovingSlotData n t small bulk a) XL XR := by
  rw [movingSupportedSampledWeight_eq, movingCompensatedAverage] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ht : movingSupportedSampleTerm value outside childBound pivotBound F E
      n t small bulk XL XR a ≠ 0 := by
    intro hz
    exact ha (by rw [hz, mul_zero])
  unfold movingSupportedSampleTerm movingSupportedWeight at ht
  refine ⟨a, ?_⟩
  by_contra hs
  exact ht (ite_eq_right hs)


theorem movingFrequencyCoefficient_nonzero_support {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (small bulk : TreeLeafTuple (List σ) n) (XL XR : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G
      n s small bulk XL XR ≠ 0) :
    (XL :: XR :: ((flattenMovingSlots n small ++ flattenMovingSlots n bulk).map value ++ outside)).Pairwise Nat.Coprime ∧
      IsCoprime (XL : ℤ) s ∧ IsCoprime (XR : ℤ) s := by
  rw [movingFrequencyCoefficient] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a, ha⟩ := movingSupportedSampledWeight_nonzero_support value outside μ childBound
    pivotBound F (movingOriginalNode value childBound pivotBound φ G) n
    (movingRootedFrequencyTree V n s t) small bulk XL XR ht
  let T := buildMovingSlotData n (movingRootedFrequencyTree V n s t) small bulk a
  have hlocal := movingFullSupport_local value outside T XL XR ha
  have hreg := buildMovingSlotData_regular_perm n (movingRootedFrequencyTree V n s t) small bulk a
  have hp : (T.currentSlots value XL XR ++ outside).Perm
      (XL :: XR :: ((flattenMovingSlots n small ++ flattenMovingSlots n bulk).map value ++ outside)) := by
    simpa only [MovingSlotData.currentSlots, List.cons_append] using
      (((hreg.map value).cons XR).cons XL).append_right outside
  have hpair := (hp.pairwise_iff (fun h => h.symm)).mp hlocal.1
  have hfreq : T.frequency = s := by
    rw [(buildMovingSlotData_follows n _ small bulk a).root, movingRootedFrequencyTree_root]
  have hL := ((T.frequencies_isCoprime (XL : ℤ)).mpr hlocal.2.1).root
  have hR := ((T.frequencies_isCoprime (XR : ℤ)).mpr hlocal.2.2.1).root
  exact ⟨hpair, hfreq ▸ hL, hfreq ▸ hR⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingChildListSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingFrequencyCoefficient_child_pairwise {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (u small bulk : TreeLeafTuple (List σ) n) (p X : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s
      (appendMovingSlotLeaves n u small) bulk p X ≠ 0) :
    (p :: X :: ((flattenMovingSlots n u).map value ++
      ((flattenMovingSlots n small ++ flattenMovingSlots n bulk).map value ++ outside))).Pairwise Nat.Coprime := by
  have hs := (movingFrequencyCoefficient_nonzero_support value outside μ childBound
    pivotBound V F φ G n s (appendMovingSlotLeaves n u small) bulk p X h).1
  have hp := (flattenMovingSlots_append_perm n u small).append_right (flattenMovingSlots n bulk)
  have hp' := (((hp.map value).append_right outside).cons X).cons p
  apply (hp'.pairwise_iff (fun h => h.symm)).mp at hs
  simpa only [List.map_append, List.append_assoc] using hs


theorem restored_child_product_support (u small outside : List ℕ) (p X : ℕ)
    (h : (p :: X :: (u ++ (small ++ outside))).Pairwise Nat.Coprime) :
    (X :: (small ++ outside)).Pairwise Nat.Coprime ∧
      (X * small.prod).Coprime (p * u.prod) := by
  obtain ⟨hp, htail⟩ := List.pairwise_cons.mp h
  obtain ⟨hX, hrest⟩ := List.pairwise_cons.mp htail
  obtain ⟨_, hsmall, hcross⟩ := List.pairwise_append.mp hrest
  refine ⟨List.pairwise_cons.mpr ⟨?_, hsmall⟩, ?_⟩
  · exact fun a ha => hX a (List.mem_append_right u ha)
  · apply Nat.Coprime.mul_right
    · apply Nat.Coprime.mul_left
      · exact (hp X List.mem_cons_self).symm
      · apply Nat.coprime_list_prod_left_iff.mpr
        intro a ha
        exact (hp a (List.mem_cons_of_mem X
          (List.mem_append_right u (List.mem_append_left outside ha)))).symm
    · apply Nat.coprime_list_prod_right_iff.mpr
      intro a ha
      apply Nat.Coprime.mul_left
      · exact hX a (List.mem_append_left (small ++ outside) ha)
      · apply Nat.coprime_list_prod_left_iff.mpr
        intro b hb
        exact (hcross a ha b (List.mem_append_left outside hb)).symm


theorem movingFrequencyCoefficient_child_products {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (s : ℤ)
    (u small bulk : TreeLeafTuple (List σ) n) (p X : ℕ)
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V F φ G n s
      (appendMovingSlotLeaves n u small) bulk p X ≠ 0) :
    (X :: (((flattenMovingSlots n small ++ flattenMovingSlots n bulk).map value) ++ outside)).Pairwise Nat.Coprime ∧
      (X * MovingSlotReversal.naturalProduct value
        (flattenMovingSlots n small ++ flattenMovingSlots n bulk)).Coprime
        (p * MovingSlotReversal.naturalProduct value (flattenMovingSlots n u)) := by
  exact restored_child_product_support _ _ _ p X
    (movingFrequencyCoefficient_child_pairwise value outside μ childBound pivotBound V F φ G
      n s u small bulk p X h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeNodeTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPrimeNodeFactor_transfer_product {σ : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ)
    (u : TreeLeafTuple (List σ) n) (small bulk : TreeLeafTuple (List σ) (n + 1))
    (XL XR : ℕ) (s v w : ℤ) (I : Finset ℕ)
    (hI : ∀ p ∈ I, 0 < p)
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
    validTransferredPivot I (v * RH - w * LH) (s * U) →
    (∀ p ∈ I, p * U ≤ pivotBound (n + 1)) →
    2 * pivotBound (n + 1) * childBound (n + 1) < RH →
    (∀ q, q.Prime → q ∣ RH → V (n + 1) < q) →
    (∀ q, q.Prime → q ∣ U → childBound (n + 1) < q) →
    movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR
      (flattenMovingSlots n u) XL XR s v w * A * star B =
        (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) * A * star B := by
  intro U CL CR LH RH p A B htrans hbound hgap hRH hU
  by_cases hA : A = 0
  · simp only [hA, mul_zero, zero_mul]
  by_cases hB : B = 0
  · simp only [hB, star_zero, mul_zero]
  have hs : s ≠ 0 := left_ne_zero_of_mul htrans.1
  have hUpos : 0 < U := Nat.pos_of_ne_zero (fun hz => htrans.1 (by simp [hz]))
  have hpI : p ∈ I := htrans.2.2.2
  have hrel : v * (RH : ℤ) - w * (LH : ℤ) = s * (p * U : ℕ) := by
    have he := validTransferredPivot_equation I (v * RH - w * LH) (s * U) htrans
    change v * (RH : ℤ) - w * (LH : ℤ) = (s * U) * p at he
    calc
      _ = (s * U) * p := he
      _ = _ := by rw [Nat.cast_mul]; ring
  have hleft := movingFrequencyCoefficient_child_products value outside μ childBound pivotBound V
    F φ G n v u small.1 bulk.1 p XL hA
  have hright := movingFrequencyCoefficient_child_products value outside μ childBound pivotBound V
    F φ G n w u small.2 bulk.2 p XR hB
  have hLunit : LH.Coprime (p * U) := hleft.2
  have hcop : LH.Coprime RH := transferred_products_coprime LH RH v w s (p * U) hs hrel
    (fun q hq _ hd => hsV.trans_lt (hRH q hq hd))
    (common_prime_pivot_unit (p * U) LH RH hLunit)
  have hmerged := pairwise_coprime_merge_shared (XL :: CL.map value) (XR :: CR.map value)
    outside hleft.1 hright.1 (by simpa only [LH, RH, List.prod_cons, MovingSlotReversal.naturalProduct] using hcop)
  have hperm : ((XL :: CL.map value) ++ (XR :: CR.map value) ++ outside).Perm
      (XL :: XR :: ((CL ++ CR).map value ++ outside)) := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_cons, List.count_append, List.map_append]
    omega
  have hpair := (hperm.pairwise_iff (fun h => h.symm)).mp hmerged
  have hw0 : w ≠ 0 := by
    intro hz
    apply hB
    subst w
    exact movingFrequencyCoefficient_zero value outside μ childBound pivotBound V F hF φ G
      n (appendMovingSlotLeaves n u small.2) bulk.2 p XR
  have hpw := (movingFrequencyCoefficient_nonzero_support value outside μ childBound pivotBound V
    F φ G n w (appendMovingSlotLeaves n u small.2) bulk.2 p XR hB).2.1
  have hpw' : p.Coprime w.natAbs := by
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using hpw
  have hUw : U.Coprime w.natAbs := large_prime_factors_coprime_frequency U w hw0
    (fun q hq hd => hw.trans_lt (hU q hq hd))
  have hroot : IsCoprime s (RH : ℤ) := by
    have h := large_prime_factors_coprime_frequency RH s hs
      (fun q hq hd => hsV.trans_lt (hRH q hq hd))
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using h.symm
  have hguard : movingNodeArithmeticGuard (childBound (n + 1)) (pivotBound (n + 1))
      LH RH s v w (p * U) :=
    ⟨hs, hroot, hrel, Nat.mul_pos (hI p hpI) hUpos, hbound p hpI, hv, hw, hgap,
      hpw'.mul_left hUw⟩
  have hfactor : movingPrimeNodeFactor value outside childBound pivotBound φ G n CL CR
      (flattenMovingSlots n u) XL XR s v w =
      (((U : ℝ) * φ (Real.log p - G (n + 1)) : ℝ) : ℂ) := by
    unfold movingPrimeNodeFactor
    exact ite_eq_left ⟨hpair, hguard, hUpos⟩
  rw [hfactor]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSumFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def movingSumFactors {J I : Type*} (Q : J → ℕ) (L : I → ℕ)
    (gQ : ∀ j, ZMod (Q j) → ℂ) (gL : ∀ i, ZMod (L i) → ℂ) :
    ∀ i, ZMod (Sum.elim Q L i) → ℂ :=
  Sum.rec (motive := fun i => ZMod (Sum.elim Q L i) → ℂ) gQ gL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/UnitResidueGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem exists_unit_residue_sqrt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
      (2 : ℝ) ^ (m.primeFactors.card + 1) ≤ C * Real.sqrt m := by
  obtain ⟨D, hD, hbound⟩ := exists_divisors_power_bound 2
  refine ⟨2 * Real.sqrt D, by positivity, ?_⟩
  intro m hm
  have hω : (2 : ℝ) ^ m.primeFactors.card ≤ m.divisors.card := by
    exact_mod_cast two_pow_primeFactors_card_le_divisors_card m hm
  have htau : (m.divisors.card : ℝ) ^ 2 ≤ (D : ℝ) * m := by
    exact_mod_cast hbound m hm
  have hsq : ((2 : ℝ) ^ m.primeFactors.card) ^ 2 ≤ (D : ℝ) * m :=
    (pow_le_pow_left₀ (by positivity) hω 2).trans htau
  have hs := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ D)] at hs
  rw [pow_succ]
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimePairDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open Filter

theorem eventual_ranged_word_pair_decay {σ : Type*} {n : ℕ}
    (K z α β γ c : ℝ) (d : ℕ)
    (hK : 0 ≤ K) (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β)
    (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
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
    with L hL template template' D D' t t' ht ht' B A E f f' P Q lower Bq m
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


theorem eventual_prime_support_decay (K z α c : ℝ) (d : ℕ)
    (hK : 0 ≤ K) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m δ loss atom value : ℝ),
      0 ≤ m → m ≤ z * L → 0 ≤ loss →
      loss ≤ Real.exp (K * (1 + m) ^ d) →
      atom ≤ Real.exp (-c * Real.exp (α * L)) →
      δ ≤ Real.exp (-(c / 4) * Real.exp (α * L)) →
      value ≤ δ + loss * atom → value ≤ Real.exp (-(c / 8) * Real.exp (α * L)) := by
  have hpoly := eventual_polynomial_log_budget K z α (c / 2) d hK hz hα (by positivity)
  have htwo := eventual_diagonal_atom_error 0 z α (c / 4) d (by norm_num) hz hα (by positivity)
  filter_upwards [hpoly, htwo] with L hpoly htwo m δ loss atom value hm hmL hloss hcost hatom hδ hv
  have he : loss * atom ≤ Real.exp (-(c / 2) * Real.exp (α * L)) := by
    calc
      _ ≤ loss * Real.exp (-c * Real.exp (α * L)) := mul_le_mul_of_nonneg_left hatom hloss
      _ ≤ Real.exp (K * (1 + m) ^ d) * Real.exp (-c * Real.exp (α * L)) :=
        mul_le_mul_of_nonneg_right hcost (Real.exp_nonneg _)
      _ = Real.exp (K * (1 + m) ^ d - c * Real.exp (α * L)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hpoly m hm hmL])
  have he' : Real.exp (-(c / 2) * Real.exp (α * L)) ≤
      Real.exp (-(c / 4) * Real.exp (α * L)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.exp_pos (α * L)]
  have hh := htwo m hm hmL
  simp only [zero_mul, zero_sub] at hh
  calc
    value ≤ δ + loss * atom := hv
    _ ≤ Real.exp (-(c / 4) * Real.exp (α * L)) + Real.exp (-(c / 4) * Real.exp (α * L)) :=
      (add_le_add) hδ (he.trans he')
    _ = 2 * Real.exp (-(c / 4) * Real.exp (α * L)) := by ring
    _ ≤ _ := by convert hh using 1 <;> congr 2 <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/NonbulkHarmonicBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def nonbulkCombinatorialCost (n B : ℕ) : ℝ :=
  (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) * (2 ^ n * B).factorial

theorem nonbulkCombinatorialCost_pos (n B : ℕ) : 0 < nonbulkCombinatorialCost n B := by
  unfold nonbulkCombinatorialCost
  positivity

theorem eventual_nonbulk_depth_budget (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 4 * c * (4 * (k : ℝ) + 8) ≤ ε * (k : ℝ) ^ 4 := by
  have hlarge : ∀ᶠ k : ℕ in atTop, 32 * c / ε ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with k hk hk2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hεk : 32 * c ≤ ε * k := by
    have h := (div_le_iff₀ hε).mp hk
    nlinarith
  have hp : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  calc
    _ ≤ 32 * c * k := by nlinarith
    _ ≤ ε * (k : ℝ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hεk hk0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hε.le

theorem scheduled_nonbulk_harmonic_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m B : ℕ)
    (word : Fin m ≃ {i : I // role i = .word})
    (hB : Fintype.card {i : I // role i ≠ .word} ≤ B)
    (mass : CopyScheduleH role n → ℝ) (c L : ℝ) (hcL : 0 ≤ c * L)
    (hmass : ∀ h : ScheduledNonbulkH role n, Real.exp (-c * L) ≤ mass h.val) :
    (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
      (Fintype.card (ScheduledNonbulkH role n)).factorial *
      (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤
        nonbulkCombinatorialCost n B * Real.exp (c * L * (2 ^ n * B : ℕ)) := by
  have hN : Fintype.card (ScheduledNonbulkH role n) ≤ 2 ^ n * B :=
    (scheduledNonbulkH_card_sharp role n m word).trans (Nat.mul_le_mul_left _ hB)
  have hf : ((Fintype.card (ScheduledNonbulkH role n)).factorial : ℝ) ≤
      (2 ^ n * B).factorial := by exact_mod_cast Nat.factorial_le hN
  have hp : (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤
      Real.exp (c * L * (2 ^ n * B : ℕ)) := by
    calc
      _ ≤ ∏ _h : ScheduledNonbulkH role n, Real.exp (c * L) := by
        apply Finset.prod_le_prod₀
        · intro h _
          exact inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))
        · intro h _
          have he := one_div_le_one_div_of_le (Real.exp_pos (-c * L)) (hmass h)
          simpa only [one_div, show -c * L = -(c * L) by ring, Real.exp_neg,
            inv_inv] using he
      _ = Real.exp (c * L * Fintype.card (ScheduledNonbulkH role n)) := by
        simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hcL)
  unfold nonbulkCombinatorialCost
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hp
    (Finset.prod_nonneg (fun h _ => inv_nonneg.mpr ((Real.exp_pos _).le.trans (hmass h))))
    (by positivity)

theorem eventual_nonbulk_cost (n B k : ℕ) (hk : 0 < k) (c ε : ℝ)
    (_hc : 0 ≤ c) (hε : 0 < ε) (hbudget : 4 * c * B ≤ ε * (k : ℝ) ^ 4) :
    ∀ᶠ L : ℝ in atTop,
      nonbulkCombinatorialCost n B * Real.exp (c * L * (2 ^ n * B : ℕ)) ≤
        Real.exp (ε * (2 ^ n : ℕ) * (spectatorBulkCount k L : ℝ)) := by
  let F := nonbulkCombinatorialCost n B
  let r : ℝ := (2 ^ n : ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hF : 0 < F := nonbulkCombinatorialCost_pos n B
  have hk4 : 0 < (k : ℝ) ^ 4 := by positivity
  have ht := (spectatorBulkCount_tendsto k hk).eventually
    (eventually_ge_atTop (2 * Real.log F / (ε * r)))
  filter_upwards [ht, eventually_ge_atTop (4 / (k : ℝ) ^ 4),
    eventually_ge_atTop (0 : ℝ)] with L hL hscale hL0
  have hscale' : 4 ≤ (k : ℝ) ^ 4 * L := by
    simpa only [mul_comm L] using (div_le_iff₀ hk4).mp hscale
  have hhalf := spectatorBulkCount_half k L hscale'
  have hc : c * L * (2 ^ n * B : ℕ) ≤
      ε / 2 * r * (spectatorBulkCount k L : ℝ) := by
    have hb := mul_le_mul_of_nonneg_right hbudget hL0
    have hb' := mul_le_mul_of_nonneg_left hb hr.le
    have hm := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hε.le hr.le)
    dsimp only [r] at hm hb' ⊢
    push_cast at hm hb' ⊢
    nlinarith
  have hlog : Real.log F ≤ ε / 2 * r * (spectatorBulkCount k L : ℝ) := by
    have hh := (div_le_iff₀ (mul_pos hε hr)).mp hL
    nlinarith
  change F * _ ≤ _
  rw [← Real.exp_log hF, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem eventual_scheduled_nonbulk_cost (n B k : ℕ) (hk : 0 < k) (c ε : ℝ)
    (hc : 0 ≤ c) (hε : 0 < ε) (hbudget : 4 * c * B ≤ ε * (k : ℝ) ^ 4) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type*} [Fintype I],
      ∀ (role : I → CopyScheduleRole)
        (_word : Fin (spectatorBulkCount k L) ≃ {i : I // role i = .word}),
      Fintype.card {i : I // role i ≠ .word} ≤ B →
      ∀ mass : CopyScheduleH role n → ℝ,
      (∀ h : ScheduledNonbulkH role n, Real.exp (-c * L) ≤ mass h.val) →
      (((2 ^ n + 1) * (2 ^ n) ^ (2 * 2 ^ n) : ℕ) : ℝ) *
        (Fintype.card (ScheduledNonbulkH role n)).factorial *
        (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) ≤
          Real.exp (ε * (2 ^ n : ℕ) * (spectatorBulkCount k L : ℝ)) := by
  filter_upwards [eventual_nonbulk_cost n B k hk c ε hc hε hbudget,
    eventually_ge_atTop (0 : ℝ)] with L hcost hL
  intro I instI role word hB mass hmass
  exact (scheduled_nonbulk_harmonic_bound role n (spectatorBulkCount k L) B word hB
    mass c L (mul_nonneg hc hL) hmass).trans hcost

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingDiagonalEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem finite_diagonal_common_transform {A K : Type*} [Fintype A] [DecidableEq K]
    (key : A → K) (W : A → ℂ) (G : K → ℂ) :
    (∑ a, ∑ b, if key a = key b then
      (W a * G (key a)) * conj (W b * G (key b)) else 0).re =
      ∑ k ∈ Finset.univ.image key, ‖G k‖ ^ 2 * ‖groupedCoefficient key W k‖ ^ 2 := by
  let T := Finset.univ.image key
  let k : A → T := fun a => ⟨key a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have h := diagonal_common_transform k W (fun x => G x.val)
  have hgroup (x : T) : groupedCoefficient k W x = groupedCoefficient key W x.val := by
    unfold groupedCoefficient
    apply Finset.sum_congr rfl
    intro a _
    rw [show k a = x ↔ key a = x.val from Subtype.ext_iff]
  calc
    _ = ∑ x : T, ‖G x.val‖ ^ 2 * ‖groupedCoefficient key W x.val‖ ^ 2 := by
      simpa only [hgroup, k, Subtype.mk.injEq] using h
    _ = _ := by
      simpa only [T] using Finset.sum_coe_sort T
        (fun x : K => ‖G x‖ ^ 2 * ‖groupedCoefficient key W x‖ ^ 2)


theorem moving_regular_pivot_diagonal {A H : Type*} [Fintype A] [Fintype H]
    (p : A → H → ℕ) [∀ a i, Fact (p a i).Prime]
    (g : ∀ q : ℕ, ZMod q → ℂ) (M : ℕ) (v : A → ℤ) (W : A → ℂ)
    (hinj : ∀ a, W a ≠ 0 → Function.Injective (p a))
    (hv : ∀ a, W a ≠ 0 → v a ≠ 0)
    (hsmall : ∀ a, W a ≠ 0 → ∀ i, (v a).natAbs < p a i) :
    (pivotDiagonal (fun a => ∏ i, p a i) v
      (fun a => W a * movingRegularTransform (p a) (fun i => g (p a i)) M (v a))).re =
      ∑ k ∈ Finset.univ.image (fun a => ((∏ i, p a i), v a)),
        ‖primeProductTransform g M k.1 k.2‖ ^ 2 *
          ‖groupedCoefficient (fun a => ((∏ i, p a i), v a)) W k‖ ^ 2 := by
  let key := fun a => ((∏ i, p a i), v a)
  let T := fun k : ℕ × ℤ => primeProductTransform g M k.1 k.2
  have he : pivotDiagonal (fun a => ∏ i, p a i) v
      (fun a => W a * movingRegularTransform (p a) (fun i => g (p a i)) M (v a)) =
      ∑ a, ∑ b, if key a = key b then (W a * T (key a)) * conj (W b * T (key b)) else 0 := by
    unfold pivotDiagonal
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : W a = 0
    · simp only [ha, zero_mul, ite_self]
    by_cases hb : W b = 0
    · simp only [hb, zero_mul, map_zero, mul_zero, ite_self]
    have hiff := pivot_zero_numerator_iff (∏ i, p a i) (∏ i, p b i)
      (Finset.prod_pos (fun i _ => (Fact.out : (p a i).Prime).pos)) (v a) (v b)
      (hv a ha) (hv b hb)
      (fun q hq hd => by
        obtain ⟨i, rfl⟩ := prime_dvd_prime_product (p a) (fun i => Fact.out) q hq hd
        exact hsmall a ha i)
      (fun q hq hd => by
        obtain ⟨i, rfl⟩ := prime_dvd_prime_product (p b) (fun i => Fact.out) q hq hd
        exact hsmall b hb i)
    have hk : (v a * (∏ i, p b i) - v b * (∏ i, p a i) = 0) ↔ key a = key b := by
      simpa only [key, Prod.mk.injEq] using hiff
    simp only [hk]
    rw [movingRegularTransform_eq_primeProduct (p a) (hinj a ha),
      movingRegularTransform_eq_primeProduct (p b) (hinj b hb)]
  rw [he]
  simpa only [key, T] using finite_diagonal_common_transform key W T


theorem grouped_weighted_norm_sq_le {A K : Type*} [Fintype A]
    (key : A → K) (μ : A → ℝ) (W : A → ℂ) (k : K) (θ : ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (hmass : (∑ a, if key a = k then μ a else 0) ≤ θ) :
    ‖groupedCoefficient key (fun a => (μ a : ℂ) * W a) k‖ ^ 2 ≤
      θ * ∑ a, if key a = k then μ a * ‖W a‖ ^ 2 else 0 := by
  let S := Finset.univ.filter (fun a => key a = k)
  have h := weighted_correlation_le_sqrt_energy S μ W (fun _ => 1)
    (fun a _ => hμ a)
  simp only [map_one, mul_one, norm_one, one_pow] at h
  have hE : 0 ≤ ∑ a ∈ S, μ a * ‖W a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (sq_nonneg _)
  have hM : 0 ≤ ∑ a ∈ S, μ a := Finset.sum_nonneg fun a _ => hμ a
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hM] at hsq
  have hmass' : (∑ a ∈ S, μ a) ≤ θ := by simpa only [S, Finset.sum_filter] using hmass
  have hb := hsq.trans (mul_le_mul_of_nonneg_left hmass' hE)
  simpa only [S, Finset.sum_filter, groupedCoefficient, mul_comm] using hb


theorem weighted_diagonal_common_transform_le {A K : Type*} [Fintype A] [Fintype K]
    (key : A → K) (μ : A → ℝ) (W : A → ℂ) (G : K → ℂ) (θ : K → ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (hmass : ∀ k, (∑ a, if key a = k then μ a else 0) ≤ θ k) :
    (∑ a, ∑ b, if key a = key b then
      ((μ a : ℂ) * W a * G (key a)) * conj ((μ b : ℂ) * W b * G (key b)) else 0).re ≤
      ∑ a, μ a * θ (key a) * ‖W a * G (key a)‖ ^ 2 := by
  rw [diagonal_common_transform key (fun a => (μ a : ℂ) * W a) G]
  calc
    _ ≤ ∑ k, ‖G k‖ ^ 2 * (θ k * ∑ a, if key a = k then μ a * ‖W a‖ ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (grouped_weighted_norm_sq_le key μ W k (θ k) hμ (hmass k))
        (sq_nonneg _)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (key a)]
      · simp only [ite_true, norm_mul, mul_pow]
        ring
      · intro k _ hk
        rw [ite_eq_right (Ne.symm hk), mul_zero, mul_zero]
      · simp


theorem finite_weighted_diagonal_common_transform_le {A K : Type*}
    [Fintype A] [DecidableEq K]
    (key : A → K) (μ : A → ℝ) (W : A → ℂ) (G : K → ℂ) (θ : K → ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (hmass : ∀ k, (∑ a, if key a = k then μ a else 0) ≤ θ k) :
    (∑ a, ∑ b, if key a = key b then
      ((μ a : ℂ) * W a * G (key a)) * conj ((μ b : ℂ) * W b * G (key b)) else 0).re ≤
      ∑ a, μ a * θ (key a) * ‖W a * G (key a)‖ ^ 2 := by
  let T := Finset.univ.image key
  let k : A → T := fun a => ⟨key a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have h := weighted_diagonal_common_transform_le
    k μ W (fun x => G x.val) (fun x => θ x.val) hμ (fun x => by
      simpa only [Subtype.ext_iff, k] using hmass x.val)
  simpa only [k, Subtype.mk.injEq] using h

theorem finite_grouped_weighted_energy_le {A K : Type*}
    [Fintype A] [DecidableEq K]
    (key : A → K) (μ : A → ℝ) (W : A → ℂ) (G : K → ℂ) (θ : K → ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (hmass : ∀ k, (∑ a, if key a = k then μ a else 0) ≤ θ k) :
    (∑ k ∈ Finset.univ.image key, ‖G k‖ ^ 2 *
      ‖groupedCoefficient key (fun a => (μ a : ℂ) * W a) k‖ ^ 2) ≤
      ∑ a, μ a * θ (key a) * ‖W a * G (key a)‖ ^ 2 := by
  rw [← finite_diagonal_common_transform]
  exact finite_weighted_diagonal_common_transform_le key μ W G θ hμ hmass


theorem moving_regular_pivot_diagonal_le {A H : Type*} [Fintype A] [Fintype H]
    (p : A → H → ℕ) [∀ a i, Fact (p a i).Prime]
    (g : ∀ q : ℕ, ZMod q → ℂ) (M : ℕ) (v : A → ℤ)
    (μ : A → ℝ) (W : A → ℂ) (θ : ℕ × ℤ → ℝ)
    (hμ : ∀ a, 0 ≤ μ a)
    (hinj : ∀ a, (μ a : ℂ) * W a ≠ 0 → Function.Injective (p a))
    (hv : ∀ a, (μ a : ℂ) * W a ≠ 0 → v a ≠ 0)
    (hsmall : ∀ a, (μ a : ℂ) * W a ≠ 0 → ∀ i, (v a).natAbs < p a i)
    (hmass : ∀ k, (∑ a, if ((∏ i, p a i), v a) = k then μ a else 0) ≤ θ k) :
    (pivotDiagonal (fun a => ∏ i, p a i) v
      (fun a => (μ a : ℂ) * W a *
        movingRegularTransform (p a) (fun i => g (p a i)) M (v a))).re ≤
      ∑ a, μ a * θ ((∏ i, p a i), v a) *
        ‖W a * primeProductTransform g M (∏ i, p a i) (v a)‖ ^ 2 := by
  rw [moving_regular_pivot_diagonal p g M v (fun a => (μ a : ℂ) * W a) hinj hv hsmall]
  exact finite_grouped_weighted_energy_le (fun a => ((∏ i, p a i), v a)) μ W
    (fun k => primeProductTransform g M k.1 k.2) θ hμ hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRegularOffDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

local instance copiedSum_neZero {H K : Type*} (L : H → ℕ) (R : K → ℕ)
    [∀ i, NeZero (L i)] [∀ i, NeZero (R i)] (i : H ⊕ K) :
    NeZero (Sum.elim L R i) := by
  cases i <;> dsimp only [Sum.elim] <;> infer_instance

noncomputable def movingRegularCoefficient {A H : Type*} [Fintype H]
    (L : A → H → ℕ) [∀ a i, NeZero (L a i)]
    (g : ∀ a i, ZMod (L a i) → ℂ) (D U : ℕ) (v : A → ℤ)
    (W : ℕ → A → ℂ) (p : ℕ) (a : A) : ℂ :=
  W p a * movingRegularTransform (L a) (g a) (p * U * D) (v a)


theorem movingGiantOffDiagonal_regular {A H : Type*} [Fintype A] [Fintype H]
    (L : A → H → ℕ) [∀ a i, Fact (L a i).Prime]
    (g : ∀ a i, ZMod (L a i) → ℂ)
    (hg : ∀ a i x, g a i (-x) = conj (g a i x))
    (I : Finset ℕ) (V U D : ℕ) (v : A → ℤ) (w : ℕ → ℝ) (W : ℕ → A → ℂ)
    (hsupport : ∀ p ∈ I, ∀ a, W p a ≠ 0 →
      Pairwise (fun i j => (L a i).Coprime (L a j)) ∧
      (∏ i, L a i).Coprime (p * U) ∧ ∀ i, D.Coprime (L a i))
    (hlarge : ∀ a q, q.Prime → q ∣ ∏ i, L a i → V < q) :
    movingGiantOffDiagonal I V U (fun a => ∏ i, L a i) v w
      (movingRegularCoefficient L g D U v W) =
    ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
      if validTransferredPivot I (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U) then
        let p := reconstructedPivot (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U)
        (w p : ℂ) * W p a * conj (W p b) *
          movingRegularTransform (Sum.elim (L a) (L b))
            (fun i => match i with | .inl j => g a j | .inr j => g b j) D s
      else 0 := by
  unfold movingGiantOffDiagonal
  apply Finset.sum_congr rfl
  intro s hsV
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hvalid
  · let p := reconstructedPivot (v a * (∏ i, L b i) - v b * (∏ i, L a i)) (s * U)
    change (w p : ℂ) * movingRegularCoefficient L g D U v W p a *
      conj (movingRegularCoefficient L g D U v W p b) =
        (w p : ℂ) * W p a * conj (W p b) * _
    by_cases ha : W p a = 0
    · simp only [movingRegularCoefficient, ha, zero_mul, mul_zero]
    by_cases hb : W p b = 0
    · simp only [movingRegularCoefficient, hb, zero_mul, map_zero, mul_zero]
    have hp : p ∈ I := hvalid.2.2.2
    obtain ⟨hpa, hMa, hDa⟩ := hsupport p hp a ha
    obtain ⟨hpb, hMb, hDb⟩ := hsupport p hp b hb
    have hs : s ≠ 0 := left_ne_zero_of_mul hvalid.1
    have hrel : v a * (∏ i, L b i) - v b * (∏ i, L a i) =
        s * ((p * U : ℕ) : ℤ) := by
      have he := validTransferredPivot_equation I _ _ hvalid
      calc
        _ = (s * (U : ℤ)) * (p : ℤ) := he
        _ = _ := by push_cast; ring
    have hAB := transferred_products_coprime (∏ i, L a i) (∏ i, L b i)
      (v a) (v b) s (p * U) hs hrel
      (fun q hq hqa _ => ((mem_transferFrequencyRange V s).mp hsV).trans_lt
        (hlarge a q hq hqa))
      (common_prime_pivot_unit (p * U) _ _ hMa)
    have hcross (i j : H) : (L a i).Coprime (L b j) :=
      (hAB.coprime_dvd_left (Finset.dvd_prod_of_mem (L a) (Finset.mem_univ i))).coprime_dvd_right
        (Finset.dvd_prod_of_mem (L b) (Finset.mem_univ j))
    have hcop : Pairwise (fun i j =>
        (Sum.elim (L a) (L b) i).Coprime (Sum.elim (L a) (L b) j)) := by
      intro i j hij
      cases i with
      | inl i =>
        cases j with
        | inl j => exact hpa (fun he => hij (congrArg Sum.inl he))
        | inr j => exact hcross i j
      | inr i =>
        cases j with
        | inl j => exact (hcross j i).symm
        | inr j => exact hpb (fun he => hij (congrArg Sum.inr he))
    have hM : ∀ i, (p * U).Coprime (Sum.elim (L a) (L b) i) := by
      intro i
      cases i with
      | inl i => exact hMa.symm.coprime_dvd_right (Finset.dvd_prod_of_mem (L a) (Finset.mem_univ i))
      | inr i => exact hMb.symm.coprime_dvd_right (Finset.dvd_prod_of_mem (L b) (Finset.mem_univ i))
    have hD : ∀ i, D.Coprime (Sum.elim (L a) (L b) i) := by
      intro i
      cases i with
      | inl i => exact hDa i
      | inr i => exact hDb i
    have he := moving_regular_transform_transfer (L a) (L b) (g a) (g b) (hg b)
      (p * U) D (v a) (v b) s hcop hM hD hrel
    simp only [movingRegularCoefficient, map_mul (starRingEnd ℂ)]
    calc
      _ = ((w p : ℂ) * W p a * conj (W p b)) *
          (movingRegularTransform (L a) (g a) (p * U * D) (v a) *
            conj (movingRegularTransform (L b) (g b) (p * U * D) (v b))) := by ring
      _ = _ := by
        rw [he]
        congr 1
        unfold movingRegularTransform
        apply Finset.prod_congr rfl
        intro i _
        cases i <;> rfl
  · rfl

end Ostmann

end OAI

end
