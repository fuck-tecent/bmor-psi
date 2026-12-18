import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrequencyBulkSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FrozenSpectatorAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenArithmeticFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingCoreSpectator_bulk_residues {σ I : Type*} [Fintype I]
    (base value : σ → ℕ) (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (hv : ∀ i ∉ Set.range slot, value i = base i)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List σ) n)
    (samples : Bool → MovingSampleSlots σ n)
    (hvsmall : ∀ b, movingSlotValues value n (small b) = movingSlotValues base n (small b))
    (hvsamples : ∀ b, (samples b).values value = (samples b).values base)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (T : Bool → MovingSlotData σ n)
    (hT : ∀ b, T b = buildMovingSlotData n (t b) (small b)
      (if b then bulkSlotLeaves n m (slot ∘ e.symm) else bulkSlotLeaves n m slot) (samples b))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    (R : ℤ) (r : ℕ) [NeZero r]
    (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hcomp : ∀ b j, (T b).CompensationAbsent (slot j))
    (hR : ∀ b, (T b).frequencyProduct ∣ R) (hr : R ^ (n + 1) ∣ (r : ℤ))
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (D : ∀ i, Bool → (ZMod (p i))ˣ)
    (z : TreeLeafIndex n × Fin m → (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hz : ∀ j, (value (slot j) : ZMod (∏ i, bulkResidueModuli r p i)) = (z j : ZMod _))
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyCorePageAverage value F E T R r input Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (D i) T =
    movingFrequencyCorePageAverage
        (Function.extend slot (fun j => ((bulkResidueEquiv r p hc z).1 j).val.val) base)
        F E T R r input Q y *
      ∏ i, frozenBulkSpectatorHaar base n m t small samples (D i) e (g i)
        ((bulkResidueEquiv r p hc z).2 i) := by
  rw [movingFrequencyCorePageAverage_bulk_residues base value slot hv r
    (bulkResidueEquiv r p hc z).1
    (bulkResidueEquiv_frequency_lift r p hc (value ∘ slot) z hz)
    F E T R hf hcomp hR hr input Q y]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have ht : T = fun b => buildMovingSlotData n (t b) (small b)
      (if b then bulkSlotLeaves n m (slot ∘ e.symm) else bulkSlotLeaves n m slot) (samples b) :=
    funext hT
  rw [ht]
  exact frozenBulkSpectatorHaar_actual base n m t small samples (D i) e value
    hvsmall hvsamples slot (g i) (hg i) ((bulkResidueEquiv r p hc z).2 i)
    (bulkResidueEquiv_spectator_lift r p hc (value ∘ slot) z hz i)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenSupportedArithmetic.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def bulkIndexPredicate {σ J : Type*} (slot : J ↪ σ) (i : σ) : Bool :=
  decide (i ∈ Set.range slot)

@[simp] theorem bulkIndexPredicate_eq_true {σ J : Type*} (slot : J ↪ σ) (i : σ) :
    bulkIndexPredicate slot i = true ↔ i ∈ Set.range slot := by
  simp only [bulkIndexPredicate, decide_eq_true_eq]

@[simp] theorem bulkIndexPredicate_eq_false {σ J : Type*} (slot : J ↪ σ) (i : σ) :
    bulkIndexPredicate slot i = false ↔ i ∉ Set.range slot := by
  simp only [bulkIndexPredicate, decide_eq_false_iff_not]

noncomputable def frozenBulkFrequencyFactor {σ J : Type*}
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (childBound : ℕ → ℕ)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput)
    (Q : ℕ) (y : ℝ) (a : J → (ZMod r)ˣ) : ℂ :=
  (if ∀ b, movingNonbulkOutsidePairwise base (bulkIndexPredicate slot) outside (T b) ∧
      (T b).FrequencyBounds childBound then (1 : ℂ) else 0) *
    movingFrequencyCorePageAverage (Function.extend slot (fun j => (a j).val.val) base)
      F E T R r input Q y

theorem frozenBulkFrequencyFactor_norm_le {σ J : Type*}
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (childBound : ℕ → ℕ)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput)
    (Q : ℕ) (y : ℝ) (hy : 0 ≤ y) (a : J → (ZMod r)ˣ) :
    ‖frozenBulkFrequencyFactor base slot outside F E T childBound R r input Q y a‖ ≤
      2 * (‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) := by
  unfold frozenBulkFrequencyFactor
  split_ifs
  · rw [one_mul]
    exact movingFrequencyCorePageAverage_norm_le _ F E T R r input Q y hy
  · rw [zero_mul, norm_zero]
    positivity


theorem movingSupportedArithmetic_bulk_residues {σ I : Type*} [Fintype I]
    (base value : σ → ℕ) (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (hv : ∀ i ∉ Set.range slot, value i = base i)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List σ) n)
    (samples : Bool → MovingSampleSlots σ n)
    (hvsmall : ∀ b, movingSlotValues value n (small b) = movingSlotValues base n (small b))
    (hvsamples : ∀ b, (samples b).values value = (samples b).values base)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (T : Bool → MovingSlotData σ n)
    (hT : ∀ b, T b = buildMovingSlotData n (t b) (small b)
      (if b then bulkSlotLeaves n m (slot ∘ e.symm) else bulkSlotLeaves n m slot) (samples b))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hprime : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, (value i).Prime)
    (hnodup : ∀ b, ∀ L ∈ (T b).regularLists,
      (L.filter (bulkIndexPredicate slot)).Nodup)
    (hinj : Function.Injective (value ∘ slot))
    (hcross : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, ∀ j ∈ L,
      bulkIndexPredicate slot i ≠ bulkIndexPredicate slot j → value i ≠ value j)
    (hout : ∀ b, ∀ L ∈ (T b).regularLists, ∀ i ∈ L, i ∈ Set.range slot →
      ∀ p ∈ outside, (value i).Coprime p)
    (R : ℤ) (r : ℕ) [NeZero r]
    (hcomp : ∀ b j, (T b).CompensationAbsent (slot j))
    (hR : ∀ b, (T b).frequencyProduct ∣ R) (hr : R ^ (n + 1) ∣ (r : ℤ))
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (D : ∀ i, Bool → (ZMod (p i))ˣ)
    (z : TreeLeafIndex n × Fin m → (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hz : ∀ j, (value (slot j) : ZMod (∏ i, bulkResidueModuli r p i)) = (z j : ZMod _))
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyPageAverage value outside F E T
        (fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b)
          (.prime false) (.prime true)) R r input Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (D i) T =
    frozenBulkFrequencyFactor base slot outside F E T childBound R r input Q y
        (bulkResidueEquiv r p hc z).1 *
      ∏ i, frozenBulkSpectatorHaar base n m t small samples (D i) e (g i)
        ((bulkResidueEquiv r p hc z).2 i) := by
  have hinj' : ∀ i j, bulkIndexPredicate slot i = true →
      bulkIndexPredicate slot j = true → value i = value j → i = j := by
    intro i j hi hj hij
    obtain ⟨a, rfl⟩ := (bulkIndexPredicate_eq_true slot i).mp hi
    obtain ⟨b, rfl⟩ := (bulkIndexPredicate_eq_true slot j).mp hj
    exact congrArg slot (hinj hij)
  rw [movingFrequencyPageAverage_actual_nonbulk value base
    (bulkIndexPredicate slot) outside
    (fun i hi => hv i ((bulkIndexPredicate_eq_false slot i).mp hi)) hvalue childBound pivotBound F E T hf
    hprime hnodup hinj' hcross (fun b L hL i hi hb => hout b L hL i hi ((bulkIndexPredicate_eq_true slot i).mp hb))]
  rw [mul_assoc, movingCoreSpectator_bulk_residues base value n m slot hv t small samples
    hvsmall hvsamples e T hT F E R r hf hcomp hR hr p hc g hg D z hz input Q y]
  simp only [frozenBulkFrequencyFactor, mul_assoc, finite_univ_canonical]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkFrozen.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingPatternBulkEmbedding_external_mem {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (slot : (TreeLeafIndex n × Fin m) ↪ B) (b : B) :
    e.symm (.inl b) ∈ Set.range (movingPatternBulkEmbedding e slot) ↔ b ∈ Set.range slot := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Sum.inl.inj (e.symm.injective hj)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩

theorem movingPatternBulkEmbedding_internal_absent {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (slot : (TreeLeafIndex n × Fin m) ↪ B) (c : C) :
    e.symm (.inr c) ∉ Set.range (movingPatternBulkEmbedding e slot) := by
  rintro ⟨j, hj⟩
  have h := e.symm.injective hj
  cases h

theorem movingPatternFiniteSmall_absent {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (small : TreeLeafTuple (List B) n)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot) :
    ∀ i ∈ flattenMovingSlots n (movingPatternFiniteSmall e n small),
      i ∉ Set.range (movingPatternBulkEmbedding e slot) := by
  intro i hi
  rw [movingPatternFiniteSmall, flattenMovingSlots_map] at hi
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
  exact fun h => hsmall b hb ((movingPatternBulkEmbedding_external_mem e slot b).mp h)

theorem movingPattern_nonbulk_values {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (base value : Fin (N + 1) → ℕ)
    (hv : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), value i = base i)
    (small : TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (side : Bool) :
    movingSlotValues value n (movingPatternFiniteSmall e n small) =
        movingSlotValues base n (movingPatternFiniteSmall e n small) ∧
      (movingPatternFiniteSamples e n pattern side).values value =
        (movingPatternFiniteSamples e n pattern side).values base := by
  apply frozenMoving_nonbulk_values ((Sum.elim tierB tierC) ∘ e) base value
    (movingPatternBulkEmbedding e slot) n _ hv _ _
    (movingPatternFiniteSmall_absent e slot small hsmall)
    (movingPatternFiniteSamples_levels e tierB tierC n pattern htier side)
  intro j
  change n ≤ Sum.elim tierB tierC (e (e.symm (.inl (slot j))))
  simpa only [Equiv.apply_symm_apply, Sum.elim_inl] using hB (slot j)

theorem movingPatternFinBulkData_bulk_nodup {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2) :
    ∀ b, ∀ L ∈ (movingPatternFinBulkData e n m t small slot perm pattern b).regularLists,
      (L.filter (bulkIndexPredicate (movingPatternBulkEmbedding e slot))).Nodup := by
  let lift := movingPatternBulkEmbedding e slot
  let tier := (Sum.elim tierB tierC) ∘ e
  have hgrade (i) (hi : bulkIndexPredicate lift i = true) : n ≤ tier i := by
    obtain ⟨j, rfl⟩ := (bulkIndexPredicate_eq_true lift i).mp hi
    change n ≤ Sum.elim tierB tierC (e (e.symm (.inl (slot j))))
    simpa only [Equiv.apply_symm_apply, Sum.elim_inl] using hB (slot j)
  have hs (b) (i) (hi : i ∈ flattenMovingSlots n (movingPatternFiniteSmall e n (small b))) :
      bulkIndexPredicate lift i = false :=
    (bulkIndexPredicate_eq_false lift i).mpr (movingPatternFiniteSmall_absent e slot _ (hsmall b) i hi)
  have hst (b) (i) (hi : i ∈ flattenMovingSlots n (movingPatternFiniteSmall e n (small b))) :
      n ≤ tier i := by
    rw [movingPatternFiniteSmall, flattenMovingSlots_map] at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    simpa only [tier, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl] using hB j
  intro b
  rw [movingPatternFinBulkData_build]
  cases b
  · exact buildMovingSlotData_bulk_nodup n m (bulkIndexPredicate lift) tier lift
      (fun j => (bulkIndexPredicate_eq_true lift _).mpr ⟨j, rfl⟩) hgrade
      (t false) (movingPatternFiniteSmall e n (small false))
      (movingPatternFiniteSamples e n pattern false) (hs false) (hst false)
      (movingPatternFiniteSamples_levels e tierB tierC n pattern htier false)
  · exact buildMovingSlotData_bulk_nodup n m (bulkIndexPredicate lift) tier
      (perm.symm.toEmbedding.trans lift)
      (fun j => (bulkIndexPredicate_eq_true lift _).mpr ⟨perm.symm j, rfl⟩) hgrade
      (t true) (movingPatternFiniteSmall e n (small true))
      (movingPatternFiniteSamples e n pattern true) (hs true) (hst true)
      (movingPatternFiniteSamples_levels e tierB tierC n pattern htier true)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternFrozenMultiplier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingPatternFeasible {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) : Prop :=
  let T := movingPatternFinData e n t small bulk pattern
  let base := movingPatternFinRepresentative e n t small bulk pattern rep
  ∀ c, lineFeasibleFlags true (fun s => arithmeticTestFlag (lineTestPolynomials
    (movingIndexedLine T (e.symm (.inr c)) (base c)) ⟨(base c).1, (base c).2.val⟩ s = 0))


theorem movingPatternFlagProduct_eq {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (x : Fin (N + 1) → A) :
    movingPatternFlagProduct e prime n t small bulk pattern rep x =
      if movingPatternFeasible e n t small bulk pattern rep then
        ∏ c : C, ((prime (x (e.symm (.inr c))) : ℝ)⁻¹ : ℂ) else 0 := by
  by_cases h : movingPatternFeasible e n t small bulk pattern rep
  · rw [ite_eq_left h]
    unfold movingPatternFlagProduct
    apply Finset.prod_congr rfl
    intro c _
    simp only [internalLineFlagWeight, h c, ite_true, internalLineScalar, Complex.ofReal_inv]
  · rw [ite_eq_right h]
    obtain ⟨c, hc⟩ := not_forall.mp h
    unfold movingPatternFlagProduct
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    simp only [internalLineFlagWeight, hc, ite_false, Complex.ofReal_zero]

theorem movingPatternFlagProduct_congr {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (x y : Fin (N + 1) → A) (h : ∀ c, x (e.symm (.inr c)) = y (e.symm (.inr c))) :
    movingPatternFlagProduct e prime n t small bulk pattern rep x =
      movingPatternFlagProduct e prime n t small bulk pattern rep y := by
  rw [movingPatternFlagProduct_eq, movingPatternFlagProduct_eq]
  simp only [h]


theorem movingPatternFlagProduct_bulk_frozen {A B C : Type*} [Fintype C] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (x y : TreeLeafIndex n × Fin m → A)
    (a : {i : Fin (N + 1) // i ∉ Set.range (movingPatternBulkEmbedding e slot)} → A) :
    movingPatternFlagProduct e prime n t small (movingPatternBulkLeaves n m slot perm) pattern rep
        (joinBulkNonbulk (movingPatternBulkEmbedding e slot) x a) =
      movingPatternFlagProduct e prime n t small (movingPatternBulkLeaves n m slot perm) pattern rep
        (joinBulkNonbulk (movingPatternBulkEmbedding e slot) y a) := by
  apply movingPatternFlagProduct_congr
  intro c
  exact (joinBulkNonbulk_nonbulk _ x a
    ⟨e.symm (.inr c), movingPatternBulkEmbedding_internal_absent e slot c⟩).trans
      (joinBulkNonbulk_nonbulk _ y a
        ⟨e.symm (.inr c), movingPatternBulkEmbedding_internal_absent e slot c⟩).symm

theorem movingPairCompensatedMass_bulk_frozen {A B C : Type*} [Fintype A] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (prime : A → ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (pattern : Bool × MovingSampleIndex n → C)
    (x y : TreeLeafIndex n × Fin m → A)
    (a : {i : Fin (N + 1) // i ∉ Set.range (movingPatternBulkEmbedding e slot)} → A) :
    movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
      (fun i => joinBulkNonbulk (movingPatternBulkEmbedding e slot) x a (e.symm (.inr (pattern i))))) =
    movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
      (fun i => joinBulkNonbulk (movingPatternBulkEmbedding e slot) y a (e.symm (.inr (pattern i))))) := by
  congr 2
  funext i
  exact (joinBulkNonbulk_nonbulk _ x a
    ⟨e.symm (.inr (pattern i)), movingPatternBulkEmbedding_internal_absent e slot (pattern i)⟩).trans
      (joinBulkNonbulk_nonbulk _ y a
        ⟨e.symm (.inr (pattern i)), movingPatternBulkEmbedding_internal_absent e slot (pattern i)⟩).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkFubini.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingPatternExternalLaw {A B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (ν : B → A → ℝ) : Fin (N + 1) → A → ℝ :=
  fun i => Sum.elim ν (fun _ _ => 1) (e i)

theorem movingPatternExternalLaw_product {A B C : Type*} [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (ν : B → A → ℝ) (x : Fin (N + 1) → A) :
    (∏ i, movingPatternExternalLaw e ν i (x i)) =
      ∏ b, ν b (x (e.symm (.inl b))) := by
  have h := e.prod_comp (fun j => Sum.elim ν (fun _ _ => 1) j (x (e.symm j)))
  simpa only [Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr, Finset.prod_const_one, mul_one, movingPatternExternalLaw] using h

noncomputable def movingPatternBulkMultiplier {A B C : Type*} [Fintype A] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (x : Fin (N + 1) → A) : ℂ :=
  (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
    (fun i => x (e.symm (.inr (pattern i))))) : ℂ) *
    movingPatternFlagProduct e prime n t small bulk pattern rep x

theorem movingPatternBulkMultiplier_frozen {A B C : Type*} [Fintype A] [Fintype C] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (prime : A → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (x y : TreeLeafIndex n × Fin m → A)
    (a : {i : Fin (N + 1) // i ∉ Set.range (movingPatternBulkEmbedding e slot)} → A) :
    movingPatternBulkMultiplier e μ prime n t small (movingPatternBulkLeaves n m slot perm) pattern rep
        (joinBulkNonbulk (movingPatternBulkEmbedding e slot) x a) =
      movingPatternBulkMultiplier e μ prime n t small (movingPatternBulkLeaves n m slot perm) pattern rep
        (joinBulkNonbulk (movingPatternBulkEmbedding e slot) y a) := by
  unfold movingPatternBulkMultiplier
  rw [movingPairCompensatedMass_bulk_frozen e μ prime slot pattern x y a,
    movingPatternFlagProduct_bulk_frozen e prime t small slot perm pattern rep x y a]

theorem movingPattern_original_bulk_fubini {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (G : (Fin (N + 1) → A) → ℂ) (seed : TreeLeafIndex n × Fin m → A) :
    let bulk := movingPatternBulkLeaves n m slot perm
    let lift := movingPatternBulkEmbedding e slot
    let law := movingPatternExternalLaw e ν
    (∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternFlagProduct e prime n t small bulk pattern rep x) =
      ∑ a : {i : Fin (N + 1) // i ∉ Set.range lift} → A,
        ((∏ i : {i : Fin (N + 1) // i ∉ Set.range lift}, law i (a i) : ℝ) : ℂ) *
          (movingPatternBulkMultiplier e μ prime n t small bulk pattern rep (joinBulkNonbulk lift seed a) *
            ∑ x : TreeLeafIndex n × Fin m → A,
              ((∏ j, ν (slot j) (x j) : ℝ) : ℂ) *
                movingPatternInjectionGuard e G (joinBulkNonbulk lift x a)) := by
  dsimp only
  let lift := movingPatternBulkEmbedding e slot
  let law := movingPatternExternalLaw e ν
  let bulk := movingPatternBulkLeaves n m slot perm
  let M := movingPatternBulkMultiplier e μ prime n t small bulk pattern rep
  have heq : (∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternFlagProduct e prime n t small bulk pattern rep x) =
      ∑ x, ((∏ i, law i (x i) : ℝ) : ℂ) * (M x * movingPatternInjectionGuard e G x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [show (∏ i, law i (x i)) = ∏ b, ν b (x (e.symm (.inl b))) from
      movingPatternExternalLaw_product e ν x]
    unfold movingOriginalPatternWeight M movingPatternBulkMultiplier
    ring
  rw [heq]
  have hsplit := finite_prior_selected_fubini lift law
    (fun x => M x * movingPatternInjectionGuard e G x)
  simp only [finite_univ_canonical] at hsplit ⊢
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hm := movingPatternBulkMultiplier_frozen e μ prime t small slot perm pattern rep x seed a
  change M (joinBulkNonbulk lift x a) = M (joinBulkNonbulk lift seed a) at hm
  rw [hm]
  have hlaw (j : TreeLeafIndex n × Fin m) : law (lift j) (x j) = ν (slot j) (x j) := by
    change Sum.elim ν (fun _ _ => 1) (e (e.symm (.inl (slot j)))) (x j) = _
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [hlaw]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkCollisionSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem prime_list_injective_of_pairwise {σ : Type*} (value : σ → ℕ)
    (L : List σ) (hprime : ∀ i ∈ L, (value i).Prime)
    (hp : (L.map value).Pairwise Nat.Coprime) :
    ∀ i ∈ L, ∀ j ∈ L, value i = value j → i = j := by
  have hn : (L.map value).Nodup := by
    apply hp.imp_of_mem
    intro a b ha hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact (Nat.coprime_primes (hprime i hi) (hprime j hj)).mp hab
  exact fun i hi j hj hij => List.inj_on_of_nodup_map hn hi hj hij

theorem buildMovingSlotData_injective_of_support {σ : Type*}
    (value : σ → ℕ) (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (outside : List ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hs : movingRegularOutsidePairwise value outside
      (buildMovingSlotData n t small (bulkSlotLeaves n m slot) samples)) :
    Function.Injective (value ∘ slot) := by
  let T := buildMovingSlotData n t small (bulkSlotLeaves n m slot) samples
  have hp : (T.regularSlots.map value).Pairwise Nat.Coprime := by
    have hroot : (T.regularSlots.map value ++ outside).Pairwise Nat.Coprime := by
      cases hT : T with
      | leaf s L => simpa only [T, hT, movingRegularOutsidePairwise,
          MovingSlotData.regularSlots] using hs
      | node s CL CR u left right =>
        have hs' := hs
        change movingRegularOutsidePairwise value outside T at hs'
        rw [hT] at hs'
        exact hs'.1
    exact (List.pairwise_append.mp hroot).1
  have hm (j) : slot j ∈ T.regularSlots := by
    apply (buildMovingSlotData_regular_perm n t small (bulkSlotLeaves n m slot) samples).mem_iff.mpr
    exact List.mem_append_right _ ((mem_flatten_bulkSlotLeaves n m slot _).mpr ⟨j, rfl⟩)
  intro i j hij
  exact slot.injective (prime_list_injective_of_pairwise value T.regularSlots
    (fun i _ => hprime i) hp (slot i) (hm i) (slot j) (hm j) hij)


theorem movingFrequencyPageAverage_zero_of_bulk_collision {σ : Type*}
    (value : σ → ℕ) (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (outside : List ℕ)
    (hprime : ∀ i, (value i).Prime) (hbad : ¬Function.Injective (value ∘ slot))
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    (T : Bool → MovingSlotData σ n)
    (hT : T false = buildMovingSlotData n t small (bulkSlotLeaves n m slot) samples)
    (nodes : Bool → List MovingFormulaNode) (R : ℤ)
    (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    movingFrequencyPageAverage value outside F E T nodes R r input Q y = 0 := by
  have hsupport : ¬(∀ b, movingRegularOutsidePairwise value outside (T b) ∧
      ∀ f ∈ nodes b, f.guard.frequencyBounds) := by
    intro hs
    apply hbad
    apply buildMovingSlotData_injective_of_support value n m slot t small samples outside hprime
    rw [← hT]
    exact (hs false).1
  rw [movingFrequencyPageAverage_core]
  simp only [hsupport, ite_false, zero_mul]


theorem movingFrequencyPageAverage_collision_gate {σ : Type*}
    (value : σ → ℕ) (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (outside : List ℕ)
    (hprime : ∀ i, (value i).Prime)
    (F : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData σ k → ℤ → ℤ → ℤ → ℝ)
    (T : Bool → MovingSlotData σ n)
    (hT : T false = buildMovingSlotData n t small (bulkSlotLeaves n m slot) samples)
    (nodes : Bool → List MovingFormulaNode) (R : ℤ)
    (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) (A : ℂ) :
    movingFrequencyPageAverage value outside F E T nodes R r input Q y * A =
      if Function.Injective (value ∘ slot) then
        movingFrequencyPageAverage value outside F E T nodes R r input Q y * A else 0 := by
  by_cases h : Function.Injective (value ∘ slot)
  · simp only [h, ite_true]
  · rw [ite_eq_right h, movingFrequencyPageAverage_zero_of_bulk_collision value n m slot
      t small samples outside hprime h F E T hT nodes R r input Q y, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPattern_supported_arithmetic {B C I : Type*} [Fintype I] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (base value : Fin (N + 1) → ℕ)
    (hv : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), value i = base i)
    (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hf : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).Frequencies (· ≠ 0))
    (hinj : Function.Injective (value ∘ movingPatternBulkEmbedding e slot))
    (hcross : ∀ i j, bulkIndexPredicate (movingPatternBulkEmbedding e slot) i ≠
      bulkIndexPredicate (movingPatternBulkEmbedding e slot) j → value i ≠ value j)
    (hout : ∀ j p, p ∈ outside → (value (movingPatternBulkEmbedding e slot j)).Coprime p)
    (R : ℤ) (r : ℕ) [NeZero r]
    (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
    (hr : R ^ (n + 1) ∣ (r : ℤ))
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (D : ∀ i, Bool → (ZMod (p i))ˣ)
    (z : TreeLeafIndex n × Fin m → (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hz : ∀ j, (value (movingPatternBulkEmbedding e slot j) : ZMod (∏ i, bulkResidueModuli r p i)) =
      (z j : ZMod _))
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    let hvalue := fun i => (hprime i).ne_zero
    movingFrequencyPageAverage value outside F E T
        (fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b)
          (.prime false) (.prime true)) R r input Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (D i) T =
    frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
        F E T childBound R r input Q y (bulkResidueEquiv r p hc z).1 *
      ∏ i, frozenBulkSpectatorHaar base n m t (fun b => movingPatternFiniteSmall e n (small b))
        (movingPatternFiniteSamples e n pattern) (D i) perm (g i)
        ((bulkResidueEquiv r p hc z).2 i) := by
  have hfixed := fun b => movingPattern_nonbulk_values e tierB tierC slot base value hv
    (small b) pattern (hsmall b) hB htier b
  exact movingSupportedArithmetic_bulk_residues base value n m (movingPatternBulkEmbedding e slot)
    hv t (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
    (fun b => (hfixed b).1) (fun b => (hfixed b).2) perm
    (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternFinBulkData_build e n m t small slot perm pattern) F E outside childBound pivotBound
    (fun i => (hprime i).ne_zero) hf (fun _ _ _ i _ => hprime i)
    (movingPatternFinBulkData_bulk_nodup e tierB tierC t small slot perm pattern hsmall hB htier)
    hinj (fun _ _ _ i _ j _ h => hcross i j h)
    (fun _ _ _ i _ hi p hp => by
      obtain ⟨j, rfl⟩ := hi
      exact hout j p hp)
    R r (movingPatternFinBulkData_compensationAbsent e tierB tierC n m t small slot perm pattern hB htier)
    hR hr p hc g hg D z hz input Q y


theorem movingPattern_arithmetic_collision_gate {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (value : Fin (N + 1) → ℕ) (hprime : ∀ i, (value i).Prime)
    (outside : List ℕ)
    (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
    (nodes : Bool → List MovingFormulaNode) (R : ℤ) (r : ℕ) [NeZero r]
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) (A : ℂ) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    movingFrequencyPageAverage value outside F E T nodes R r input Q y * A =
      if Function.Injective (value ∘ movingPatternBulkEmbedding e slot) then
        movingFrequencyPageAverage value outside F E T nodes R r input Q y * A else 0 := by
  exact movingFrequencyPageAverage_collision_gate value n m (movingPatternBulkEmbedding e slot)
    (t false) (movingPatternFiniteSmall e n (small false)) (movingPatternFiniteSamples e n pattern false)
    outside hprime F E (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternFinBulkData_build e n m t small slot perm pattern false) nodes R r input Q y A

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyBulkNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem arithmeticLeafSupport_mean_le {Q : ℕ} [NeZero Q]
    (S : Finset ℤ) (N n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
    (t : FrequencyTree (S × S) n)
    (data : (ZMod Q)ˣ → List (ZMod Q)ˣ → Option (ArithmeticSplitData Q × ArithmeticSplitData Q))
    (hmatch : ∀ P past d e, data P past = some (d, e) →
      d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
        e.hasFrequencies (treeNodeFrequencies S n t past.length).2) :
    (Fintype.card (TreeLeafTuple (ZMod Q)ˣ n) : ℝ)⁻¹ *
        (∑ z : TreeLeafTuple (ZMod Q)ˣ n, arithmeticLeafSupport n data z) ≤
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
  have he : (∏ j ∈ Finset.range (2 ^ n - 1),
      pairFrequencySupportBound D (treeNodeFrequencies S n t j)) =
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
    rw [← frequencySplitList_length S n t]
    exact prod_range_list_getD _ _ _
  unfold arithmeticLeafSupport
  apply treeLeaf_average_le (G := (ZMod Q)ˣ) n
    (fun P x => sequentialSupport (fun past y => arithmeticPairSplitTest (data P past) y)
      [] (2 ^ n - 1) (treeLeafSplitEquiv n P x)) _
  intro P
  exact (arithmetic_leaf_support_fixed_frequencies (data P) (treeNodeFrequencies S n t)
    D hD (hmatch P) (treeNodeFrequencies_divisor_bound S N D hD hS hdiv n t) n P).trans_eq he

theorem uniform_average_norm_average_mul_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → B → ℂ) (w : B → ℂ) (C K : ℝ) (hC : 0 ≤ C)
    (hw : ∀ b, ‖w b‖ ≤ C)
    (hf : ∀ b, (Fintype.card A : ℝ)⁻¹ * ∑ a, ‖f a b‖ ≤ K) :
    (Fintype.card A : ℝ)⁻¹ *
      (∑ a, ‖(Fintype.card B : ℂ)⁻¹ * ∑ b, f a b * w b‖) ≤ C * K := by
  have hpoint (a : A) : ‖(Fintype.card B : ℂ)⁻¹ * ∑ b, f a b * w b‖ ≤
      (Fintype.card B : ℝ)⁻¹ * ∑ b, C * ‖f a b‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hw b) (norm_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ *
        ∑ a, (Fintype.card B : ℝ)⁻¹ * ∑ b, C * ‖f a b‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hpoint a)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card B : ℝ)⁻¹ * ∑ b, C * ((Fintype.card A : ℝ)⁻¹ * ∑ a, ‖f a b‖) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ (Fintype.card B : ℝ)⁻¹ * ∑ _b : B, C * K := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf b) hC
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

section
variable {σ : Type*} (base : σ → ℕ) (tier : σ → ℕ) (S : Finset ℤ) (n m R : ℕ)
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
  (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : ∀ s ∈ S, s.natAbs ≤ N)
  (hdiv : ∀ q : ℕ, q ≠ 0 → q ≤ N ^ 2 → (q.divisors.card : ℝ) ≤ D)
  (hm : 0 < m)

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frequencyModelBulkCore_mean_le (x y : ℤ) :
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        (∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          ‖movingFrequencyCore (Function.extend slot (fun j => (z j).val.val) base) F E T R x y‖) ≤
      (‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod := by
  intro T
  let data := frequencyModelPairData base S n R t hS hR small a x y
  let amp := ‖movingDataWeight (F false) (E false) (T false)‖ *
    ‖movingDataWeight (F true) (E true) (T true)‖
  have hs := arithmeticLeafSupport_mean_le S N n D hD (fun s hs => ⟨hS s hs, hN s hs⟩)
    hdiv t data (frequencyModelPairData_frequencies base S n R t hS hR small a x y)
  calc
    _ ≤ (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        ∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          amp * arithmeticLeafSupport n data
            ((treeLeafTupleEquiv (ZMod (R ^ (n - 1 + 2)))ˣ n).symm (bulkBlockProduct z)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun z _ =>
        frequencyModelBulkCore_norm_support base tier S n m R t hS hR slot small a hslot hsmall ha hbase F E x y z
    _ = amp * ((Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        ∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          arithmeticLeafSupport n data
            ((treeLeafTupleEquiv (ZMod (R ^ (n - 1 + 2)))ˣ n).symm (bulkBlockProduct z))) := by
      rw [← Finset.mul_sum]
      ring
    _ = amp * ((Fintype.card (TreeLeafTuple (ZMod (R ^ (n - 1 + 2)))ˣ n) : ℝ)⁻¹ *
        ∑ z : TreeLeafTuple (ZMod (R ^ (n - 1 + 2)))ˣ n, arithmeticLeafSupport n data z) := by
      rw [arithmeticLeafSupport_bulk_average n m hm data]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg (norm_nonneg _) (norm_nonneg _))

include hslot hsmall ha hbase hS hR hD hN hdiv hm in

theorem frequencyModelBulkPage_mean_le (input : PublishedProgressionInput)
    (Q : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    let T := fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ) : ℝ)⁻¹ *
        (∑ z : TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ,
          ‖movingFrequencyCorePageAverage (Function.extend slot (fun j => (z j).val.val) base)
            F E T R (R ^ (n - 1 + 2)) input Q Y‖) ≤
      2 * ((‖movingDataWeight (F false) (E false) (T false)‖ *
        ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) := by
  intro T
  have h := uniform_average_norm_average_mul_le
    (A := TreeLeafIndex n × Fin m → (ZMod (R ^ (n - 1 + 2)))ˣ)
    (B := ZMod (R ^ (n - 1 + 2)) × (ZMod (R ^ (n - 1 + 2)))ˣ)
    (fun z (xy : ZMod (R ^ (n - 1 + 2)) × (ZMod (R ^ (n - 1 + 2)))ˣ) =>
      movingFrequencyCore (Function.extend slot (fun j => (z j).val.val) base) F E T R
        xy.1.val xy.2.val.val)
    (fun xy => pageGiantWeight input Q (R ^ (n - 1 + 2)) xy.2.val.val Y)
    2 ((‖movingDataWeight (F false) (E false) (T false)‖ *
      ‖movingDataWeight (F true) (E true) (T true)‖) *
      ((frequencySplitList S n t).map (pairFrequencySupportBound D)).prod) (by norm_num)
    (fun xy => pageGiantWeight_norm_le_two input Q (R ^ (n - 1 + 2)) _ Y hY)
    (fun xy => frequencyModelBulkCore_mean_le base tier S n m R t hS hR slot small a
      hslot hsmall ha hbase F E N D hD hN hdiv hm xy.1.val xy.2.val.val)
  simpa only [movingFrequencyCorePageAverage] using h

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenSpectatorAbsolute.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem frozenBulkSpectatorPair_absolute_mean_le {σ : Type*} {q : ℕ} [Fact q.Prime]
    (hq : 3 ≤ q) (base : σ → ℕ) (n m : ℕ) (hm : 0 < m)
    (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ b, movingGiantFrequencyUnits q n (t b))
    (hsmall : ∀ b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ b, ((samples b).values base).UnitsAt q)
    (D : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (g : ZMod q → ℂ) (hg : g 0 = 0) (henergy : ∑ x : ZMod q, ‖g x‖ ^ 2 ≤ (q : ℝ))
    (a : (ZMod q)ˣ × (ZMod q)ˣ) :
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod q)ˣ) : ℝ)⁻¹ *
      (∑ z : TreeLeafIndex n × Fin m → (ZMod q)ˣ,
        ‖frozenBulkSpectatorPair base n m t small samples D e g a z‖) ≤ (3 : ℝ) ^ (2 ^ n) := by
  have hex (b : Bool) := (buildMovingGiantTree n (t b)
    (movingSlotValues base n (small b)) ((samples b).values base)).exists_field_diagram
      (buildMovingGiantTree_units (t b) _ _ (hfreq b) (hsmall b) (hsamples b))
  choose U R _ _ hR using hex
  let d (b : Bool) : SpectatorDiagram q n :=
    ⟨D b, U b, R b, a.1, a.2, transferConjugations n false⟩
  have he (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ) :
      frozenBulkSpectatorPair base n m t small samples D e
        g a z =
      (d false).bulkValue g z *
        conj ((d true).bulkValue g (z ∘ e.symm)) := by
    unfold frozenBulkSpectatorPair
    rw [show movingFieldGiantAmplitude g (D false)
        (buildMovingGiantTree n (t false) (movingSlotValues base n (small false))
          ((samples false).values base)) a.1 a.2 _ = _ from
        hR false g (D false) a.1 a.2 _ false,
      show movingFieldGiantAmplitude g (D true)
        (buildMovingGiantTree n (t true) (movingSlotValues base n (small true))
          ((samples true).values base)) a.1 a.2 _ = _ from
        hR true g (D true) a.1 a.2 _ false]
    rfl
  simp_rw [he]
  exact spectator_bulk_absolute_le hq hm g hg henergy (d false) (d true) e

theorem frozenBulkSpectatorHaar_absolute_mean_le {σ : Type*} {q : ℕ} [Fact q.Prime]
    (hq : 3 ≤ q) (base : σ → ℕ) (n m : ℕ) (hm : 0 < m)
    (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ b, movingGiantFrequencyUnits q n (t b))
    (hsmall : ∀ b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ b, ((samples b).values base).UnitsAt q)
    (D : Bool → (ZMod q)ˣ) (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (g : ZMod q → ℂ) (hg : g 0 = 0) (henergy : ∑ x : ZMod q, ‖g x‖ ^ 2 ≤ (q : ℝ)) :
    (Fintype.card (TreeLeafIndex n × Fin m → (ZMod q)ˣ) : ℝ)⁻¹ *
      (∑ z : TreeLeafIndex n × Fin m → (ZMod q)ˣ,
        ‖frozenBulkSpectatorHaar base n m t small samples D e g z‖) ≤ (3 : ℝ) ^ (2 ^ n) := by
  let F := frozenBulkSpectatorPair base n m t small samples D e g
  have hmean := uniform_average_norm_average_mul_le
    (A := TreeLeafIndex n × Fin m → (ZMod q)ˣ)
    (B := (ZMod q)ˣ × (ZMod q)ˣ) (fun z a => F a z) (fun _ => 1) 1 ((3 : ℝ) ^ (2 ^ n))
    (by norm_num) (fun _ => by simp)
    (fun a => frozenBulkSpectatorPair_absolute_mean_le hq base n m hm t small samples
      hfreq hsmall hsamples D e g hg henergy a)
  simp only [mul_one, one_mul] at hmean
  have hratio : ‖(Fintype.card (ZMod q)ˣ : ℂ) / (q : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_one (by positivity : (0 : ℝ) < q)).mpr
    exact_mod_cast (ZMod.card_units q ▸ Nat.sub_le q 1)
  apply le_trans _ hmean
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro z _
  rw [frozenBulkSpectatorHaar, norm_mul]
  exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans_eq (one_mul _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkResidueAbsolute.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem uniform_equiv_product_average_real {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) (f : B → ℝ) (g : C → ℝ) :
    (Fintype.card A : ℝ)⁻¹ * (∑ a, f (e a).1 * g (e a).2) =
      ((Fintype.card B : ℝ)⁻¹ * ∑ b, f b) *
        ((Fintype.card C : ℝ)⁻¹ * ∑ c, g c) := by
  rw [e.sum_comp (fun z => f z.1 * g z.2), Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring


theorem bulk_residue_absolute_mean_le {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ) (Y : J → ℝ) (hY : ∀ j, 0 ≤ Y j)
    (F : (J → (ZMod r)ˣ) → ℂ) (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (C : I → ℝ)
    (hF : (Fintype.card (J → (ZMod r)ˣ) : ℝ)⁻¹ * ∑ a, ‖F a‖ ≤ B)
    (hG : ∀ i, (Fintype.card (J → (ZMod (p i))ˣ) : ℝ)⁻¹ * ∑ a, ‖G i a‖ ≤ C i) :
    (Fintype.card (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) : ℝ)⁻¹ *
      (∑ x : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ,
        ‖(F (bulkResidueEquiv r p hc x).1 *
          ∏ j, pageGiantWeight P Q (∏ i, bulkResidueModuli r p i) (x j).val.val (Y j)) *
          ∏ i, G i ((bulkResidueEquiv r p hc x).2 i)‖) ≤
      (2 : ℝ) ^ Fintype.card J * (B * ∏ i, C i) := by
  let e := bulkResidueEquiv (J := J) r p hc
  have hpage (x : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) :
      ‖∏ j, pageGiantWeight P Q (∏ i, bulkResidueModuli r p i) (x j).val.val (Y j)‖ ≤
        (2 : ℝ) ^ Fintype.card J := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      pageGiantWeight_norm_le_two P Q _ _ _ (hY j))).trans_eq (by simp)
  have hspec := product_uniform_mean_le (fun i a => ‖G i a‖) (fun _ _ => norm_nonneg _)
    C hG
  have hspec0 : 0 ≤ (Fintype.card (∀ i, J → (ZMod (p i))ˣ) : ℝ)⁻¹ *
      ∑ a : ∀ i, J → (ZMod (p i))ˣ, ∏ i, ‖G i (a i)‖ := by positivity
  calc
    _ ≤ (Fintype.card (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) : ℝ)⁻¹ *
        ∑ x : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ,
          (2 : ℝ) ^ Fintype.card J * (‖F (e x).1‖ * ∏ i, ‖G i ((e x).2 i)‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro x _
      have hgn : 0 ≤ ∏ i, ‖G i ((e x).2 i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpage x) (norm_nonneg (F (e x).1))) hgn
      simpa only [norm_mul, norm_prod, mul_assoc, mul_comm, mul_left_comm] using hp
    _ = (2 : ℝ) ^ Fintype.card J *
        (((Fintype.card (J → (ZMod r)ˣ) : ℝ)⁻¹ * ∑ a, ‖F a‖) *
          ((Fintype.card (∀ i, J → (ZMod (p i))ˣ) : ℝ)⁻¹ *
            ∑ a : ∀ i, J → (ZMod (p i))ˣ, ∏ i, ‖G i (a i)‖)) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ Fintype.card J), mul_assoc]
      rw [uniform_equiv_product_average_real e (fun a => ‖F a‖) (fun a => ∏ i, ‖G i (a i)‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hF hspec hspec0 hB) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternKernelNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical SchwartzMap


theorem realValueKernelPair_norm_le {σ : Type*}
    (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n)
    (hcomp : ∀ b, (T b).CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) :
    ‖realValueKernelPair value childBound pivotBound T ψ X lo hi hlo hhi φ G L R‖ ≤
      (movingFourierVariationBudget ψ V lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 := by
  have hb (b) := realValueKernel_norm value i childBound pivotBound (T b) (hcomp b)
    ψ X lo hi V hlo hhi (hV b) φ G B D hB hD hφ hlip hout L R
  have hpos := (norm_nonneg _).trans (hb false)
  rw [realValueKernelPair, norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul (hb false) (hb true) (norm_nonneg _) hpos

theorem movingPattern_kernel_norm_le {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (value : Fin (N + 1) → ℝ) (childBound pivotBound : ℕ → ℕ)
    (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) :
    ‖realValueKernelPair value childBound pivotBound
      (movingPatternFinBulkData e n m t small slot perm pattern) ψ X lo hi hlo hhi φ G L R‖ ≤
      (movingFourierVariationBudget ψ V lo hi n *
        (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 :=
  realValueKernelPair_norm_le value (movingPatternBulkEmbedding e slot j₀) childBound pivotBound _
    (fun b => movingPatternFinBulkData_compensationAbsent e tierB tierC n m t small slot perm pattern hB htier b j₀)
    ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L R

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternIntegrand.lean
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

noncomputable def movingPatternBulkIntegrand : BulkIntegrand (TreeLeafIndex n × Fin m) :=
  (bulkLogKernelPairIntegrand base (selectedBulkSet (movingPatternBulkEmbedding e slot))
    childBound pivotBound (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternBulkSet_compensationAbsent e tierB tierC t small slot perm pattern hB htier)
    (movingPatternBulkEmbedding e slot j₀) ((mem_selectedBulkSet _ _).mpr ⟨j₀, rfl⟩)
    ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L U).pullBulk base (movingPatternBulkEmbedding e slot)

theorem movingPatternBulkIntegrand_norm (z : (TreeLeafIndex n × Fin m) → ℝ) :
    ‖movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U z‖ ≤
    (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 :=
  movingPattern_kernel_norm_le e tierB tierC t small slot perm pattern hB htier
    (bulkLogValues base (selectedBulkSet (movingPatternBulkEmbedding e slot))
      (bulkCoordinateInsert base (movingPatternBulkEmbedding e slot) z))
    childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U

theorem movingPatternBulkIntegrand_nat
    (base₀ value : Fin (N + 1) → ℕ)
    (hv : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), value i = base₀ i)
    (hvalue : ∀ i, value i ≠ 0)
    (hf : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier
      (fun i => (base₀ i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq
      φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
      (fun j => Real.log (value (movingPatternBulkEmbedding e slot j) : ℝ)) =
    movingRealKernelPair value T
      (fun b => (T b).formulaNodes value hvalue childBound pivotBound
        (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hf b)
        (.prime false) (.prime true)) ψ X lo hi hlo hhi φ G L U :=
  movingPattern_bulk_kernel_nat e t small slot perm pattern base₀ value hv hvalue
    childBound pivotBound hf ψ X lo hi hlo hhi φ G L U

theorem PublishedProgressionInput.movingPatternBulkIntegrand_comparison
    (P : PublishedProgressionInput) {r₀ : ℕ}
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r₀)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q a : TreeLeafIndex n × Fin m → ℕ) (u v : TreeLeafIndex n × Fin m → ℝ)
    (hq : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q) (ha : ∀ i, (a i).Coprime (q i))
    (hu : ∀ i, 1 ≤ u i) (huv : ∀ i, u i ≤ v i) (hshort : ∀ i, v i ≤ u i + 1)
    (hmass : ∀ i, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let K := movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier base
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
    ‖(∫ z, K z ∂Measure.pi (fun i => primeLogCellMeasure (q i) (a i) (u i) (v i))) -
      ∫ z, K z ∂Measure.pi (fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i))‖ ≤
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ i,
        bulkKernelPairComparisonBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 Bφ Dφ *
          bulkPrimeErrorFactor P Q (u i) :=
  P.movingPattern_kernel_integral_comparison e tierB tierC t small slot perm pattern hB htier hsmall
    base childBound pivotBound j₀ ψ X lo hi V hlo hhi hfreq φ G Bφ Dφ hBφ hDφ hφ hlip hout L U
    hQ q a u v hq hqQ ha hu huv hshort hmass

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem movingPattern_bulk_supported_identity {B C I : Type*} [Fintype I] {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (base value : Fin (N + 1) → ℕ)
    (hv : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), value i = base i)
    (hprime : ∀ i, (value i).Prime) (childBound pivotBound : ℕ → ℕ)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
    (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
    (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
    (outside : List ℕ)
    (hcross : ∀ i j, bulkIndexPredicate (movingPatternBulkEmbedding e slot) i ≠
      bulkIndexPredicate (movingPatternBulkEmbedding e slot) j → value i ≠ value j)
    (hout : ∀ j p, p ∈ outside → (value (movingPatternBulkEmbedding e slot j)).Coprime p)
    (R : ℤ) (r : ℕ) [NeZero r]
    (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
    (hr : R ^ (n + 1) ∣ (r : ℤ))
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (twist : ∀ i, Bool → (ZMod (p i))ˣ)
    (z : TreeLeafIndex n × Fin m → (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hz : ∀ j, (value (movingPatternBulkEmbedding e slot j) : ZMod (∏ i, bulkResidueModuli r p i)) =
      (z j : ZMod _))
    (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
    (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let nodes := fun b => (data b).formulaNodes value (fun i => (hprime i).ne_zero)
      childBound pivotBound
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq b)
      (.prime false) (.prime true)
    movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U *
      (movingFrequencyPageAverage value outside F E data nodes R r P Q y *
        ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data) =
      if Function.Injective (value ∘ movingPatternBulkEmbedding e slot) then
        movingPatternBulkIntegrand e tierB tierC t small slot perm pattern hB htier
          (fun i => (base i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hV
          φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
          (fun j => Real.log (value (movingPatternBulkEmbedding e slot j) : ℝ)) *
        (frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
          F E data childBound R r P Q y (bulkResidueEquiv r p hc z).1 *
          ∏ i, frozenBulkSpectatorHaar base n m t (fun b => movingPatternFiniteSmall e n (small b))
            (movingPatternFiniteSamples e n pattern) (twist i) perm (g i)
            ((bulkResidueEquiv r p hc z).2 i))
      else 0 := by
  intro data nodes
  by_cases hinj : Function.Injective (value ∘ movingPatternBulkEmbedding e slot)
  · rw [ite_eq_left hinj]
    rw [movingPatternBulkIntegrand_nat e tierB tierC t small slot perm pattern hB htier
      childBound pivotBound j₀ ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
      base value hv (fun i => (hprime i).ne_zero) hfreq]
    congr 1
    exact movingPattern_supported_arithmetic e tierB tierC t small slot perm pattern hsmall hB htier
      base value hv F E outside childBound pivotBound hprime
      (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq)
      hinj hcross hout R r hR hr p hc g hg twist z hz P Q y
  · rw [ite_eq_right hinj]
    have hzero := movingPattern_arithmetic_collision_gate e t small slot perm pattern value hprime
      outside F E nodes R r P Q y (∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data)
    dsimp only at hzero
    rw [ite_eq_right hinj] at hzero
    rw [hzero, mul_zero]

end Ostmann

end OAI

end
