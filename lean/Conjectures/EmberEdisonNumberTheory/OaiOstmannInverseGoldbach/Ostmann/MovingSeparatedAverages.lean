import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatedPatternPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAtomSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageRegularAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/InternalPatternWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators


noncomputable def internalPatternWeight {I C A : Type*} [Fintype I]
    (pattern : I → C) (μ : I → A → ℝ) (prime : A → ℕ) (x : C → A) : ℝ :=
  ∏ i, (prime (x (pattern i)) : ℝ) * μ i (x (pattern i))


theorem internalPatternWeight_bound {I C A : Type*} [Fintype I] [Fintype C]
    (pattern : I → C) (rep : ∀ c, {i : I // pattern i = c})
    (μ : I → A → ℝ) (prime : A → ℕ) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime)
    (hμ : ∀ i a, 0 ≤ μ i a) (hbound : ∀ i a, (prime a : ℝ) * μ i a ≤ E)
    (x : C → A) :
    internalPatternWeight pattern μ prime x * (∏ c, (prime (x c) : ℝ)⁻¹) ≤
      ((2 : ℝ) ^ Fintype.card C * E ^ (Fintype.card I - Fintype.card C)) *
        ∏ c, μ (rep c).val (x c) := by
  have hp : ∀ a, (2 : ℝ) ≤ prime a := fun a => by exact_mod_cast (hprime a).two_le
  have hi (c : C) : (prime (x c) : ℝ)⁻¹ ≤ ((prime (x c) : ℝ) - 1)⁻¹ := by
    apply inv_anti₀ (by linarith [hp (x c)])
    linarith
  have hw : 0 ≤ internalPatternWeight pattern μ prime x :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hμ i _))
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun c _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (fun c _ => hi c)) hw).trans
      (repeated_pattern_prior_domination pattern rep μ (fun a => (prime a : ℝ)) E hp hμ hbound x)

theorem internalPatternWeight_complex_bound {I C A : Type*} [Fintype I] [Fintype C]
    (pattern : I → C) (rep : ∀ c, {i : I // pattern i = c})
    (μ : I → A → ℝ) (prime : A → ℕ) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime)
    (hμ : ∀ i a, 0 ≤ μ i a) (hbound : ∀ i a, (prime a : ℝ) * μ i a ≤ E)
    (G : (C → A) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hG : ∀ x, ‖G x‖ ≤ B)
    (x : C → A) :
    ‖(internalPatternWeight pattern μ prime x : ℂ) * G x‖ *
        (∏ c, (prime (x c) : ℝ)⁻¹) ≤
      (B * ((2 : ℝ) ^ Fintype.card C * E ^ (Fintype.card I - Fintype.card C))) *
        ∏ c, μ (rep c).val (x c) := by
  have hw : 0 ≤ internalPatternWeight pattern μ prime x :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hμ i _))
  have hc : 0 ≤ ∏ c, (prime (x c) : ℝ)⁻¹ :=
    Finset.prod_nonneg (fun c _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  calc
    _ ≤ internalPatternWeight pattern μ prime x * B * (∏ c, (prime (x c) : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG x) hw) hc
    _ = B * (internalPatternWeight pattern μ prime x * (∏ c, (prime (x c) : ℝ)⁻¹)) := by ring
    _ ≤ B * (((2 : ℝ) ^ Fintype.card C * E ^ (Fintype.card I - Fintype.card C)) *
        ∏ c, μ (rep c).val (x c)) :=
      mul_le_mul_of_nonneg_left (internalPatternWeight_bound pattern rep μ prime E hprime hμ hbound x) hB
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCompensationWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingSampleProduct {A : Type*} (value : A → ℕ) :
    {n : ℕ} → MovingSampleSlots A n → ℕ
  | _, .leaf => 1
  | n + 1, .node u l r =>
      MovingSlotReversal.naturalProduct value (flattenMovingSlots n (movingCompensationSlots n u)) *
        movingSampleProduct value l * movingSampleProduct value r

theorem movingCompensationProduct_indexed {A : Type*} (value : A → ℕ) (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → A) n) :
    MovingSlotReversal.naturalProduct value (flattenMovingSlots n (movingCompensationSlots n a)) =
      ∏ t : TreeLeafIndex n, ∏ j : Fin 4, value (treeLeafTupleEquiv (Fin 4 → A) n a t j) := by
  induction n with
  | zero =>
      simp only [flattenMovingSlots, movingCompensationSlots, MovingSlotReversal.naturalProduct,
        List.map_ofFn, List.prod_ofFn]
      change (∏ j : Fin 4, value (a j)) = ∏ _t : Unit, ∏ j : Fin 4, value (a j)
      simp only [Fintype.prod_unique]
  | succ n ih =>
      simp only [movingCompensationSlots, flattenMovingSlots, movingNaturalProduct_append, ih]
      change _ = ∏ t : TreeLeafIndex n ⊕ TreeLeafIndex n,
        ∏ j : Fin 4, value (treeLeafTupleEquiv (Fin 4 → A) (n + 1) a t j)
      rw [Fintype.prod_sum_type]
      rfl

theorem movingSampleProduct_coordinates {A : Type*} (value : A → ℕ) {n : ℕ}
    (a : MovingSampleSlots A n) :
    movingSampleProduct value a =
      ∏ i : MovingSampleIndex n, value (movingSampleCoordinates A n a i) := by
  induction a with
  | leaf => rfl
  | @node n u l r hl hr =>
      change _ = ∏ i : (TreeLeafIndex n × Fin 4) ⊕ (Bool × MovingSampleIndex n), _
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_bool]
      rw [movingSampleProduct, movingCompensationProduct_indexed, hl, hr]
      simp only [movingSampleCoordinates, Equiv.coe_fn_mk]
      ring

noncomputable def movingCompensationExtra {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ
  | _, .leaf _ _, _, _, _ => 1
  | _, .node _ _ _ u _ _, _, _, _ => MovingSlotReversal.naturalProduct value u


theorem movingDataWeight_compensations {σ : Type*} (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (a : MovingSampleSlots σ n) :
    movingDataWeight F (movingCompensationExtra value) (buildMovingSlotData n t small bulk a) =
      (movingSampleProduct value a : ℂ) *
        movingDataWeight F (fun _ _ _ _ => 1) (buildMovingSlotData n t small bulk a) := by
  induction a with
  | leaf => simp only [buildMovingSlotData, movingDataWeight, movingSampleProduct, Nat.cast_one, one_mul]
  | @node n u l r hl hr =>
      simp only [buildMovingSlotData, movingDataWeight, movingCompensationExtra,
        hl, hr, movingSampleProduct, Nat.cast_mul, Complex.ofReal_natCast,
        Complex.ofReal_one, one_mul, star_mul, star_natCast]
      ring


theorem movingSamples_compensated_prior {A : Type*} (μ : ℕ → A → ℝ)
    (value : A → ℕ) {n : ℕ} (a : MovingSampleSlots A n) :
    (movingSampleProduct value a : ℝ) * movingSamplesPrior μ a =
      ∏ i : MovingSampleIndex n,
        (value (movingSampleCoordinates A n a i) : ℝ) *
          μ (movingSampleTier i) (movingSampleCoordinates A n a i) := by
  rw [movingSampleProduct_coordinates, movingSamplesPrior_coordinates,
    Nat.cast_prod, Finset.prod_mul_distrib]

theorem movingSamples_compensated_pattern {A C : Type*} (μ : ℕ → A → ℝ)
    (value : A → ℕ) (n : ℕ) (pattern : MovingSampleIndex n → C) (x : C → A) :
    let a := (movingSampleCoordinates A n).symm (x ∘ pattern)
    (movingSampleProduct value a : ℝ) * movingSamplesPrior μ a =
      internalPatternWeight pattern (fun i => μ (movingSampleTier i)) value x := by
  dsimp only
  rw [movingSamples_compensated_prior, Equiv.apply_symm_apply]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSamplePairPatterns.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingSamplePairCoordinates (A : Type*) (n : ℕ) :
    (MovingSampleSlots A n × MovingSampleSlots A n) ≃ (Bool × MovingSampleIndex n → A) where
  toFun a i := if i.1 then movingSampleCoordinates A n a.2 i.2
    else movingSampleCoordinates A n a.1 i.2
  invFun x := ((movingSampleCoordinates A n).symm (fun i => x (false, i)),
    (movingSampleCoordinates A n).symm (fun i => x (true, i)))
  left_inv a := by
    rcases a with ⟨l, r⟩
    simp only [Bool.false_eq_true, ite_false, ite_true, Equiv.symm_apply_apply]
  right_inv x := by
    funext i
    rcases i with ⟨b, i⟩
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Equiv.apply_symm_apply]

@[simp] theorem movingSamplePairCoordinates_left {A : Type*} (n : ℕ)
    (x : Bool × MovingSampleIndex n → A) (i : MovingSampleIndex n) :
    movingSampleCoordinates A n ((movingSamplePairCoordinates A n).symm x).1 i = x (false, i) := by
  exact congrFun ((movingSampleCoordinates A n).apply_symm_apply (fun i => x (false, i))) i

@[simp] theorem movingSamplePairCoordinates_right {A : Type*} (n : ℕ)
    (x : Bool × MovingSampleIndex n → A) (i : MovingSampleIndex n) :
    movingSampleCoordinates A n ((movingSamplePairCoordinates A n).symm x).2 i = x (true, i) := by
  exact congrFun ((movingSampleCoordinates A n).apply_symm_apply (fun i => x (true, i))) i

theorem sum_movingSamplePair {A M : Type*} [Fintype A] [AddCommMonoid M]
    (n : ℕ) (F : MovingSampleSlots A n → MovingSampleSlots A n → M) :
    (∑ l, ∑ r, F l r) = ∑ x : Bool × MovingSampleIndex n → A,
      F ((movingSamplePairCoordinates A n).symm x).1 ((movingSamplePairCoordinates A n).symm x).2 := by
  have hs := Fintype.sum_prod_type (fun a : MovingSampleSlots A n × MovingSampleSlots A n => F a.1 a.2)
  have he := (movingSamplePairCoordinates A n).symm.sum_comp
    (fun a : MovingSampleSlots A n × MovingSampleSlots A n => F a.1 a.2)
  simp only [finite_univ_canonical] at hs he ⊢
  exact hs.symm.trans he.symm


theorem card_movingSamplePairIndex (n : ℕ) :
    Fintype.card (Bool × MovingSampleIndex n) = 4 * n * 2 ^ n := by
  rw [Fintype.card_prod, Fintype.card_bool, card_movingSampleIndex]
  ring

theorem movingSamplePair_compensated_prior {A : Type*} (μ : ℕ → A → ℝ)
    (value : A → ℕ) (n : ℕ) (x : Bool × MovingSampleIndex n → A) :
    let a := (movingSamplePairCoordinates A n).symm x
    ((movingSampleProduct value a.1 : ℝ) * movingSamplesPrior μ a.1) *
      ((movingSampleProduct value a.2 : ℝ) * movingSamplesPrior μ a.2) =
        ∏ i : Bool × MovingSampleIndex n, (value (x i) : ℝ) * μ (movingSampleTier i.2) (x i) := by
  dsimp only
  rw [movingSamples_compensated_prior, movingSamples_compensated_prior,
    Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [movingSamplePairCoordinates_left, movingSamplePairCoordinates_right]
  ring


theorem sum_movingSamplePair_patterns {A M : Type*} [Fintype A] [AddCommMonoid M]
    (n : ℕ) (F : MovingSampleSlots A n → MovingSampleSlots A n → M) :
    letI := sampleSetoidFintype (Bool × MovingSampleIndex n)
    (∑ l, ∑ r, F l r) =
      ∑ s : Setoid (Bool × MovingSampleIndex n),
        ∑ x : {x : Quotient s → A // Function.Injective x},
          let a := (movingSamplePairCoordinates A n).symm (fun i => x.val (Quotient.mk'' i))
          F a.1 a.2 := by
  let _ := sampleSetoidFintype (Bool × MovingSampleIndex n)
  have h₁ := sum_movingSamplePair n F
  have h₂ := sum_sample_equality_patterns (I := Bool × MovingSampleIndex n) (A := A) (M := M)
      (fun x => F ((movingSamplePairCoordinates A n).symm x).1
        ((movingSamplePairCoordinates A n).symm x).2)
  simp only [finite_univ_canonical] at h₁ h₂ ⊢
  exact h₁.trans h₂

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternTree.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


def movingPatternSamples (C : Type*) (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) : MovingSampleSlots C n :=
  (movingSampleCoordinates C n).symm (fun i => pattern (side, i))

theorem movingPatternSamples_map {C A : Type*} (f : C → A) (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) :
    (movingPatternSamples C n pattern side).map f =
      movingPatternSamples A n (f ∘ pattern) side := by
  apply (movingSampleCoordinates A n).injective
  funext i
  rw [movingSampleCoordinates_map]
  simp only [movingPatternSamples, Equiv.apply_symm_apply, Function.comp_apply]

theorem movingPatternSamples_pair {C : Type*} (n : ℕ)
    (pattern : Bool × MovingSampleIndex n → C) :
    (movingPatternSamples C n pattern false, movingPatternSamples C n pattern true) =
      (movingSamplePairCoordinates C n).symm pattern := rfl

theorem treeLeafMap_list_comp {A B C : Type*} (f : A → B) (g : B → C)
    (n : ℕ) (x : TreeLeafTuple (List A) n) :
    treeLeafMap (List.map g) n (treeLeafMap (List.map f) n x) =
      treeLeafMap (List.map (g ∘ f)) n x := by
  induction n with
  | zero => exact List.map_map
  | succ n ih => exact Prod.ext (ih x.1) (ih x.2)

def movingPatternSlotData {B C : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (side : Bool) : MovingSlotData (B ⊕ C) n :=
  buildMovingSlotData n t (treeLeafMap (List.map Sum.inl) n small)
    (treeLeafMap (List.map Sum.inl) n bulk)
    (movingPatternSamples (B ⊕ C) n (Sum.inr ∘ pattern) side)


theorem movingPatternSlotData_evaluate {A B C : Type*} (external : B → A) (internal : C → A)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) :
    (movingPatternSlotData n t small bulk pattern side).map (Sum.elim external internal) =
      buildMovingSlotData n t (treeLeafMap (List.map external) n small)
        (treeLeafMap (List.map external) n bulk)
        (movingPatternSamples A n (internal ∘ pattern) side) := by
  unfold movingPatternSlotData
  rw [buildMovingSlotData_map, treeLeafMap_list_comp, treeLeafMap_list_comp,
    movingPatternSamples_map]
  rfl

theorem movingPatternSlotData_levels {B C : Type*} (tierB : B → ℕ) (tierC : C → ℕ)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, n ≤ tierB i)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2) (side : Bool) :
    (movingPatternSlotData n t small bulk pattern side).Levels (Sum.elim tierB tierC) := by
  apply buildMovingSlotData_levels
  · intro i hi
    rw [flattenMovingSlots_map] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact hsmall j hj
  · intro i hi
    rw [flattenMovingSlots_map] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact hbulk j hj
  · apply movingSampleCoordinates_levels
    intro i
    exact htier (side, i)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleOccurrence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingCompensationSlots_mem {A : Type*} (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → A) n) (t : TreeLeafIndex n) (j : Fin 4) :
    treeLeafTupleEquiv (Fin 4 → A) n a t j ∈
      flattenMovingSlots n (movingCompensationSlots n a) := by
  induction n with
  | zero => exact List.mem_ofFn.mpr ⟨j, rfl⟩
  | succ n ih =>
    cases t with
    | inl t => exact List.mem_append_left _ (ih a.1 t)
    | inr t => exact List.mem_append_right _ (ih a.2 t)


theorem movingSample_occurs {A : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List A) n) (a : MovingSampleSlots A n)
    (i : MovingSampleIndex n) :
    ∃ o ∈ (buildMovingSlotData n t small bulk a).occurrences,
      movingSampleCoordinates A n a i ∈ o.current.compensationSlots := by
  induction a with
  | leaf => exact Empty.elim i
  | @node n a l r hl hr =>
    let U := flattenMovingSlots n (movingCompensationSlots n a)
    let CL := flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1
    let CR := flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2
    let L := buildMovingSlotData n t.2.1
      (appendMovingSlotLeaves n (movingCompensationSlots n a) small.1) bulk.1 l
    let R := buildMovingSlotData n t.2.2
      (appendMovingSlotLeaves n (movingCompensationSlots n a) small.2) bulk.2 r
    change ∃ o ∈ (MovingSlotData.node t.1 CL CR U L R).occurrences,
      movingSampleCoordinates A (n + 1) (.node a l r) i ∈ o.current.compensationSlots
    rcases i with ⟨ti, j⟩ | ⟨b, i⟩
    · refine ⟨⟨n + 1, MovingSlotData.step t.1 CL CR U L R false, []⟩, List.mem_cons_self, ?_⟩
      exact movingCompensationSlots_mem n a ti j
    · cases b with
      | false =>
        obtain ⟨o, ho, hi⟩ := hr t.2.2
          (appendMovingSlotLeaves n (movingCompensationSlots n a) small.2) bulk.2 i
        refine ⟨o.extend (MovingSlotData.step t.1 CL CR U L R false), ?_, hi⟩
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩))
      | true =>
        obtain ⟨o, ho, hi⟩ := hl t.2.1
          (appendMovingSlotLeaves n (movingCompensationSlots n a) small.1) bulk.1 i
        refine ⟨o.extend (MovingSlotData.step t.1 CL CR U L R true), ?_, hi⟩
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))


theorem movingPattern_representative_nonempty {B C : Type*}
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (c : C) :
    Nonempty (MovingPairRepresentativeOccurrences
      (fun side => movingPatternSlotData n (t side) (small side) (bulk side) pattern side) (.inr c)) := by
  let i := rep c
  have h := movingSample_occurs n (t i.val.1)
    (treeLeafMap (List.map Sum.inl) n (small i.val.1)) (treeLeafMap (List.map Sum.inl) n (bulk i.val.1))
    (movingPatternSamples (B ⊕ C) n (Sum.inr ∘ pattern) i.val.1) i.val.2
  simp only [movingPatternSamples, Equiv.apply_symm_apply, Function.comp_apply, i.property] at h
  obtain ⟨o, ho, hi⟩ := h
  change o ∈ (movingPatternSlotData n (t i.val.1) (small i.val.1) (bulk i.val.1) pattern i.val.1).occurrences at ho
  obtain ⟨k, hk, hko⟩ := List.mem_iff_getElem.mp ho
  refine ⟨⟨i.val.1, ⟨⟨k, hk⟩, ?_⟩⟩⟩
  simpa only [List.get_eq_getElem, hko] using hi

noncomputable def movingPatternRepresentative {B C : Type*}
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (c : C) :
    MovingPairRepresentativeOccurrences
      (fun side => movingPatternSlotData n (t side) (small side) (bulk side) pattern side) (.inr c) :=
  Classical.choice (movingPattern_representative_nonempty n t small bulk pattern rep c)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalFiber.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingInternalPairFactor_fiber {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ)
    (x₀ y₀ : ZMod p) (v : SquareLiftPairs p x₀ y₀) :
    movingInternalPairFactor value T p v.1.1 v.2.1 =
      movingInternalBaseFactor value T p x₀ y₀ *
        (if ∀ j : MovingPrimeOccurrences value T p,
          let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
          let L := movingPrimeOccurrenceLine value T p j
          φ L.a * v.1.1 + φ L.b * v.2.1 ≠ 0 then 1 else 0) := by
  let A := ∀ j : MovingPrimeOccurrences value T p,
    let φ := MovingSlotReversal.naturalReduction p value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a * x₀ + φ L.b * y₀ = 0
  let B := ∀ j : MovingPrimeOccurrences value T p,
    let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a * v.1.1 + φ L.b * v.2.1 ≠ 0
  have hs : (∀ side, movingInternalLocalSupport value (T side) p v.1.1 v.2.1) ↔ A ∧ B := by
    rw [movingInternalLocalSupport_occurrences]
    simp only [map_add, map_mul, naturalReduction_square, v.1.property, v.2.property]
    exact forall_and
  change (if ∀ side, movingInternalLocalSupport value (T side) p v.1.1 v.2.1 then 1 else 0) =
    (if A then 1 else 0) * (if B then 1 else 0)
  by_cases ha : A
  · by_cases hb : B
    · simp only [ite_eq_left (hs.mpr ⟨ha, hb⟩), ite_eq_left ha, ite_eq_left hb, mul_one]
    · simp only [ite_eq_right (fun h => hb (hs.mp h).2), ite_eq_left ha, ite_eq_right hb, mul_zero]
  · simp only [ite_eq_right (fun h => ha (hs.mp h).1), ite_eq_right ha, zero_mul]


theorem movingInternalPairFactor_fiber_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (x₀ y₀ : ZMod p) (hy : y₀ ≠ 0)
    (hbase : ∀ j : MovingPrimeOccurrences value T p,
      let φ := MovingSlotReversal.naturalReduction p value
      let L := movingPrimeOccurrenceLine value T p j
      φ L.a * x₀ + φ L.b * y₀ = 0) :
    ((p : ℝ) ^ 2)⁻¹ *
      ‖(∑ v : SquareLiftPairs p x₀ y₀, movingInternalPairFactor value T p v.1.1 v.2.1) -
        (p : ℂ) ^ 2‖ ≤ 2 * (2 ^ n - 1 : ℕ) / (p : ℝ) := by
  let J := MovingPrimeOccurrences value T p
  let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
  let L := movingPrimeOccurrenceLine value T p
  let bad := fun v : SquareLiftPairs p x₀ y₀ => ∃ j : J, φ (L j).a * v.1.1 + φ (L j).b * v.2.1 = 0
  have hr (j : J) : squareReduction p (φ (L j).a) ≠ 0 ∨ squareReduction p (φ (L j).b) ≠ 0 := by
    simp only [φ, naturalReduction_square]
    exact movingPrimeOccurrenceLine_nonzero tier value hprime hdisjoint T hlevels p hf j
  have hlocal := square_lift_nonzero_rows_removed_mass_le
    (fun j : J => φ (L j).a) (fun j : J => φ (L j).b) x₀ y₀ hy hr
    (by simpa only [φ, naturalReduction_square] using hbase)
    (fun _ => (1 : ℂ)) 1 (by norm_num) (by simp)
  have hid (v : SquareLiftPairs p x₀ y₀) :
      movingInternalPairFactor value T p v.1.1 v.2.1 - 1 = -(if bad v then 1 else 0) := by
    rw [movingInternalPairFactor_on_fiber value T p x₀ y₀ hbase]
    change (if ∀ j : J, φ (L j).a * v.1.1 + φ (L j).b * v.2.1 ≠ 0 then 1 else 0) - 1 =
      -(if bad v then 1 else 0)
    by_cases h : bad v
    · have hn : ¬ ∀ j : J, φ (L j).a * v.1.1 + φ (L j).b * v.2.1 ≠ 0 := by
        obtain ⟨j, hj⟩ := h
        exact fun hall => hall j hj
      simp only [ite_eq_right hn, ite_eq_left h, zero_sub]
    · have hg : ∀ j : J, φ (L j).a * v.1.1 + φ (L j).b * v.2.1 ≠ 0 := not_exists.mp h
      simp only [ite_eq_left hg, ite_eq_right h, sub_self, neg_zero]
  have hsum : (∑ v : SquareLiftPairs p x₀ y₀, movingInternalPairFactor value T p v.1.1 v.2.1) -
      (p : ℂ) ^ 2 = -(∑ v ∈ Finset.univ.filter bad, (1 : ℂ)) := by
    calc
      _ = ∑ v : SquareLiftPairs p x₀ y₀, (movingInternalPairFactor value T p v.1.1 v.2.1 - 1) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, squareLiftPairs_card, Nat.cast_pow]
      _ = ∑ v : SquareLiftPairs p x₀ y₀, -(if bad v then 1 else 0) := Finset.sum_congr rfl (fun v _ => hid v)
      _ = _ := by rw [Finset.sum_neg_distrib, Finset.sum_filter]
  rw [hsum, norm_neg]
  have hbound : (Fintype.card J : ℝ) / p ≤ 2 * (2 ^ n - 1 : ℕ) / (p : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast movingPrimeOccurrences_card value T p
  have he : ((p : ℝ) ^ 2)⁻¹ * ‖∑ v ∈ Finset.univ.filter bad, (1 : ℂ)‖ ≤
      (Fintype.card J : ℝ) / p := by
    simpa only [bad, φ, L, J, one_mul, div_eq_mul_inv, mul_comm] using hlocal
  exact he.trans hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalAverageError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingInternalPairFactor_fiber_norm_le {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime]
    (x₀ y₀ : ZMod p) (v : SquareLiftPairs p x₀ y₀) :
    ‖movingInternalPairFactor value T p v.1.val v.2.val‖ ≤
      ‖movingInternalBaseFactor value T p x₀ y₀‖ := by
  rw [movingInternalPairFactor_fiber, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  split_ifs <;> norm_num

theorem movingInternalPairFactor_normalized_fiber_norm_le {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime]
    (x₀ y₀ : ZMod p) :
    ‖((p : ℂ) ^ 2)⁻¹ *
        (∑ v : SquareLiftPairs p x₀ y₀, movingInternalPairFactor value T p v.1.val v.2.val)‖ ≤
      ‖movingInternalBaseFactor value T p x₀ y₀‖ := by
  have hp : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ ((p : ℝ) ^ 2)⁻¹ * ∑ _v : SquareLiftPairs p x₀ y₀,
        ‖movingInternalBaseFactor value T p x₀ y₀‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
        movingInternalPairFactor_fiber_norm_le value T p x₀ y₀ v)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        squareLiftPairs_card, Nat.cast_pow]
      rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]

theorem movingInternalPairFactor_normalized_fiber_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (x₀ y₀ : ZMod p) (hy : y₀ ≠ 0) :
    ‖((p : ℂ) ^ 2)⁻¹ *
        (∑ v : SquareLiftPairs p x₀ y₀, movingInternalPairFactor value T p v.1.1 v.2.1) -
        movingInternalBaseFactor value T p x₀ y₀‖ ≤
      (2 * (2 ^ n - 1 : ℕ) / (p : ℝ)) * ‖movingInternalBaseFactor value T p x₀ y₀‖ := by
  let A := ∀ j : MovingPrimeOccurrences value T p,
    let φ := MovingSlotReversal.naturalReduction p value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a * x₀ + φ L.b * y₀ = 0
  by_cases h : A
  · have hval : movingInternalBaseFactor value T p x₀ y₀ = 1 := ite_eq_left h
    have hb := movingInternalPairFactor_fiber_error tier value hprime hdisjoint T hlevels p hf x₀ y₀ hy h
    have hp : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have he (z : ℂ) : ((p : ℂ) ^ 2)⁻¹ * z - 1 = ((p : ℂ) ^ 2)⁻¹ * (z - (p : ℂ) ^ 2) := by
      rw [mul_sub, inv_mul_cancel₀ hp]
    rw [hval, norm_one, mul_one, he, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    exact hb
  · have hval : movingInternalBaseFactor value T p x₀ y₀ = 0 := ite_eq_right h
    have hz (v : SquareLiftPairs p x₀ y₀) : movingInternalPairFactor value T p v.1.1 v.2.1 = 0 := by
      rw [movingInternalPairFactor_fiber, hval, zero_mul]
    simp only [hz, Finset.sum_const_zero, mul_zero, hval, sub_self, norm_zero, le_refl]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalHaarError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingInternalPairFactor_haar_norm_le {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    ‖(Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2)‖ ≤
      (Fintype.card (ZMod p × (ZMod p)ˣ) : ℝ)⁻¹ *
        ∑ z : ZMod p × (ZMod p)ˣ, ‖movingInternalBaseFactor value T p z.1 z.2‖ := by
  rw [externalSquare_raw_average p (movingInternalPairFactor value T p), norm_mul,
    norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ =>
    movingInternalPairFactor_normalized_fiber_norm_le value T p z.1 z.2)

theorem movingInternalPairFactor_haar_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0)) :
    ‖(Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2) -
      (Fintype.card (ZMod p × (ZMod p)ˣ) : ℂ)⁻¹ *
        (∑ z : ZMod p × (ZMod p)ˣ, movingInternalBaseFactor value T p z.1 z.2)‖ ≤
      (2 * (2 ^ n - 1 : ℕ) / (p : ℝ)) *
        ((Fintype.card (ZMod p × (ZMod p)ˣ) : ℝ)⁻¹ *
          ∑ z : ZMod p × (ZMod p)ˣ, ‖movingInternalBaseFactor value T p z.1 z.2‖) := by
  let c : ℂ := (Fintype.card (ZMod p × (ZMod p)ˣ) : ℂ)⁻¹
  let w : ℝ := (Fintype.card (ZMod p × (ZMod p)ˣ) : ℝ)⁻¹
  let K : ℝ := 2 * (2 ^ n - 1 : ℕ) / (p : ℝ)
  let H := fun z : ZMod p × (ZMod p)ˣ => ((p : ℂ) ^ 2)⁻¹ *
    ∑ v : SquareLiftPairs p z.1 (z.2 : ZMod p), movingInternalPairFactor value T p v.1.1 v.2.1
  let G := fun z : ZMod p × (ZMod p)ˣ => movingInternalBaseFactor value T p z.1 z.2
  have havg : (Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
      (∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2) =
      c * ∑ z, H z := by
    exact externalSquare_raw_average p (movingInternalPairFactor value T p)
  have he (z : ZMod p × (ZMod p)ˣ) : ‖H z - G z‖ ≤ K * ‖G z‖ :=
    movingInternalPairFactor_normalized_fiber_error tier value hprime hdisjoint T hlevels p hf
      z.1 z.2 (Units.ne_zero z.2)
  have hc : ‖c‖ = w := by simp only [c, w, norm_inv, Complex.norm_natCast]
  have hw : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [havg]
  change ‖c * (∑ z, H z) - c * (∑ z, G z)‖ ≤ K * (w * ∑ z, ‖G z‖)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hc]
  calc
    w * ‖∑ z, (H z - G z)‖ ≤ w * ∑ z, ‖H z - G z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ ≤ w * ∑ z, K * ‖G z‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => he z) hw
    _ = _ := by rw [← Finset.mul_sum]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalProbabilityError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingInternalBaseFactor_norm_average {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    (Fintype.card (ZMod p × (ZMod p)ˣ) : ℝ)⁻¹ *
      (∑ z : ZMod p × (ZMod p)ˣ, ‖movingInternalBaseFactor value T p z.1 z.2‖) =
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b) := by
  have he (z : ZMod p × (ZMod p)ˣ) :
      (movingInternalBaseFactor value T p z.1 z.2).re =
        ‖movingInternalBaseFactor value T p z.1 z.2‖ := by
    unfold movingInternalBaseFactor
    split_ifs <;> simp
  have h := congrArg Complex.re (movingInternalBaseFactor_average value T p)
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, he] using h

theorem movingInternalPairFactor_probability_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0)) :
    let prob := internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b)
    ‖(Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2) -
        (prob : ℂ)‖ ≤ (2 * (2 ^ n - 1 : ℕ) / (p : ℝ)) * prob := by
  have h := movingInternalPairFactor_haar_error tier value hprime hdisjoint T hlevels p hf
  rw [movingInternalBaseFactor_average, movingInternalBaseFactor_norm_average] at h
  exact h

theorem movingInternalPairFactor_probability_norm_le {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    ‖(Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
        (∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2)‖ ≤
      internalLineProbability true
        (fun j => MovingSlotReversal.naturalReduction p value
          (movingPrimeOccurrenceLine value T p j).a)
        (fun j => MovingSlotReversal.naturalReduction p value
          (movingPrimeOccurrenceLine value T p j).b) := by
  have h := movingInternalPairFactor_haar_norm_le value T p
  rwa [movingInternalBaseFactor_norm_average] at h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalProductError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingInternalHaarAverage {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] : ℂ :=
  (Fintype.card (ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ) : ℂ)⁻¹ *
    ∑ z : ZMod (p ^ 2) × (ZMod (p ^ 2))ˣ, movingInternalPairFactor value T p z.1 z.2

noncomputable def movingInternalLineProbability {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] : ℝ :=
  internalLineProbability true
    (fun j => MovingSlotReversal.naturalReduction p value
      (movingPrimeOccurrenceLine value T p j).a)
    (fun j => MovingSlotReversal.naturalReduction p value
      (movingPrimeOccurrenceLine value T p j).b)

theorem movingInternalLineProbability_nonneg {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    0 ≤ movingInternalLineProbability value T p := internalLineProbability_nonneg _ _ _

theorem movingInternalLineProbability_le_inv {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (base : MovingPrimeOccurrences value T p) :
    movingInternalLineProbability value T p ≤ (p : ℝ)⁻¹ := by
  unfold movingInternalLineProbability
  rw [movingInternalBaseProbability_eq_flags tier value hprime hdisjoint T hlevels p hf base]
  unfold internalLineFlagWeight internalLineScalar
  simp only [ite_true]
  split_ifs
  · rfl
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)


theorem movingInternalProduct_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (P : Finset ℕ) [∀ p : P, Fact p.val.Prime]
    (hf : ∀ p : P, ∀ side, (T side).Frequencies (fun s => (s : ZMod p.val) ≠ 0)) :
    ‖(∏ p : P, movingInternalHaarAverage value T p.val) -
        ∏ p : P, (movingInternalLineProbability value T p.val : ℂ)‖ ≤
      (2 * (2 ^ n - 1 : ℕ) * ∑ p : P, (p.val : ℝ)⁻¹) *
        ∏ p : P, movingInternalLineProbability value T p.val := by
  have h := finite_relative_product_error (Finset.univ : Finset P)
    (fun p => movingInternalHaarAverage value T p.val)
    (fun p => (movingInternalLineProbability value T p.val : ℂ))
    (fun p => movingInternalLineProbability value T p.val)
    (fun p => 2 * (2 ^ n - 1 : ℕ) / (p.val : ℝ))
    (fun p _ => movingInternalLineProbability_nonneg value T p.val)
    (fun p _ => div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (fun p _ => movingInternalPairFactor_probability_norm_le value T p.val)
    (fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg
      (movingInternalLineProbability_nonneg value T p.val)])
    (fun p _ => movingInternalPairFactor_probability_error tier value hprime hdisjoint T hlevels p.val (hf p))
  simpa only [div_eq_mul_inv, ← Finset.mul_sum] using h


theorem movingInternalProduct_weighted_error {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (P : Finset ℕ) [∀ p : P, Fact p.val.Prime]
    (hf : ∀ p : P, ∀ side, (T side).Frequencies (fun s => (s : ZMod p.val) ≠ 0))
    (W : ℂ) (B : ℝ)
    (hW : ‖W‖ * (∏ p : P, movingInternalLineProbability value T p.val) ≤ B) :
    ‖W * ((∏ p : P, movingInternalHaarAverage value T p.val) -
        ∏ p : P, (movingInternalLineProbability value T p.val : ℂ))‖ ≤
      B * (2 * (2 ^ n - 1 : ℕ) * ∑ p : P, (p.val : ℝ)⁻¹) := by
  have hK : 0 ≤ 2 * (2 ^ n - 1 : ℕ) * ∑ p : P, (p.val : ℝ)⁻¹ := by positivity
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (movingInternalProduct_error tier value hprime hdisjoint T hlevels P hf) (norm_nonneg W)).trans
  calc
    _ = (‖W‖ * (∏ p : P, movingInternalLineProbability value T p.val)) *
        (2 * (2 ^ n - 1 : ℕ) * ∑ p : P, (p.val : ℝ)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW hK

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def movingFrequencyPairSupport {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (nodes : Bool → List MovingFormulaNode) (R x y : ℤ) : Prop :=
  ∀ side, movingRegularOutsidePairwise value outside (T side) ∧
    (∀ f ∈ nodes side, f.guard.frequencyBounds) ∧
    movingFrequencyGate value R (T side) x y

noncomputable def movingFrequencyPairFactor {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n)
    (nodes : Bool → List MovingFormulaNode) (R x y : ℤ) : ℂ :=
  if movingFrequencyPairSupport value outside T nodes R x y then
    movingDataWeight (F false) (E false) (T false) *
      conj (movingDataWeight (F true) (E true) (T true)) else 0

noncomputable def movingSpectatorPairFactor {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : Bool → (ZMod q)ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (x y : ZMod q) : ℂ :=
  movingModularSpectator value q g (D false) (T false) x y *
    conj (movingModularSpectator value q g (D true) (T true) x y)


theorem movingSeparatedPairResidueCoefficient_product {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (P : Finset ℕ)
    (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
      ∀ i ∈ o.current.compensationSlots, value i ∈ P) (x y : ℕ) :
    movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R x y =
      movingFrequencyPairFactor value outside F E T nodes R x y *
        (∏ p ∈ P, movingInternalPairFactor value T p x y) *
        ∏ i ∈ S, movingSpectatorPairFactor value (q i) (g i) (fun side => D side i) T x y := by
  have hint := movingInternalPairFactor_product value T P hcover (x : ℤ) (y : ℤ)
  simp only [Int.cast_natCast] at hint
  rw [hint]
  have hsplit : (∀ side, movingSeparatedSupport value outside (T side) (nodes side) R x y) ↔
      movingFrequencyPairSupport value outside T nodes R x y ∧
        (∀ side, movingPrimeLineSupport value (T side) x y ∧
          movingSquareLineSupport value (T side) x y) := by
    simp only [movingSeparatedSupport, movingFrequencyPairSupport, Bool.forall_bool]
    tauto
  have hprod : (∏ i ∈ S,
        movingSpectatorPairFactor value (q i) (g i) (fun side => D side i) T x y) =
      (∏ i ∈ S, movingModularSpectator value (q i) (g i) (D false i) (T false) x y) *
        conj (∏ i ∈ S, movingModularSpectator value (q i) (g i) (D true i) (T true) x y) := by
    simp only [movingSpectatorPairFactor, Finset.prod_mul_distrib, map_prod]
  rw [hprod]
  unfold movingSeparatedPairResidueCoefficient movingSeparatedResidueCoefficient
    movingFrequencyPairFactor
  by_cases h0 : movingSeparatedSupport value outside (T false) (nodes false) R x y
  · by_cases h1 : movingSeparatedSupport value outside (T true) (nodes true) R x y
    · have hall : ∀ side, movingSeparatedSupport value outside (T side) (nodes side) R x y := by
        simp only [Bool.forall_bool]; exact ⟨h0, h1⟩
      obtain ⟨hf, hi⟩ := hsplit.mp hall
      simp only [ite_eq_left h0, ite_eq_left h1, ite_eq_left hf, ite_eq_left hi, map_mul, Int.cast_natCast]
      ring
    · have hall : ¬ (movingFrequencyPairSupport value outside T nodes R x y ∧
          ∀ side, movingPrimeLineSupport value (T side) x y ∧
            movingSquareLineSupport value (T side) x y) := fun h => h1 (hsplit.mpr h true)
      by_cases hf : movingFrequencyPairSupport value outside T nodes R x y
      · have hi := fun hi => hall ⟨hf, hi⟩
        simp only [ite_eq_left h0, ite_eq_right h1, ite_eq_left hf, ite_eq_right hi,
          map_zero, mul_zero, zero_mul]
      · simp only [ite_eq_left h0, ite_eq_right h1, ite_eq_right hf,
          map_zero, mul_zero, zero_mul]
  · have hall : ¬ (movingFrequencyPairSupport value outside T nodes R x y ∧
        ∀ side, movingPrimeLineSupport value (T side) x y ∧
          movingSquareLineSupport value (T side) x y) := fun h => h0 (hsplit.mpr h false)
    by_cases hf : movingFrequencyPairSupport value outside T nodes R x y
    · have hi := fun hi => hall ⟨hf, hi⟩
      simp only [ite_eq_right h0, ite_eq_left hf, ite_eq_right hi, mul_zero, zero_mul]
    · simp only [ite_eq_right h0, ite_eq_right hf, zero_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingArithmeticBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingArithmeticBlocks {I : Type*} (P : Finset ℕ) (S : Finset I) :=
  Unit ⊕ (P ⊕ S)


def movingArithmeticModuli {I : Type*} (r : ℕ) (q : I → ℕ)
    (P : Finset ℕ) (S : Finset I) : MovingArithmeticBlocks P S → ℕ
  | .inl _ => r
  | .inr (.inl p) => p.val ^ 2
  | .inr (.inr i) => q i.val

theorem movingArithmeticModuli_product {I : Type*} (r : ℕ) (q : I → ℕ)
    (P : Finset ℕ) (S : Finset I) :
    (∏ b, movingArithmeticModuli r q P S b) =
      r * ((∏ p ∈ P, p) ^ 2 * ∏ i ∈ S, q i) := by
  simp only [Fintype.prod_sum_type, movingArithmeticModuli, Fintype.prod_unique,
    Finset.prod_coe_sort, Finset.prod_pow]
  have hp : (∏ x : P, (x : ℕ)) = ∏ p ∈ P, p := Finset.prod_coe_sort P (fun p : ℕ => p)
  rw [hp]

theorem movingFrequencyPairFactor_modEq {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (hf : ∀ side, (T side).Frequencies (· ≠ 0))
    (hR : ∀ side, (T side).frequencyProduct ∣ R) (x y a b M : ℤ)
    (hM : R ^ (n + 1) ∣ M) (hx : x ≡ a [ZMOD M]) (hy : y ≡ b [ZMOD M]) :
    movingFrequencyPairFactor value outside F E T nodes R x y =
      movingFrequencyPairFactor value outside F E T nodes R a b := by
  have he (side : Bool) := movingFrequencyGate_modEq value R (T side) (hf side) (hR side)
    x y a b (hx.of_dvd hM) (hy.of_dvd hM)
  have hs : movingFrequencyPairSupport value outside T nodes R x y ↔
      movingFrequencyPairSupport value outside T nodes R a b := by
    simp only [movingFrequencyPairSupport, he]
  by_cases h : movingFrequencyPairSupport value outside T nodes R a b
  · simp only [movingFrequencyPairFactor, ite_eq_left (hs.mpr h), ite_eq_left h]
  · simp only [movingFrequencyPairFactor, ite_eq_right (fun hxy => h (hs.mp hxy)),
      ite_eq_right h]

theorem crtExternalPairEquiv_casts {B : Type*} [Fintype B] (a : B → ℕ)
    [NeZero (∏ i, a i)] (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (z : ZMod (∏ i, a i) × (ZMod (∏ i, a i))ˣ) (i : B) :
    ((z.1.val : ZMod (a i)), ((z.2 : ZMod (∏ i, a i)).val : ZMod (a i))) =
      ((crtExternalPairEquiv a hc z i).1, ((crtExternalPairEquiv a hc z i).2 : ZMod (a i))) := by
  rcases z with ⟨x, y⟩
  rw [crtExternalPairEquiv_apply, crtUnitEquiv_apply, ZMod.prodEquivPi_apply]
  apply Prod.ext
  · have h := congrArg (ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i))
        (ZMod (a i))) (ZMod.natCast_zmod_val x)
    simpa only [map_natCast] using h
  · have h := congrArg (ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i))
        (ZMod (a i))) (ZMod.natCast_zmod_val (y : ZMod (∏ i, a i)))
    change ((y : ZMod (∏ i, a i)).val : ZMod (a i)) =
      (ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ZMod (a i)))
        (y : ZMod (∏ i, a i))
    simpa only [map_natCast] using h

noncomputable def movingArithmeticLocalFactor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) (P : Finset ℕ) (S : Finset I) :
    (b : MovingArithmeticBlocks P S) →
      ZMod (movingArithmeticModuli r q P S b) × (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ
  | .inl _, z => movingFrequencyPairFactor value outside F E T nodes R
      z.1.val (show (ZMod r)ˣ from z.2).val.val
  | .inr (.inl p), z => movingInternalPairFactor value T p.val z.1 (show (ZMod (p.val ^ 2))ˣ from z.2).val
  | .inr (.inr i), z => movingSpectatorPairFactor value (q i.val) (g i.val)
      (fun side => D side i.val) T z.1 (show (ZMod (q i.val))ˣ from z.2).val

theorem movingArithmeticBlocks_average {I : Type*} (r : ℕ) (q : I → ℕ)
    (P : Finset ℕ) (S : Finset I)
    [∀ b, NeZero (movingArithmeticModuli r q P S b)]
    [NeZero (∏ b, movingArithmeticModuli r q P S b)]
    (hc : Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
      (movingArithmeticModuli r q P S c)))
    (f : ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ) :
    (Fintype.card (ZMod (∏ b, movingArithmeticModuli r q P S b) ×
      (ZMod (∏ b, movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      (∑ z, ∏ b, f b (crtExternalPairEquiv (movingArithmeticModuli r q P S) hc z b)) =
    ∏ b, (Fintype.card (ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ * ∑ z, f b z := by
  let e := crtExternalPairEquiv (movingArithmeticModuli r q P S) hc
  rw [e.sum_comp (fun x => ∏ b, f b (x b)), Fintype.card_congr e, Fintype.card_pi]
  rw [← Fintype.prod_sum]
  simp only [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingArithmeticModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingArithmeticModuli_ne_zero {I : Type*} (r : ℕ) (q : I → ℕ)
    (P : Finset ℕ) (S : Finset I) (hr : r ≠ 0)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ i ∈ S, (q i).Prime)
    (b : MovingArithmeticBlocks P S) : movingArithmeticModuli r q P S b ≠ 0 := by
  rcases b with u | (p | i)
  · exact hr
  · exact pow_ne_zero _ (hp p.val p.property).ne_zero
  · exact (hq i.val i.property).ne_zero

theorem movingArithmeticModuli_coprime {I : Type*} (r : ℕ) (q : I → ℕ)
    (P : Finset ℕ) (S : Finset I)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ i ∈ S, (q i).Prime)
    (hinj : Set.InjOn q S)
    (hrp : ∀ p ∈ P, r.Coprime p) (hrq : ∀ i ∈ S, r.Coprime (q i))
    (hd : ∀ p ∈ P, ∀ i ∈ S, p ≠ q i) :
    Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
      (movingArithmeticModuli r q P S c)) := by
  rintro (u | (p | i)) (v | (t | j)) hne
  · cases u; cases v
    exact False.elim (hne rfl)
  · exact (hrp t.val t.property).pow_right 2
  · exact hrq j.val j.property
  · exact (hrp p.val p.property).symm.pow_left 2
  · have hpt : p.val ≠ t.val := fun h => hne (by rw [Subtype.ext h])
    exact (((Nat.coprime_primes (hp p.val p.property) (hp t.val t.property)).mpr hpt).pow_left 2).pow_right 2
  · exact ((Nat.coprime_primes (hp p.val p.property) (hq j.val j.property)).mpr
      (hd p.val p.property j.val j.property)).pow_left 2
  · exact (hrq i.val i.property).symm
  · exact ((Nat.coprime_primes (hp t.val t.property) (hq i.val i.property)).mpr
      (hd t.val t.property i.val i.property)).symm.pow_right 2
  · have hij : q i.val ≠ q j.val := fun h =>
      hne (by rw [Subtype.ext (hinj i.property j.property h)])
    exact (Nat.coprime_primes (hq i.val i.property) (hq j.val j.property)).mpr hij

theorem movingArithmeticModuli_periods {I : Type*} (r : ℕ) (q : I → ℕ)
    (P : Finset ℕ) (S : Finset I) (R : ℤ) (k : ℕ) (hR : R ^ k ∣ (r : ℤ)) :
    (R ^ k ∣ ((∏ b, movingArithmeticModuli r q P S b : ℕ) : ℤ)) ∧
    (∀ p ∈ P, (p ^ 2 : ℤ) ∣ ((∏ b, movingArithmeticModuli r q P S b : ℕ) : ℤ)) ∧
    (∀ i ∈ S, (q i : ℤ) ∣ ((∏ b, movingArithmeticModuli r q P S b : ℕ) : ℤ)) := by
  constructor
  · apply hR.trans
    exact_mod_cast (Finset.dvd_prod_of_mem (movingArithmeticModuli r q P S)
      (Finset.mem_univ (Sum.inl ())))
  constructor
  · intro p hp
    have h : p ^ 2 ∣ ∏ b, movingArithmeticModuli r q P S b :=
      Finset.dvd_prod_of_mem (movingArithmeticModuli r q P S)
        (Finset.mem_univ (Sum.inr (Sum.inl (⟨p, hp⟩ : P))))
    exact_mod_cast h
  · intro i hi
    have h : q i ∣ ∏ b, movingArithmeticModuli r q P S b :=
      Finset.dvd_prod_of_mem (movingArithmeticModuli r q P S)
        (Finset.mem_univ (Sum.inr (Sum.inr (⟨i, hi⟩ : S))))
    exact_mod_cast h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

section
variable {σ I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
  (value : σ → ℕ) (outside : List ℕ)
  (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
  (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
  (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
  {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
  (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
  [NeZero (∏ b, movingArithmeticModuli r q P S b)]
  (hf : ∀ side, (T side).Frequencies (· ≠ 0))
  (hR : ∀ side, (T side).frequencyProduct ∣ R)
  (hfrequency : R ^ (n + 1) ∣ (r : ℤ))
  (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
    ∀ i ∈ o.current.compensationSlots, value i ∈ P)
  (hc : Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
    (movingArithmeticModuli r q P S c)))

include hf hR hfrequency hcover hc


theorem movingSeparatedPairResidueCoefficient_crt
    (z : ZMod (∏ b, movingArithmeticModuli r q P S b) ×
      (ZMod (∏ b, movingArithmeticModuli r q P S b))ˣ) :
    movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R
      z.1.val (z.2 : ZMod (∏ b, movingArithmeticModuli r q P S b)).val =
    ∏ b, movingArithmeticLocalFactor q value outside F E g D T nodes R r P S b
      (crtExternalPairEquiv (movingArithmeticModuli r q P S) hc z b) := by
  let a := movingArithmeticModuli r q P S
  let e := crtExternalPairEquiv a hc
  let f := movingArithmeticLocalFactor q value outside F E g D T nodes R r P S
  let x := z.1.val
  let y := (z.2 : ZMod (∏ b, a b)).val
  have hcasts (b) := crtExternalPairEquiv_casts a hc z b
  have hfreq : f (.inl ()) (e z (.inl ())) =
      movingFrequencyPairFactor value outside F E T nodes R x y := by
    let v : ZMod r × (ZMod r)ˣ := e z (.inl ())
    have hl : (x : ZMod r) = v.1 := congrArg Prod.fst (hcasts (.inl ()))
    have hr : (y : ZMod r) = (v.2 : ZMod r) := congrArg Prod.snd (hcasts (.inl ()))
    have hx : (x : ℤ) ≡ (v.1.val : ℤ) [ZMOD (r : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ r).mp
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        hl
    have hy : (y : ℤ) ≡ ((v.2 : ZMod r).val : ℤ) [ZMOD (r : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ r).mp
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
        hr
    exact (movingFrequencyPairFactor_modEq value outside F E T nodes R hf hR
      x y v.1.val (v.2 : ZMod r).val r hfrequency hx hy).symm
  have hint (p : P) : f (.inr (.inl p)) (e z (.inr (.inl p))) =
      movingInternalPairFactor value T p.val x y := by
    have hl : (x : ZMod (p.val ^ 2)) = (e z (.inr (.inl p))).1 :=
      congrArg Prod.fst (hcasts (.inr (.inl p)))
    have hr : (y : ZMod (p.val ^ 2)) =
        (show (ZMod (p.val ^ 2))ˣ from (e z (.inr (.inl p))).2).val :=
      congrArg Prod.snd (hcasts (.inr (.inl p)))
    exact congrArg₂ (movingInternalPairFactor value T p.val) hl.symm hr.symm
  have hspec (i : S) : f (.inr (.inr i)) (e z (.inr (.inr i))) =
      movingSpectatorPairFactor value (q i.val) (g i.val) (fun side => D side i.val) T x y := by
    have hl : (x : ZMod (q i.val)) = (e z (.inr (.inr i))).1 :=
      congrArg Prod.fst (hcasts (.inr (.inr i)))
    have hr : (y : ZMod (q i.val)) =
        (show (ZMod (q i.val))ˣ from (e z (.inr (.inr i))).2).val :=
      congrArg Prod.snd (hcasts (.inr (.inr i)))
    exact congrArg₂ (movingSpectatorPairFactor value (q i.val) (g i.val)
      (fun side => D side i.val) T) hl.symm hr.symm
  change movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R x y =
    ∏ b, f b (e z b)
  rw [movingSeparatedPairResidueCoefficient_product q value outside F E g D S T nodes R P hcover]
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, hfreq, hint, hspec]
  rw [Finset.prod_coe_sort P (fun p => movingInternalPairFactor value T p x y),
    Finset.prod_coe_sort S (fun i =>
      movingSpectatorPairFactor value (q i) (g i) (fun side => D side i) T x y)]
  ring


theorem movingSeparatedPairResidueCoefficient_average
    [∀ b, NeZero (movingArithmeticModuli r q P S b)] :
    (Fintype.card (ZMod (∏ b, movingArithmeticModuli r q P S b) ×
      (ZMod (∏ b, movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      (∑ z : ZMod (∏ b, movingArithmeticModuli r q P S b) ×
        (ZMod (∏ b, movingArithmeticModuli r q P S b))ˣ, movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R
        z.1.val (z.2 : ZMod (∏ b, movingArithmeticModuli r q P S b)).val) =
    ∏ b, (Fintype.card (ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      ∑ z, movingArithmeticLocalFactor q value outside F E g D T nodes R r P S b z := by
  simp_rw [movingSeparatedPairResidueCoefficient_crt q value outside F E g D T nodes
    R r P S hf hR hfrequency hcover hc]
  exact movingArithmeticBlocks_average r q P S hc _

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedPageCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingArithmeticPageFactor {I : Type*}
    (r : ℕ) (q : I → ℕ) (P : Finset ℕ) (S : Finset I)
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
    (f : ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ) :
    ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ
  | .inl u, z => f (.inl u) z *
      pageGiantWeight input Q r (show (ZMod r)ˣ from z.2).val.val y
  | .inr b, z => f (.inr b) z

theorem movingArithmeticPageFactor_product {I : Type*}
    (r : ℕ) (q : I → ℕ) (P : Finset ℕ) (S : Finset I)
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
    (f : ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ → ℂ)
    (v : ∀ b, ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) :
    (∏ b, movingArithmeticPageFactor r q P S input Q y f b (v b)) =
      (∏ b, f b (v b)) *
        pageGiantWeight input Q r
          (show (ZMod r)ˣ from (v (.inl ())).2).val.val y := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, movingArithmeticPageFactor]
  ring

section
variable {σ I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
  (value : σ → ℕ) (outside : List ℕ)
  (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
  (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
  (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
  {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
  (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
  [∀ b, NeZero (movingArithmeticModuli r q P S b)]
  [NeZero (∏ b, movingArithmeticModuli r q P S b)]
  (hf : ∀ side, (T side).Frequencies (· ≠ 0))
  (hR : ∀ side, (T side).frequencyProduct ∣ R)
  (hfrequency : R ^ (n + 1) ∣ (r : ℤ))
  (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
    ∀ i ∈ o.current.compensationSlots, value i ∈ P)
  (hc : Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
    (movingArithmeticModuli r q P S c)))
  (input : PublishedProgressionInput) (Q : ℕ)
  (hpage : pageAtModulus (∏ b, movingArithmeticModuli r q P S b) (selectedPageZero input Q) =
    pageAtModulus r (selectedPageZero input Q))

include hf hR hfrequency hcover hc hpage


theorem movingSeparatedPairResidueCoefficient_page_average (y : ℝ) :
    correctedMixedPairAverage input Q (∏ b, movingArithmeticModuli r q P S b)
      (movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R) y =
    ∏ b, (Fintype.card (ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      ∑ z, movingArithmeticPageFactor r q P S input Q y
        (movingArithmeticLocalFactor q value outside F E g D T nodes R r P S) b z := by
  let a := movingArithmeticModuli r q P S
  let e := crtExternalPairEquiv a hc
  let f := movingArithmeticLocalFactor q value outside F E g D T nodes R r P S
  let fP := movingArithmeticPageFactor r q P S input Q y f
  have hpageA : pageAtModulus (∏ b, a b) (selectedPageZero input Q) =
      pageAtModulus r (selectedPageZero input Q) := hpage
  have he (z : ZMod (∏ b, a b) × (ZMod (∏ b, a b))ˣ) :
      movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R
          z.1.val (z.2 : ZMod (∏ b, a b)).val *
        pageGiantWeight input Q (∏ b, a b) (z.2 : ZMod (∏ b, a b)).val y =
      ∏ b, fP b (e z b) := by
    have hcast := crtExternalPairEquiv_casts a hc z (.inl ())
    let v : ZMod r × (ZMod r)ˣ := e z (.inl ())
    have hm : Nat.ModEq r (z.2 : ZMod (∏ b, a b)).val (v.2 : ZMod r).val := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hh : ((z.2 : ZMod (∏ b, a b)).val : ZMod r) = (v.2 : ZMod r) :=
        congrArg Prod.snd hcast
      simpa only [ZMod.natCast_zmod_val] using hh
    have hp : pageGiantWeight input Q (∏ b, a b) (z.2 : ZMod (∏ b, a b)).val y =
        pageGiantWeight input Q r (v.2 : ZMod r).val y := by
      calc
        _ = pageGiantWeight input Q r (z.2 : ZMod (∏ b, a b)).val y := by
          simp only [pageGiantWeight, hpageA]
        _ = _ := pageGiantWeight_modEq input Q r _ _ hm y
    rw [movingSeparatedPairResidueCoefficient_crt q value outside F E g D T nodes
      R r P S hf hR hfrequency hcover hc, hp]
    exact (movingArithmeticPageFactor_product r q P S input Q y f (e z)).symm
  unfold correctedMixedPairAverage
  calc
    _ = (Fintype.card (ZMod (∏ b, a b) × (ZMod (∏ b, a b))ˣ) : ℂ)⁻¹ *
        (∑ z, ∏ b, fP b (e z b)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      exact he z
    _ = _ := movingArithmeticBlocks_average r q P S hc fP

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedAverages.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingFrequencyPageAverage {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) : ℂ :=
  (Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ *
    ∑ z : ZMod r × (ZMod r)ˣ,
      movingFrequencyPairFactor value outside F E T nodes R z.1.val z.2.val.val *
        pageGiantWeight input Q r z.2.val.val y

noncomputable def movingSpectatorHaarAverage {σ : Type*} (value : σ → ℕ)
    (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : Bool → (ZMod q)ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) : ℂ :=
  (Fintype.card (ZMod q × (ZMod q)ˣ) : ℂ)⁻¹ *
    ∑ z : ZMod q × (ZMod q)ˣ, movingSpectatorPairFactor value q g D T z.1 z.2

theorem movingArithmeticPageFactor_averages {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
    [∀ p : P, Fact p.val.Prime] [∀ b, NeZero (movingArithmeticModuli r q P S b)]
    (input : PublishedProgressionInput) (Q : ℕ) (y : ℝ) :
    (∏ b, (Fintype.card (ZMod (movingArithmeticModuli r q P S b) ×
      (ZMod (movingArithmeticModuli r q P S b))ˣ) : ℂ)⁻¹ *
      ∑ z, movingArithmeticPageFactor r q P S input Q y
        (movingArithmeticLocalFactor q value outside F E g D T nodes R r P S) b z) =
      movingFrequencyPageAverage value outside F E T nodes R r input Q y *
        (∏ p : P, movingInternalHaarAverage value T p.val) *
        ∏ i : S, movingSpectatorHaarAverage value (q i.val) (g i.val)
          (fun side => D side i.val) T := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, movingArithmeticPageFactor,
    movingArithmeticLocalFactor, movingArithmeticModuli, movingFrequencyPageAverage,
    movingInternalHaarAverage, movingSpectatorHaarAverage]
  rw [← mul_assoc]
  congr 4

section
variable {σ I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
  (value : σ → ℕ) (outside : List ℕ)
  (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
  (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
  (g : ∀ i, ZMod (q i) → ℂ) (D : Bool → ∀ i, (ZMod (q i))ˣ)
  {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
  (R : ℤ) (r : ℕ) [NeZero r] (P : Finset ℕ) (S : Finset I)
  [∀ p : P, Fact p.val.Prime]
  [∀ b, NeZero (movingArithmeticModuli r q P S b)]
  [NeZero (∏ b, movingArithmeticModuli r q P S b)]
  (hf : ∀ side, (T side).Frequencies (· ≠ 0))
  (hR : ∀ side, (T side).frequencyProduct ∣ R)
  (hfrequency : R ^ (n + 1) ∣ (r : ℤ))
  (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
    ∀ i ∈ o.current.compensationSlots, value i ∈ P)
  (hc : Pairwise (fun b c => (movingArithmeticModuli r q P S b).Coprime
    (movingArithmeticModuli r q P S c)))
  (input : PublishedProgressionInput) (Q : ℕ)
  (hpage : pageAtModulus (∏ b, movingArithmeticModuli r q P S b) (selectedPageZero input Q) =
    pageAtModulus r (selectedPageZero input Q))

include hf hR hfrequency hcover hc hpage

theorem movingSeparatedPairResidueCoefficient_page_factorization (y : ℝ) :
    correctedMixedPairAverage input Q (∏ b, movingArithmeticModuli r q P S b)
      (movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R) y =
      movingFrequencyPageAverage value outside F E T nodes R r input Q y *
        (∏ p : P, movingInternalHaarAverage value T p.val) *
        ∏ i : S, movingSpectatorHaarAverage value (q i.val) (g i.val)
          (fun side => D side i.val) T := by
  rw [movingSeparatedPairResidueCoefficient_page_average q value outside F E g D T nodes
    R r P S hf hR hfrequency hcover hc input Q hpage]
  exact movingArithmeticPageFactor_averages q value outside F E g D T nodes R r P S input Q y


theorem movingSeparatedPairResidueCoefficient_square_error
    (tier : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (hlevels : ∀ side, (T side).Levels tier)
    (hfmod : ∀ p : P, ∀ side, (T side).Frequencies (fun s => (s : ZMod p.val) ≠ 0))
    (y B : ℝ)
    (hweight : ‖movingFrequencyPageAverage value outside F E T nodes R r input Q y *
        (∏ i : S, movingSpectatorHaarAverage value (q i.val) (g i.val)
          (fun side => D side i.val) T)‖ *
      (∏ p : P, movingInternalLineProbability value T p.val) ≤ B) :
    ‖correctedMixedPairAverage input Q (∏ b, movingArithmeticModuli r q P S b)
        (movingSeparatedPairResidueCoefficient q value outside F E g D S T nodes R) y -
      movingFrequencyPageAverage value outside F E T nodes R r input Q y *
        (∏ p : P, (movingInternalLineProbability value T p.val : ℂ)) *
        ∏ i : S, movingSpectatorHaarAverage value (q i.val) (g i.val)
          (fun side => D side i.val) T‖ ≤
      B * (2 * (2 ^ n - 1 : ℕ) * ∑ p : P, (p.val : ℝ)⁻¹) := by
  rw [movingSeparatedPairResidueCoefficient_page_factorization q value outside F E g D T nodes
    R r P S hf hR hfrequency hcover hc input Q hpage]
  have h := movingInternalProduct_weighted_error tier value hprime hdisjoint T hlevels P hfmod
    (movingFrequencyPageAverage value outside F E T nodes R r input Q y *
      ∏ i : S, movingSpectatorHaarAverage value (q i.val) (g i.val)
        (fun side => D side i.val) T) B hweight
  convert h using 1
  congr 1
  ring

end
end Ostmann

end OAI

end
