import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSamples
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UnitRangedWordPairBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExpandedRangeReplay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/TotalAtomUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def totalAtomUnitRanges {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) : List (ScheduleAtomRange role n) :=
  [⟨Finset.univ.toList, 0, 0⟩]


theorem totalAtomUnitRanges_iff {I : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (s : ℤ) :
    (∀ r ∈ totalAtomUnitRanges role n, ((r.atoms.map x).prod).Coprime s.natAbs) ↔
      ∀ i, (x i).Coprime s.natAbs := by
  simp only [totalAtomUnitRanges, List.mem_singleton, forall_eq]
  rw [Finset.prod_map_toList]
  exact Nat.coprime_fintype_prod_left_iff

theorem WordRangeDecoration.wordsBounded_mono {σ : Type*} {n B C : ℕ}
    (D : WordRangeDecoration σ n) (hD : D.WordsBounded B) (hBC : B ≤ C) : D.WordsBounded C := by
  induction D with
  | leaf ranges => exact fun r hr => (hD r hr).trans hBC
  | node ranges L R ihL ihR => exact ⟨fun r hr => (hD.1 r hr).trans hBC, ihL hD.2.1, ihR hD.2.2⟩

theorem copyScheduleAtoms_card_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (CopyScheduleAtoms role n) ≤ 3 ^ n * Fintype.card I := by
  rw [← copyScheduleVertex_card n]
  exact Fintype.card_subtype_le _

theorem totalAtomUnits_count {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V) :
    (expandedRootRanges role n words (totalAtomUnitRanges role)).count ≤ 2 ^ (n + 1) - 1 := by
  have h := expandedScheduleRanges_count_bounded role (expandedPivotAddress V n)
    (totalAtomUnitRanges role) n 1 (fun _ _ => by simp [totalAtomUnitRanges]) []
    (fun i => (words i).map Sum.inl)
  simpa only [Nat.one_mul, expandedRootRanges] using WordRangeDecoration.count_le _ 1 h

theorem totalAtomUnits_words_bounded {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (M : ℕ) (hM : 1 ≤ M) (hwords : ∀ i, (words i).length ≤ M) :
    (expandedRootRanges role n words (totalAtomUnitRanges role)).WordsBounded
      (2 * 3 ^ n * Fintype.card I * M + 4) := by
  have hA : ∀ j ≤ n, ∀ r ∈ totalAtomUnitRanges role j,
      r.atoms.length ≤ 3 ^ n * Fintype.card I := by
    intro j hj r hr
    have he : r = ⟨Finset.univ.toList, 0, 0⟩ := List.mem_singleton.mp hr
    subst r
    simp only [Finset.length_toList, Finset.card_univ]
    exact (copyScheduleAtoms_card_le role j).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj))
  have hh := expandedScheduleRanges_words_bounded role (expandedPivotAddress V n)
    (totalAtomUnitRanges role) n (3 ^ n * Fintype.card I) M hM hA []
    (fun i => (words i).map Sum.inl) (fun i => by simpa only [List.length_map] using hwords i)
  exact WordRangeDecoration.wordsBounded_mono _ hh (by nlinarith only [Nat.zero_le (3 ^ n * Fintype.card I * M)])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/UnitRangedOriginalPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem selected_unit_ranged_expanded_word_pair_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable V n) n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hnonprincipal : ∀ q ∈ Q, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q, lower ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (Bq : ℕ) (hBq : ∀ q : Q, (q : ℕ) ≤ Bq) (outside : OtherVertices a b → ℕ) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (let x := twoCoordinateAssignment a b hab outside (q : ℕ) (p : ℕ)
         finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
           (f.unitRangedCoefficient U D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
             conj (f'.unitRangedCoefficient U' D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ))))))‖ ^ 2 ≤
      rangedWordTransferPairBound template template' D D' t t' hn hn' B f f' A E P Q lower Bq := by
  let e := twoVertexEquiv a b hab
  let fixed (q : Q) := expandedPrimeValues n
    (twoCoordinateAssignment a b hab (fun i => (outside i : ℤ)) (q : ℕ) 0)
  have hh := unitRangedWordTransfer_pair_dyadic_bound template template' U U' D D' t t' hn hn' B hB hwords hwords'
    hD hD' hU hU' hz hz' f f' (fun i => χ (e i)) (fun i j => graph (e i) (e j))
    (fun i => unary (e i)) outside (fun i x => hunary (e i) x) hself hreverse
    P Q hprime hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    hPmass hQmass fixed (.inl b) Bq hBq
  simp_rw [finiteEdgeWeight_twoCoordinate_reindex a b hab,
    expandedPrimeValues_twoCoordinate a b hab n]
  exact hh


theorem unit_ranged_expanded_word_pair_original_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable V n) n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (Q : V → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hprime : ∀ q ∈ Q a, q.Prime)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' D D' t t' hn hn' B f f' A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : V → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
        (f.unitRangedCoefficient U D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
          conj (f'.unitRangedCoefficient U' D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ))))))‖ ≤ δ := by
  apply original_harmonic_pair_bound a b hab P Q hQP (fun i => (hQmass i).ne')
    (fun x => finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
      (f.unitRangedCoefficient U D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
        conj (f'.unitRangedCoefficient U' D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ)))))) δ hδ
  intro outside
  have hs := selected_unit_ranged_expanded_word_pair_bound a b hab template template' U U' D D' t t' hn hn' B hB
    hwords hwords' hD hD' hU hU' hz hz' f f' χ graph unary hunary hself hreverse (Q b) (Q a) hprime
    hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    (hQmass b) (hQmass a) Bq hBq (fun i => (outside i : ℕ))
  exact (sq_le_sq₀ (norm_nonneg _) hδ).mp (hs.trans hnum)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleSlots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


inductive MovingSampleSlots (σ : Type*) : ℕ → Type _
  | leaf : MovingSampleSlots σ 0
  | node {n : ℕ} (samples : TreeLeafTuple (Fin 4 → σ) n)
      (left right : MovingSampleSlots σ n) : MovingSampleSlots σ (n + 1)

def movingCompensationSlots {σ : Type*} : (n : ℕ) →
    TreeLeafTuple (Fin 4 → σ) n → TreeLeafTuple (List σ) n
  | 0, x => List.ofFn (show Fin 4 → σ from x)
  | n + 1, x => (movingCompensationSlots n x.1, movingCompensationSlots n x.2)

def flattenMovingSlots {σ : Type*} : (n : ℕ) → TreeLeafTuple (List σ) n → List σ
  | 0, x => (show List σ from x)
  | n + 1, x => flattenMovingSlots n x.1 ++ flattenMovingSlots n x.2

def appendMovingSlotLeaves {σ : Type*} : (n : ℕ) →
    TreeLeafTuple (List σ) n → TreeLeafTuple (List σ) n → TreeLeafTuple (List σ) n
  | 0, x, y => (show List σ from x) ++ (show List σ from y)
  | n + 1, x, y => (appendMovingSlotLeaves n x.1 y.1, appendMovingSlotLeaves n x.2 y.2)

theorem flattenMovingSlots_append_bound {σ : Type*} (tier : σ → ℕ) (r n : ℕ)
    (x y : TreeLeafTuple (List σ) n)
    (hx : ∀ i ∈ flattenMovingSlots n x, r ≤ tier i)
    (hy : ∀ i ∈ flattenMovingSlots n y, r ≤ tier i) :
    ∀ i ∈ flattenMovingSlots n (appendMovingSlotLeaves n x y), r ≤ tier i := by
  induction n with
  | zero =>
    intro i hi
    exact (List.mem_append.mp hi).elim (hx i) (hy i)
  | succ n ih =>
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ih x.1 y.1 (fun i h => hx i (List.mem_append_left _ h))
        (fun i h => hy i (List.mem_append_left _ h)) i hi
    · exact ih x.2 y.2 (fun i h => hx i (List.mem_append_right _ h))
        (fun i h => hy i (List.mem_append_right _ h)) i hi

def MovingSampleSlots.Levels {σ : Type*} (tier : σ → ℕ) :
    {n : ℕ} → MovingSampleSlots σ n → Prop
  | _, .leaf => True
  | n + 1, .node samples left right =>
      (∀ i ∈ flattenMovingSlots n (movingCompensationSlots n samples), tier i = n) ∧
      left.Levels tier ∧ right.Levels tier


def buildMovingSlotData {σ : Type*} : (n : ℕ) → FrequencyTree ℤ n →
    TreeLeafTuple (List σ) n → TreeLeafTuple (List σ) n →
    MovingSampleSlots σ n → MovingSlotData σ n
  | 0, t, small, bulk, .leaf =>
      .leaf (frequencyRoot 0 t) (flattenMovingSlots 0 small ++ flattenMovingSlots 0 bulk)
  | n + 1, t, small, bulk, .node samples left right =>
      let u := movingCompensationSlots n samples
      .node t.1
        (flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1)
        (flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2)
        (flattenMovingSlots n u)
        (buildMovingSlotData n t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 left)
        (buildMovingSlotData n t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 right)

theorem buildMovingSlotData_levels {σ : Type*} (tier : σ → ℕ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, n ≤ tier i)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, n ≤ tier i)
    (hsamples : samples.Levels tier) :
    (buildMovingSlotData n t small bulk samples).Levels tier := by
  induction samples with
  | leaf => trivial
  | @node n samples left right ihL ihR =>
    have hsmallL : ∀ i ∈ flattenMovingSlots n small.1, n + 1 ≤ tier i :=
      fun i hi => hsmall i (List.mem_append_left _ hi)
    have hsmallR : ∀ i ∈ flattenMovingSlots n small.2, n + 1 ≤ tier i :=
      fun i hi => hsmall i (List.mem_append_right _ hi)
    have hbulkL : ∀ i ∈ flattenMovingSlots n bulk.1, n + 1 ≤ tier i :=
      fun i hi => hbulk i (List.mem_append_left _ hi)
    have hbulkR : ∀ i ∈ flattenMovingSlots n bulk.2, n + 1 ≤ tier i :=
      fun i hi => hbulk i (List.mem_append_right _ hi)
    refine ⟨?_, ?_, hsamples.1, ?_, ?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (hsmallL i) (hbulkL i)
    · intro i hi
      exact (List.mem_append.mp hi).elim (hsmallR i) (hbulkR i)
    · apply ihL _ _ _ _ _ hsamples.2.1
      · apply flattenMovingSlots_append_bound
        · intro i hi
          exact le_of_eq (hsamples.1 i hi).symm
        · intro i hi
          exact (Nat.le_succ n).trans (hsmallL i hi)
      · intro i hi
        exact (Nat.le_succ n).trans (hbulkL i hi)
    · apply ihR _ _ _ _ _ hsamples.2.2
      · apply flattenMovingSlots_append_bound
        · intro i hi
          exact le_of_eq (hsamples.1 i hi).symm
        · intro i hi
          exact (Nat.le_succ n).trans (hsmallR i hi)
      · intro i hi
        exact (Nat.le_succ n).trans (hbulkR i hi)

theorem buildMovingSlotData_occurrence_absent {σ : Type*} (tier : σ → ℕ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, n ≤ tier i)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, n ≤ tier i)
    (hsamples : samples.Levels tier) (o : MovingSlotOccurrence σ)
    (ho : o ∈ (buildMovingSlotData n t small bulk samples).occurrences)
    (i : σ) (hi : tier i < o.level) :
    (∀ s ∈ o.path, i ∉ s.leftSlots ∧ i ∉ s.rightSlots ∧ i ∉ s.compensationSlots) ∧
      i ∉ o.current.leftSlots ∧ i ∉ o.current.rightSlots := by
  have h := MovingSlotData.occurrence_bounds tier _
    (buildMovingSlotData_levels tier n t small bulk samples hsmall hbulk hsamples) o ho
  exact o.absent_of_level tier h.2.2 i hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleSizes.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def MovingLeafLengthLE {σ : Type*} : (n : ℕ) → TreeLeafTuple (List σ) n → ℕ → Prop
  | 0, x, A => (show List σ from x).length ≤ A
  | n + 1, x, A => MovingLeafLengthLE n x.1 A ∧ MovingLeafLengthLE n x.2 A

theorem moving_flatten_length_le {σ : Type*} (n : ℕ) (x : TreeLeafTuple (List σ) n)
    (A : ℕ) (hx : MovingLeafLengthLE n x A) :
    (flattenMovingSlots n x).length ≤ 2 ^ n * A := by
  induction n with
  | zero => simpa only [MovingLeafLengthLE, flattenMovingSlots, pow_zero, one_mul] using hx
  | succ n ih =>
    simp only [flattenMovingSlots, List.length_append]
    have h := Nat.add_le_add (ih x.1 hx.1) (ih x.2 hx.2)
    convert h using 1
    rw [pow_succ]
    ring

theorem moving_append_length_le {σ : Type*} (n : ℕ)
    (x y : TreeLeafTuple (List σ) n) (A B : ℕ)
    (hx : MovingLeafLengthLE n x A) (hy : MovingLeafLengthLE n y B) :
    MovingLeafLengthLE n (appendMovingSlotLeaves n x y) (A + B) := by
  induction n with
  | zero =>
    change ((show List σ from x) ++ (show List σ from y)).length ≤ A + B
    rw [List.length_append]
    exact Nat.add_le_add hx hy
  | succ n ih => exact ⟨ih x.1 y.1 hx.1 hy.1, ih x.2 y.2 hx.2 hy.2⟩

theorem moving_compensation_length {σ : Type*} (n : ℕ)
    (samples : TreeLeafTuple (Fin 4 → σ) n) :
    MovingLeafLengthLE n (movingCompensationSlots n samples) 4 := by
  induction n with
  | zero => simp [MovingLeafLengthLE, movingCompensationSlots]
  | succ n ih => exact ⟨ih samples.1, ih samples.2⟩

def MovingSlotData.SizeLE {σ : Type*} (D : ℕ) : {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | _, .node _ CL CR u left right =>
      CL.length ≤ D ∧ CR.length ≤ D ∧ u.length ≤ D ∧ left.SizeLE D ∧ right.SizeLE D

theorem MovingSlotData.SizeLE.mono {σ : Type*} {n D E : ℕ} {T : MovingSlotData σ n}
    (h : T.SizeLE D) (hDE : D ≤ E) : T.SizeLE E := by
  induction T with
  | leaf => trivial
  | node s CL CR u left right ihL ihR =>
    exact ⟨h.1.trans hDE, h.2.1.trans hDE, h.2.2.1.trans hDE, ihL h.2.2.2.1, ihR h.2.2.2.2⟩

theorem buildMovingSlotData_size {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n)
    (A B : ℕ) (hsmall : MovingLeafLengthLE n small A) (hbulk : MovingLeafLengthLE n bulk B) :
    (buildMovingSlotData n t small bulk samples).SizeLE (2 ^ n * (A + B + 4 * n + 4)) := by
  induction samples generalizing A B with
  | leaf => trivial
  | @node n samples left right ihL ihR =>
    have hp : 0 < 2 ^ n := by positivity
    have hleft := ihL t.2.1 (appendMovingSlotLeaves n (movingCompensationSlots n samples) small.1)
      bulk.1 (4 + A) B (moving_append_length_le n _ _ 4 A
        (moving_compensation_length n samples) hsmall.1) hbulk.1
    have hright := ihR t.2.2 (appendMovingSlotLeaves n (movingCompensationSlots n samples) small.2)
      bulk.2 (4 + A) B (moving_append_length_le n _ _ 4 A
        (moving_compensation_length n samples) hsmall.2) hbulk.2
    have hD : 2 ^ n * (4 + A + B + 4 * n + 4) ≤ 2 ^ (n + 1) * (A + B + 4 * (n + 1) + 4) := by
      rw [pow_succ]
      nlinarith
    have hbase : 2 ^ n * A + 2 ^ n * B ≤ 2 ^ (n + 1) * (A + B + 4 * (n + 1) + 4) := by
      rw [pow_succ]
      nlinarith
    have hcomp : 2 ^ n * 4 ≤ 2 ^ (n + 1) * (A + B + 4 * (n + 1) + 4) := by
      rw [pow_succ]
      nlinarith
    refine ⟨?_, ?_, ?_, hleft.mono hD, hright.mono hD⟩
    · rw [List.length_append]
      exact (Nat.add_le_add (moving_flatten_length_le n _ A hsmall.1)
        (moving_flatten_length_le n _ B hbulk.1)).trans hbase
    · rw [List.length_append]
      exact (Nat.add_le_add (moving_flatten_length_le n _ A hsmall.2)
        (moving_flatten_length_le n _ B hbulk.2)).trans hbase
    · exact (moving_flatten_length_le n _ 4 (moving_compensation_length n samples)).trans hcomp

theorem MovingSlotData.occurrence_size {σ : Type*} {n D : ℕ}
    (T : MovingSlotData σ n) (hT : T.SizeLE D) :
    ∀ o ∈ T.occurrences,
      o.current.lengthLE D ∧ ∀ s ∈ o.path, s.lengthLE D := by
  induction T with
  | leaf => simp [occurrences]
  | @node n s CL CR u left right ihL ihR =>
    intro o ho
    have hb (b : Bool) : (step s CL CR u left right b).lengthLE D :=
      ⟨hT.2.1, hT.1, hT.2.2.1⟩
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      exact ⟨hb false, by simp⟩
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        have h := ihL hT.2.2.2.1 o' ho'
        refine ⟨h.1, ?_⟩
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h.2 t ht
        · simpa only [List.mem_singleton.mp ht] using hb true
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        have h := ihR hT.2.2.2.2 o' ho'
        refine ⟨h.1, ?_⟩
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h.2 t ht
        · simpa only [List.mem_singleton.mp ht] using hb false

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotRealization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

namespace MovingSlotReversal

def naturalProduct {σ : Type*} (value : σ → ℕ) (slots : List σ) : ℕ :=
  (slots.map value).prod

theorem coefficient_nat_eval {σ K : Type*} [CommRing K]
    (value : σ → ℕ) (s : ℤ) (slots : List σ) :
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (value i : K))
      (movingSlotCoefficient s slots) = (s : K) * (naturalProduct value slots : K) := by
  rw [movingSlotCoefficient_eval]
  congr 1
  induction slots with
  | nil => simp [naturalProduct]
  | cons i slots ih =>
    simpa only [List.map_cons, List.prod_cons, naturalProduct, Nat.cast_mul] using
      (congrArg ((value i : K) * ·) ih)

def naturalPivot {σ : Type*} (s : MovingSlotReversal σ) (value : σ → ℕ) (XL XR : ℕ) : ℕ :=
  movingGiantPivot s.rootFrequency s.leftFrequency s.rightFrequency
    (naturalProduct value s.leftSlots) (naturalProduct value s.rightSlots)
    (naturalProduct value s.compensationSlots) XL XR 1 1

def naturalStep {σ : Type*} (s : MovingSlotReversal σ) (value : σ → ℕ)
    (pair : ℕ × ℕ) : ℕ × ℕ :=
  (s.naturalPivot value pair.1 pair.2, if s.left then pair.1 else pair.2)

def IntegralAt {σ : Type*} (s : MovingSlotReversal σ) (value : σ → ℕ)
    (pair : ℕ × ℕ) : Prop :=
  0 < s.naturalPivot value pair.1 pair.2 ∧
  s.leftFrequency * ((pair.2 * naturalProduct value s.rightSlots : ℕ) : ℤ) -
    s.rightFrequency * ((pair.1 * naturalProduct value s.leftSlots : ℕ) : ℤ) =
    s.rootFrequency * ((naturalProduct value s.compensationSlots *
      s.naturalPivot value pair.1 pair.2 : ℕ) : ℤ)

noncomputable def naturalReduction {σ : Type*} (q : ℕ) (value : σ → ℕ) :
    MvPolynomial σ ℤ →+* ZMod q :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod q)) (fun i => (value i : ZMod q))

theorem polynomial_step_integer {σ : Type*} {q : ℕ} [Fact q.Prime]
    (s : MovingSlotReversal σ) (value : σ → ℕ) (T : GiantRows (ZMod q))
    (x y : ZMod q) (pair : ℕ × ℕ)
    (hpair : T.eval x y = ((pair.1 : ZMod q), (pair.2 : ZMod q)))
    (hvalid : s.IntegralAt value pair)
    (hunit : naturalReduction q value s.polynomial.v ≠ 0 ∧
      naturalReduction q value s.polynomial.w ≠ 0 ∧ naturalReduction q value s.polynomial.u ≠ 0) :
    (T.movingReverse s.left (Units.mk0 (naturalReduction q value s.polynomial.v) hunit.1)
      (Units.mk0 (naturalReduction q value s.polynomial.w) hunit.2.1)
      (Units.mk0 (naturalReduction q value s.polynomial.u) hunit.2.2)).eval x y =
      (((s.naturalStep value pair).1 : ZMod q), ((s.naturalStep value pair).2 : ZMod q)) := by
  have hcast : ((if s.left then pair.1 else pair.2 : ℕ) : ZMod q) =
      if s.left then (pair.1 : ZMod q) else (pair.2 : ZMod q) := by
    split_ifs <;> rfl
  change _ = ((s.naturalPivot value pair.1 pair.2 : ZMod q),
    ((if s.left then pair.1 else pair.2 : ℕ) : ZMod q))
  rw [hcast]
  apply GiantRows.movingReverse_integer_node T s.left _ _ _ x y pair.1 pair.2
    (s.naturalPivot value pair.1 pair.2) (naturalProduct value s.leftSlots)
    (naturalProduct value s.rightSlots) 1 1 (naturalProduct value s.compensationSlots)
    s.rootFrequency s.leftFrequency s.rightFrequency hpair
  · simpa only [Units.val_mk0, polynomial, Nat.mul_one, naturalReduction] using
      coefficient_nat_eval (K := ZMod q) value s.leftFrequency s.rightSlots
  · simpa only [Units.val_mk0, polynomial, Nat.mul_one, naturalReduction] using
      coefficient_nat_eval (K := ZMod q) value s.rightFrequency s.leftSlots
  · simpa only [Units.val_mk0, polynomial, naturalReduction] using
      coefficient_nat_eval (K := ZMod q) value s.rootFrequency s.compensationSlots
  · simpa only [Nat.mul_one] using hvalid.2

end MovingSlotReversal


def movingSlotNaturalPath {σ : Type*} (value : σ → ℕ) :
    List (MovingSlotReversal σ) → (ℕ × ℕ) → ℕ × ℕ
  | [], pair => pair
  | s :: path, pair => s.naturalStep value (movingSlotNaturalPath value path pair)

def MovingSlotPathIntegral {σ : Type*} (value : σ → ℕ) :
    List (MovingSlotReversal σ) → (ℕ × ℕ) → Prop
  | [], _ => True
  | s :: path, pair => MovingSlotPathIntegral value path pair ∧
      s.IntegralAt value (movingSlotNaturalPath value path pair)


theorem movingSlotNaturalPath_realized {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ)) (pair : ℕ × ℕ)
    (hvalid : MovingSlotPathIntegral value path pair)
    (hunit : ∀ s ∈ path,
      MovingSlotReversal.naturalReduction q value s.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value s.polynomial.w ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value s.polynomial.u ≠ 0) :
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod q))
        (fun i => (value i : ZMod q));
    ((movingPolynomialAncestors (path.map MovingSlotReversal.polynomial)).normalized φ).eval
        (pair.1 : ZMod q) (pair.2 : ZMod q) =
      (((movingSlotNaturalPath value path pair).1 : ZMod q),
       ((movingSlotNaturalPath value path pair).2 : ZMod q)) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom (ZMod q)) (fun i => (value i : ZMod q));
  induction path with
  | nil =>
    simp [movingPolynomialAncestors, PolynomialGiantRows.normalized,
      PolynomialGiantRows.identity, GiantRows.identity, GiantRows.eval, movingSlotNaturalPath]
  | cons s path ih =>
    have hs := hunit s (by simp)
    have ht := fun t ht => hunit t (List.mem_cons_of_mem _ ht)
    have hden : φ (movingPolynomialAncestors (path.map MovingSlotReversal.polynomial)).denominator ≠ 0 := by
      apply movingPolynomialAncestors_denominator
      intro t ht'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht'
      exact (ht u hu).2.2
    change (((movingPolynomialAncestors (path.map MovingSlotReversal.polynomial)).movingReverse
      s.left s.polynomial.v s.polynomial.w s.polynomial.u).normalized φ).eval _ _ = _
    rw [PolynomialGiantRows.normalized_movingReverse _ φ _ _ _ _ hden hs.1 hs.2.1 hs.2.2]
    exact s.polynomial_step_integer value _ _ _ _ (ih hvalid.1 ht) hvalid.2 hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleValues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

def movingSlotValues {σ : Type*} (value : σ → ℕ) : (n : ℕ) →
    TreeLeafTuple (List σ) n → TreeLeafTuple ℕ n
  | 0, x => MovingSlotReversal.naturalProduct value (show List σ from x)
  | n + 1, x => (movingSlotValues value n x.1, movingSlotValues value n x.2)

def movingCompensationValues {σ : Type*} (value : σ → ℕ) : (n : ℕ) →
    TreeLeafTuple (Fin 4 → σ) n → TreeLeafTuple (Fin 4 → ℕ) n
  | 0, x => fun i => value ((show Fin 4 → σ from x) i)
  | n + 1, x => (movingCompensationValues value n x.1, movingCompensationValues value n x.2)

def MovingSampleSlots.values {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSampleSlots σ n → MovingGiantSamples n
  | _, .leaf => .leaf
  | n + 1, .node samples left right =>
      .node (movingCompensationValues value n samples) (left.values value) (right.values value)

theorem movingNaturalProduct_append {σ : Type*} (value : σ → ℕ) (x y : List σ) :
    MovingSlotReversal.naturalProduct value (x ++ y) =
      MovingSlotReversal.naturalProduct value x * MovingSlotReversal.naturalProduct value y := by
  simp only [MovingSlotReversal.naturalProduct, List.map_append, List.prod_append]

theorem movingSlotValues_flatten {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (x : TreeLeafTuple (List σ) n) :
    MovingSlotReversal.naturalProduct value (flattenMovingSlots n x) =
      treeLeafProduct n (movingSlotValues value n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [flattenMovingSlots, MovingSlotReversal.naturalProduct, List.map_append,
      List.prod_append, movingSlotValues, treeLeafProduct]
    exact congrArg₂ (· * ·) (ih x.1) (ih x.2)

theorem movingSlotValues_append {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (x y : TreeLeafTuple (List σ) n) :
    movingSlotValues value n (appendMovingSlotLeaves n x y) =
      multiplySmallLeaves n (movingSlotValues value n x) (movingSlotValues value n y) := by
  induction n with
  | zero =>
    simp only [movingSlotValues, appendMovingSlotLeaves, multiplySmallLeaves,
      MovingSlotReversal.naturalProduct, List.map_append, List.prod_append]
  | succ n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

theorem movingCompensationValues_product {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (x : TreeLeafTuple (Fin 4 → σ) n) :
    movingSlotValues value n (movingCompensationSlots n x) =
      compensationLeafProducts n (movingCompensationValues value n x) := by
  induction n with
  | zero =>
    change ((List.ofFn (show Fin 4 → σ from x)).map value).prod = ∏ i : Fin 4, value (x i)
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  | succ n ih => exact Prod.ext (ih x.1) (ih x.2)

theorem buildMovingSlotData_frequency {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n) :
    (buildMovingSlotData n t small bulk samples).frequency = frequencyRoot n t := by
  cases samples <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleIntegrality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

@[simp] theorem MovingGiantTree.castConstant_integral {n C D : ℕ} (h : C = D)
    (T : MovingGiantTree n C) (XL XR : ℕ) (bulk : TreeLeafTuple ℕ n) :
    (T.castConstant h).Integral XL XR bulk ↔ T.Integral XL XR bulk := by
  subst D
  rfl


def MovingSlotData.Integral {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → Prop
  | _, .leaf _ _, _, _ => True
  | _, .node s CL CR u left right, XL, XR =>
      let step := MovingSlotData.step s CL CR u left right false
      let p := step.naturalPivot value XL XR
      step.IntegralAt value (XL, XR) ∧ left.Integral value p XL ∧ right.Integral value p XR

theorem buildMovingSlotData_integral {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (XL XR : ℕ) :
    (buildMovingSlotData n t small bulk samples).Integral value XL XR ↔
      (buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value)).Integral
        XL XR (movingSlotValues value n bulk) := by
  induction samples generalizing XL XR with
  | leaf => rfl
  | @node n samples left right ihL ihR =>
    let u := movingCompensationSlots n samples
    let comp := treeLeafProduct n (movingSlotValues value n u)
    let CL := treeLeafProduct n (movingSlotValues value n small.1)
    let CR := treeLeafProduct n (movingSlotValues value n small.2)
    let ML := treeLeafProduct n (movingSlotValues value n bulk.1)
    let MR := treeLeafProduct n (movingSlotValues value n bulk.2)
    let step := MovingSlotData.step t.1
      (flattenMovingSlots n small.1 ++ flattenMovingSlots n bulk.1)
      (flattenMovingSlots n small.2 ++ flattenMovingSlots n bulk.2)
      (flattenMovingSlots n u)
      (buildMovingSlotData n t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1 left)
      (buildMovingSlotData n t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2 right) false
    have hp : step.naturalPivot value XL XR =
        movingGiantPivot t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
          CL CR comp XL XR ML MR := by
      simp only [MovingSlotReversal.naturalPivot, step, MovingSlotData.step,
        buildMovingSlotData_frequency, movingNaturalProduct_append, movingSlotValues_flatten]
      simp only [movingGiantPivot, CL, CR, ML, MR, comp, Nat.mul_one, Nat.mul_assoc]
    have hL := ihL t.2.1 (appendMovingSlotLeaves n u small.1) bulk.1
      (step.naturalPivot value XL XR) XL
    have hR := ihR t.2.2 (appendMovingSlotLeaves n u small.2) bulk.2
      (step.naturalPivot value XL XR) XR
    change (step.IntegralAt value (XL, XR) ∧ _ ∧ _) ↔ _
    rw [hL, hR]
    simp only [buildMovingGiantTree, MovingSampleSlots.values, movingSlotValues,
      MovingGiantTree.Integral, MovingGiantTree.castConstant_frequency,
      buildMovingGiantTree_frequency, MovingGiantTree.castConstant_integral]
    simp only [← movingCompensationValues_product, hp]
    have hstep : step.IntegralAt value (XL, XR) ↔
        0 < step.naturalPivot value XL XR ∧
          frequencyRoot n t.2.1 * ((XR * CR * MR : ℕ) : ℤ) -
            frequencyRoot n t.2.2 * ((XL * CL * ML : ℕ) : ℤ) =
              t.1 * ((comp * step.naturalPivot value XL XR : ℕ) : ℤ) := by
      simp only [MovingSlotReversal.IntegralAt, step, MovingSlotData.step,
        buildMovingSlotData_frequency, movingNaturalProduct_append, movingSlotValues_flatten]
      dsimp only [CL, CR, ML, MR, comp]
      simp only [Nat.mul_assoc]
    rw [hstep]
    simp only [hp]
    simp only [CL, CR, ML, MR, comp, u, and_assoc]
    rw [movingSlotValues_append, movingSlotValues_append, movingCompensationValues_product]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOccurrenceIntegrality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingSlotNaturalPath_append {σ : Type*} (value : σ → ℕ)
    (a b : List (MovingSlotReversal σ)) (pair : ℕ × ℕ) :
    movingSlotNaturalPath value (a ++ b) pair =
      movingSlotNaturalPath value a (movingSlotNaturalPath value b pair) := by
  induction a with
  | nil => rfl
  | cons s a ih => simp only [List.cons_append, movingSlotNaturalPath, ih]

theorem movingSlotPathIntegral_append {σ : Type*} (value : σ → ℕ)
    (a b : List (MovingSlotReversal σ)) (pair : ℕ × ℕ) :
    MovingSlotPathIntegral value (a ++ b) pair ↔
      MovingSlotPathIntegral value b pair ∧
        MovingSlotPathIntegral value a (movingSlotNaturalPath value b pair) := by
  induction a with
  | nil => simp [MovingSlotPathIntegral]
  | cons s a ih =>
    simp only [List.cons_append, MovingSlotPathIntegral, movingSlotNaturalPath_append, ih, and_assoc]


theorem MovingSlotData.occurrence_integral {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (XL XR : ℕ) (hT : T.Integral value XL XR) :
    ∀ o ∈ T.occurrences,
      MovingSlotPathIntegral value o.path (XL, XR) ∧
      o.current.IntegralAt value (movingSlotNaturalPath value o.path (XL, XR)) := by
  induction T generalizing XL XR with
  | leaf s regular => simp [occurrences]
  | @node n s CL CR u left right ihL ihR =>
    let step := MovingSlotData.step s CL CR u left right
    let p := (step false).naturalPivot value XL XR
    have hroot : (step false).IntegralAt value (XL, XR) := hT.1
    have htrue : (step true).IntegralAt value (XL, XR) := hroot
    have hleft := ihL p XL hT.2.1
    have hright := ihR p XR hT.2.2
    intro o ho
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      exact ⟨trivial, hroot⟩
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        obtain ⟨hp, hc⟩ := hleft o' ho'
        have hpair : movingSlotNaturalPath value [step true] (XL, XR) = (p, XL) := rfl
        constructor
        · change MovingSlotPathIntegral value (o'.path ++ [step true]) (XL, XR)
          rw [movingSlotPathIntegral_append, hpair]
          exact ⟨⟨trivial, htrue⟩, hp⟩
        · change o'.current.IntegralAt value (movingSlotNaturalPath value (o'.path ++ [step true]) (XL, XR))
          rw [movingSlotNaturalPath_append, hpair]
          exact hc
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        obtain ⟨hp, hc⟩ := hright o' ho'
        have hpair : movingSlotNaturalPath value [step false] (XL, XR) = (p, XR) := rfl
        constructor
        · change MovingSlotPathIntegral value (o'.path ++ [step false]) (XL, XR)
          rw [movingSlotPathIntegral_append, hpair]
          exact ⟨⟨trivial, hroot⟩, hp⟩
        · change o'.current.IntegralAt value (movingSlotNaturalPath value (o'.path ++ [step false]) (XL, XR))
          rw [movingSlotNaturalPath_append, hpair]
          exact hc

theorem buildMovingSlotData_occurrence_integral {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (XL XR : ℕ)
    (hT : (buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value)).Integral
      XL XR (movingSlotValues value n bulk))
    (o : MovingSlotOccurrence σ)
    (ho : o ∈ (buildMovingSlotData n t small bulk samples).occurrences) :
    MovingSlotPathIntegral value o.path (XL, XR) ∧
      o.current.IntegralAt value (movingSlotNaturalPath value o.path (XL, XR)) :=
  MovingSlotData.occurrence_integral value _ XL XR
    ((buildMovingSlotData_integral value n t small bulk samples XL XR).mpr hT) o ho

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotSystem.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

structure MovingSlotState (σ : Type*) where
  depth : ℕ
  data : MovingSlotData σ depth
  leftGiant : ℕ
  rightGiant : ℕ

def MovingSlotState.leftProduct {σ : Type*} (value : σ → ℕ) (x : MovingSlotState σ) : ℕ :=
  match x with
  | ⟨0, .leaf _ _, _, _⟩ => 1
  | ⟨_ + 1, .node _ CL _ _ _ _, XL, _⟩ => XL * MovingSlotReversal.naturalProduct value CL

def MovingSlotState.rightProduct {σ : Type*} (value : σ → ℕ) (x : MovingSlotState σ) : ℕ :=
  match x with
  | ⟨0, .leaf _ _, _, _⟩ => 1
  | ⟨_ + 1, .node _ _ CR _ _ _, _, XR⟩ => XR * MovingSlotReversal.naturalProduct value CR

def MovingSlotState.compensation {σ : Type*} (value : σ → ℕ) (x : MovingSlotState σ) : ℕ :=
  match x with
  | ⟨0, .leaf _ _, _, _⟩ => 1
  | ⟨_ + 1, .node _ _ _ u _ _, _, _⟩ => MovingSlotReversal.naturalProduct value u

def MovingSlotState.child {σ : Type*} (value : σ → ℕ) (left : Bool)
    (x : MovingSlotState σ) (P : ℕ) : MovingSlotState σ :=
  match x with
  | ⟨0, .leaf s regular, XL, XR⟩ => ⟨0, .leaf s regular, XL, XR⟩
  | ⟨n + 1, .node _ _ _ u L R, XL, XR⟩ =>
      ⟨n, if left then L else R, P / MovingSlotReversal.naturalProduct value u,
        if left then XL else XR⟩

def movingSlotSystem {σ : Type*} (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ) :
    TransferHistorySystem (MovingSlotState σ) where
  leftProduct := MovingSlotState.leftProduct value
  rightProduct := MovingSlotState.rightProduct value
  childBound x := childBound x.depth
  pivotBound x := pivotBound x.depth
  leftState := MovingSlotState.child value true
  rightState := MovingSlotState.child value false


noncomputable def movingSlotCutoff {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) : ℝ :=
  if 0 < x.compensation value ∧
      x.compensation value ∣ historyPivot (movingSlotSystem value childBound pivotBound) x s v w
  then extra x s v w else 0

def MovingSlotData.Follows {σ : Type*} : {n : ℕ} →
    MovingSlotData σ n → FrequencyTree ℤ n → Prop
  | _, .leaf s _, t => s = frequencyRoot 0 t
  | _n + 1, .node s _ _ _ left right, t =>
      s = t.1 ∧ left.Follows t.2.1 ∧ right.Follows t.2.2

theorem MovingSlotData.Follows.root {σ : Type*} {n : ℕ} {T : MovingSlotData σ n}
    {t : FrequencyTree ℤ n} (h : T.Follows t) : T.frequency = frequencyRoot n t := by
  cases T with
  | leaf => exact h
  | node => exact h.1

theorem buildMovingSlotData_follows {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n) :
    (buildMovingSlotData n t small bulk samples).Follows t := by
  induction samples with
  | leaf => rfl
  | node samples left right ihL ihR => exact ⟨rfl, ihL _ _ _, ihR _ _ _⟩


theorem movingSlotWeight_nonzero_integral {σ : Type*}
    (value : σ → ℕ) (childBound pivotBound : ℕ → ℕ)
    (leaf : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (XL XR : ℕ)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) leaf
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t ≠ 0) :
    T.Integral value XL XR := by
  let sys := movingSlotSystem value childBound pivotBound
  let cutoff := movingSlotCutoff value childBound pivotBound extra
  induction T generalizing XL XR with
  | leaf s regular => trivial
  | @node n s CL CR u left right ihL ihR =>
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
    let P := historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    have hvalid : ValidTransferNode sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P := by
      by_contra h
      apply hw
      change recursiveTransferWeight sys leaf cutoff (n + 1) x t = 0
      simp only [recursiveTransferWeight, P, h, ite_false]
    have hnode := recursiveTransferWeight_node sys leaf cutoff n x t P hvalid
    have hcut : cutoff x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ≠ 0 := by
      intro h
      apply hw
      rw [hnode, h, Complex.ofReal_zero, zero_mul, zero_mul]
    have hdiv : 0 < MovingSlotReversal.naturalProduct value u ∧
        MovingSlotReversal.naturalProduct value u ∣ P := by
      by_contra h
      apply hcut
      change (if 0 < MovingSlotReversal.naturalProduct value u ∧
        MovingSlotReversal.naturalProduct value u ∣ P then _ else 0) = 0
      exact ite_eq_right h
    let p := P / MovingSlotReversal.naturalProduct value u
    have hP : P = MovingSlotReversal.naturalProduct value u * p := by
      exact (Nat.mul_div_cancel' hdiv.2).symm
    have hp : 0 < p := by
      by_contra hp
      have hz : p = 0 := Nat.eq_zero_of_not_pos hp
      have := hvalid.pivot_pos
      rw [hP, hz, Nat.mul_zero] at this
      omega
    have hL : recursiveTransferWeight sys leaf cutoff n
        ⟨n, left, p, XL⟩ t.2.1 ≠ 0 := by
      intro h
      apply hw
      rw [hnode]
      change (cutoff x t.1 _ _ : ℂ) *
        recursiveTransferWeight sys leaf cutoff n ⟨n, left, p, XL⟩ t.2.1 * _ = 0
      rw [h, mul_zero, zero_mul]
    have hR : recursiveTransferWeight sys leaf cutoff n
        ⟨n, right, p, XR⟩ t.2.2 ≠ 0 := by
      intro h
      apply hw
      rw [hnode]
      change _ * star (recursiveTransferWeight sys leaf cutoff n ⟨n, right, p, XR⟩ t.2.2) = 0
      rw [h, star_zero, mul_zero]
    have hrel : left.frequency * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
        right.frequency * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ) =
        s * ((MovingSlotReversal.naturalProduct value u * p : ℕ) : ℤ) := by
      simpa only [sys, movingSlotSystem, MovingSlotState.leftProduct, MovingSlotState.rightProduct,
        x, ← hT.1, ← hT.2.1.root, ← hT.2.2.root, hP, Int.cast_natCast] using hvalid.relation
    have hnat : (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR = p := by
      unfold MovingSlotReversal.naturalPivot movingGiantPivot
      simp only [MovingSlotData.step, Nat.mul_one]
      rw [reconstructedPivot_of_eq _ _ (by simpa only [← hT.1] using hvalid.root_ne_zero)
        (MovingSlotReversal.naturalProduct value u * p) hrel]
      exact Nat.mul_div_cancel_left p hdiv.1
    change (_ ∧ _ ∧ _)
    refine ⟨?_, ?_, ?_⟩
    · change 0 < (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR ∧ _
      constructor
      · exact hnat.symm ▸ hp
      · change left.frequency * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
          right.frequency * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ) =
          s * ((MovingSlotReversal.naturalProduct value u *
            (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR : ℕ) : ℤ)
        rw [hnat]
        exact hrel
    · rw [hnat]
      exact ihL t.2.1 hT.2.1 p XL hL
    · rw [hnat]
      exact ihR t.2.2 hT.2.2 p XR hR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticSpectatorHistory.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate

noncomputable def spectatorHistoryLeaf {State : Type*} {q : ℕ} [Fact q.Prime]
    (modulus : State → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (σ : State) (s : ℤ) : ℂ :=
  g ((s : ZMod q) / ((D : ZMod q) * (modulus σ : ZMod q)))

noncomputable def spectatorHistoryCutoff {State : Type*} {q : ℕ} [Fact q.Prime]
    (sys : TransferHistorySystem State) (σ : State) (s v w : ℤ) : ℝ :=
  if (historyPivot sys σ s v w : ZMod q) = 0 then 0 else 1

noncomputable def spectatorHistoryWeight {State : Type*} {q : ℕ} [Fact q.Prime]
    (sys : TransferHistorySystem State) (modulus : State → ℕ)
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) : ℂ :=
  recursiveTransferWeight sys (spectatorHistoryLeaf modulus g D)
    (spectatorHistoryCutoff (q := q) sys) n σ t

def SpectatorHistoryRealizes {State : Type*} {q : ℕ} [Fact q.Prime]
    (sys : TransferHistorySystem State) (modulus : State → ℕ) :
    {n : ℕ} → {C : (ZMod q)ˣ} → RationalTreeData (ZMod q)ˣ n C →
      State → FrequencyTree ℤ n → (ZMod q)ˣ → (ZMod q)ˣ → TreeLeafTuple (ZMod q)ˣ n → Prop
  | _, _, .leaf s C, σ, t, XL, XR, x =>
      ((frequencyRoot (A := ℤ) 0 t : ℤ) : ZMod q) = s ∧
        (modulus σ : ZMod q) = (XL * XR * C * treeLeafProduct 0 x : (ZMod q)ˣ)
  | n + 1, _, .node s CL CR u left right, σ, t, XL, XR, x =>
      let v := frequencyRoot n t.2.1
      let w := frequencyRoot n t.2.2
      let P := historyPivot sys σ t.1 v w
      ValidTransferNode sys σ t.1 v w P ∧
      (Int.cast t.1 : ZMod q) = s ∧ (Int.cast v : ZMod q) = left.frequency ∧
      (Int.cast w : ZMod q) = right.frequency ∧
      (sys.leftProduct σ : ZMod q) = (XL * CL * treeLeafProduct n x.1 : (ZMod q)ˣ) ∧
      (sys.rightProduct σ : ZMod q) = (XR * CR * treeLeafProduct n x.2 : (ZMod q)ˣ) ∧
      ∀ h : (P : ZMod q) ≠ 0,
        SpectatorHistoryRealizes sys modulus left (sys.leftState σ P) t.2.1
          (Units.mk0 (P : ZMod q) h / u) XL x.1 ∧
        SpectatorHistoryRealizes sys modulus right (sys.rightState σ P) t.2.2
          (Units.mk0 (P : ZMod q) h / u) XR x.2

theorem spectatorHistoryWeight_eq_tree {State : Type*} {q : ℕ} [Fact q.Prime]
    (sys : TransferHistorySystem State) (modulus : State → ℕ)
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    {n : ℕ} {C : (ZMod q)ˣ} (T : RationalTreeData (ZMod q)ˣ n C)
    (σ : State) (t : FrequencyTree ℤ n) (XL XR : (ZMod q)ˣ)
    (x : TreeLeafTuple (ZMod q)ˣ n)
    (h : SpectatorHistoryRealizes sys modulus T σ t XL XR x) (b : Bool) :
    (if b then conj (spectatorHistoryWeight sys modulus g D n σ t)
      else spectatorHistoryWeight sys modulus g D n σ t) =
      rationalTreeAmplitude g D T XL XR (transferConjugations n b) x := by
  induction T generalizing σ XL XR b with
  | leaf s C =>
    rcases h with ⟨hs, hM⟩
    have ha : ((frequencyRoot (A := ℤ) 0 t : ℤ) : ZMod q) / ((D : ZMod q) * (modulus σ : ZMod q)) =
        (rationalTreeArgument s C D XL XR x : ZMod q) := by
      rw [hs, hM]
      simp only [rationalTreeArgument, Units.val_div_eq_div_val, Units.val_mul]
      apply congrArg (fun z : ZMod q => (s : ZMod q) / z)
      dsimp only [treeLeafProduct]
      ring
    cases b with
    | false => exact congrArg g ha
    | true => exact congrArg star (congrArg g ha)
  | @node n s CL CR u left right ihL ihR =>
    rcases h with ⟨hvalid, hs, hv, hw, hL, hR, hchild⟩
    let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    let V := reconstructedEntry (s : ZMod q) left.frequency right.frequency u
      ((XL * CL * treeLeafProduct n x.1 : (ZMod q)ˣ) : ZMod q)
      ((XR * CR * treeLeafProduct n x.2 : (ZMod q)ˣ) : ZMod q)
    have hs0 : (t.1 : ZMod q) ≠ 0 := by rw [hs]; exact Units.ne_zero s
    have hV : V = (P : ZMod q) / u := by
      dsimp only [V]
      rw [← hs, ← hv, ← hw, ← hL, ← hR]
      exact hvalid.spectator_composite_reconstruction u hs0
    have hW := recursiveTransferWeight_node sys (spectatorHistoryLeaf modulus g D)
      (spectatorHistoryCutoff (q := q) sys) n σ t P hvalid
    change (if b then conj _ else _) = _
    by_cases hp : (P : ZMod q) = 0
    · have hV0 : V = 0 := by rw [hV, hp, zero_div]
      have hweight : spectatorHistoryWeight sys modulus g D (n + 1) σ t = 0 := by
        unfold spectatorHistoryWeight
        rw [hW]
        simp only [spectatorHistoryCutoff, show (historyPivot sys σ t.1
          (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) : ZMod q) = 0 from hp,
          ↓reduceIte, Complex.ofReal_zero, zero_mul]
      simp only [hweight, map_zero, ite_self, rationalTreeAmplitude, transferConjugations]
      change 0 = if hv : V = 0 then 0 else _
      rw [dite_eq_left hV0]
    · have hV0 : V ≠ 0 := by rw [hV]; exact div_ne_zero hp (Units.ne_zero u)
      have hunit : Units.mk0 V hV0 = Units.mk0 (P : ZMod q) hp / u := by
        apply Units.ext
        simpa only [Units.val_mk0, Units.val_div_eq_div_val] using hV
      have hweight : spectatorHistoryWeight sys modulus g D (n + 1) σ t =
          spectatorHistoryWeight sys modulus g D n (sys.leftState σ P) t.2.1 *
            conj (spectatorHistoryWeight sys modulus g D n (sys.rightState σ P) t.2.2) := by
        unfold spectatorHistoryWeight
        rw [hW]
        simp only [spectatorHistoryCutoff, show (historyPivot sys σ t.1
          (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) : ZMod q) ≠ 0 from hp,
          ↓reduceIte, Complex.ofReal_one, one_mul, Complex.star_def]
      have hl := ihL (sys.leftState σ P) t.2.1
        (Units.mk0 (P : ZMod q) hp / u) XL x.1 (hchild hp).1 b
      have hr := ihR (sys.rightState σ P) t.2.2
        (Units.mk0 (P : ZMod q) hp / u) XR x.2 (hchild hp).2 (!b)
      rw [hweight]
      simp only [rationalTreeAmplitude, transferConjugations]
      change _ = if hv : V = 0 then 0 else _
      rw [dite_eq_right hV0, hunit, ← hl, ← hr]
      cases b <;> simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOccurrenceUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotReversal.Frequencies {σ : Type*} (s : MovingSlotReversal σ)
    (P : ℤ → Prop) : Prop := P s.leftFrequency ∧ P s.rightFrequency ∧ P s.rootFrequency

def MovingSlotData.Frequencies {σ : Type*} (P : ℤ → Prop) : {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf s _ => P s
  | _, .node s _ _ _ left right => P s ∧ left.Frequencies P ∧ right.Frequencies P

theorem MovingSlotData.Frequencies.root {σ : Type*} {P : ℤ → Prop} {n : ℕ}
    {T : MovingSlotData σ n} (h : T.Frequencies P) : P T.frequency := by
  cases T with
  | leaf => exact h
  | node => exact h.1

theorem MovingSlotData.occurrence_frequencies {σ : Type*} (P : ℤ → Prop) {n : ℕ}
    (T : MovingSlotData σ n) (hT : T.Frequencies P) :
    ∀ o ∈ T.occurrences, o.current.Frequencies P ∧ ∀ s ∈ o.path, s.Frequencies P := by
  induction T with
  | leaf => simp [occurrences]
  | @node n s CL CR u left right ihL ihR =>
    intro o ho
    have hb (b : Bool) : (step s CL CR u left right b).Frequencies P :=
      ⟨hT.2.1.root, hT.2.2.root, hT.1⟩
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      exact ⟨hb false, by simp⟩
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        have h := ihL hT.2.1 o' ho'
        refine ⟨h.1, ?_⟩
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h.2 t ht
        · simpa only [List.mem_singleton.mp ht] using hb true
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        have h := ihR hT.2.2 o' ho'
        refine ⟨h.1, ?_⟩
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h.2 t ht
        · simpa only [List.mem_singleton.mp ht] using hb false


theorem MovingSlotData.occurrence_units {σ : Type*} {q : ℕ} [Fact q.Prime]
    (tier : σ → ℕ) (value : σ → ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hlevels : T.Levels tier) (hfreq : T.Frequencies (fun s => (s : ZMod q) ≠ 0))
    (o : MovingSlotOccurrence σ) (ho : o ∈ T.occurrences)
    (hcop : ∀ i, o.level ≤ tier i → (value i).Coprime q) :
    (∀ s ∈ o.path,
      MovingSlotReversal.naturalReduction q value s.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value s.polynomial.w ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value s.polynomial.u ≠ 0) ∧
    MovingSlotReversal.naturalReduction q value o.current.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value o.current.polynomial.w ≠ 0 := by
  have hl := (T.occurrence_bounds tier hlevels o ho).2.2
  have hf := T.occurrence_frequencies _ hfreq o ho
  have hc (s : ℤ) (slots : List σ) (hs : (s : ZMod q) ≠ 0)
      (hslots : ∀ i ∈ slots, o.level ≤ tier i) :
      MovingSlotReversal.naturalReduction q value (movingSlotCoefficient s slots) ≠ 0 := by
    simpa only [MovingSlotReversal.naturalReduction] using
      movingSlotCoefficient_ne_zero (fun i => (value i : ZMod q)) s slots hs
        (fun i hi => ((ZMod.isUnit_iff_coprime _ _).mpr (hcop i (hslots i hi))).ne_zero)
  refine ⟨?_, hc _ _ hf.1.1 hl.2.2, hc _ _ hf.1.2.1 hl.2.1⟩
  intro s hs
  exact ⟨hc _ _ (hf.2 s hs).1 (hl.1 s hs).2.1,
    hc _ _ (hf.2 s hs).2.1 (hl.1 s hs).1,
    hc _ _ (hf.2 s hs).2.2 (hl.1 s hs).2.2⟩


theorem MovingSlotData.occurrence_units_of_prime_types {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (o : MovingSlotOccurrence σ) (ho : o ∈ T.occurrences) (rep : σ)
    (hrep : tier rep < o.level)
    (hfreq : T.Frequencies (fun s => (s : ZMod (value rep)) ≠ 0)) :
    (∀ s ∈ o.path,
      MovingSlotReversal.naturalReduction (value rep) value s.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction (value rep) value s.polynomial.w ≠ 0 ∧
      MovingSlotReversal.naturalReduction (value rep) value s.polynomial.u ≠ 0) ∧
    MovingSlotReversal.naturalReduction (value rep) value o.current.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction (value rep) value o.current.polynomial.w ≠ 0 := by
  let : Fact (value rep).Prime := ⟨hprime rep⟩
  apply T.occurrence_units tier value hlevels hfreq o ho
  intro i hi
  exact (Nat.coprime_primes (hprime i) (hprime rep)).mpr
    (hdisjoint i rep (by omega))

theorem buildMovingSlotData_frequencyUnits {σ : Type*} {q : ℕ} (n : ℕ)
    (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (h : movingGiantFrequencyUnits q n t) :
    (buildMovingSlotData n t small bulk samples).Frequencies (fun s => (s : ZMod q) ≠ 0) := by
  induction samples with
  | leaf => exact h
  | @node n samples left right ihL ihR =>
    exact ⟨h.1, ihL _ _ _ h.2.1, ihR _ _ _ h.2.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOccurrenceNumerator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingSlotLine_integer_numerator {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (XL XR : ℕ)
    (hvalid : MovingSlotPathIntegral value path (XL, XR))
    (hunit : ∀ s ∈ path,
      MovingSlotReversal.naturalReduction q value s.polynomial.v ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value s.polynomial.w ≠ 0 ∧
      MovingSlotReversal.naturalReduction q value s.polynomial.u ≠ 0) :
    let φ := MovingSlotReversal.naturalReduction q value
    let pair := movingSlotNaturalPath value path (XL, XR)
    ((movingSlotLine path current).normalized φ).1 * (XL : ZMod q) +
      ((movingSlotLine path current).normalized φ).2 * (XR : ZMod q) =
        (current.leftFrequency : ZMod q) *
            ((pair.2 * MovingSlotReversal.naturalProduct value current.rightSlots : ℕ) : ZMod q) -
          (current.rightFrequency : ZMod q) *
            ((pair.1 * MovingSlotReversal.naturalProduct value current.leftSlots : ℕ) : ZMod q) := by
  let φ := MovingSlotReversal.naturalReduction q value
  let T := movingPolynomialAncestors (path.map MovingSlotReversal.polynomial)
  have hden : φ T.denominator ≠ 0 := by
    apply movingPolynomialAncestors_denominator
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (hunit t ht).2.2
  have he := movingSlotNaturalPath_realized value path (XL, XR) hvalid hunit
  have hL := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  change (T.normalized φ).a * (XL : ZMod q) + (T.normalized φ).b * XR = _ at hL
  change (T.normalized φ).c * (XL : ZMod q) + (T.normalized φ).d * XR = _ at hR
  change ((T.numeratorLine current.polynomial.v current.polynomial.w).normalized φ).1 *
      (XL : ZMod q) +
    ((T.numeratorLine current.polynomial.v current.polynomial.w).normalized φ).2 * XR = _
  rw [PolynomialGiantRows.normalized_numeratorLine T _ _ φ hden]
  dsimp only
  calc
    _ = φ current.polynomial.v * ((T.normalized φ).c * XL + (T.normalized φ).d * XR) -
        φ current.polynomial.w * ((T.normalized φ).a * XL + (T.normalized φ).b * XR) := by ring
    _ = _ := by
      rw [hL, hR]
      simp only [φ, MovingSlotReversal.naturalReduction, MovingSlotReversal.polynomial,
        MovingSlotReversal.coefficient_nat_eval, Nat.cast_mul]
      ring


theorem sampled_occurrence_numerator {σ : Type*}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (XL XR : ℕ)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, n ≤ tier i)
    (hbulk : ∀ i ∈ flattenMovingSlots n bulk, n ≤ tier i)
    (hsamples : samples.Levels tier)
    (hI : (buildMovingGiantTree n t (movingSlotValues value n small) (samples.values value)).Integral
      XL XR (movingSlotValues value n bulk))
    (o : MovingSlotOccurrence σ) (ho : o ∈ (buildMovingSlotData n t small bulk samples).occurrences)
    (rep : σ) (hrep : tier rep < o.level)
    (hfreq : movingGiantFrequencyUnits (value rep) n t) :
    let _ : Fact (value rep).Prime := ⟨hprime rep⟩
    let φ := MovingSlotReversal.naturalReduction (value rep) value
    let pair := movingSlotNaturalPath value o.path (XL, XR)
    ((movingSlotLine o.path o.current).normalized φ).1 * (XL : ZMod (value rep)) +
      ((movingSlotLine o.path o.current).normalized φ).2 * (XR : ZMod (value rep)) =
        (o.current.leftFrequency : ZMod (value rep)) *
            ((pair.2 * MovingSlotReversal.naturalProduct value o.current.rightSlots : ℕ) : ZMod (value rep)) -
          (o.current.rightFrequency : ZMod (value rep)) *
            ((pair.1 * MovingSlotReversal.naturalProduct value o.current.leftSlots : ℕ) : ZMod (value rep)) := by
  let : Fact (value rep).Prime := ⟨hprime rep⟩
  have hlevels := buildMovingSlotData_levels tier n t small bulk samples hsmall hbulk hsamples
  have hfreq' := buildMovingSlotData_frequencyUnits n t small bulk samples hfreq
  have hu := MovingSlotData.occurrence_units_of_prime_types tier value hprime hdisjoint
    _ hlevels o ho rep hrep hfreq'
  have hi := buildMovingSlotData_occurrence_integral value n t small bulk samples XL XR hI o ho
  exact movingSlotLine_integer_numerator value o.path o.current XL XR hi.1 hu.1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingClearedRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

namespace PolynomialGiantRows

theorem cleared_movingReverse {σ R : Type*} [CommRing R]
    (T : PolynomialGiantRows σ) (φ : MvPolynomial σ ℤ →+* R)
    (left : Bool) (v w u : MvPolynomial σ ℤ) (x y L H p : R)
    (hL : φ T.rows.a * x + φ T.rows.b * y = φ T.denominator * L)
    (hH : φ T.rows.c * x + φ T.rows.d * y = φ T.denominator * H)
    (hp : φ v * H - φ w * L = φ u * p) :
    let S := T.movingReverse left v w u
    φ S.rows.a * x + φ S.rows.b * y = φ S.denominator * p ∧
      φ S.rows.c * x + φ S.rows.d * y =
        φ S.denominator * (if left then L else H) := by
  have hnew : φ (v * T.rows.c - w * T.rows.a) * x +
      φ (v * T.rows.d - w * T.rows.b) * y = φ (T.denominator * u) * p := by
    simp only [map_sub, map_mul]
    linear_combination φ v * hH - φ w * hL + φ T.denominator * hp
  have hkeepL : φ (u * T.rows.a) * x + φ (u * T.rows.b) * y =
      φ (T.denominator * u) * L := by
    simp only [map_mul]
    linear_combination φ u * hL
  have hkeepH : φ (u * T.rows.c) * x + φ (u * T.rows.d) * y =
      φ (T.denominator * u) * H := by
    simp only [map_mul]
    linear_combination φ u * hH
  cases left
  · exact ⟨hnew, hkeepH⟩
  · exact ⟨hnew, hkeepL⟩

end PolynomialGiantRows


theorem movingSlotNaturalPath_cleared {σ R : Type*} [CommRing R]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ)) (pair : ℕ × ℕ)
    (hvalid : MovingSlotPathIntegral value path pair) :
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => (value i : R))
    let T := movingPolynomialAncestors (path.map MovingSlotReversal.polynomial)
    let out := movingSlotNaturalPath value path pair
    φ T.rows.a * (pair.1 : R) + φ T.rows.b * (pair.2 : R) =
        φ T.denominator * (out.1 : R) ∧
      φ T.rows.c * (pair.1 : R) + φ T.rows.d * (pair.2 : R) =
        φ T.denominator * (out.2 : R) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => (value i : R))
  induction path with
  | nil => simp [movingPolynomialAncestors, PolynomialGiantRows.identity,
      GiantRows.identity, movingSlotNaturalPath]
  | cons s path ih =>
    let out := movingSlotNaturalPath value path pair
    have he : φ s.polynomial.v * (out.2 : R) - φ s.polynomial.w * (out.1 : R) =
        φ s.polynomial.u * (s.naturalPivot value out.1 out.2 : R) := by
      have hc := congrArg (fun z : ℤ => (z : R)) hvalid.2.2
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at hc
      simp only [φ, MovingSlotReversal.polynomial, MovingSlotReversal.coefficient_nat_eval]
      convert hc using 1 <;> ring
    have h := PolynomialGiantRows.cleared_movingReverse
      (movingPolynomialAncestors (path.map MovingSlotReversal.polynomial)) φ
      s.left s.polynomial.v s.polynomial.w s.polynomial.u
      (pair.1 : R) (pair.2 : R) (out.1 : R) (out.2 : R)
      (s.naturalPivot value out.1 out.2 : R) (ih hvalid.1).1 (ih hvalid.1).2 he
    cases hleft : s.left <;>
      simpa only [List.map_cons, movingPolynomialAncestors, movingSlotNaturalPath,
        MovingSlotReversal.naturalStep, MovingSlotReversal.polynomial, hleft, Bool.false_eq_true, ite_false, ite_true, out] using h


theorem movingSlotLine_cleared_numerator {σ R : Type*} [CommRing R]
    (value : σ → ℕ) (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (XL XR : ℕ)
    (hvalid : MovingSlotPathIntegral value path (XL, XR)) :
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => (value i : R))
    let pair := movingSlotNaturalPath value path (XL, XR)
    φ (movingSlotLine path current).a * (XL : R) +
      φ (movingSlotLine path current).b * (XR : R) =
        φ (movingSlotLine path current).denominator *
          ((current.leftFrequency : R) *
              ((pair.2 * MovingSlotReversal.naturalProduct value current.rightSlots : ℕ) : R) -
            (current.rightFrequency : R) *
              ((pair.1 * MovingSlotReversal.naturalProduct value current.leftSlots : ℕ) : R)) := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => (value i : R))
  have h := movingSlotNaturalPath_cleared (R := R) value path (XL, XR) hvalid
  change φ _ * (XL : R) + φ _ * (XR : R) = _
  simp only [movingSlotLine, movingHistoryLine, PolynomialGiantRows.numeratorLine,
    map_sub, map_mul]
  have he : φ current.polynomial.v *
      ((movingSlotNaturalPath value path (XL, XR)).2 : R) -
      φ current.polynomial.w * ((movingSlotNaturalPath value path (XL, XR)).1 : R) =
      (current.leftFrequency : R) *
        (((movingSlotNaturalPath value path (XL, XR)).2 *
          MovingSlotReversal.naturalProduct value current.rightSlots : ℕ) : R) -
      (current.rightFrequency : R) *
        (((movingSlotNaturalPath value path (XL, XR)).1 *
          MovingSlotReversal.naturalProduct value current.leftSlots : ℕ) : R) := by
    simp only [φ, MovingSlotReversal.polynomial, MovingSlotReversal.coefficient_nat_eval,
      Nat.cast_mul]
    ring
  rw [← he]
  linear_combination φ current.polynomial.v * h.2 - φ current.polynomial.w * h.1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RootCellPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory


theorem PublishedProgressionInput.root_cell_prime_comparison (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (c : (S → Ordering) → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ code, ‖c code‖ ≤ C) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧ N ≤ S.card + 1 ∧ (∀ j, ‖d j‖ ≤ C) ∧
      ‖complexPrimeInterval q a u v
          (fun y => c (rootCellCode S (Real.exp y)) * smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) *
            (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        ∑ j ∈ Finset.range N,
          (‖d j‖ * smoothPolynomialBudget F *
            (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
              Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
            2 * C * smoothPolynomialBudget F * Real.exp (-(s j))) := by
  obtain ⟨s, N, hs, hs0, hsN, hN, hfree⟩ := finite_log_root_mesh S u v huv
  let d := fun j => c (rootCellCode S (Real.exp ((s j + s (j + 1)) / 2)))
  have hd (j : ℕ) : ‖d j‖ ≤ C := hc _
  refine ⟨s, N, d, hs, hs0, hsN, hN, hd, ?_⟩
  rw [← hs0, ← hsN]
  apply P.piecewise_prime_comparison hQ hq hqQ ha s hs N (by simpa only [hs0] using hu)
    (by simpa only [hs0, hsN] using hshort)
    _ (fun j y => d j * smoothPolynomialWeight F (Real.exp y))
    (fun j => ‖d j‖ * smoothPolynomialBudget F)
    (fun _ => 2 * C * smoothPolynomialBudget F)
  · intro j hj
    exact continuousOn_const.mul
      (((continuous_smoothPolynomialWeight F).comp Real.continuous_exp).continuousOn)
  · intro j hj r hr M hr0 hrM
    rw [discreteVariation_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply smoothPolynomialWeight_variation_no_roots F (fun k => Real.exp (r k))
      (Real.exp_monotone.comp hr) M
    intro i x hx hxin
    apply hfree j hj x (hroots i x hx)
    refine ⟨?_, ?_⟩
    · simpa only [hr0] using hxin.1
    · have hlast : Real.exp (r (M - 1)) ≤ Real.exp (s (j + 1)) := by
        rw [← hrM]
        exact Real.exp_le_exp.mpr (hr (Nat.sub_le M 1))
      exact hxin.2.trans_le hlast
  · intro j hj
    exact mul_nonneg (mul_nonneg (by positivity) hC) (smoothPolynomialBudget_nonneg F)
  · intro j hj y hy
    calc
      _ ≤ ‖c (rootCellCode S (Real.exp y)) * smoothPolynomialWeight F (Real.exp y)‖ +
          ‖d j * smoothPolynomialWeight F (Real.exp y)‖ := norm_sub_le _ _
      _ ≤ C * smoothPolynomialBudget F + C * smoothPolynomialBudget F := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (hc _) (smoothPolynomialWeight_norm F _) (norm_nonneg _) hC)
          (mul_le_mul (hd _) (smoothPolynomialWeight_norm F _) (norm_nonneg _) hC)
      _ = _ := by ring
  · intro j hj y hy
    congr 2
    apply rootCellCode_eq_of_root_free S (Real.exp (s j)) (Real.exp (s (j + 1)))
      (Real.exp y) (Real.exp ((s j + s (j + 1)) / 2)) (hfree j hj)
    · exact ⟨Real.exp_lt_exp.mpr hy.1, Real.exp_lt_exp.mpr hy.2⟩
    · constructor <;> apply Real.exp_lt_exp.mpr <;> linarith [hy.1, hy.2]

end Ostmann

end OAI

end
