import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.NormalizedFourierProfile
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PositiveFourierCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopConditions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAtomGuards.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem initial_atom_units_iff {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (x : (Σ i, Fin (size i)) → ℕ) (v : ℤ) :
    (∀ a : CopyScheduleAtoms role 0, (∏ k, x ⟨a.val, k⟩).Coprime v.natAbs) ↔
      ∀ i, (x i).Coprime v.natAbs := by
  constructor
  · intro h i
    exact Nat.coprime_fintype_prod_left_iff.mp (h ⟨i.1, trivial⟩) i.2
  · intro h a
    exact Nat.coprime_fintype_prod_left_iff.mpr (fun k => h ⟨a.val, k⟩)

theorem initial_atom_pairwise {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (x : (Σ i, Fin (size i)) → ℕ)
    (hx : Pairwise (fun i j => (x i).Coprime (x j))) :
    Pairwise (fun a b : CopyScheduleAtoms role 0 =>
      (∏ k, x ⟨a.val, k⟩).Coprime (∏ k, x ⟨b.val, k⟩)) := by
  intro a b hab
  apply Nat.coprime_fintype_prod_left_iff.mpr
  intro k
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro l
  apply hx
  intro he
  exact hab (Subtype.ext (congrArg Sigma.fst he))

theorem fullAtomTransferWeight_initial {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (x : (Σ i, Fin (size i)) → ℕ) (v : ℤ)
    (hx : Pairwise (fun i j => (x i).Coprime (x j)))
    (hrange : ∀ r ∈ ranges 0, r.Holds (fun a => ∏ k, x ⟨a.val, k⟩)) :
    fullAtomTransferWeight role childBound pivotBound ranges leaf 0
      (fun a => ∏ k, x ⟨a.val, k⟩) v =
      if ∀ i, (x i).Coprime v.natAbs then leaf ⟨0, fun a => ∏ k, x ⟨a.val, k⟩⟩ v else 0 := by
  have hpair := initial_atom_pairwise role size x hx
  have hg : fullAtomWeightGuard role childBound pivotBound ranges 0
      (fun a => ∏ k, x ⟨a.val, k⟩) v ↔ ∀ i, (x i).Coprime v.natAbs := by
    constructor
    · intro hg
      exact (initial_atom_units_iff role size x v).mp
        ((totalAtomUnitRanges_iff role 0 _ v).mp hg.2.1)
    · intro hu
      exact ⟨hpair, (totalAtomUnitRanges_iff role 0 _ v).mpr
        ((initial_atom_units_iff role size x v).mpr hu), hrange⟩
  simp only [fullAtomTransferWeight, hg, recursiveTransferWeight]

theorem initial_atom_total {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (x : (Σ i, Fin (size i)) → ℕ) :
    scheduleAtomTotal role ⟨0, fun a => ∏ k, x ⟨a.val, k⟩⟩ = ∏ i, x i := by
  unfold scheduleAtomTotal
  trans ∏ i : I, ∏ k : Fin (size i), x ⟨i, k⟩
  · exact ((initialSurvivorEquiv role).prod_comp
      (fun a : CopyScheduleAtoms role 0 => ∏ k, x ⟨a.val, k⟩)).symm
  · exact (Fintype.prod_sigma (fun i => x i)).symm


theorem normalizedFourierProfile_even_original (ψ : ℝ → ℂ)
    (heven : ∀ t, ψ (-t) = ψ t) (X M v : ℝ) (hX : X ≠ 0) (hM : M ≠ 0) :
    normalizedFourierProfile ψ v (M / X) =
      (Real.sqrt (X / M) : ℂ) * ψ (v * X / M) := by
  rw [normalizedFourierProfile_original ψ X M v hX hM]
  unfold archimedeanLeafFactor
  rw [mul_one, show -v * X / M = -(v * X / M) by ring, heven]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedGraphRatioPair.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap

theorem retained_graph_original_pair_ratio_bound {J : Type*} [Fintype J] {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (a b : K) (hab : a ≠ b)
    (template template' : WordTransferTemplate (ExpandedScheduledVariable (Option (K)) n) n)
    (C C' : WordPrimeDecoration (Option (K)) n)
    (U U' D D' : WordRangeDecoration (ExpandedScheduledVariable (Option (K)) n) n)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : C.Coordinates (· ≠ none)) (hC' : C'.Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hU : U.WordsBounded B) (hU' : U'.WordsBounded B)
    (f f' : WordFourierParameters n)
    (χ : K → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : K → K → ℤ)
    (unary : K → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (checks : J → TopPrimeCondition (K))
    (hchecks : ∀ j, (checks j).Bounded R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (word : List (K)) (hword : word.length + 1 ≤ B)
    (X : ℝ) (hX : 0 < X)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' (D.prependRoot (originalProductRange (word.map some) n X 0)) D' t t' ht ht' B f f'
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    let F : (K → P) → ℂ := fun x =>
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
        (if ∀ j, (checks j).Holds (fun i => (x i : ℕ)) then
          finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
          (f.primeUnitRangedCoefficient C U D template t ht (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
            conj (f'.primeUnitRangedCoefficient C' U' D' template' t' ht' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))) else 0)
    ‖∑ x, ((X / ((word.map (fun i => (x i : ℕ))).prod : ℝ) : ℝ) : ℂ) *
      (if X ≤ ((word.map (fun i => (x i : ℕ))).prod : ℝ) then F x else 0)‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 f.profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 f'.profile) ^ (2 ^ n)) *
        (((C.count + C'.count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) + Fintype.card J) *
        (α + Real.log R / V * α) := by
  have hh := fixed_pivot_full_original_pair_ratio_bound a b hab template template'
    C C' U U' D D' t t' ht ht' hC hC' B hB hwords hwords' hD hD' hU hU' f f'
    (fixedPivotCharacters χ) (fixedPivotGraph graph) (fixedPivotUnary unary)
    (fixedPivotUnary_norm unary hunary) hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    α V R hα hV hR M hM hmax hlowerP hupperP checks hchecks hfreq hfreq' word hword X hX δ hδ hnum
  simpa only [fixedPivotGraph_phase] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedFixedPivotPair.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap FourierTransform

section
variable {I K : Type*} [Fintype I] [Fintype K] [Nonempty K]
variable (role : I → CopyScheduleRole) (n : ℕ)
variable (words words' : CopyScheduleAtoms role n → List (Option K))
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
variable (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
variable (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)

include hreal hu in
theorem grouped_fixed_pivot_original_ratio_bound
    (a b : K) (hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words i)))).Coordinates (· ≠ none)) (hC' : ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words' i)))).Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : ((expandedRootTemplate role n words childBound pivotBound)).WordsBounded B) (hwords' : ((expandedRootTemplate role n words' childBound pivotBound)).WordsBounded B)
    (hD : ((expandedRootRanges role n words ranges)).WordsBounded B) (hD' : ((expandedRootRanges role n words' ranges)).WordsBounded B)
    (hU : ((expandedRootRanges role n words (totalAtomUnitRanges role))).WordsBounded B) (hU' : ((expandedRootRanges role n words' (totalAtomUnitRanges role))).WordsBounded B)
    (χ : K → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : K → K → ℤ)
    (unary : K → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (extra : List (TopPrimeCondition (Option K)))
    (hExtra : ∀ c ∈ extra, c.HasVariable) (hExtraR : ∀ c ∈ extra, c.Bounded R)
    (hLeft : ∀ c ∈ atomPairChecks words, c.HasVariable)
    (hRight : ∀ c ∈ atomPairChecks words', c.HasVariable)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (word : List (K)) (hword : word.length + 1 ≤ B)
    (Z : ℝ) (hZ : 0 < Z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound (expandedRootTemplate role n words childBound pivotBound) (expandedRootTemplate role n words' childBound pivotBound) (((expandedRootRanges role n words ranges)).prependRoot (originalProductRange (word.map some) n Z 0)) (expandedRootRanges role n words' ranges) t t' ht ht' B (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi) (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    let q := fun x : K → P => fixedPivotPrimeValues M (fun i => (x i : ℕ))
    let G : (K → P) → ℂ := fun x =>
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
        (if ∀ c ∈ extra, c.Holds (q x) then
          finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
            (groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t (q x) *
              conj (groupedFullCoprimeFourierWeight role n words' childBound pivotBound ranges ψ X lo hi t' (q x)))
        else 0)
    ‖∑ x, ((Z / ((word.map (fun i => (x i : ℕ))).prod : ℝ) : ℝ) : ℂ) *
      (if Z ≤ ((word.map (fun i => (x i : ℕ))).prod : ℝ) then G x else 0)‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n)) *
        (((((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words i)))).count + ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words' i)))).count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) +
          (extra ++ atomPairChecks words ++ atomPairChecks words').length) *
        (α + Real.log R / V * α) := by
  let tests := extra ++ atomPairChecks words ++ atomPairChecks words'
  have htests : ∀ c ∈ tests, c.HasVariable := by
    simpa only [tests, List.forall_mem_append] using ⟨⟨hExtra, hLeft⟩, hRight⟩
  have htestsR : ∀ c ∈ tests, c.Bounded R := by
    simpa only [tests, List.forall_mem_append] using
      ⟨⟨hExtraR, atomPairChecks_bounded words R⟩, atomPairChecks_bounded words' R⟩
  have hh := retained_graph_original_pair_ratio_bound a b hab (expandedRootTemplate role n words childBound pivotBound) (expandedRootTemplate role n words' childBound pivotBound) (expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words i))) (expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words' i))) (expandedRootRanges role n words (totalAtomUnitRanges role)) (expandedRootRanges role n words' (totalAtomUnitRanges role)) (expandedRootRanges role n words ranges) (expandedRootRanges role n words' ranges)
    t t' ht ht' hC hC' B hB hwords hwords' hD hD' hU hU' (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi) (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)
    χ graph unary hunary hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    α V R hα hV hR M hM hmax hlowerP hupperP
    (fixedPivotCheckAt M tests htests) (fixedPivotCheckAt_bounded M R hM tests htests htestsR)
    hfreq hfreq' word hword Z hZ δ hδ hnum
  dsimp only at hh ⊢
  rw [Fintype.card_fin] at hh
  simp_rw [fixedPivotCheckAt_all] at hh
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [groupedFullCoprimeFourierWeight_coefficient role n words childBound pivotBound ranges
    ψ hreal X lo hi hlo hhi t ht _ hu,
    groupedFullCoprimeFourierWeight_coefficient role n words' childBound pivotBound ranges
      ψ hreal X lo hi hlo hhi t' ht' _ hu]
  simp only [tests, List.mem_append, or_imp, forall_and]
  split_ifs <;> simp_all

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedPrimePair.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators ComplexConjugate Classical SchwartzMap FourierTransform

section
variable {I K : Type*} [Fintype I] [Fintype K] [Nonempty K]
variable (role : I → CopyScheduleRole) (n : ℕ)
variable (words words' : CopyScheduleAtoms role n → List (Option K))
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
variable (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
variable (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)

include hreal hu in
theorem grouped_prime_original_pair_bound
    (a b : K) (hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (hC : ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words i)))).Coordinates (· ≠ none)) (hC' : ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words' i)))).Coordinates (· ≠ none))
    (B : ℕ) (hB : 1 ≤ B) (hwords : ((expandedRootTemplate role n words childBound pivotBound)).WordsBounded B) (hwords' : ((expandedRootTemplate role n words' childBound pivotBound)).WordsBounded B)
    (hD : ((expandedRootRanges role n words ranges)).WordsBounded B) (hD' : ((expandedRootRanges role n words' ranges)).WordsBounded B)
    (hU : ((expandedRootRanges role n words (totalAtomUnitRanges role))).WordsBounded B) (hU' : ((expandedRootRanges role n words' (totalAtomUnitRanges role))).WordsBounded B)
    (χ : K → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : K → K → ℤ)
    (unary : K → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (extra : List (TopPrimeCondition (Option K)))
    (hExtra : ∀ c ∈ extra, c.HasVariable) (hExtraR : ∀ c ∈ extra, c.Bounded R)
    (hLeft : ∀ c ∈ atomPairChecks words, c.HasVariable)
    (hRight : ∀ c ∈ atomPairChecks words', c.HasVariable)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound (expandedRootTemplate role n words childBound pivotBound) (expandedRootTemplate role n words' childBound pivotBound) (((expandedRootRanges role n words ranges)).prependRoot (originalProductRange ([] : List (Option K)) n 1 0)) (expandedRootRanges role n words' ranges) t t' ht ht' B (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi) (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    let q := fun x : K → P => fixedPivotPrimeValues 1 (fun i => (x i : ℕ))
    let G : (K → P) → ℂ := fun x =>
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
        (if ∀ c ∈ extra, c.Holds (q x) then
          finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
            (groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t (q x) *
              conj (groupedFullCoprimeFourierWeight role n words' childBound pivotBound ranges ψ X lo hi t' (q x)))
        else 0)
    ‖∑ x, G x‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n)) *
        (((((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words i)))).count + ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (words' i)))).count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) +
          (extra ++ atomPairChecks words ++ atomPairChecks words').length) *
        (α + Real.log R / V * α) := by
  have hh := grouped_fixed_pivot_original_ratio_bound role n words words'
    childBound pivotBound ranges ψ hreal X lo hi hlo hhi hu
    a b hab t t' ht ht' hC hC' B hB hwords hwords' hD hD' hU hU'
    χ graph unary hunary hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    α V R hα hV hR 1 (by norm_num; linarith) hmax hlowerP hupperP
    extra hExtra hExtraR hLeft hRight hfreq hfreq' [] (by simpa using hB)
    1 (by norm_num) δ hδ hnum
  dsimp only at hh ⊢
  simpa only [List.map_nil, List.prod_nil, Nat.cast_one, div_one, le_refl,
    ite_true, Complex.ofReal_one, one_mul] using hh

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeWordEmbedding.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical SchwartzMap FourierTransform

def primeWordEmbedding {I K : Type*} (words : I → List K) : I → List (Option K) :=
  fun i => (words i).map some

theorem primeWordEmbedding_unfixed {I K : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List K) :
    (expandedSchedulePrimes role n n []
      (fun i => (primeWordEmbedding words i).map Sum.inl)).Coordinates (· ≠ none) := by
  apply expandedSchedulePrimes_unfixed
  intro i _ v hv
  simp only [primeWordEmbedding, List.map_map, List.mem_map] at hv
  obtain ⟨a, _, rfl⟩ := hv
  exact ⟨a, rfl⟩

theorem primeWordEmbedding_hasVariable {I K : Type*} [Fintype I]
    (words : I → List K) :
    ∀ c ∈ atomPairChecks (primeWordEmbedding words), c.HasVariable := by
  apply atomPairChecks_hasVariable
  intro i j hi
  simp only [primeWordEmbedding, List.mem_map, Option.some_ne_none, and_false, exists_false] at hi

theorem groupedFullCoprimeFourierWeight_primeWordEmbedding {I K : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List K)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (p : K → ℕ) :
    groupedFullCoprimeFourierWeight role n (primeWordEmbedding words) childBound pivotBound
      ranges ψ X lo hi t (fixedPivotPrimeValues 1 p) =
    groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t p := by
  rw [groupedFullCoprimeFourierWeight_atom, groupedFullCoprimeFourierWeight_atom]
  congr 1
  funext i
  simp only [primeWordEmbedding, List.map_map, Function.comp_def, fixedPivotPrimeValues]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicTuplePointBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem primeSubsetPrior_le_lower_endpoint (P Q : Finset ℕ) (lo : ℝ) (hlo : 0 < lo)
    (hcell : ∀ p ∈ Q, lo ≤ (p : ℝ)) (p : P) :
    primeSubsetPrior P Q p ≤ (∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * lo⁻¹ := by
  unfold primeSubsetPrior
  split_ifs with hp
  · rw [div_eq_mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_div] using one_div_le_one_div_of_le hlo (hcell p hp)
  · positivity


theorem harmonicTuple_point_le {H : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (lo : H → ℝ)
    (hlo : ∀ h, 0 < lo h) (hcell : ∀ h p, p ∈ Q h → lo h ≤ (p : ℝ))
    (x : H → P) :
    (∏ h, primeSubsetPrior P (Q h) (x h)) ≤
      (∏ h, (∑ q ∈ Q h, (q : ℝ)⁻¹)⁻¹) * (∏ h, lo h)⁻¹ := by
  calc
    _ ≤ ∏ h, (∑ q ∈ Q h, (q : ℝ)⁻¹)⁻¹ * (lo h)⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _ => primeSubsetPrior_nonneg _ _ _)
        (fun h _ => primeSubsetPrior_le_lower_endpoint P (Q h) (lo h) (hlo h) (hcell h) (x h))
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicTupleProductBound.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem harmonicTuple_point_product {H : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (x : H → P) :
    (∏ h, primeSubsetPrior P (Q h) (x h)) ≤
      (∏ h, (∑ q ∈ Q h, (q : ℝ)⁻¹)⁻¹) * (∏ h, (x h : ℝ))⁻¹ := by
  calc
    _ ≤ ∏ h, (∑ q ∈ Q h, (q : ℝ)⁻¹)⁻¹ * (x h : ℝ)⁻¹ := by
      apply Finset.prod_le_prod₀ (fun _ _ => primeSubsetPrior_nonneg _ _ _)
      intro h _
      unfold primeSubsetPrior
      split_ifs
      · rw [div_eq_mul_inv, mul_comm]
      · positivity
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]

theorem harmonicTuple_point_le_product_lower {H : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (x : H → P) (lower : ℝ)
    (hlower : 0 < lower) (hprod : lower ≤ ∏ h, (x h : ℝ)) :
    (∏ h, primeSubsetPrior P (Q h) (x h)) ≤
      (∏ h, (∑ q ∈ Q h, (q : ℝ)⁻¹)⁻¹) * lower⁻¹ := by
  apply (harmonicTuple_point_product P Q x).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => by positivity))
  exact inv_anti₀ hlower hprod

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordPeriodBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def wordPeriodExponent (n : ℕ) (b : ℝ) : ℝ :=
  ((2 ^ n - 1 : ℕ) : ℝ) * (b ^ (n + 1) + 1) + ((2 ^ (n + 1) - 1 : ℕ) : ℝ)

theorem wordTransferFullPeriod_le_exp (n : ℕ) (t : FrequencyTree ℤ n) (B V : ℕ)
    (b C m : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hB : (B : ℝ) ≤ b * (1 + m)) (hV : (V : ℝ) ≤ Real.exp (C * (1 + m)))
    (hf : ∀ s ∈ allFrequencyList n t, s.natAbs ≤ V) :
    (wordTransferFullPeriod n t B : ℝ) ≤
      Real.exp (C * wordPeriodExponent n b * (1 + m) ^ (n + 2)) := by
  let e := (2 ^ n - 1) * (B ^ (n + 1) + 1) + (2 ^ (n + 1) - 1)
  have hr : 0 ≤ 1 + m := by linarith
  have hr1 : 1 ≤ (1 + m) ^ (n + 1) := one_le_pow₀ (by linarith)
  have hbp : (B : ℝ) ^ (n + 1) ≤ b ^ (n + 1) * (1 + m) ^ (n + 1) := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg B) hB (n + 1)
  have he : (e : ℝ) ≤ wordPeriodExponent n b * (1 + m) ^ (n + 1) := by
    dsimp [e, wordPeriodExponent]
    push_cast
    calc
      _ ≤ ((2 ^ n - 1 : ℕ) : ℝ) * ((b ^ (n + 1) + 1) * (1 + m) ^ (n + 1)) +
          ((2 ^ (n + 1) - 1 : ℕ) : ℝ) * (1 + m) ^ (n + 1) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (by nlinarith only [hbp, hr1]) (Nat.cast_nonneg _))
          (le_mul_of_one_le_right (Nat.cast_nonneg _) hr1)
      _ = _ := by ring
  have hnat : (wordTransferFullPeriod n t B : ℝ) ≤ (V : ℝ) ^ e := by
    exact_mod_cast wordTransferFullPeriod_le n t B V hf
  calc
    _ ≤ (V : ℝ) ^ e := hnat
    _ ≤ (Real.exp (C * (1 + m))) ^ e :=
      pow_le_pow_left₀ (Nat.cast_nonneg V) hV e
    _ = Real.exp ((e : ℝ) * (C * (1 + m))) := (Real.exp_nat_mul _ e).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hC hr)
      calc
        _ = (C * (1 + m)) * e := by ring
        _ ≤ (C * (1 + m)) * (wordPeriodExponent n b * (1 + m) ^ (n + 1)) := hh
        _ = _ := by rw [pow_succ]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalPairPeriodScale.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_final_pair_period_scale (n : ℕ) (b C z β : ℝ)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hz : 0 ≤ z) (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℝ) (B V A : ℕ) (t t' : FrequencyTree ℤ n),
      0 ≤ m → m ≤ z * L → (B : ℝ) ≤ b * (1 + m) →
      (V : ℝ) ≤ Real.exp (C * (1 + m)) →
      (∀ s ∈ allFrequencyList n t, s.natAbs ≤ V) →
      (∀ s ∈ allFrequencyList n t', s.natAbs ≤ V) →
      Real.exp (Real.exp (β * L)) ≤ (A : ℝ) →
      wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A := by
  have hK : 0 ≤ 2 * C * wordPeriodExponent n b := by
    unfold wordPeriodExponent
    positivity
  filter_upwards [eventual_polynomial_log_budget (2 * C * wordPeriodExponent n b)
    z β 1 (n + 2) hK hz hβ zero_lt_one] with L hL m B V A t t' hm hmL hB hV hf hf' hA
  have hleft := wordTransferFullPeriod_le_exp n t B V b C m hC hm hB hV hf
  have hright := wordTransferFullPeriod_le_exp n t' B V b C m hC hm hB hV hf'
  have hprod : ((wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B : ℕ) : ℝ) ≤
      Real.exp (2 * C * wordPeriodExponent n b * (1 + m) ^ (n + 2)) := by
    push_cast
    calc
      _ ≤ Real.exp (C * wordPeriodExponent n b * (1 + m) ^ (n + 2)) *
          Real.exp (C * wordPeriodExponent n b * (1 + m) ^ (n + 2)) :=
        mul_le_mul hleft hright (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he := hL m hm hmL
  simp only [one_mul] at he
  exact_mod_cast hprod.trans ((Real.exp_le_exp.mpr he).trans hA)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentInvariantFourier.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem constituentCharacterCore_invariant_pair_fourier {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (hχ : ∀ h, χ (copyScheduleOrigin n (e h).val) = χ (copyScheduleOrigin n h.val))
    (d d' : D) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let χR := scheduledRetainedCharacters ρ χ n
    let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY ρ n))
    let g := scheduledRetainedGraph ρ initialCompleteGraph pivot n
    let ν := scheduledRetainedUnary ρ χ κ pivot n (hist d)
    let ω := scheduledRetainedUnary ρ χ κ pivot n (hist d')
    constituentCharacterCore role size χ κ pivot n P hP
        childBound pivotBound ranges (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M (l, d) *
      conj (constituentCharacterCore role size χ κ pivot n P hP
        childBound pivotBound ranges (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M (l ∘ e, d')) =
    if Pairwise (fun i j =>
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) j)) then
      (groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
          childBound pivotBound ranges ψ X lo hi (hist d)
          (insertedConstituentValues role size n M (fun h => (l h : ℕ)) (fun y => (u y : ℕ))) *
        conj (groupedFullCoprimeFourierWeight role n
          (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
          childBound pivotBound ranges ψ X lo hi (hist d')
          (insertedConstituentValues role size n M (fun h => (l h : ℕ)) (fun y => (u y : ℕ))))) *
    finiteEdgeWeight (dirichletGraphEdge χR
      (graphDifference (retainedInternalGraph g) (transportGraph σ (retainedInternalGraph g))))
      (fun i x => externalPivotUnary χR g ν M i x *
        conj (externalPivotUnary χR g ω M (σ.symm i) x))
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)))
    else 0 := by
  have h := constituentCharacterCore_invariant_matching role size χ κ pivot n P hP
    childBound pivotBound ranges (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M l e hχ d d'
  dsimp only at h ⊢
  rw [constituentUnweighted_fourier_eq_grouped,
    constituentUnweighted_permuted_fourier_eq_grouped] at h
  split_ifs at h ⊢ with hp
  · exact h
  · simpa only [map_zero, zero_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentInvariantPairFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform
section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ)

noncomputable def constituentInvariantUnary (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
    (Q : (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) → Finset ℕ) (M : ℕ) (t t' : FrequencyTree ℤ n) : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → ℕ → ℂ :=
  let g := scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n
  let ν := scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t
  let ω := scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t'
  let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
  fun i p => constituentCounterpartMask Q e i p *
    (externalPivotUnary (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n) g ν M i p *
      conj (externalPivotUnary (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n) g ω M (σ.symm i) p))

omit [Fintype I] in
theorem constituentInvariantUnary_norm (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) (Q : (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) → Finset ℕ) (M : ℕ)
    (t t' : FrequencyTree ℤ n) (i : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) (p : ℕ) :
    ‖constituentInvariantUnary role size χ κ pivot n e Q M t t' i p‖ ≤ 1 := by
  have hh (s : FrequencyTree ℤ n) (i : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) :
      ‖externalPivotUnary (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n) (scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n)
        (scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n s) M i p‖ ≤ 1 :=
    externalPivotUnary_norm_le_one _ _ _ M
      (scheduledRetainedUnary_norm ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot hκ n s) i p
  unfold constituentInvariantUnary
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc
    _ ≤ 1 * (1 * 1) := mul_le_mul (constituentCounterpartMask_norm Q e i p)
      (mul_le_mul (hh t i) (hh t' _) (norm_nonneg _) (by norm_num))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = 1 := by norm_num

theorem constituentMaskedPair_invariant_fourier (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t t' : FrequencyTree ℤ n)
    (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
    (hχ : ∀ h, χ (copyScheduleOrigin n (e h).val) = χ (copyScheduleOrigin n h.val))
    (Q : (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) → Finset ℕ) (M : ℕ) (x : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → P) :
    let leaf := fun τ (v : ℤ) => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)
    let core := constituentCharacterCore role size χ κ pivot n P hP
      childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z) (fun y => x (.inr y)) M
    ((∏ h, if (x (.inl h) : ℕ) ∈ Q (e.symm h) then (1 : ℝ) else 0) : ℂ) *
      (core ((fun h => x (.inl h)), t) * conj (core ((fun h => x (.inl (e h))), t'))) =
    if ∀ c ∈ constituentPrimePairChecks ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)), c.Holds (fixedPivotPrimeValues M (fun i => (x i : ℕ))) then
      finiteEdgeWeight (dirichletGraphEdge (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n) (constituentMatchedGraph role size pivot n e))
        (constituentInvariantUnary role size χ κ pivot n e Q M t t') (fun i => (x i : ℕ)) *
      (groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
        childBound pivotBound ranges ψ X lo hi t (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
      conj (groupedFullCoprimeFourierWeight role n
        (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
        childBound pivotBound ranges ψ X lo hi t' (fixedPivotPrimeValues M (fun i => (x i : ℕ)))))
    else 0 := by
  dsimp only
  simp only [constituentPrimePairChecks_iff]
  have hx : Sum.elim (fun h => (x (.inl h) : ℕ)) (fun y => (x (.inr y) : ℕ)) =
      (fun i => (x i : ℕ)) := by funext i; cases i <;> rfl
  have hv : insertedConstituentValues role size n M (fun h => (x (.inl h) : ℕ))
      (fun y => (x (.inr y) : ℕ)) = fixedPivotPrimeValues M (fun i => (x i : ℕ)) := by
    funext i; rcases i with _ | (h | y) <;> rfl
  have hp := constituentCharacterCore_invariant_pair_fourier role size χ κ pivot n P hP
    childBound pivotBound ranges ψ X lo hi (fun z : FrequencyTree ℤ n => z)
    (fun y => x (.inr y)) M (fun h => x (.inl h)) e hχ t t'
  simp only [hx, hv] at hp
  trans (∏ h, if (x (.inl h) : ℕ) ∈ Q (e.symm h) then (1 : ℝ) else 0 : ℂ) *
    (if Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) then
      (groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
        childBound pivotBound ranges ψ X lo hi t (fixedPivotPrimeValues M (fun i => (x i : ℕ))) *
      conj (groupedFullCoprimeFourierWeight role n
        (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
        childBound pivotBound ranges ψ X lo hi t' (fixedPivotPrimeValues M (fun i => (x i : ℕ))))) *
      finiteEdgeWeight (dirichletGraphEdge (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n) (constituentMatchedGraph role size pivot n e))
        (fun i p => externalPivotUnary (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n)
          (scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n)
          (scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t) M i p *
          conj (externalPivotUnary (scheduledRetainedCharacters ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ n)
            (scheduledRetainedGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) initialCompleteGraph pivot n)
            (scheduledRetainedUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t') M
            ((Equiv.sumCongr e (Equiv.refl (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))).symm i) p)) (fun i => (x i : ℕ))
    else 0)
  · congr 1
  split_ifs
  · rw [← constituentCounterpartMask_prod Q e (fun i => (x i : ℕ))]
    unfold constituentMatchedGraph constituentInvariantUnary
    conv_rhs => rw [← finiteEdgeWeight_mul_unary]
    ring
  · simp only [mul_zero]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSignedPairRatio.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators ComplexConjugate Classical SchwartzMap FourierTransform

section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
variable (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
variable (hχ : ∀ h, χ (copyScheduleOrigin n (e h).val) = χ (copyScheduleOrigin n h.val))
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
variable (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
variable (hu : ∀ j ≤ n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)

include hreal hu hκ hχ in
set_option maxHeartbeats 2000000 in
theorem constituent_signed_pair_ratio_bound
    (a b : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) (hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : ((expandedRootTemplate role n (insertedConstituentWord role size n) childBound pivotBound)).WordsBounded B) (hwordsR : ((expandedRootTemplate role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) childBound pivotBound)).WordsBounded B)
    (hD : ((expandedRootRanges role n (insertedConstituentWord role size n) ranges)).WordsBounded B) (hD' : ((expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) ranges)).WordsBounded B)
    (hU : ((expandedRootRanges role n (insertedConstituentWord role size n) (totalAtomUnitRanges role))).WordsBounded B) (hU' : ((expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) (totalAtomUnitRanges role))).WordsBounded B)
    (hself : ((constituentMatchedGraph role size pivot n e)) a a = 0 ∧ ((constituentMatchedGraph role size pivot n e)) b b = 0) (hreverse : ((constituentMatchedGraph role size pivot n e)) b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, ((scheduledRetainedCharacters (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) χ n) a q) ^ ((constituentMatchedGraph role size pivot n e)) a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (word : List (((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)))) (hword : word.length + 1 ≤ B)
    (Z : ℝ) (hZ : 0 < Z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound (expandedRootTemplate role n (insertedConstituentWord role size n) childBound pivotBound) (expandedRootTemplate role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) childBound pivotBound) (((expandedRootRanges role n (insertedConstituentWord role size n) ranges)).prependRoot (originalProductRange (word.map some) n Z 0)) (expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) ranges) t t' ht ht' B (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi) (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    let leaf := fun τ (v : ℤ) => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)
    let core := fun x : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → P => constituentCharacterCore role size χ κ pivot n P hprime
      childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z) (fun y => x (.inr y)) M
    let G := fun x : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → P =>
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (((∏ h, if (x (.inl h) : ℕ) ∈ Q (.inl (e.symm h)) then (1 : ℝ) else 0) : ℂ) *
        (core x ((fun h => x (.inl h)), t) * conj (core x ((fun h => x (.inl (e h))), t'))))
    ‖∑ x, ((Z / ((word.map (fun i => (x i : ℕ))).prod : ℝ) : ℝ) : ℂ) *
      (if Z ≤ ((word.map (fun i => (x i : ℕ))).prod : ℝ) then G x else 0)‖ ≤
      δ + ((SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n)) *
        (((((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl ((insertedConstituentWord role size n) i)))).count + ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) i)))).count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) +
          (constituentPrimePairChecks ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) ++ atomPairChecks (insertedConstituentWord role size n) ++ atomPairChecks ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i)))).length) *
        (α + Real.log R / V * α) := by
  let : Nonempty ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) := ⟨a⟩
  have hh := grouped_fixed_pivot_original_ratio_bound role n (insertedConstituentWord role size n) ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i)))
    childBound pivotBound ranges ψ hreal X lo hi hlo hhi
    (fun j hj => hu j (Nat.le_of_lt hj)) a b hab t t' ht ht'
    (insertedSchedulePrimes_unfixed role size n) (insertedPermutedSchedulePrimes_unfixed role size n e)
    B hB hwords hwordsR hD hD' hU hU' (scheduledRetainedCharacters (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) χ n) (constituentMatchedGraph role size pivot n e)
    (constituentInvariantUnary role size χ κ pivot n e (fun h => Q (.inl h)) M t t')
    (constituentInvariantUnary_norm role size χ κ pivot n hκ e (fun h => Q (.inl h)) M t t')
    hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    α V R hα hV hR M hM hmax hlowerP hupperP
    (constituentPrimePairChecks ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) (constituentPrimePairChecks_hasVariable ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)))
    (atomPairChecks_bounded _ R)
    (insertedAtomPairChecks_hasVariable role size n (hu n le_rfl))
    (insertedPermutedAtomPairChecks_hasVariable role size n (hu n le_rfl) e)
    hfreq hfreq' word hword Z hZ δ hδ hnum
  dsimp only at hh ⊢
  convert hh using 1
  congr 1
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) ?_
  intro x _
  congr 2
  apply congrArg (fun z : ℂ => ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) * z)
  exact constituentMaskedPair_invariant_fourier role size χ κ pivot n P hprime
    childBound pivotBound ranges ψ X lo hi t t' e hχ (fun h => Q (.inl h)) M x

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPairComplexity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem WordTransferTemplate.wordsBounded_mono {V : Type*} {n B C : ℕ}
    (T : WordTransferTemplate V n) (hT : T.WordsBounded B) (hBC : B ≤ C) : T.WordsBounded C := by
  induction T with
  | leaf w => exact hT.trans hBC
  | node d L R ihL ihR => exact ⟨hT.1.trans hBC, ihL hT.2.1, ihR hT.2.2⟩

section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
variable (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))


theorem constituent_pair_word_bounds
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (S A : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S)
    (hA : ∀ j ≤ n, ∀ r ∈ ranges j, r.atoms.length ≤ A) :
    let B := 2 * 3 ^ n * Fintype.card I * S + A * S + 4
    (expandedRootTemplate role n (insertedConstituentWord role size n) childBound pivotBound).WordsBounded B ∧
    (expandedRootTemplate role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) childBound pivotBound).WordsBounded B ∧
    (expandedRootRanges role n (insertedConstituentWord role size n) ranges).WordsBounded B ∧
    (expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) ranges).WordsBounded B ∧
    (expandedRootRanges role n (insertedConstituentWord role size n) (totalAtomUnitRanges role)).WordsBounded B ∧
    (expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) (totalAtomUnitRanges role)).WordsBounded B := by
  dsimp only
  have hw := insertedConstituentWord_length_le role size n S hS hsize
  have hwR (i) : (((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) i).length ≤ S := by simpa only [List.length_map] using hw i
  have ht : 2 * 3 ^ n * Fintype.card I * S + 4 ≤
      2 * 3 ^ n * Fintype.card I * S + A * S + 4 := by omega
  have hr : A * S + 1 ≤ 2 * 3 ^ n * Fintype.card I * S + A * S + 4 := by omega
  have hd (words : CopyScheduleAtoms role n → List (Option ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))))
      (hwords : ∀ i, (words i).length ≤ S) :
      (expandedRootRanges role n words ranges).WordsBounded
        (2 * 3 ^ n * Fintype.card I * S + A * S + 4) := by
    apply WordRangeDecoration.wordsBounded_mono _ _ hr
    exact expandedScheduleRanges_words_bounded role _ ranges n A S hS hA [] _
      (fun i => by simpa only [List.length_map] using hwords i)
  exact ⟨WordTransferTemplate.wordsBounded_mono _ (expandedRootTemplate_size role n (insertedConstituentWord role size n) childBound pivotBound S hS hw) ht,
    WordTransferTemplate.wordsBounded_mono _ (expandedRootTemplate_size role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) childBound pivotBound S hS hwR) ht,
    hd (insertedConstituentWord role size n) hw, hd ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) hwR,
    WordRangeDecoration.wordsBounded_mono _ (totalAtomUnits_words_bounded role n (insertedConstituentWord role size n) S hS hw) ht,
    WordRangeDecoration.wordsBounded_mono _ (totalAtomUnits_words_bounded role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) S hS hwR) ht⟩

theorem constituent_pair_prime_count (S : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S) :
    (expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl ((insertedConstituentWord role size n) i))).count +
    (expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) i))).count ≤
      2 * ((3 ^ n * Fintype.card I * S) * (2 ^ n - 1)) := by
  have hw := insertedConstituentWord_length_le role size n S hS hsize
  have hwR (i) : (((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) i).length ≤ S := by simpa only [List.length_map] using hw i
  have hL := expandedRootPrimes_count role n S hS (insertedConstituentWord role size n) hw
  have hR := expandedRootPrimes_count role n S hS ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) hwR
  exact (Nat.add_le_add hL hR).trans_eq (by omega)

theorem constituent_pair_top_count (S : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S) :
    (constituentPrimePairChecks ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) ++ atomPairChecks (insertedConstituentWord role size n) ++ atomPairChecks ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i)))).length ≤
      (Fintype.card ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) ^ 2 + 2 * (3 ^ n * Fintype.card I * S) ^ 2 := by
  have hw := insertedConstituentWord_length_le role size n S hS hsize
  have hwR (i) : (((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) i).length ≤ S := by simpa only [List.length_map] using hw i
  have he := atomPairChecks_length (fun i : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) => [some i]) 1 (by intro i; rfl)
  simp only [Nat.mul_one] at he
  have hL := atomPairChecks_length (insertedConstituentWord role size n) S hw
  have hR := atomPairChecks_length ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) S hwR
  have hc := Nat.mul_le_mul_right S (copyScheduleAtoms_card_le role n)
  have hs := Nat.pow_le_pow_left hc 2
  simp only [List.length_append, constituentPrimePairChecks]
  omega

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentRangeCounts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem expandedRootRanges_count_le {I σ : Type*}
    (role : I → CopyScheduleRole) (n K : ℕ)
    (words : CopyScheduleAtoms role n → List σ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (hK : ∀ j ≤ n, (ranges j).length ≤ K) :
    (expandedRootRanges role n words ranges).count ≤ K * (2 ^ (n + 1) - 1) := by
  exact WordRangeDecoration.count_le _ K
    (expandedScheduleRanges_count_bounded role _ ranges n K hK [] _)

theorem expandedRootRanges_cutoff_count_le {I σ : Type*}
    (role : I → CopyScheduleRole) (n K : ℕ)
    (words : CopyScheduleAtoms role n → List σ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (hK : ∀ j ≤ n, (ranges j).length ≤ K)
    (r : WordRange (ExpandedScheduledVariable σ n)) :
    ((expandedRootRanges role n words ranges).prependRoot r).count ≤
      K * (2 ^ (n + 1) - 1) + 1 := by
  rw [WordRangeDecoration.prependRoot_count]
  exact Nat.add_le_add_right (expandedRootRanges_count_le role n K words ranges hK) 1


theorem expandedRootRanges_pair_linear_count {I σ : Type*}
    (role : I → CopyScheduleRole) (n K : ℕ)
    (words words' : CopyScheduleAtoms role n → List σ)
    (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (hK : ∀ j ≤ n, (ranges j).length ≤ K)
    (r : WordRange (ExpandedScheduledVariable σ n)) (m : ℝ) (hm : 0 ≤ m) :
    (((expandedRootRanges role n words ranges).prependRoot r).count : ℝ) ≤
      (K * (2 ^ (n + 1) - 1) + 1 : ℕ) * (1 + m) ∧
    ((expandedRootRanges role n words' ranges).count : ℝ) ≤
      (K * (2 ^ (n + 1) - 1) + 1 : ℕ) * (1 + m) := by
  have hL : (((expandedRootRanges role n words ranges).prependRoot r).count : ℝ) ≤
      (K * (2 ^ (n + 1) - 1) + 1 : ℕ) := by
    exact_mod_cast expandedRootRanges_cutoff_count_le role n K words ranges hK r
  have hR : ((expandedRootRanges role n words' ranges).count : ℝ) ≤
      (K * (2 ^ (n + 1) - 1) + 1 : ℕ) := by
    exact_mod_cast (expandedRootRanges_count_le role n K words' ranges hK).trans (Nat.le_add_right _ 1)
  have hb : ((K * (2 ^ (n + 1) - 1) + 1 : ℕ) : ℝ) ≤
      (K * (2 ^ (n + 1) - 1) + 1 : ℕ) * (1 + m) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  exact ⟨hL.trans hb, hR.trans hb⟩

theorem constituent_word_budget_linear {I : Type*} [Fintype I]
    (n A S : ℕ) (s m : ℝ) (hs : (S : ℝ) ≤ s * (1 + m)) (hm : 0 ≤ m) :
    ((2 * 3 ^ n * Fintype.card I * S + A * S + 4 : ℕ) : ℝ) ≤
      (((2 * 3 ^ n * Fintype.card I + A : ℕ) : ℝ) * s + 4) * (1 + m) := by
  have hmult := mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg (2 * 3 ^ n * Fintype.card I + A))
  push_cast at hmult ⊢
  nlinarith only [hm, hmult]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/MatchedCellSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem matched_prior_preserves_cell {H K : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K)
    (hdisjoint : ∀ i j, label i ≠ label j → Disjoint (Q i) (Q j))
    (e : Equiv.Perm H) (x : H → P)
    (hx : (∏ i, primeSubsetPrior P (Q i) (x i)) ≠ 0)
    (he : (∏ i, primeSubsetPrior P (Q i) (x (e i))) ≠ 0) :
    ∀ i, label (e i) = label i := by
  intro i
  by_contra hn
  have h₁ : (x (e i) : ℕ) ∈ Q (e i) := primeSubsetPrior_support P _ _
    ((Finset.prod_ne_zero_iff.mp hx) (e i) (Finset.mem_univ _))
  have h₂ : (x (e i) : ℕ) ∈ Q i := primeSubsetPrior_support P _ _
    ((Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ _))
  exact Finset.disjoint_left.mp (hdisjoint (e i) i hn) h₁ h₂

theorem matched_prior_zero_of_changes_cell {H K : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K)
    (hdisjoint : ∀ i j, label i ≠ label j → Disjoint (Q i) (Q j))
    (e : Equiv.Perm H) (hchange : ∃ i, label (e i) ≠ label i)
    (x : H → P) :
    (∏ i, primeSubsetPrior P (Q i) (x i)) *
      (∏ i, primeSubsetPrior P (Q i) (x (e i))) = 0 := by
  by_contra hn
  have h := mul_ne_zero_iff.mp hn
  obtain ⟨i, hi⟩ := hchange
  exact hi (matched_prior_preserves_cell P Q label hdisjoint e x h.1 h.2 i)

theorem matched_correlation_zero_of_changes_cell {H K : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K)
    (hdisjoint : ∀ i j, label i ≠ label j → Disjoint (Q i) (Q j))
    (e : Equiv.Perm H) (hchange : ∃ i, label (e i) ≠ label i)
    (F : (H → P) → ℂ) :
    (∑ x : H → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ i, primeSubsetPrior P (Q i) (x (e i)) : ℝ) : ℂ) * F x) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  rw [← Complex.ofReal_mul, matched_prior_zero_of_changes_cell P Q label hdisjoint e hchange x,
    Complex.ofReal_zero, zero_mul]

theorem matched_prior_preserves_prime_label {H K : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K) (cell : ℕ → K)
    (hsupport : ∀ i p, p ∈ Q i → cell p = label i)
    (e : Equiv.Perm H) (x : H → P)
    (hx : (∏ i, primeSubsetPrior P (Q i) (x i)) ≠ 0)
    (he : (∏ i, primeSubsetPrior P (Q i) (x (e i))) ≠ 0) :
    ∀ i, label (e i) = label i := by
  apply matched_prior_preserves_cell P Q label _ e x hx he
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  exact hij ((hsupport i p hi).symm.trans (hsupport j p hj))

theorem matched_correlation_zero_of_changes_prime_label {H K : Type*} [Fintype H]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K) (cell : ℕ → K)
    (hsupport : ∀ i p, p ∈ Q i → cell p = label i)
    (e : Equiv.Perm H) (hchange : ∃ i, label (e i) ≠ label i)
    (F : (H → P) → ℂ) :
    (∑ x : H → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ i, primeSubsetPrior P (Q i) (x (e i)) : ℝ) : ℂ) * F x) = 0 := by
  apply matched_correlation_zero_of_changes_cell P Q label _ e hchange F
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  exact hij ((hsupport i p hi).symm.trans (hsupport j p hj))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteMatchedWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem finite_prime_prior_product_lower {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (Q : H ⊕ Y → Finset ℕ) (lo : H → ℝ)
    (hcell : ∀ h p, p ∈ Q (.inl h) → lo h ≤ (p : ℝ))
    (hlo : ∀ h, 0 ≤ lo h) (x : H ⊕ Y → P)
    (hx : (∏ i, primeSubsetPrior P (Q i) (x i)) ≠ 0) :
    (∏ h, lo h) ≤ ∏ h, (x (.inl h) : ℝ) := by
  apply Finset.prod_le_prod₀ (fun h _ => hlo h)
  intro h _
  exact hcell h _ (primeSubsetPrior_support P _ _
    ((Finset.prod_ne_zero_iff.mp hx) (.inl h) (Finset.mem_univ _)))


theorem finite_matched_window_eq {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (Q : H ⊕ Y → Finset ℕ) (e : Equiv.Perm H)
    (F : (H ⊕ Y → P) → ℂ) (lo : H → ℝ) (hlo : ∀ h, 0 ≤ lo h)
    (hcell : ∀ h p, p ∈ Q (.inl h) → lo h ≤ (p : ℝ))
    (Z : ℝ) (hZ : 0 < Z) (hscale : Z ≤ ∏ h, lo h) :
    (∑ x : H ⊕ Y → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) * F x) =
    (((∏ h, (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ : ℝ) : ℂ) *
      ∑ x : H ⊕ Y → P, ((Z / (∏ h, (x (.inl h) : ℝ)) : ℝ) : ℂ) *
        (if Z ≤ ∏ h, (x (.inl h) : ℝ) then
          ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
          (((∏ h, if (x (.inl h) : ℕ) ∈ Q (.inl (e.symm h)) then (1 : ℝ) else 0) : ℂ) * F x)
        else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (∏ i, primeSubsetPrior P (Q i) (x i)) = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul]
    split_ifs <;> simp only [mul_zero]
  · have hs := hscale.trans (finite_prime_prior_product_lower P Q lo hcell hlo x hx)
    rw [ite_eq_left hs, finite_matched_harmonic_prior P (fun h => Q (.inl h)) e
      (fun h => x (.inl h))]
    have he (C D U : ℝ) : C * D⁻¹ * U = (C * Z⁻¹) * (Z / D) * U := by
      rw [div_eq_mul_inv]
      field_simp
    rw [he]
    push_cast
    simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
    ring

noncomputable def retainedHWord (H Y : Type*) [Fintype H] : List (H ⊕ Y) :=
  Finset.univ.toList.map Sum.inl

theorem retainedHWord_length (H Y : Type*) [Fintype H] :
    (retainedHWord H Y).length = Fintype.card H := by
  simp only [retainedHWord, List.length_map, Finset.length_toList, Finset.card_univ]

theorem retainedHWord_prod {H Y : Type*} [Fintype H] (x : H ⊕ Y → ℕ) :
    ((retainedHWord H Y).map x).prod = ∏ h, x (.inl h) := by
  simp only [retainedHWord, List.map_map, Finset.prod_map_toList, Function.comp_apply]

theorem finite_matched_window_bound {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (Q : H ⊕ Y → Finset ℕ) (e : Equiv.Perm H)
    (F : (H ⊕ Y → P) → ℂ) (lo : H → ℝ) (hlo : ∀ h, 0 ≤ lo h)
    (hcell : ∀ h p, p ∈ Q (.inl h) → lo h ≤ (p : ℝ))
    (Z : ℝ) (hZ : 0 < Z) (hscale : Z ≤ ∏ h, lo h) (δ : ℝ)
    (hbound : ‖∑ x : H ⊕ Y → P, ((Z / (∏ h, (x (.inl h) : ℝ)) : ℝ) : ℂ) *
        (if Z ≤ ∏ h, (x (.inl h) : ℝ) then
          ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
          (((∏ h, if (x (.inl h) : ℕ) ∈ Q (.inl (e.symm h)) then (1 : ℝ) else 0) : ℂ) * F x)
        else 0)‖ ≤ δ) :
    ‖∑ x : H ⊕ Y → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) * F x‖ ≤
        (∏ h, (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ * δ := by
  rw [finite_matched_window_eq P Q e F lo hlo hcell Z hZ hscale, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end Ostmann

end OAI

end
