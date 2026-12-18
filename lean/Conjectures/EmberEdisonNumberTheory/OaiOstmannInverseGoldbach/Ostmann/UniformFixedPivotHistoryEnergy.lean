import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Mathlib.Logic.Equiv.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSpectatorSplit
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchingEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem primePermutationCorrelation_split {H D : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (v : D → ℤ) (c : ((H → P) × D) → ℂ) :
    primePermutationCorrelation P v c =
      ∑ e : Equiv.Perm H, ∑ d : D, ∑ d' : D,
        if v d = v d' then ∑ l : H → P, c (l, d) * conj (c (l ∘ e.symm, d')) else 0 := by
  unfold primePermutationCorrelation
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d' _
  split_ifs <;> simp


theorem constituent_matching_energy_bound {I D R : Type*}
    [Fintype I] [Fintype D] [Fintype R]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' → frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (lo : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℝ)
    (hlo : ∀ h, 0 < lo h)
    (hcell : ∀ h p, p ∈ Q (copyScheduleOrigin n h.val) → lo h ≤ (p : ℝ)) :
    ‖∑ d : D, ∑ d' : D, if root d = root d' then
      ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l, d) *
        conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) else 0‖ ≤
      ((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * (∏ h, lo h)⁻¹) *
      ∑ d : D, ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
        ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
          (scheduledInsertedAtoms role n M
            (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
            (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ ^ 2 := by
  let H := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n
  let μ := fun l : H → P => ∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)
  let A₀ := (∏ h : H, (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * (∏ h, lo h)⁻¹
  have hA₀ : 0 ≤ A₀ := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun _ _ => by positivity)
    · exact inv_nonneg.mpr (Finset.prod_nonneg (fun h _ => (hlo h).le))
  let E : Equiv.Perm (H → P) :=
    { toFun := fun l => l ∘ e.symm
      invFun := fun l => l ∘ e
      left_inv := by intro l; funext h; simp
      right_inv := by intro l; funext h; simp }
  let F := fun d l => constituentCharacterCore role size χ κ pivot n P hP
    childBound pivotBound ranges leaf hist u M (l, d)
  have he := permuted_history_energy_le E μ root F A₀ hA₀
    (fun _ => Finset.prod_nonneg (fun _ _ => primeSubsetPrior_nonneg _ _ _))
    (fun l => harmonicTuple_point_le P (fun h => Q (copyScheduleOrigin n h.val)) lo hlo hcell l)
    (fun l d d' hd hd' hr => hhist (validTransferHistory_unique
      (scheduleAtomSystem role childBound pivotBound) n _ _ _
      (constituentCharacterCore_nonzero_valid role size χ κ pivot n P hP childBound pivotBound
        ranges leaf hist u M l d hd)
      (constituentCharacterCore_nonzero_valid role size χ κ pivot n P hP childBound pivotBound
        ranges leaf hist u M l d' hd') (hroot d d' hr)))
  have hpair (l : H → P) (d d' : D) :
      constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) =
      ((μ l * μ (E l) : ℝ) : ℂ) * (F d l * conj (F d' (E l))) := by
    rw [constituentCharacterCoefficient_factor, constituentCharacterCoefficient_factor]
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    dsimp only [μ, E, Equiv.coe_fn_mk, F]
    ring
  simp_rw [hpair]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hA₀
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (constituentCharacterCore_norm_le_full role size χ κ pivot n P hP childBound pivotBound
      ranges leaf hist u M hκ l d) 2) (Finset.prod_nonneg (fun _ _ => primeSubsetPrior_nonneg _ _ _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeMatchingSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def cellPreservingMatchings {H K : Type*} [Fintype H]
    (label : H → K) : Finset (Equiv.Perm H) :=
  Finset.univ.filter (fun e => ∀ h, label (e h) = label h)

@[simp] theorem mem_cellPreservingMatchings {H K : Type*} [Fintype H]
    (label : H → K) (e : Equiv.Perm H) :
    e ∈ cellPreservingMatchings label ↔ ∀ h, label (e h) = label h := by
  simp [cellPreservingMatchings]

noncomputable def primeMatchingContribution {H D : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (v : D → ℤ) (c : ((H → P) × D) → ℂ)
    (e : Equiv.Perm H) : ℂ :=
  ∑ d : D, ∑ d' : D, if v d = v d' then
    ∑ l : H → P, c (l, d) * conj (c (l ∘ e.symm, d')) else 0

theorem primePermutationCorrelation_fintype {H D : Type*} [Finite H] [Finite D]
    (fH : Fintype H) (fD : Fintype D)
    (P : Finset ℕ) (v : D → ℤ) (c : ((H → P) × D) → ℂ) :
    @primePermutationCorrelation H D fH fD P v c =
      @primePermutationCorrelation H D (Fintype.ofFinite H) (Fintype.ofFinite D) P v c := by
  cases Subsingleton.elim fH (Fintype.ofFinite H)
  cases Subsingleton.elim fD (Fintype.ofFinite D)
  rfl

theorem primeMatchingContribution_fintype {H D : Type*} [Finite H] [Finite D]
    (fH : Fintype H) (fD : Fintype D)
    (P : Finset ℕ) (v : D → ℤ) (c : ((H → P) × D) → ℂ) (e : Equiv.Perm H) :
    @primeMatchingContribution H D fH fD P v c e =
      @primeMatchingContribution H D (Fintype.ofFinite H) (Fintype.ofFinite D) P v c e := by
  cases Subsingleton.elim fH (Fintype.ofFinite H)
  cases Subsingleton.elim fD (Fintype.ofFinite D)
  rfl

theorem cellPreservingMatchings_fintype {H K : Type*} [Finite H]
    (fH : Fintype H) (label : H → K) :
    @cellPreservingMatchings H K fH label =
      @cellPreservingMatchings H K (Fintype.ofFinite H) label := by
  cases Subsingleton.elim fH (Fintype.ofFinite H)
  rfl

theorem primeMatchingContribution_zero_of_changes_cell
    {H D K : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K)
    (hdisjoint : ∀ i j, label i ≠ label j → Disjoint (Q i) (Q j))
    (v : D → ℤ) (c F : ((H → P) × D) → ℂ)
    (hc : ∀ l d, c (l, d) = ((∏ h, primeSubsetPrior P (Q h) (l h) : ℝ) : ℂ) * F (l, d))
    (e : Equiv.Perm H) (he : e ∉ cellPreservingMatchings label) :
    primeMatchingContribution P v c e = 0 := by
  have hn : ∃ i, label (e i) ≠ label i := by
    simpa only [mem_cellPreservingMatchings, not_forall] using he
  obtain ⟨i, hi⟩ := hn
  have hsymm : ∃ j, label (e.symm j) ≠ label j :=
    ⟨e i, by simpa only [e.symm_apply_apply] using hi.symm⟩
  unfold primeMatchingContribution
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro d' _
  split_ifs
  · convert matched_correlation_zero_of_changes_cell P Q label hdisjoint e.symm hsymm
      (fun l => F (l, d) * conj (F (l ∘ e.symm, d'))) using 1
    apply Finset.sum_congr rfl
    intro l _
    rw [hc, hc]
    simp only [map_mul, Complex.conj_ofReal, Function.comp_apply]
    ring
  · rfl

theorem primePermutationCorrelation_cell_support
    {H D K : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K)
    (hdisjoint : ∀ i j, label i ≠ label j → Disjoint (Q i) (Q j))
    (v : D → ℤ) (c F : ((H → P) × D) → ℂ)
    (hc : ∀ l d, c (l, d) = ((∏ h, primeSubsetPrior P (Q h) (l h) : ℝ) : ℂ) * F (l, d)) :
    primePermutationCorrelation P v c =
      ∑ e ∈ cellPreservingMatchings label, primeMatchingContribution P v c e := by
  rw [primePermutationCorrelation_split]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun e _ he =>
    primeMatchingContribution_zero_of_changes_cell P Q label hdisjoint v c F hc e he)).symm

theorem primePermutationCorrelation_cell_split
    {H D K : Type*} [Fintype H] [Fintype D]
    (P : Finset ℕ) (Q : H → Finset ℕ) (label : H → K)
    (hdisjoint : ∀ i j, label i ≠ label j → Disjoint (Q i) (Q j))
    (v : D → ℤ) (c F : ((H → P) × D) → ℂ)
    (hc : ∀ l d, c (l, d) = ((∏ h, primeSubsetPrior P (Q h) (l h) : ℝ) : ℂ) * F (l, d))
    (S : Finset (Equiv.Perm H)) (hS : S ⊆ cellPreservingMatchings label) :
    primePermutationCorrelation P v c =
      (∑ e ∈ S, primeMatchingContribution P v c e) +
      ∑ e ∈ cellPreservingMatchings label \ S, primeMatchingContribution P v c e := by
  rw [primePermutationCorrelation_cell_support P Q label hdisjoint v c F hc]
  exact (Finset.sum_sdiff hS).symm.trans (add_comm _ _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentDiagonalSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem scheduledBadMatchingSet_subset {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) :
    scheduledBadMatchingSet role n m word ⊆ cellPreservingMatchings (scheduledBulkLabel role n) := by
  intro e he
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
  exact (mem_cellPreservingMatchings _ _).mpr f.val.property

noncomputable def scheduledGoodMatchingSet {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) : Finset (Equiv.Perm (CopyScheduleH role n)) :=
  cellPreservingMatchings (scheduledBulkLabel role n) \ scheduledBadMatchingSet role n m word

section
variable {I D K : Type*} [Fintype I] [Fintype D]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)

noncomputable def constituentMatchingFamily
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (M : ℕ) : ℂ :=
  ∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
    ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
    ∑ e ∈ S, primeMatchingContribution P (fun d => frequencyRoot n (hist d))
      (constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M) e

theorem constituentCharacterCorrelation_cell_split
    (label : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → K)
    (hdisjoint : ∀ i j, label i ≠ label j →
      Disjoint (Q (copyScheduleOrigin n i.val)) (Q (copyScheduleOrigin n j.val)))
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (hS : S ⊆ cellPreservingMatchings label) :
    let c := constituentCharacterCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist u M
    primePermutationCorrelation P (fun d => frequencyRoot n (hist d)) c =
      (∑ e ∈ S, primeMatchingContribution P (fun d => frequencyRoot n (hist d)) c e) +
      ∑ e ∈ cellPreservingMatchings label \ S,
        primeMatchingContribution P (fun d => frequencyRoot n (hist d)) c e := by
  intro c
  generalize hcf : c = c'
  let H := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n
  let : Fintype H := Fintype.ofFinite H
  let : Fintype D := Fintype.ofFinite D
  let F : ((H → P) × D) → ℂ :=
    constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M
  have hc (l : H → P) (d : D) : c' (l, d) =
      ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h) : ℝ) : ℂ) * F (l, d) := by
    rw [← hcf]
    simpa only [finite_univ_canonical] using
      (constituentCharacterCoefficient_factor role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l, d))
  have hS' : S ⊆ cellPreservingMatchings label := by
    simpa only [cellPreservingMatchings_fintype] using hS
  have hs := primePermutationCorrelation_cell_split P
    (fun h : H => Q (copyScheduleOrigin n h.val)) label hdisjoint
    (fun d => frequencyRoot n (hist d)) c' F hc S hS'
  simpa only [primePermutationCorrelation_fintype, primeMatchingContribution_fintype,
    cellPreservingMatchings_fintype, finset_sdiff_canonical] using hs

theorem constituentPivotDiagonal_cell_split
    (label : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → K)
    (hdisjoint : ∀ i j, label i ≠ label j →
      Disjoint (Q (copyScheduleOrigin n i.val)) (Q (copyScheduleOrigin n j.val)))
    (center : ∀ p : ℕ, ZMod p)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d p, p ∈ P → (frequencyRoot n (hist d)).natAbs < p)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (hS : S ⊆ cellPreservingMatchings label) :
    let c := constituentCharacterCoefficient role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist u M
    constituentPivotDiagonal role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist center u M =
      (∑ e ∈ S, primeMatchingContribution P (fun d => frequencyRoot n (hist d)) c e) +
      ∑ e ∈ cellPreservingMatchings label \ S,
        primeMatchingContribution P (fun d => frequencyRoot n (hist d)) c e := by
  exact (constituentPivotDiagonal_characters role size χ κ pivot n P hP Q
    childBound pivotBound ranges leaf hist center u M hzero hsmall).trans
    (constituentCharacterCorrelation_cell_split role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist label hdisjoint u M S hS)

theorem constituentPivotDiagonal_average_split
    (label : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → K)
    (hdisjoint : ∀ i j, label i ≠ label j →
      Disjoint (Q (copyScheduleOrigin n i.val)) (Q (copyScheduleOrigin n j.val)))
    (center : ∀ p : ℕ, ZMod p) (M : ℕ)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d p, p ∈ P → (frequencyRoot n (hist d)).natAbs < p)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (hS : S ⊆ cellPreservingMatchings label) :
    (∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
      ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
      constituentPivotDiagonal role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist center u M) =
    constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist S M +
    constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist
      (cellPreservingMatchings label \ S) M := by
  simp_rw [constituentPivotDiagonal_cell_split role size χ κ pivot n P hP Q childBound pivotBound
    ranges leaf hist label hdisjoint center _ M hzero hsmall S hS, mul_add]
  exact Finset.sum_add_distrib

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchingExpansion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem sum_split_prime_prior {H Y : Type*} [Fintype H] [Fintype Y]
    (P : Finset ℕ) (Q : H ⊕ Y → Finset ℕ) (F : (H ⊕ Y → P) → ℂ) :
    (∑ x : H ⊕ Y → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) * F x) =
      ∑ u : Y → P, ((∏ y, primeSubsetPrior P (Q (.inr y)) (u y) : ℝ) : ℂ) *
        ∑ l : H → P, ((∏ h, primeSubsetPrior P (Q (.inl h)) (l h) : ℝ) : ℂ) *
          F (Sum.elim l u) := by
  rw [← (Equiv.sumArrowEquivProdArrow H Y P).symm.sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, Complex.ofReal_mul]
  change _ * F (Sum.elim l u) = _
  ring

section
variable {I D : Type*} [Fintype I] [Fintype D]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)


noncomputable def constituentOriginalMatchedPair
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (d d' : D) (M : ℕ) : ℂ :=
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let Qr : CopyScheduleH ρ n ⊕ CopyScheduleY ρ n → Finset ℕ := Sum.elim
    (fun h => Q (copyScheduleOrigin n h.val)) (fun y => Q (copyScheduleOrigin n y.val))
  let core := fun x : CopyScheduleH ρ n ⊕ CopyScheduleY ρ n → P =>
    constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist
      (fun y => x (.inr y)) M
  ∑ x, ((∏ i, primeSubsetPrior P (Qr i) (x i) : ℝ) : ℂ) *
    ((∏ h, primeSubsetPrior P (Qr (.inl h)) (x (.inl (e.symm h))) : ℝ) : ℂ) *
    (core x ((fun h => x (.inl h)), d) * conj (core x ((fun h => x (.inl (e.symm h))), d')))

omit [Fintype D] in
theorem constituentOriginalMatchedPair_eq
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (d d' : D) (M : ℕ) :
    constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist e d d' M =
      ∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
        ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
        ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
          constituentCharacterCoefficient role size χ κ pivot n P hP Q childBound pivotBound ranges
            leaf hist u M (l, d) *
          conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q childBound pivotBound ranges
            leaf hist u M (l ∘ e.symm, d')) := by
  unfold constituentOriginalMatchedPair
  simp_rw [mul_assoc]
  have hsplit := sum_split_prime_prior (H := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)
    (Y := CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n) P
    (Sum.elim (fun h => Q (copyScheduleOrigin n h.val)) (fun y => Q (copyScheduleOrigin n y.val)))
    (fun x => ((∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val))
      (x (.inl (e.symm h))) : ℝ) : ℂ) *
      (constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist
        (fun y => x (.inr y)) M ((fun h => x (.inl h)), d) *
      conj (constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist
        (fun y => x (.inr y)) M ((fun h => x (.inl (e.symm h))), d'))))
  simp only [finite_univ_canonical, Sum.elim_inl, Sum.elim_inr] at hsplit ⊢
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [constituentCharacterCoefficient_factor, constituentCharacterCoefficient_factor]
  simp only [Function.comp_apply, map_mul, Complex.conj_ofReal, finite_univ_canonical]
  dsimp only [Function.comp_def]
  ring

theorem constituentMatchingFamily_expand
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))) (M : ℕ) :
    constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist S M =
      ∑ e ∈ S, ∑ d : D, ∑ d' : D, if frequencyRoot n (hist d) = frequencyRoot n (hist d') then
        constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist e d d' M
        else 0 := by
  simp_rw [constituentOriginalMatchedPair_eq]
  unfold constituentMatchingFamily primeMatchingContribution
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d' _
  by_cases h : frequencyRoot n (hist d) = frequencyRoot n (hist d')
  · simp only [h, ite_true, Finset.mul_sum, finite_univ_canonical]
  · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchingPairSum.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

section
variable {I D : Type*} [Fintype I] [Fintype D]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)

theorem constituentMatchingFamily_pair_sum_bound
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (M : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hpair : ∀ e ∈ S, ∀ d d', frequencyRoot n (hist d) = frequencyRoot n (hist d') →
      ‖constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges
        leaf hist e d d' M‖ ≤ E) :
    ‖constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist S M‖ ≤
      (S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 * E := by
  rw [constituentMatchingFamily_expand]
  calc
    _ ≤ ∑ e ∈ S, ‖∑ d : D, ∑ d' : D, if frequencyRoot n (hist d) = frequencyRoot n (hist d') then
        constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges
          leaf hist e d d' M else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ S, (Fintype.card D : ℝ) ^ 2 * E := by
      apply Finset.sum_le_sum
      intro e he
      calc
        _ ≤ ∑ d : D, ∑ d' : D, ‖if frequencyRoot n (hist d) = frequencyRoot n (hist d') then
            constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges
              leaf hist e d d' M else 0‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => norm_sum_le _ _)
        _ ≤ ∑ _d : D, ∑ _d' : D, E := by
          apply Finset.sum_le_sum
          intro d _
          apply Finset.sum_le_sum
          intro d' _
          split_ifs with hr
          · exact hpair e he d d' hr
          · simpa only [norm_zero] using hE
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem constituentMatchingFamily_interval_pair_bound
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (a b : ℕ) (ha : 0 < a) (gap E : ℝ) (hE : 0 ≤ E)
    (loH : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℝ)
    (hloH : ∀ h, 0 < loH h) (hgap : Real.exp gap * (b : ℝ) ≤ ∏ h, loH h)
    (hpair : ∀ M ∈ Finset.Icc a b, ∀ e ∈ S, ∀ d d',
      frequencyRoot n (hist d) = frequencyRoot n (hist d') →
      ‖constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges
        leaf hist e d d' M‖ ≤
        (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * (∏ h, loH h)⁻¹ * E) :
    (∑ M ∈ Finset.Icc a b,
      (constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist S M).re) ≤
      Real.exp (-gap) * ((S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 *
        (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹)) * E := by
  let Z : ℝ := ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
    (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun _ _ => by positivity
  have hlo : 0 ≤ (∏ h, loH h)⁻¹ := inv_nonneg.mpr
    (Finset.prod_nonneg fun h _ => (hloH h).le)
  apply finite_pivot_sum_bound a b ha _ ((S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 * Z)
    E gap (by positivity) hE _ loH hloH hgap
  intro M hM
  calc
    _ ≤ (S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 * (Z * (∏ h, loH h)⁻¹ * E) :=
      constituentMatchingFamily_pair_sum_bound role size χ κ pivot n P hP Q childBound pivotBound
        ranges leaf hist S M _ (mul_nonneg (mul_nonneg hZ hlo) hE) (hpair M hM)
    _ = _ := by ring

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSupportedPairSum.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

section
variable {I D : Type*} [Fintype I] [Fintype D]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)

theorem constituentMatchingFamily_interval_pair_product
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (a b : ℕ) (ha : 0 < a) (gap E : ℝ) (hE : 0 ≤ E)
    (productLower : ℝ) (hpositive : 0 < productLower)
    (hgap : Real.exp gap * (b : ℝ) ≤ productLower)
    (hpair : ∀ M ∈ Finset.Icc a b, ∀ e ∈ S, ∀ d d',
      frequencyRoot n (hist d) = frequencyRoot n (hist d') →
      ‖constituentOriginalMatchedPair role size χ κ pivot n P hP Q childBound pivotBound ranges
        leaf hist e d d' M‖ ≤
        (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * productLower⁻¹ * E) :
    (∑ M ∈ Finset.Icc a b,
      (constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist S M).re) ≤
      Real.exp (-gap) * ((S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 *
        (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹)) * E := by
  let Z : ℝ := ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
    (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun _ _ => by positivity
  have hlo : 0 ≤ productLower⁻¹ := inv_nonneg.mpr hpositive.le
  apply finite_pivot_sum_bound a b ha _ ((S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 * Z)
    E gap (by positivity) hE Unit (fun _ => productLower) (fun _ => hpositive) (by simpa using hgap)
  intro M hM
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one]
  calc
    _ ≤ (S.card : ℝ) * (Fintype.card D : ℝ) ^ 2 * (Z * productLower⁻¹ * E) :=
      constituentMatchingFamily_pair_sum_bound role size χ κ pivot n P hP Q childBound pivotBound
        ranges leaf hist S M _ (mul_nonneg (mul_nonneg hZ hlo) hE) (hpair M hM)
    _ = _ := by ring

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialSpectatorWitness.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem exists_supported_complex_mean_witness {I : Type*} [Fintype I]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hmass : ∑ i, μ i = 1)
    (F : I → ℂ) (β : ℝ) (hmean : β ≤ ‖∑ i, (μ i : ℂ) * F i‖) :
    ∃ i, 0 < μ i ∧ β ≤ ‖F i‖ := by
  by_contra hn
  push Not at hn
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hμ j)).mp
    (show 0 < ∑ i, μ i by rw [hmass]; norm_num)
  have hbound (j : I) : μ j * ‖F j‖ ≤ μ j * β := by
    by_cases hj : 0 < μ j
    · exact mul_le_mul_of_nonneg_left (hn j hj).le (hμ j)
    · have hz : μ j = 0 := le_antisymm (le_of_not_gt hj) (hμ j)
      simp only [hz, zero_mul, le_refl]
  have hstrict : ∑ j, μ j * ‖F j‖ < ∑ j, μ j * β :=
    Finset.sum_lt_sum (fun j _ => hbound j)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hn i hi) hi⟩
  have hnrm : ‖∑ i, (μ i : ℂ) * F i‖ ≤ ∑ i, μ i * ‖F i‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ j)]
  rw [← Finset.sum_mul, hmass, one_mul] at hstrict
  exact (not_lt_of_ge (hmean.trans hnrm)) hstrict

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialFrozenAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def initialFrozenAmplitude (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (μg : P → ℝ) (μb : Fin b → P → ℝ) (μc : Fin r → P → ℝ)
    (F : Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → (p : P) → ZMod (p : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ)
    (w : (Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P) → ℂ)
    (sl sr : Fin d → P) : ℂ :=
  let νr := Sum.elim (fun _ : Unit => μg) (Sum.elim μb μc)
  ∑ yl : Unit ⊕ (Fin b ⊕ Fin r) → P, ((∏ i, νr i (yl i) : ℝ) : ℂ) *
    ∑ yr : Unit ⊕ (Fin b ⊕ Fin r) → P, ((∏ i, νr i (yr i) : ℝ) : ℂ) *
      let x := Fin.append (initialHalfAssemble b d r sl yl) (initialHalfAssemble b d r sr yr)
      w x * if Function.Injective x then primeTupleFourierCoefficient P F ψ X V x else 0

theorem regularInitialAmplitude_freeze (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (μg : P → ℝ) (μb : Fin b → P → ℝ)
    (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (F : Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → (p : P) → ZMod (p : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ)
    (w : (Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P) → ℂ) :
    let ν := Fin.cons μg (Fin.append μb (Fin.append μd μc))
    regularInitialAmplitude P (Fin.append ν ν) F ψ X V w =
      ∑ sl : Fin d → P, (productPrior μd sl : ℂ) *
        ∑ sr : Fin d → P, (productPrior μd sr : ℂ) *
          initialFrozenAmplitude P b d r μg μb μc F ψ X V w sl sr := by
  intro ν
  have hh := initial_doubled_prior_split b d r μg μb μd μc
    (fun x => w x * if Function.Injective x then primeTupleFourierCoefficient P F ψ X V x else 0)
  simpa only [regularInitialAmplitude, initialFrozenAmplitude, mul_assoc] using hh

theorem exists_initial_frozen_amplitude (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (μg : P → ℝ) (μb : Fin b → P → ℝ)
    (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (hμd : ∀ i p, 0 ≤ μd i p) (hμdmass : ∀ i, ∑ p, μd i p = 1)
    (F : Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → (p : P) → ZMod (p : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ)
    (w : (Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P) → ℂ) (β : ℝ)
    (hβ : let ν := Fin.cons μg (Fin.append μb (Fin.append μd μc))
      β ≤ ‖regularInitialAmplitude P (Fin.append ν ν) F ψ X V w‖) :
    ∃ sl sr : Fin d → P,
      (∀ i, μd i (sl i) ≠ 0) ∧ (∀ i, μd i (sr i) ≠ 0) ∧
      β ≤ ‖initialFrozenAmplitude P b d r μg μb μc F ψ X V w sl sr‖ := by
  dsimp only at hβ
  rw [regularInitialAmplitude_freeze] at hβ
  have hμ := productPrior_nonneg μd hμd
  have hm := productPrior_mass μd hμdmass
  obtain ⟨sl, hsl, hl⟩ := exists_supported_complex_mean_witness (productPrior μd) hμ hm _ β hβ
  obtain ⟨sr, hsr, hr⟩ := exists_supported_complex_mean_witness (productPrior μd) hμ hm _ β hl
  refine ⟨sl, sr, ?_, ?_, hr⟩
  · intro i
    exact (Finset.prod_ne_zero_iff.mp hsl.ne') i (Finset.mem_univ _)
  · intro i
    exact (Finset.prod_ne_zero_iff.mp hsr.ne') i (Finset.mem_univ _)

theorem initialFrozenAmplitude_support (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (μg : P → ℝ) (μb : Fin b → P → ℝ) (μc : Fin r → P → ℝ)
    (F : Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → (p : P) → ZMod (p : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ)
    (w : (Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P) → ℂ)
    (sl sr : Fin d → P)
    (hne : initialFrozenAmplitude P b d r μg μb μc F ψ X V w sl sr ≠ 0) :
    Function.Injective (Fin.append sl sr) := by
  unfold initialFrozenAmplitude at hne
  obtain ⟨yl, _, hyl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hyrsum := right_ne_zero_of_mul hyl
  obtain ⟨yr, _, hyr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyrsum
  have hkernel := right_ne_zero_of_mul hyr
  have hfull : Function.Injective (Fin.append (initialHalfAssemble b d r sl yl)
      (initialHalfAssemble b d r sr yr)) := by
    by_contra hn
    simp only [hn, ite_false, mul_zero] at hkernel
    exact hkernel rfl
  exact initial_doubled_spectators_injective b d r sl sr yl yr hfull

theorem exists_distinct_initial_spectators (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (μg : P → ℝ) (μb : Fin b → P → ℝ)
    (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (hμd : ∀ i p, 0 ≤ μd i p) (hμdmass : ∀ i, ∑ p, μd i p = 1)
    (F : Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → (p : P) → ZMod (p : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ)
    (w : (Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P) → ℂ)
    (β : ℝ) (hβpos : 0 < β)
    (hβ : let ν := Fin.cons μg (Fin.append μb (Fin.append μd μc))
      β ≤ ‖regularInitialAmplitude P (Fin.append ν ν) F ψ X V w‖) :
    ∃ sl sr : Fin d → P, Function.Injective (Fin.append sl sr) ∧
      (∀ i, μd i (sl i) ≠ 0) ∧ (∀ i, μd i (sr i) ≠ 0) ∧
      β ≤ ‖initialFrozenAmplitude P b d r μg μb μc F ψ X V w sl sr‖ := by
  obtain ⟨sl, sr, hsl, hsr, hlower⟩ := exists_initial_frozen_amplitude P b d r
    μg μb μd μc hμd hμdmass F ψ X V w β hβ
  have hne : initialFrozenAmplitude P b d r μg μb μc F ψ X V w sl sr ≠ 0 :=
    norm_pos_iff.mp (hβpos.trans_le hlower)
  exact ⟨sl, sr, initialFrozenAmplitude_support P b d r μg μb μc F ψ X V w sl sr hne,
    hsl, hsr, hlower⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingSlots.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

abbrev InitialRetainedSlot (b r : ℕ) := Unit ⊕ (Fin b ⊕ Fin r)

def initialRetainedIndexEquiv (b r : ℕ) :
    InitialRetainedSlot b r ⊕ InitialRetainedSlot b r ≃
      Bool ⊕ MovingRegularSlot 0 (r + r) (b + b) where
  toFun
    | .inl (.inl _) => .inl true
    | .inr (.inl _) => .inl false
    | .inl (.inr (.inl i)) => .inr ((), .inr (i.castAdd b))
    | .inr (.inr (.inl i)) => .inr ((), .inr (Fin.natAdd b i))
    | .inl (.inr (.inr i)) => .inr ((), .inl (i.castAdd r))
    | .inr (.inr (.inr i)) => .inr ((), .inl (Fin.natAdd r i))
  invFun
    | .inl true => .inl (.inl ())
    | .inl false => .inr (.inl ())
    | .inr (_, .inl i) => Fin.addCases (fun j => .inl (.inr (.inr j)))
        (fun j => .inr (.inr (.inr j))) i
    | .inr (_, .inr i) => Fin.addCases (fun j => .inl (.inr (.inl j)))
        (fun j => .inr (.inr (.inl j))) i
  left_inv := by
    rintro ((u | (i | i)) | (u | (i | i))) <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv := by
    rintro (a | ⟨u, i | i⟩)
    · cases a <;> rfl
    · cases u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.addCases_left, Fin.addCases_right]
    · cases u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.addCases_left, Fin.addCases_right]

def initialCompleteIndexEquiv (b d r : ℕ) :
    Fin (d + d) ⊕ (Bool ⊕ MovingRegularSlot 0 (r + r) (b + b)) ≃
      Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) :=
  (Equiv.sumCongr finSumFinEquiv.symm (initialRetainedIndexEquiv b r).symm).trans
    ((Equiv.sumSumSumComm (Fin d) (Fin d) (InitialRetainedSlot b r)
      (InitialRetainedSlot b r)).trans
      ((Equiv.sumCongr (initialSpectatorSlotEquiv b d r)
        (initialSpectatorSlotEquiv b d r)).trans finSumFinEquiv))

noncomputable def initialMovingTuple {P : Type*} (b d r : ℕ)
    (sl sr : Fin d → P) (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P :=
  Sum.elim (Fin.append sl sr) (Sum.elim (fun a : Bool => if a then XL else XR) y) ∘
    (initialCompleteIndexEquiv b d r).symm

theorem initialCompleteIndexEquiv_assemble {P : Type*} (b d r : ℕ)
    (sl sr : Fin d → P) (yl yr : InitialRetainedSlot b r → P) :
    Fin.append (initialHalfAssemble b d r sl yl) (initialHalfAssemble b d r sr yr) ∘
      initialCompleteIndexEquiv b d r =
    Sum.elim (Fin.append sl sr)
      (Sum.elim yl yr ∘ (initialRetainedIndexEquiv b r).symm) := by
  funext i
  rcases i with i | i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [initialCompleteIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.sumSumSumComm_apply, Equiv.sumAssoc, Equiv.sumComm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, id_eq,
        finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, initialHalfAssemble, Function.comp_apply,
        Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl]
  · obtain ⟨j, rfl⟩ := (initialRetainedIndexEquiv b r).surjective i
    rcases j with j | j <;>
      simp only [initialCompleteIndexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.sumSumSumComm_apply, Equiv.sumAssoc, Equiv.sumComm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, id_eq,
        finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, initialHalfAssemble, Function.comp_apply,
        Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Sum.swap_inr]

theorem initial_reassembled_moving_tuple {P : Type*} (b d r : ℕ)
    (sl sr : Fin d → P) (z : Bool ⊕ MovingRegularSlot 0 (r + r) (b + b) → P) :
    Fin.append
      (initialHalfAssemble b d r sl (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inl))
      (initialHalfAssemble b d r sr (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inr)) =
    Sum.elim (Fin.append sl sr) z ∘ (initialCompleteIndexEquiv b d r).symm := by
  have h := initialCompleteIndexEquiv_assemble b d r sl sr
    (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inl)
    (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inr)
  have he : Sum.elim (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inl)
      (z ∘ initialRetainedIndexEquiv b r ∘ Sum.inr) = z ∘ initialRetainedIndexEquiv b r := by
    funext i
    cases i <;> rfl
  rw [he] at h
  have hz : (z ∘ initialRetainedIndexEquiv b r) ∘ (initialRetainedIndexEquiv b r).symm = z := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hz] at h
  funext i
  have hh := congrFun h ((initialCompleteIndexEquiv b d r).symm i)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hh

theorem initialMovingTuple_reindex {P : Type*} (b d r : ℕ)
    (sl sr : Fin d → P) (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    initialMovingTuple b d r sl sr XL XR y ∘ initialCompleteIndexEquiv b d r =
      Sum.elim (Fin.append sl sr) (Sum.elim (fun a : Bool => if a then XL else XR) y) := by
  funext i
  simp only [initialMovingTuple, Function.comp_apply, Equiv.symm_apply_apply]

theorem initialMovingTuple_product {P : Type*} (value : P → ℕ) (b d r : ℕ)
    (sl sr : Fin d → P) (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    (∏ i, value (initialMovingTuple b d r sl sr XL XR y i)) =
      (∏ i, value (Fin.append sl sr i)) * (value XL * value XR * ∏ i, value (y i)) := by
  rw [← (initialCompleteIndexEquiv b d r).prod_comp]
  change (∏ i, value ((initialMovingTuple b d r sl sr XL XR y ∘
    initialCompleteIndexEquiv b d r) i)) = _
  rw [initialMovingTuple_reindex, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_bool, Bool.false_eq_true,
    ite_false, ite_true]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialSpectatorFourier.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem movingRegularTransform_sum {I J : Type*} [Fintype I] [Fintype J]
    (p : I ⊕ J → ℕ) [∀ i, NeZero (p i)] (g : ∀ i, ZMod (p i) → ℂ)
    (D : ℕ) (s : ℤ) :
    movingRegularTransform p g D s =
      movingRegularTransform (fun i => p (.inl i)) (fun i => g (.inl i))
        (D * ∏ j, p (.inr j)) s *
      movingRegularTransform (fun j => p (.inr j)) (fun j => g (.inr j))
        (D * ∏ i, p (.inl i)) s := by
  let L : I → ℕ := fun i => p (.inl i)
  let R : J → ℕ := fun j => p (.inr j)
  have hp : p = Sum.elim L R := by funext i; cases i <;> rfl
  unfold movingRegularTransform
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hc : tupleCofactor p (.inl i) = tupleCofactor L i * ∏ j, R j := by
      rw [hp, tupleCofactor_sum_left L R i (NeZero.ne (p (.inl i)))]
    have hm : D * (tupleCofactor L i * ∏ j, R j) =
        (D * ∏ j, R j) * tupleCofactor L i := by ring
    rw [hc, hm]
  · apply Finset.prod_congr rfl
    intro j _
    have hc : tupleCofactor p (.inr j) = (∏ i, L i) * tupleCofactor R j := by
      rw [hp, tupleCofactor_sum_right L R j (NeZero.ne (p (.inr j)))]
    rw [hc, ← mul_assoc]


theorem primeTupleFourierCoefficient_split {I J : Type*} [Fintype I] [Fintype J]
    {n : ℕ} (e : I ⊕ J ≃ Fin n) (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (F : Fin n → (p : P) → ZMod (p : ℕ) → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (V : ℕ) (x : Fin n → P) :
    primeTupleFourierCoefficient P F ψ X V x =
      ∑ v ∈ transferFrequencyRange V,
        normalizedFourierProfile (fun t => 𝓕 ψ t) v ((∏ i, (x i : ℕ)) / X) *
          (movingRegularTransform (fun i => (x (e (.inl i)) : ℕ))
            (fun i => densityFourier (F (e (.inl i)) (x (e (.inl i)))))
            (∏ j, (x (e (.inr j)) : ℕ)) v *
          movingRegularTransform (fun j => (x (e (.inr j)) : ℕ))
            (fun j => densityFourier (F (e (.inr j)) (x (e (.inr j)))))
            (∏ i, (x (e (.inl i)) : ℕ)) v) := by
  unfold primeTupleFourierCoefficient
  apply Finset.sum_congr rfl
  intro v _
  rw [← movingRegularTransform_equiv e]
  rw [movingRegularTransform_sum]
  simp only [one_mul]

theorem movingTaggedTransform_spectator_split {I J : Type*} [Fintype I] [Fintype J]
    (q : I → ℕ) (p : J → ℕ) (hq : ∀ i, q i ≠ 0) (hp : ∀ j, p j ≠ 0)
    (tag : J → Bool) (g h : ∀ q : ℕ, ZMod q → ℂ) (fav : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingTaggedTransform (Sum.elim q p) (Sum.elim (fun _ => false) tag) g h fav D s =
      (∏ i, g (q i) ((s : ZMod (q i)) * ((D * (∏ j, p j) * tupleCofactor q i : ℕ) : ZMod (q i))⁻¹)) *
        movingTaggedTransform p tag g h fav (D * ∏ i, q i) s := by
  unfold movingTaggedTransform
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [tupleCofactor_sum_left q p i (hq i)]
    simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
    have hm : D * (tupleCofactor q i * ∏ j, p j) =
        (D * ∏ j, p j) * tupleCofactor q i := by ring
    rw [hm]
    rfl
  · apply Finset.prod_congr rfl
    intro j _
    rw [tupleCofactor_sum_right q p j (hp j)]
    simp only [Sum.elim_inr]
    rw [← mul_assoc]
    rfl

noncomputable def initialSpectatorCofactor {I : Type*} [Fintype I]
    (q : I → ℕ) (hc : Pairwise (fun i j => (q i).Coprime (q j))) (i : I) :
    (ZMod (q i))ˣ :=
  ZMod.unitOfCoprime (tupleCofactor q i) (tupleCofactor_coprime q hc i)

theorem initialSpectatorCofactor_val {I : Type*} [Fintype I]
    (q : I → ℕ) (hc : Pairwise (fun i j => (q i).Coprime (q j))) (i : I) :
    (initialSpectatorCofactor q hc i : ZMod (q i)) = (tupleCofactor q i : ℕ) := by
  simp only [initialSpectatorCofactor, ZMod.coe_unitOfCoprime]

theorem initial_spectator_transform {I : Type*} [Fintype I]
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (g : ∀ i, ZMod (q i) → ℂ) (M : ℕ) (s : ℤ) :
    movingRegularTransform q g M s =
      ∏ i, spectatorHistoryLeaf (fun _ : Unit => M) (g i)
        (initialSpectatorCofactor q hc i) () s := by
  unfold movingRegularTransform
  apply Finset.prod_congr rfl
  intro i _
  simp only [spectatorHistoryLeaf, initialSpectatorCofactor_val,
    Nat.cast_mul, div_eq_mul_inv]
  rw [mul_comm (M : ZMod (q i))]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingTests.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialGiantFlag (b d r : ℕ) :
    Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → Bool :=
  let a : Fin (b + (d + r) + 1) → Bool := Fin.cons true (fun _ => false)
  Fin.append a a

theorem initialGiantFlag_reindex (b d r : ℕ)
    (i : Fin (d + d) ⊕ (Bool ⊕ MovingRegularSlot 0 (r + r) (b + b))) :
    initialGiantFlag b d r (initialCompleteIndexEquiv b d r i) =
      Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)) i := by
  let a : InitialRetainedSlot b r → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hhalf : initialHalfAssemble b d r (fun _ => false) a =
      Fin.cons true (fun _ => false) := by
    funext j
    obtain ⟨i, rfl⟩ := (initialSpectatorSlotEquiv b d r).surjective j
    rcases i with i | (u | (i | i)) <;>
      simp [initialHalfAssemble, initialSpectatorSlotEquiv, a]
  have h := initialCompleteIndexEquiv_assemble b d r (fun _ => false) (fun _ => false) a a
  rw [hhalf] at h
  have hret : Sum.elim a a ∘ (initialRetainedIndexEquiv b r).symm =
      Sum.elim (fun _ : Bool => true) (fun _ => false) := by
    funext j
    obtain ⟨i, rfl⟩ := (initialRetainedIndexEquiv b r).surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases i with ((u | (i | i)) | (u | (i | i))) <;> rfl
  rw [hret] at h
  have ha : Fin.append (fun _ : Fin d => false) (fun _ : Fin d => false) =
      (fun _ : Fin (d + d) => false) := by
    funext j
    exact Fin.addCases (fun _ => Fin.append_left _ _ _) (fun _ => Fin.append_right _ _ _) j
  rw [ha] at h
  exact congrFun h i

theorem initial_full_physical_test (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (S : (p : P) → Finset (ZMod (p : ℕ))) (fav : P → Bool)
    (i : Fin ((b + (d + r) + 1) + (b + (d + r) + 1))) (p : P) :
    Fin.append (primeHalfTests (n := b + (d + r)) P S fav)
      (primeHalfTests (n := b + (d + r)) P S fav) i p =
    primePhysicalTest (S p) (initialGiantFlag b d r i) (fav p) := by
  let flag : Fin (b + (d + r) + 1) → Bool := Fin.cons true (fun _ => false)
  have hh (j : Fin (b + (d + r) + 1)) :
      primeHalfTests P S fav j p =
        primePhysicalTest (S p) (flag j) (fav p) := by
    refine Fin.cases ?_ (fun k => ?_) j <;>
      simp only [flag, primeHalfTests, Fin.cons_zero, Fin.cons_succ, primePhysicalTest,
        Bool.false_eq_true, ↓reduceIte]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [initialGiantFlag, Fin.append_left] using hh j
  · simpa only [initialGiantFlag, Fin.append_right] using hh j


theorem initial_full_transform (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool)
    (x : Fin ((b + (d + r) + 1) + (b + (d + r) + 1)) → P) (s : ℤ) :
    movingRegularTransform (fun i => (x i : ℕ))
      (fun i => densityFourier (Fin.append
        (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p))
        (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p)) i (x i))) 1 s =
    movingTaggedTransform (fun i => (x i : ℕ)) (initialGiantFlag b d r)
      (normalizedResidueFamily S) (normalizedResidueFamily S) fav 1 s := by
  unfold movingRegularTransform movingTaggedTransform
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [initial_full_physical_test, primePhysicalTest_fourier, normalizedResidueFamily_eq]
  split_ifs <;> rfl

theorem initial_moving_transform (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b d r : ℕ) (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool)
    (sl sr : Fin d → P) (XL XR : P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) (s : ℤ) :
    let x := initialMovingTuple b d r sl sr XL XR y
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append sl sr i : P) : ℕ)
    let p := Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ))
    movingRegularTransform (fun i => (x i : ℕ))
      (fun i => densityFourier (Fin.append
        (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p))
        (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p)) i (x i))) 1 s =
      (∏ i, normalizedResidueFamily S (q i)
        ((s : ZMod (q i)) * (((∏ j, p j) * tupleCofactor q i : ℕ) : ZMod (q i))⁻¹)) *
      movingTaggedTransform p (Sum.elim (fun _ => true) (fun _ => false))
        (normalizedResidueFamily S) (normalizedResidueFamily S) fav (∏ i, q i) s := by
  intro x q p
  rw [initial_full_transform]
  have hx : (fun i => (x i : ℕ)) ∘ initialCompleteIndexEquiv b d r = Sum.elim q p := by
    funext i
    change ((initialMovingTuple b d r sl sr XL XR y ∘ initialCompleteIndexEquiv b d r) i : ℕ) = _
    rw [initialMovingTuple_reindex]
    rcases i with i | (a | i)
    · rfl
    · cases a <;> rfl
    · rfl
  have ht : initialGiantFlag b d r ∘ initialCompleteIndexEquiv b d r =
      Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)) := by
    funext i
    exact initialGiantFlag_reindex b d r i
  have he := movingTaggedTransform_equiv (initialCompleteIndexEquiv b d r)
    (fun i => (x i : ℕ)) (fun i => NeZero.ne (x i : ℕ)) (initialGiantFlag b d r)
    (normalizedResidueFamily S) (normalizedResidueFamily S) fav 1 s
  rw [hx, ht] at he
  rw [← he, movingTaggedTransform_spectator_split]
  · simp only [one_mul]
  · intro i
    exact NeZero.ne ((Fin.append sl sr i : P) : ℕ)
  · rintro (a | i)
    · cases a
      · exact NeZero.ne (XR : ℕ)
      · exact NeZero.ne (XL : ℕ)
    · exact NeZero.ne (y i : ℕ)

theorem initial_moving_tagged_zero (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (b r : ℕ) (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool)
    (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P) (D : ℕ) :
    movingTaggedTransform
      (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ)))
      (Sum.elim (fun _ => true) (fun _ => false))
      (normalizedResidueFamily S) (normalizedResidueFamily S) fav D 0 = 0 := by
  unfold movingTaggedTransform
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl true))
  let c : ZMod (XL : ℕ) := ((D * tupleCofactor
    (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ)))
    (Sum.inl true) : ℕ) : ZMod (XL : ℕ))⁻¹
  change (if fav (XL : ℕ) then complexUnitPhase (normalizedResidueFamily S (XL : ℕ)
    (((0 : ℤ) : ZMod (XL : ℕ)) * c)) else 0) = 0
  have hz : ((0 : ℤ) : ZMod (XL : ℕ)) * c = 0 := by simp
  rw [hz, normalizedResidueFamily_zero, complexUnitPhase_zero]
  split_ifs <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchingAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem constituent_matching_family_energy_bound {I D R : Type*}
    [Fintype I] [Fintype D] [Fintype R]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' → frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (M : ℕ)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (lo : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℝ)
    (hlo : ∀ h, 0 < lo h)
    (hcell : ∀ h p, p ∈ Q (copyScheduleOrigin n h.val) → lo h ≤ (p : ℝ)) :
    ‖∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
      ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
      ∑ e ∈ S, ∑ d : D, ∑ d' : D, if root d = root d' then
      ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l, d) *
        conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) else 0‖ ≤
      (S.card : ℝ) * ((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * (∏ h, lo h)⁻¹) *
      ∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
        (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
        ∑ d : D, ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
        ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
          (scheduledInsertedAtoms role n M
            (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
            (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ ^ 2 := by
  let H := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n
  let Y := CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n
  let μ := fun u : Y → P => ∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)
  let A₀ := (∏ h : H, (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * (∏ h, lo h)⁻¹
  let F := fun (e : Equiv.Perm H) (u : Y → P) =>
    ∑ d : D, ∑ d' : D, if root d = root d' then ∑ l : H → P,
      constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l, d) *
      conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) else 0
  let E := fun u : Y → P => ∑ d : D, ∑ l : H → P,
    (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
    ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ ^ 2
  have hμ (u) : 0 ≤ μ u := Finset.prod_nonneg (fun _ _ => primeSubsetPrior_nonneg _ _ _)
  have hf (e : Equiv.Perm H) (u : Y → P) : ‖F e u‖ ≤ A₀ * E u :=
    constituent_matching_energy_bound role size χ κ pivot hκ n P hP Q childBound pivotBound
      ranges leaf hist hhist root hroot u M e lo hlo hcell
  change ‖∑ u : Y → P, (μ u : ℂ) * ∑ e ∈ S, F e u‖ ≤
    (S.card : ℝ) * A₀ * ∑ u, μ u * E u
  calc
    _ ≤ ∑ u : Y → P, ‖(μ u : ℂ) * ∑ e ∈ S, F e u‖ := norm_sum_le _ _
    _ ≤ ∑ u : Y → P, μ u * ∑ e ∈ S, ‖F e u‖ := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ u)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le S _) (hμ u)
    _ ≤ ∑ u : Y → P, μ u * ∑ _e ∈ S, A₀ * E u := by
      apply Finset.sum_le_sum
      intro u _
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e _ => hf e u)) (hμ u)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simp_rw [show ∀ u : Y → P, μ u * ((S.card : ℝ) * (A₀ * E u)) =
        ((S.card : ℝ) * A₀) * (μ u * E u) by intro u; ring]
      exact (Finset.mul_sum _ _ _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFamilyEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

section
variable {I D : Type*} [Fintype I] [Fintype D]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (Q : (Σ i, Fin (size i)) → Finset ℕ)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)

noncomputable def constituentHistoryEnergy (M : ℕ) : ℝ :=
  ∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
    (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
    ∑ d : D, ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
      (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
      ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ ^ 2

theorem constituentMatchingFamily_norm_le {R : Type*} [Fintype R]
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' ↔ frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (M : ℕ)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (lo : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℝ)
    (hlo : ∀ h, 0 < lo h)
    (hcell : ∀ h p, p ∈ Q (copyScheduleOrigin n h.val) → lo h ≤ (p : ℝ)) :
    ‖constituentMatchingFamily role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist S M‖ ≤
      (S.card : ℝ) * ((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
        (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * (∏ h, lo h)⁻¹) *
        constituentHistoryEnergy role size n P Q childBound pivotBound ranges leaf hist M := by
  have h := constituent_matching_family_energy_bound role size χ κ pivot hκ n P hP Q
    childBound pivotBound ranges leaf hist hhist root (fun d d' hd => (hroot d d').mp hd)
    M S lo hlo hcell
  simpa only [constituentMatchingFamily, primeMatchingContribution, constituentHistoryEnergy, hroot, finite_univ_canonical] using h

theorem constituentMatchingFamily_interval_le {R : Type*} [Fintype R]
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' ↔ frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (lo : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℝ)
    (hlo : ∀ h, 0 < lo h)
    (hcell : ∀ h p, p ∈ Q (copyScheduleOrigin n h.val) → lo h ≤ (p : ℝ))
    (a b : ℕ) (ha : 0 < a) (gap E : ℝ) (hE : 0 ≤ E)
    (hgap : Real.exp gap * (b : ℝ) ≤ ∏ h, lo h)
    (henergy : ∀ M ∈ Finset.Icc a b,
      constituentHistoryEnergy role size n P Q childBound pivotBound ranges leaf hist M ≤ E) :
    (∑ M ∈ Finset.Icc a b,
      (constituentMatchingFamily role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist S M).re) ≤
      Real.exp (-gap) * ((S.card : ℝ) *
        ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * E := by
  let Z : ℝ := ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
    (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun h _ => inv_nonneg.mpr
    (Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  apply finite_pivot_sum_bound a b ha
    (fun M => constituentMatchingFamily role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist S M)
    ((S.card : ℝ) * Z) E gap (mul_nonneg (Nat.cast_nonneg _) hZ) hE _ lo hlo hgap
  intro M hM
  calc
    _ ≤ (S.card : ℝ) * (Z * (∏ h, lo h)⁻¹) *
        constituentHistoryEnergy role size n P Q childBound pivotBound ranges leaf hist M :=
      constituentMatchingFamily_norm_le role size χ κ pivot n P hP Q childBound pivotBound
        ranges leaf hist hκ hhist root hroot M S lo hlo hcell
    _ ≤ (S.card : ℝ) * (Z * (∏ h, lo h)⁻¹) * E :=
      mul_le_mul_of_nonneg_left (henergy M hM) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hZ (inv_nonneg.mpr (Finset.prod_nonneg fun h _ => (hlo h).le))))
    _ = _ := by ring

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/UniformFixedPivotHistoryEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem uniform_constituent_history_energy (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ m : ℝ in atTop,
    ∀ {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hu : ∀ k < n, ∀ a b, role a = .pivot k → role b = .pivot k → a = b)
      (p : I) (_hp : role p = .pivot n) (_hunique : ∀ j, role j = .pivot n → j = p),
    ∀ (V : ℕ → ℕ) (Δ X lo upper : ℝ) (M : ℕ)
      (P : Finset ℕ) (cells : (Σ a, Fin (size a)) → Finset ℕ),
      Monotone V → (V n : ℝ) ≤ Real.exp (C * m) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (∀ p ∈ P, p.Prime ∧ V n < p) →
      0 < X → 1 < X * lo → Real.exp (Δ - C₀) ≤ lo →
      (∀ j, cells j ⊆ P) → (∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0) →
      ∀ h J : ℕ,
      (∀ t : FrequencyTree ((transferFrequencyRange (V n)).erase 0) n,
        historyFrequencyModulus ((transferFrequencyRange (V n)).erase 0) n n t ≤ 2 ^ h) →
      (∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J)) →
      ∀ a C₁ L : ℝ, 0 < a → 1 ≤ L →
      a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹ → (J : ℝ) ≤ Real.exp (C₁ * L) →
      constituentHistoryEnergy role size n P cells childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo upper) (scheduledFrequencyHistory V n) M ≤
        Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ n : ℕ) * L + ε * m) := by
  filter_upwards [uniform_constituent_fixedPivot_scheduled_square_rate n ψ C₀ K C ε hC hε hψ]
    with m hm
  intro I instI role size childBound pivotBound ranges i hi hu p hp hunique V Δ X lo upper M P cells
    hV hN hV₀ hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  have he := hm role size childBound pivotBound ranges i hi hu V Δ X lo upper M P cells
    hV hN hV₀ hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  have hf := constituent_fixedPivot_prior_fubini role size n M p hp hunique P
    (fun j => primeSubsetPrior P (cells (copyScheduleOrigin n j.val)))
    (fun j => primeSubsetPrior_mass P _ (hsub _) (hmass _))
    (fun d v => ‖fullAtomTransferWeight role childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo upper) n v (scheduledFrequencyHistory V n d)‖ ^ 2)
  have h := (le_of_eq hf.symm).trans he
  simp only [enumeratedPartitionEquiv_rest, Sum.elim_inl, Sum.elim_inr] at h
  apply le_trans (le_of_eq ?_) h
  unfold constituentHistoryEnergy
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

end Ostmann

end OAI

end
