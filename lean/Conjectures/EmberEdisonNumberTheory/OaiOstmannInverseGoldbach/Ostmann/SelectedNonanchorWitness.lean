import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UniformFixedPivotHistoryEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairPopulationFibers
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCharacterReal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmallKernelMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedBulkCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSupportedMatchingEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem constituent_matching_energy_on_product {I D R : Type*}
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
    (lower : ℝ) (hlower : 0 < lower)
    (hproduct : ∀ (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D),
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 →
      lower ≤ ∏ h, (l h : ℝ)) :
    ‖∑ d : D, ∑ d' : D, if root d = root d' then
      ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l, d) *
        conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) else 0‖ ≤
      ((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * lower⁻¹) *
      ∑ d : D, ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)) *
        ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
          (scheduledInsertedAtoms role n M
            (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
            (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ ^ 2 := by
  let H := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n
  let μ := fun l : H → P => ∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (l h)
  let A₀ := (∏ h : H, (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * lower⁻¹
  have hA₀ : 0 ≤ A₀ := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun _ _ => by positivity)
    · exact inv_nonneg.mpr hlower.le
  let E : Equiv.Perm (H → P) :=
    { toFun := fun l => l ∘ e.symm
      invFun := fun l => l ∘ e
      left_inv := by intro l; funext h; simp
      right_inv := by intro l; funext h; simp }
  let F := fun d l => constituentCharacterCore role size χ κ pivot n P hP
    childBound pivotBound ranges leaf hist u M (l, d)
  have he := permuted_history_energy_on_support E μ root F A₀ hA₀
    (fun _ => Finset.prod_nonneg (fun _ _ => primeSubsetPrior_nonneg _ _ _))
    (by
      intro l d hd
      have hfull := (norm_pos_iff.mpr hd).trans_le
        (constituentCharacterCore_norm_le_full role size χ κ pivot n P hP childBound
          pivotBound ranges leaf hist u M hκ l d)
      exact harmonicTuple_point_le_product_lower P _ l lower hlower
        (hproduct l d (norm_pos_iff.mp hfull)))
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSupportedMatchingAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem constituent_matching_family_energy_on_product {I D R : Type*}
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
    (lower : ℝ) (hlower : 0 < lower)
    (hproduct : ∀ (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
      (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D),
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 →
      lower ≤ ∏ h, (l h : ℝ)) :
    ‖∑ u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P,
      ((∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y) : ℝ) : ℂ) *
      ∑ e ∈ S, ∑ d : D, ∑ d' : D, if root d = root d' then
      ∑ l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P,
        constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l, d) *
        conj (constituentCharacterCoefficient role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist u M (l ∘ e.symm, d')) else 0‖ ≤
      (S.card : ℝ) * ((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
          (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * lower⁻¹) *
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
  let A₀ := (∏ h : H, (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * lower⁻¹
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
    constituent_matching_energy_on_product role size χ κ pivot hκ n P hP Q childBound pivotBound
      ranges leaf hist hhist root hroot u M e lower hlower (hproduct u)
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSupportedFamilyEnergy.lean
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

theorem constituentMatchingFamily_norm_on_product {R : Type*} [Fintype R]
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' ↔ frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (M : ℕ)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (lower : ℝ) (hlower : 0 < lower)
    (hproduct : ∀ (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
      (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D),
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 →
      lower ≤ ∏ h, (l h : ℝ)) :
    ‖constituentMatchingFamily role size χ κ pivot n P hP Q
      childBound pivotBound ranges leaf hist S M‖ ≤
      (S.card : ℝ) * ((∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
        (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) * lower⁻¹) *
        constituentHistoryEnergy role size n P Q childBound pivotBound ranges leaf hist M := by
  have h := constituent_matching_family_energy_on_product role size χ κ pivot hκ n P hP Q
    childBound pivotBound ranges leaf hist hhist root (fun d d' hd => (hroot d d').mp hd)
    M S lower hlower hproduct
  simpa only [constituentMatchingFamily, primeMatchingContribution, constituentHistoryEnergy, hroot, finite_univ_canonical] using h

theorem constituentMatchingFamily_interval_on_product {R : Type*} [Fintype R]
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' ↔ frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)))
    (a b : ℕ) (ha : 0 < a) (gap E lower : ℝ) (hE : 0 ≤ E) (hlower : 0 < lower)
    (hgap : Real.exp gap * (b : ℝ) ≤ lower)
    (hproduct : ∀ M ∈ Finset.Icc a b, ∀ (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P)
      (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D),
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 →
      lower ≤ ∏ h, (l h : ℝ))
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
    ((S.card : ℝ) * Z) E gap (mul_nonneg (Nat.cast_nonneg _) hZ) hE Unit (fun _ => lower) (fun _ => hlower) (by simpa using hgap)
  intro M hM
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one]
  calc
    _ ≤ (S.card : ℝ) * (Z * lower⁻¹) *
        constituentHistoryEnergy role size n P Q childBound pivotBound ranges leaf hist M :=
      constituentMatchingFamily_norm_on_product role size χ κ pivot n P hP Q childBound pivotBound
        ranges leaf hist hκ hhist root hroot M S lower hlower (hproduct M hM)
    _ ≤ (S.card : ℝ) * (Z * lower⁻¹) * E :=
      mul_le_mul_of_nonneg_left (henergy M hM) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hZ (inv_nonneg.mpr hlower.le)))
    _ = _ := by ring

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/EndpointKernelPairCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem endpoint_kernel_product_count (S T : Finset ℤ) (f g : ℤ → ℤ) (d : ℤ)
    (hS : ∀ x ∈ S, f x ≠ 0)
    (hcross : ∀ x ∈ S, ∀ y ∈ T, (f x).natAbs.Coprime (g y).natAbs)
    (K : ℝ) (hK : 0 ≤ K)
    (hpop : ∀ u ∈ S.image f, ∀ v ∈ T.image g, u * v = d →
      ((S.filter fun x => f x = u).card : ℝ) * (T.filter fun y => g y = v).card ≤ K) :
    (Fintype.card {z : S × T // f z.1 * g z.2 = d} : ℝ) ≤ 2 * K := by
  let A := S.image f
  let B := T.image g
  let F : S → A := fun x => ⟨f x, Finset.mem_image.mpr ⟨x, x.property, rfl⟩⟩
  let G : T → B := fun y => ⟨g y, Finset.mem_image.mpr ⟨y, y.property, rfl⟩⟩
  have hA (u : ℤ) (hu : u ∈ A) : u ≠ 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact hS x hx
  have hAB (u : ℤ) (hu : u ∈ A) (v : ℤ) (hv : v ∈ B) : u.natAbs.Coprime v.natAbs := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact hcross x hx y hy
  have hlabels : (Fintype.card {z : A × B // (z.1 : ℤ) * (z.2 : ℤ) = d} : ℝ) ≤ 2 := by
    exact_mod_cast kernel_product_fiber_card_le_two A B d hA hAB
  have hpops (q : {z : A × B // (z.1 : ℤ) * (z.2 : ℤ) = d}) :
      (Fintype.card {x : S // F x = q.1.1} : ℝ) * Fintype.card {y : T // G y = q.1.2} ≤ K := by
    have eF : {x : S // F x = q.1.1} ≃ {x : S // f x = (q.1.1 : ℤ)} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    have eG : {y : T // G y = q.1.2} ≃ {y : T // g y = (q.1.2 : ℤ)} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    rw [Fintype.card_congr eF, Fintype.card_congr eG]
    have hF := finset_fiber_card S f (q.1.1 : ℤ)
    have hG := finset_fiber_card T g (q.1.2 : ℤ)
    simp only [Fintype.card_eq_nat_card] at hF hG ⊢
    rw [hF, hG]
    exact hpop q.1.1 q.1.1.property q.1.2 q.1.2.property q.2
  have hb := filteredPair_card_le F G (fun u v => (u : ℤ) * (v : ℤ) = d) K 2 hK
    (by simpa only [Fintype.card_eq_nat_card] using hlabels)
    (by simpa only [Fintype.card_eq_nat_card] using hpops)
  simpa only [Fintype.card_eq_nat_card] using hb


theorem exists_endpoint_kernel_product_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S T : Finset ℤ) (f g : ℤ → ℤ)
      (r s : ℤ → ℕ) (m : ℕ) (h d : ℤ) (X : ℝ),
      0 < m → 0 ≤ X →
      (∀ x ∈ S, f x ≠ 0) → (∀ y ∈ T, g y ≠ 0) →
      h.natAbs.Coprime m →
      (∀ x ∈ S, f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ y ∈ T, g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) →
      (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ X) →
      (∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ X) →
      (∀ x ∈ S, ∀ y ∈ T, (f x).natAbs.Coprime (g y).natAbs) →
      (Fintype.card {z : S × T // f z.1 * g z.2 = d} : ℝ) ≤
        C * (X / Real.sqrt |(d : ℝ)| + 2 * Real.sqrt (X * m) + m) := by
  obtain ⟨C, hC, hpop⟩ := exists_kernel_population_uniform_bound
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro S T f g r s m h d X hm hX hf hg hred hr hs hspanS hspanT hcross
  let K := C ^ 2 * (X / Real.sqrt |(d : ℝ)| + 2 * Real.sqrt (X * m) + m)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb := endpoint_kernel_product_count S T f g d hf hcross K hK (by
    intro u hu v hv huv
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp hv
    have hu0 : u ≠ 0 := hxu ▸ hf x hx
    have hv0 : v ≠ 0 := hyv ▸ hg y hy
    have hau : (1 : ℝ) ≤ |(u : ℝ)| := by
      have hn : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu0
      have hh : (1 : ℝ) ≤ u.natAbs := by exact_mod_cast hn
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
    have hav : (1 : ℝ) ≤ |(v : ℝ)| := by
      have hn : 1 ≤ v.natAbs := Int.natAbs_pos.mpr hv0
      have hh : (1 : ℝ) ≤ v.natAbs := by exact_mod_cast hn
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
    have hS := hpop (S.filter fun x => f x = u) r m h u X hm hu0 hred
      (by intro x hx; obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx; rw [← he]; exact hr x hx)
      (by intro x hx y hy; exact hspanS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    have hT := hpop (T.filter fun y => g y = v) s m h v X hm hv0 hred
      (by intro y hy; obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy; rw [← he]; exact hs y hy)
      (by intro x hx y hy; exact hspanT x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    have hprod : |(u : ℝ)| * |(v : ℝ)| = |(d : ℝ)| := by
      rw [← abs_mul, ← Int.cast_mul, huv]
    calc
      _ ≤ (C * (Real.sqrt (X / |(u : ℝ)|) + Real.sqrt m)) *
          (C * (Real.sqrt (X / |(v : ℝ)|) + Real.sqrt m)) :=
        mul_le_mul hS hT (Nat.cast_nonneg _) (by positivity)
      _ ≤ C ^ 2 * (X / Real.sqrt (|(u : ℝ)| * |(v : ℝ)|) +
          2 * Real.sqrt (X * m) + m) :=
        root_population_product_bound X m |(u : ℝ)| |(v : ℝ)| C hX (Nat.cast_nonneg _) hau hav
      _ = K := by rw [hprod])
  convert hb using 1
  dsimp [K]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalOffWitnessMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap Classical

noncomputable def principalSmallWitness (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : Prop :=
  ∃ s ∈ smallSquarefreeKernels Q.toList.prod N, ∃ V ∈ Q.powerset, ∃ U ∈ Q.powerset,
    Real.exp (-(Q.card : ℝ)) * (Real.sqrt 2) ^ U.card <
      ‖primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
        (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod U s‖

theorem eventual_original_off_witness_mean (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      1 ≤ Q.card → (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ (primeSubsetProducts P k).filter
          (fun m => ¬principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ),
          ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖) ≤
        Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) + Real.exp (-113 * T) := by
  filter_upwards [eventual_off_witness_family_covers H Φ hH hΦ,
    eventual_off_witness_prime_mean hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hK1 hQT hlarge hL hP hodd hPZ hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let S := smallSquarefreeKernels Q.toList.prod N
  let E := (primeSubsetProducts P k).filter
    (fun m => ¬principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ)
  have hES : E ⊆ primeSubsetProducts P k := Finset.filter_subset _ _
  by_cases hE : E.Nonempty
  · have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
      hL.trans (Real.exp_le_exp.mpr (by linarith))
    have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
      (Nat.cast_le.mpr (filteredKernel_card_le Q.toList.prod N _)).trans hN
    have hspec (s : ℕ) (hs : s ∈ S) := smallSquarefreeKernels_spec Q.toList.prod N s hs
    have hprodOdd (m : ℕ) (hm : m ∈ primeSubsetProducts P k) : Odd m :=
      (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hm)).2.1
    have hcover (m : ℕ) (hmem : m ∈ E) :
        ∃ i : offWitnessParameters T Q hQ D Φ S,
          ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
            quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
              Real.exp (-113 * T) := by
      have hmemP := hES hmem
      obtain ⟨hh, hθ0, hθ1, hR, hRU, hmargin⟩ := hrange m hmemP
      have hfail (s : ℕ) (hs : s ∈ S) (V : Finset ℕ) (hV : V ∈ Q.powerset)
          (U : Finset ℕ) (hU : U ∈ Q.powerset) :
          ‖primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue m) V)
            (fun _ => (h₀ m : ℝ) + θ m) Φ (R m) V.toList.prod U s‖ ≤
              Real.exp (-(Q.card : ℝ)) * (Real.sqrt 2) ^ U.card := by
        apply le_of_not_gt
        intro hbad
        exact (Finset.mem_filter.mp hmem).2 ⟨s, hs, V, hV, U, hU, hbad⟩
      obtain ⟨i, hi, he⟩ := hgrid Q hQ D m (h₀ m) (θ m) (R m) S hK1 hQT hlarge hLe
        (hprodOdd m hmemP) hh (fun s hs => ⟨(hspec s hs).1,
          (Nat.cast_le.mpr (hspec s hs).2.1).trans hN⟩)
        hθ0 hθ1 hR hRU hmargin hfail
      refine ⟨⟨i, hi⟩, ?_⟩
      exact quadraticArrayStatistic_grid_error T S m _ _
        (fun s hs => (hspec s hs).1) hcard he
    obtain ⟨m₀, hm₀⟩ := hE
    obtain ⟨i₀, _⟩ := hcover m₀ hm₀
    have hex (m : ℕ) : ∃ i : offWitnessParameters T Q hQ D Φ S, m ∈ E →
        ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
      by_cases hh : m ∈ E
      · obtain ⟨i, hi⟩ := hcover m hh
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => (hh h).elim⟩
    choose pick hpick using hex
    let SR := S.biUnion Nat.primeFactors
    have hmean := hm Q hQ D P S SR N Z k l hK hQT hlarge hL
      (fun s hs => (hspec s hs).2.2.1)
      (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs)
      hP hodd (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN pick
    change (P.card.choose k : ℝ)⁻¹ * (∑ m ∈ primeSubsetProducts P k,
      ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m))‖) ≤
      Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) at hmean
    rw [← primeSubsetProducts_card P k hP] at hmean ⊢
    apply finite_restricted_mean_pointwise_le_add _ E hES _ _ (Real.exp (-113 * T)) _
      (Real.exp_nonneg _) (fun _ _ => norm_nonneg _) _ hmean
    intro m hmem
    have hp := hpick m hmem
    have hh := norm_add_le
      (principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
        quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
      (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
    simp only [sub_add_cancel] at hh
    linarith
  · have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    change _ * (∑ m ∈ E, _) ≤ _
    rw [he, Finset.sum_empty, mul_zero]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalTupleLifts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap Classical

theorem int_mem_symmetric_Ico_of_abs_le (n : ℤ) (H : ℕ)
    (hn : |(n : ℝ)| ≤ H) : n ∈ Finset.Ico (-(H : ℤ)) (H + 1) := by
  have hh := abs_le.mp hn
  apply Finset.mem_Ico.mpr
  constructor
  · exact_mod_cast hh.1
  · have h : n ≤ (H : ℤ) := by exact_mod_cast hh.2
    omega

theorem eventual_original_tuple_witness_lift (B : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hB : 3 ≤ B) (hΦ : ∀ x : ℝ, B ^ 2 < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
      (k N : ℕ) (t τ : ℕ → ℤ) (h₀ : ℕ → ℕ) (X : ℝ),
      0 < X → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ m ∈ primeSubsetProducts P k,
        Real.exp (10 * T) ≤ (m : ℝ) / X ∧ (m : ℝ) / X ≤ Real.exp (14 * T) ∧
        ∀ p ∈ m.primeFactors, (p : ℤ) ∣ τ m - t p) →
      ∀ e : Fin k ↪ P,
        principalSmallWitness Q hQ D (primeTupleProduct P e) N (h₀ (primeTupleProduct P e))
          ((τ (primeTupleProduct P e) : ℝ) / primeTupleProduct P e)
          ((primeTupleProduct P e : ℝ) / X) Φ →
        ∃ a ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊,
          ∃ n ∈ Finset.Ico (-(⌈X * Real.exp (13 * T / 100)⌉₊ : ℤ))
            (⌈X * Real.exp (13 * T / 100)⌉₊ + 1),
            ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1 := by
  filter_upwards [eventual_quadratic_witness_lift B Φ hB hΦ] with T hw
  intro Q hQ D P hP k N t τ h₀ X hX hL hK hrange e he
  have heP := primeTupleProduct_mem P e
  obtain ⟨hRlo, hRhi, ht⟩ := hrange _ heP
  obtain ⟨s, hs, V, hV, U, hU, hval⟩ := he
  have hs' := smallSquarefreeKernels_spec Q.toList.prod N s hs
  obtain ⟨a, ha, n, hn, hd⟩ := hw Q hQ D P hP k e t (τ (primeTupleProduct P e))
    (h₀ (primeTupleProduct P e)) X hX hL hK hRlo hRhi
    (fun i => ht _ (primeTuple_member_primeFactors P hP e i))
    ⟨U, V, Finset.mem_powerset.mp hU, Finset.mem_powerset.mp hV,
      s, hs'.1, hs'.2.2.2.2, by simpa only [mul_comm] using hval⟩
  exact ⟨a, ha, n, int_mem_symmetric_Ico_of_abs_le n _ (hn.trans (Nat.le_ceil _)), hd⟩

noncomputable def tupleLiftFamily (P : Finset ℕ) (k A H : ℕ) (t : ℕ → ℤ) : Finset (Fin k ↪ P) :=
  Finset.univ.filter fun e => ∃ a ∈ Finset.Icc 1 A, ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
    ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1

theorem primeTuple_event_probability (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (E : ℕ → Prop) [DecidablePred E] :
    (Fintype.card (Fin k ↪ P) : ℝ)⁻¹ *
      ((Finset.univ : Finset (Fin k ↪ P)).filter (fun e => E (primeTupleProduct P e))).card =
      (P.card.choose k : ℝ)⁻¹ * ((primeSubsetProducts P k).filter E).card := by
  have hh := primeTuple_uniform_mean P hP k (fun m => if E m then (1 : ℝ) else 0)
  simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hh

theorem tupleLiftFamily_probability (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k A H : ℕ) (t : ℕ → ℤ) (E : ℕ → Prop) [DecidablePred E]
    (hlift : ∀ e : Fin k ↪ P, E (primeTupleProduct P e) →
      ∃ a ∈ Finset.Icc 1 A, ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
        ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1) :
    (P.card.choose k : ℝ)⁻¹ * ((primeSubsetProducts P k).filter E).card ≤
      (Fintype.card (Fin k ↪ P) : ℝ)⁻¹ * (tupleLiftFamily P k A H t).card := by
  rw [← primeTuple_event_probability P hP k E]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift e (Finset.mem_filter.mp he).2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledAnchorMatchingCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def scheduledBulkAnchorCode (n : ℕ) {m : ℕ}
    (x : Fin (2 ^ n) × Fin m) : Fin n → ℤ × ℤ :=
  finiteAnchorCode (fun _ => 1) (scheduledPathEnumeration n x.1)


def PreservesScheduledAnchorCode {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n)) : Prop :=
  ∀ x, scheduledBulkAnchorCode n
    (separatedMatchingLeft (scheduledSeparatedMatching role n m word e) x) =
      scheduledBulkAnchorCode n x

theorem card_scheduled_bulk_anchor_matching (n m : ℕ) :
    Fintype.card (PartitionMatching (@scheduledBulkAnchorCode n m)
      (@scheduledBulkAnchorCode n m)) ≤ (2 * m) ^ (2 ^ n * m) := by
  let g := (scheduledPathEnumeration n).prodCongr (Equiv.refl (Fin m))
  let f : PartitionMatching (@scheduledBulkAnchorCode n m) (@scheduledBulkAnchorCode n m) →
      PartitionMatching (fun x : (Fin n → Bool) × Fin m => finiteAnchorCode (fun _ => 1) x.1)
        (fun x : (Fin n → Bool) × Fin m => finiteAnchorCode (fun _ => 1) x.1) :=
    fun e => ⟨(g.symm.trans e.val).trans g, by
      intro x
      have h := e.property (g.symm x)
      simpa [scheduledBulkAnchorCode, g] using h⟩
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h := congrArg (fun z => g.symm (z.val (g x))) he
    simpa only [f, Equiv.trans_apply, Equiv.symm_apply_apply] using h
  exact (Fintype.card_le_of_injective f hf).trans
    (card_anchor_matching_le (fun _ => 1) (fun _ => Or.inl rfl))

theorem scheduled_anchor_matching_count {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) :
    Fintype.card {e : PartitionMatching (scheduledBulkLabel role n)
      (scheduledBulkLabel role n) // PreservesScheduledAnchorCode role n m word e} ≤
      (2 * m) ^ (2 ^ n * m) * (Fintype.card (ScheduledNonbulkH role n)).factorial := by
  let f : {e : PartitionMatching (scheduledBulkLabel role n) (scheduledBulkLabel role n) //
      PreservesScheduledAnchorCode role n m word e} →
      PartitionMatching (@scheduledBulkAnchorCode n m) (@scheduledBulkAnchorCode n m) ×
        Equiv.Perm (ScheduledNonbulkH role n) :=
    fun e => (⟨separatedMatchingLeft (scheduledSeparatedMatching role n m word e.val), e.property⟩,
      separatedMatchingRight (scheduledSeparatedMatching role n m word e.val))
  have hf : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    apply scheduledSeparatedMatching_injective role n m word
    apply separatedMatching_pair_injective
    have hl : separatedMatchingLeft (scheduledSeparatedMatching role n m word e.val) =
        separatedMatchingLeft (scheduledSeparatedMatching role n m word e'.val) :=
      congrArg (fun z => z.1.val) h
    have hr : separatedMatchingRight (scheduledSeparatedMatching role n m word e.val) =
        separatedMatchingRight (scheduledSeparatedMatching role n m word e'.val) :=
      congrArg Prod.snd h
    exact Prod.ext hl hr
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_perm] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (card_scheduled_bulk_anchor_matching n m))

noncomputable def scheduledAnchorMatchingSet {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) : Finset (Equiv.Perm (CopyScheduleH role n)) :=
  Finset.univ.image (fun e : {e : PartitionMatching (scheduledBulkLabel role n)
    (scheduledBulkLabel role n) // PreservesScheduledAnchorCode role n m word e} => e.val.val)

theorem scheduledAnchorMatchingSet_card_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) :
    (scheduledAnchorMatchingSet role n m word).card ≤
      (2 * m) ^ (2 ^ n * m) * (Fintype.card (ScheduledNonbulkH role n)).factorial :=
  (Finset.card_image_le.trans_eq (by simp)).trans (scheduled_anchor_matching_count role n m word)

@[simp] theorem mem_scheduledAnchorMatchingSet {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e : Equiv.Perm (CopyScheduleH role n)) :
    e ∈ scheduledAnchorMatchingSet role n m word ↔
      ∃ h : ∀ x, scheduledBulkLabel role n (e x) = scheduledBulkLabel role n x,
        PreservesScheduledAnchorCode role n m word ⟨e, h⟩ := by
  simp only [scheduledAnchorMatchingSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨f, hf⟩, hc⟩, rfl⟩
    exact ⟨hf, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨⟨e, h⟩, hc⟩, rfl⟩

theorem scheduledAnchorMatchingSet_subset {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) :
    scheduledAnchorMatchingSet role n m word ⊆ cellPreservingMatchings (scheduledBulkLabel role n) := by
  intro e he
  obtain ⟨h, _⟩ := (mem_scheduledAnchorMatchingSet role n m word e).mp he
  exact (mem_cellPreservingMatchings _ _).mpr h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledAnchorHarmonicBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem anchor_harmonic_entropy (r m : ℕ) (L z : ℝ)
    (hL : 0 < L) (hz : 0 < z) (hm : (m : ℝ) ≤ z * L) :
    ((2 * m : ℕ) : ℝ) ^ (r * m) * (L⁻¹) ^ (r * m) ≤
      Real.exp ((Real.log 2 + Real.log z) * (r * m : ℕ)) := by
  have hratio : (m : ℝ) * L⁻¹ ≤ z := by
    have hh := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hL.le)
    simpa only [mul_assoc, mul_inv_cancel₀ hL.ne', mul_one] using hh
  have hbase : ((2 * m : ℕ) : ℝ) * L⁻¹ ≤ 2 * z := by
    push_cast
    nlinarith
  calc
    _ = (((2 * m : ℕ) : ℝ) * L⁻¹) ^ (r * m) := (mul_pow _ _ _).symm
    _ ≤ (2 * z) ^ (r * m) := pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by
      rw [← Real.exp_log (show 0 < 2 * z by positivity), ← Real.exp_nat_mul,
        Real.log_mul (by norm_num) hz.ne']
      congr 1
      ring

theorem scheduled_anchor_harmonic_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word})
    (mass : CopyScheduleH role n → ℝ) (L z : ℝ) (hL : 0 < L) (hz : 0 < z)
    (hm : (m : ℝ) ≤ z * L) (hmass : ∀ h, 0 < mass h)
    (hbulk : ∀ x, L ≤ mass (scheduledBulkCoordinates role n m word x).val) :
    ((scheduledAnchorMatchingSet role n m word).card : ℝ) * (∏ h, (mass h)⁻¹) ≤
      (Fintype.card (ScheduledNonbulkH role n)).factorial *
        (∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹) *
        Real.exp ((Real.log 2 + Real.log z) * (2 ^ n * m : ℕ)) := by
  let R : ℝ := ∏ h : ScheduledNonbulkH role n, (mass h.val)⁻¹
  have hR : 0 ≤ R := Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h.val)).le)
  have hc : ((scheduledAnchorMatchingSet role n m word).card : ℝ) ≤
      ((2 * m : ℕ) : ℝ) ^ (2 ^ n * m) *
        (Fintype.card (ScheduledNonbulkH role n)).factorial := by
    exact_mod_cast scheduledAnchorMatchingSet_card_le role n m word
  have hp := scheduled_harmonic_normalization_bound role n m word mass L hL hmass hbulk
  calc
    _ ≤ (((2 * m : ℕ) : ℝ) ^ (2 ^ n * m) *
        (Fintype.card (ScheduledNonbulkH role n)).factorial) *
        ((L⁻¹) ^ (2 ^ n * m) * R) :=
      mul_le_mul hc hp (Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h)).le)) (by positivity)
    _ = (Fintype.card (ScheduledNonbulkH role n)).factorial * R *
        (((2 * m : ℕ) : ℝ) ^ (2 ^ n * m) * (L⁻¹) ^ (2 ^ n * m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (anchor_harmonic_entropy (2 ^ n) m L z hL hz hm)
      (mul_nonneg (by positivity) hR)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedCharacterTargetCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def fixedTargetCells {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (i : Σ j, Fin (w j).indices.length) : Finset ℕ :=
  (w i.1).cell ((w i.1).indices.get i.2)

theorem fixedTargetCells_subset {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (i : Σ j, Fin (w j).indices.length) : fixedTargetCells w i ⊆ P :=
  (w i.1).cell_subset _

theorem fixedTargetCells_mass {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) (hc : 0 < c) (hδ : 0 < δ)
    (β L : ℝ) (hU : U ≤ β * L) (hL : 5 * (k : ℝ) - Real.log (δ * c / 32) ≤ L)
    (i : Σ j, Fin (w j).indices.length) :
    Real.exp (-(β + 1) * L) ≤ ∑ p ∈ fixedTargetCells w i, (p : ℝ)⁻¹ :=
  (w i.1).cell_mass_exponential hc hδ β L hU hL _ (List.get_mem _ _)


theorem fixedTargetCells_unrotated_mean {P : Finset ℕ} {F G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T S : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (v : ∀ j, CharacterTargetWord P (fun p => ζ * G p) c δ U k (S j))
    (hdata : ∀ j, (v j).indices = (w j).indices ∧
      ∀ h, (v j).cell h = (w j).cell h)
    (i : Σ j, Fin (w j).indices.length) :
    δ / 2 ≤ ‖∑ p : P, (primeSubsetPrior P (fixedTargetCells w i) p : ℂ) * G p‖ := by
  have hmem : (w i.1).indices.get i.2 ∈ (v i.1).indices := by
    rw [(hdata i.1).1]
    exact List.get_mem _ _
  have hm := (v i.1).cell_unrotated_mean ζ hζ _ hmem
  rw [(hdata i.1).2] at hm
  exact hm

theorem fixedTargetCells_product_bounds {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j)) (E : ℝ)
    (hE : ∀ j, 64 / (δ * c) + (w j).indices.length ≤ E) (j : Option (Fin k)) :
    Real.exp (T j - E) ≤
      (∏ i : Fin (w j).indices.length, primeCellLower ((w j).indices.get i) : ℕ) ∧
    (∏ i : Fin (w j).indices.length, primeCellUpper ((w j).indices.get i) : ℕ) ≤
      Real.exp (T j + E) :=
  list_primeCell_target_products (w j).indices (T j) (64 / (δ * c)) E (w j).error.le (hE j)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorMatchingCount.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

def PreservesSelectedAnchorCode {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : PartitionMatching (selectedBulkLabel role n m bulk hbulk) (selectedBulkLabel role n m bulk hbulk)) : Prop :=
  ∀ x, scheduledBulkAnchorCode n
    (separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk e) x) =
      scheduledBulkAnchorCode n x

theorem selected_anchor_matching_count {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    Fintype.card {e : PartitionMatching (selectedBulkLabel role n m bulk hbulk)
      (selectedBulkLabel role n m bulk hbulk) // PreservesSelectedAnchorCode role n m bulk hbulk e} ≤
      (2 * m) ^ (2 ^ n * m) * (Fintype.card (SelectedNonbulkH role n m bulk hbulk)).factorial := by
  let f : {e : PartitionMatching (selectedBulkLabel role n m bulk hbulk) (selectedBulkLabel role n m bulk hbulk) //
      PreservesSelectedAnchorCode role n m bulk hbulk e} →
      PartitionMatching (@scheduledBulkAnchorCode n m) (@scheduledBulkAnchorCode n m) ×
        Equiv.Perm (SelectedNonbulkH role n m bulk hbulk) :=
    fun e => (⟨separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk e.val), e.property⟩,
      separatedMatchingRight (selectedSeparatedMatching role n m bulk hbulk e.val))
  have hf : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    apply selectedSeparatedMatching_injective role n m bulk hbulk
    apply separatedMatching_pair_injective
    have hl : separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk e.val) =
        separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk e'.val) :=
      congrArg (fun z => z.1.val) h
    have hr : separatedMatchingRight (selectedSeparatedMatching role n m bulk hbulk e.val) =
        separatedMatchingRight (selectedSeparatedMatching role n m bulk hbulk e'.val) :=
      congrArg Prod.snd h
    exact Prod.ext hl hr
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_perm] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (card_scheduled_bulk_anchor_matching n m))

noncomputable def selectedAnchorMatchingSet {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) : Finset (Equiv.Perm (CopyScheduleH role n)) :=
  Finset.univ.image (fun e : {e : PartitionMatching (selectedBulkLabel role n m bulk hbulk)
    (selectedBulkLabel role n m bulk hbulk) // PreservesSelectedAnchorCode role n m bulk hbulk e} => e.val.val)

theorem selectedAnchorMatchingSet_card_le {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    (selectedAnchorMatchingSet role n m bulk hbulk).card ≤
      (2 * m) ^ (2 ^ n * m) * (Fintype.card (SelectedNonbulkH role n m bulk hbulk)).factorial :=
  (Finset.card_image_le.trans_eq (by simp)).trans (selected_anchor_matching_count role n m bulk hbulk)

@[simp] theorem mem_selectedAnchorMatchingSet {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) (e : Equiv.Perm (CopyScheduleH role n)) :
    e ∈ selectedAnchorMatchingSet role n m bulk hbulk ↔
      ∃ h : ∀ x, selectedBulkLabel role n m bulk hbulk (e x) = selectedBulkLabel role n m bulk hbulk x,
        PreservesSelectedAnchorCode role n m bulk hbulk ⟨e, h⟩ := by
  simp only [selectedAnchorMatchingSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨f, hf⟩, hc⟩, rfl⟩
    exact ⟨hf, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨⟨e, h⟩, hc⟩, rfl⟩

theorem selectedAnchorMatchingSet_subset {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    selectedAnchorMatchingSet role n m bulk hbulk ⊆ cellPreservingMatchings (selectedBulkLabel role n m bulk hbulk) := by
  intro e he
  obtain ⟨h, _⟩ := (mem_selectedAnchorMatchingSet role n m bulk hbulk e).mp he
  exact (mem_cellPreservingMatchings _ _).mpr h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorHarmonicBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selected_harmonic_normalization_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hrole : ∀ i, role (bulk i) = .word)
    (mass : CopyScheduleH role n → ℝ) (L : ℝ) (hL : 0 < L)
    (hmass : ∀ h, 0 < mass h)
    (hbulk : ∀ x, L ≤ mass (selectedBulkCoordinates role n m bulk hrole x).val) :
    (∏ h, (mass h)⁻¹) ≤ (L⁻¹) ^ (2 ^ n * m) *
      ∏ h : SelectedNonbulkH role n m bulk hrole, (mass h.val)⁻¹ := by
  rw [← Equiv.prod_comp (selectedSplitHCoordinates role n m bulk hrole), Fintype.prod_sum_type]
  change (∏ x : Fin (2 ^ n) × Fin m, (mass (selectedBulkCoordinates role n m bulk hrole x).val)⁻¹) *
      (∏ h : SelectedNonbulkH role n m bulk hrole, (mass h.val)⁻¹) ≤ _
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h.val)).le))
  calc
    _ ≤ ∏ _x : Fin (2 ^ n) × Fin m, L⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro x _; exact (inv_pos.mpr (hmass _)).le
      · intro x _; simpa only [one_div] using one_div_le_one_div_of_le hL (hbulk x)
    _ = _ := by simp

theorem selected_anchor_harmonic_bound {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hrole : ∀ i, role (bulk i) = .word)
    (mass : CopyScheduleH role n → ℝ) (L z : ℝ) (hL : 0 < L) (hz : 0 < z)
    (hm : (m : ℝ) ≤ z * L) (hmass : ∀ h, 0 < mass h)
    (hbulk : ∀ x, L ≤ mass (selectedBulkCoordinates role n m bulk hrole x).val) :
    ((selectedAnchorMatchingSet role n m bulk hrole).card : ℝ) * (∏ h, (mass h)⁻¹) ≤
      (Fintype.card (SelectedNonbulkH role n m bulk hrole)).factorial *
        (∏ h : SelectedNonbulkH role n m bulk hrole, (mass h.val)⁻¹) *
        Real.exp ((Real.log 2 + Real.log z) * (2 ^ n * m : ℕ)) := by
  let R : ℝ := ∏ h : SelectedNonbulkH role n m bulk hrole, (mass h.val)⁻¹
  have hR : 0 ≤ R := Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h.val)).le)
  have hc : ((selectedAnchorMatchingSet role n m bulk hrole).card : ℝ) ≤
      ((2 * m : ℕ) : ℝ) ^ (2 ^ n * m) *
        (Fintype.card (SelectedNonbulkH role n m bulk hrole)).factorial := by
    exact_mod_cast selectedAnchorMatchingSet_card_le role n m bulk hrole
  have hp := selected_harmonic_normalization_bound role n m bulk hrole mass L hL hmass hbulk
  calc
    _ ≤ (((2 * m : ℕ) : ℝ) ^ (2 ^ n * m) *
        (Fintype.card (SelectedNonbulkH role n m bulk hrole)).factorial) *
        ((L⁻¹) ^ (2 ^ n * m) * R) :=
      mul_le_mul hc hp (Finset.prod_nonneg (fun h _ => (inv_pos.mpr (hmass h)).le)) (by positivity)
    _ = (Fintype.card (SelectedNonbulkH role n m bulk hrole)).factorial * R *
        (((2 * m : ℕ) : ℝ) ^ (2 ^ n * m) * (L⁻¹) ^ (2 ^ n * m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (anchor_harmonic_entropy (2 ^ n) m L z hL hz hm)
      (mul_nonneg (by positivity) hR)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorProductBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem selected_anchor_diagonal_on_product {I D R : Type*}
    [Fintype I] [Fintype D] [Fintype R]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n m : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (hκ : ∀ i p, ‖κ i p‖ ≤ 1) (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d d', root d = root d' ↔ frequencyRoot n (hist d) = frequencyRoot n (hist d'))
    (bulk : Fin m ↪ (Σ a, Fin (size a)))
    (hrole : ∀ i, role (bulk i).1 = .word)
    (lo hi : I → ℕ) (hranges : ranges = atomIntervalRanges role lo hi)
    (a b : ℕ) (ha : 0 < a) (gap E L z : ℝ)
    (hlower : 0 < ∏ h : CopyScheduleH role n, (lo (copyScheduleOrigin n h.val) : ℝ))
    (hgap : Real.exp gap * (b : ℝ) ≤ ∏ h : CopyScheduleH role n, (lo (copyScheduleOrigin n h.val) : ℝ))
    (hL : 0 < L) (hz : 0 < z) (hm : (m : ℝ) ≤ z * L)
    (hmass : ∀ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
      0 < ∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)
    (hbulk : ∀ x, L ≤ ∑ p ∈ Q (copyScheduleOrigin n
      (selectedBulkCoordinates (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole x).val.val),
        (p : ℝ)⁻¹)
    (henergy : ∀ M ∈ Finset.Icc a b,
      constituentHistoryEnergy role size n P Q childBound pivotBound ranges leaf hist M ≤
        Real.exp E) :
    (∑ M ∈ Finset.Icc a b,
      (constituentMatchingFamily role size χ κ pivot n P hP Q childBound pivotBound ranges
        leaf hist (selectedAnchorMatchingSet
          (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole) M).re) ≤
      Real.exp (-gap) *
        (Fintype.card (SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole)).factorial *
        (∏ h : SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole,
          (∑ p ∈ Q (copyScheduleOrigin n h.val.val), (p : ℝ)⁻¹)⁻¹) *
        Real.exp ((Real.log 2 + Real.log z) * (2 ^ n * m : ℕ) + E) := by
  have h₁ := constituentMatchingFamily_interval_on_product role size χ κ pivot n P hP Q
    childBound pivotBound ranges leaf hist hκ hhist root hroot
    (selectedAnchorMatchingSet (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole)
    a b ha gap (Real.exp E) (∏ h : CopyScheduleH role n, (lo (copyScheduleOrigin n h.val) : ℝ))
    (Real.exp_pos _).le hlower hgap (by
      intro M _ u l d hw
      subst ranges
      have hb := (fullAtomTransferWeight_inserted_H_product_bounds role size n
        childBound pivotBound lo hi leaf (hist d) (fun h => (l h : ℕ))
        (fun y => (u y : ℕ)) M hw).1
      exact_mod_cast hb) henergy
  have h₂ := selected_anchor_harmonic_bound
    (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole
    (fun h => ∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)
    L z hL hz hm hmass hbulk
  calc
    _ ≤ _ := h₁
    _ = Real.exp (-gap) *
        (((selectedAnchorMatchingSet
          (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole).card : ℝ) *
          (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
            (∑ p ∈ Q (copyScheduleOrigin n h.val), (p : ℝ)⁻¹)⁻¹) *
          Real.exp E) := by ring
    _ ≤ Real.exp (-gap) *
        (((Fintype.card (SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole)).factorial *
          (∏ h : SelectedNonbulkH (fun i : Σ a, Fin (size a) => role i.1) n m bulk hrole,
            (∑ p ∈ Q (copyScheduleOrigin n h.val.val), (p : ℝ)⁻¹)⁻¹) *
          Real.exp ((Real.log 2 + Real.log z) * (2 ^ n * m : ℕ))) *
          Real.exp E) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledDiagonalDecomposition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem scheduledConstituentDiagonal_split {I K : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (lo hi : I → ℕ) (V pivotBound : ℕ → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p)
    (p : I) (j : ℕ)
    (label : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) j → K)
    (hdisjoint : ∀ a b, label a ≠ label b →
      Disjoint (Q (copyScheduleOrigin j a.val)) (Q (copyScheduleOrigin j b.val)))
    (hzero : ∀ x, fullAtomTransferWeight role V pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hlarge : ∀ q ∈ P, V j < q)
    (S : Finset (Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) j)))
    (hS : S ⊆ cellPreservingMatchings label) :
    scheduledConstituentDiagonal role size χ κ pivot P hP Q lo hi V pivotBound leaf center p j =
      (∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily role size χ κ pivot j P hP Q V pivotBound
          (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V j) S M).re) +
      ∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily role size χ κ pivot j P hP Q V pivotBound
          (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V j)
          (cellPreservingMatchings label \ S) M).re := by
  have hsmall (d : ScheduledFrequencyIndex V j) (q : ℕ) (hq : q ∈ P) :
      (frequencyRoot j (scheduledFrequencyHistory V j d)).natAbs < q :=
    (scheduledFrequencyHistory_root_bound V j d).trans_lt (hlarge q hq)
  have hM (M : ℕ) := congrArg Complex.re
    (constituentPivotDiagonal_average_split role size χ κ pivot j P hP Q V pivotBound
      (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V j)
      label hdisjoint center M hzero hsmall S hS)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re] at hM
  unfold scheduledConstituentDiagonal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hM]
  exact Finset.sum_add_distrib

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedAnchorDiagonalSplit.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selectedAnchorMatchingSet_zero {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word) :
    selectedAnchorMatchingSet role 0 m bulk hbulk =
      cellPreservingMatchings (selectedBulkLabel role 0 m bulk hbulk) := by
  apply Finset.Subset.antisymm (selectedAnchorMatchingSet_subset role 0 m bulk hbulk)
  intro e he
  apply (mem_selectedAnchorMatchingSet role 0 m bulk hbulk e).mpr
  refine ⟨(mem_cellPreservingMatchings _ _).mp he, ?_⟩
  intro x
  funext i
  exact Fin.elim0 i

theorem selected_anchor_diagonal_split {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (lo hi : I → ℕ) (V pivotBound : ℕ → ℕ)
    (leaf : ScheduleAtomState role → ℤ → ℂ) (center : ∀ p : ℕ, ZMod p)
    (p : I) (n m : ℕ)
    (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, role (bulk i).1 = .word)
    (hdisjoint : ∀ a b : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n,
      selectedBulkLabel _ n m bulk hbulk a ≠ selectedBulkLabel _ n m bulk hbulk b →
      Disjoint (Q (copyScheduleOrigin n a.val)) (Q (copyScheduleOrigin n b.val)))
    (hzero : ∀ x, fullAtomTransferWeight role V pivotBound
      (atomIntervalRanges role lo hi) leaf 0 x (0 : ℤ) = 0)
    (hlarge : ∀ q ∈ P, V n < q) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let A := selectedAnchorMatchingSet ρ n m bulk hbulk
    let B := cellPreservingMatchings (selectedBulkLabel ρ n m bulk hbulk) \ A
    scheduledConstituentDiagonal role size χ κ pivot P hP Q lo hi V pivotBound leaf center p n =
      (∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily role size χ κ pivot n P hP Q V pivotBound
          (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V n) A M).re) +
      ∑ M ∈ Finset.Icc (lo p) (hi p),
        (constituentMatchingFamily role size χ κ pivot n P hP Q V pivotBound
          (atomIntervalRanges role lo hi) leaf (scheduledFrequencyHistory V n) B M).re := by
  exact scheduledConstituentDiagonal_split role size χ κ pivot P hP Q lo hi V pivotBound leaf center p n
    (selectedBulkLabel _ n m bulk hbulk) hdisjoint hzero hlarge _
    (selectedAnchorMatchingSet_subset _ n m bulk hbulk)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedNonanchorWitness.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem scheduled_matched_code_prime_ranges_at {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (small large : Fin (n + 1) → I)
    (hsmall : ∀ j, role (small j) = .anchor j) (hlarge : ∀ j, role (large j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (i i' : I) (hi : role i = .word) (hi' : role i' = .word)
    (t t' : Fin (n + 1) → Bool) (h : CopyScheduleH role (n + 1))
    (hh : h.val = copySchedulePath (n + 1) t i)
    (hh' : (e.symm h).val = copySchedulePath (n + 1) t' i')
    (hcode : finiteAnchorCode (fun _ => 1) t ≠ finiteAnchorCode (fun _ => 1) t')
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (Q₀ : I → Finset ℕ)
    (hχsmall : ∀ j q, q ∈ Q₀ (small j) → χ (small j) q ^ 2 ≠ 1)
    (hχword : ∀ q ∈ Q₀ i, χ i q ^ 2 ≠ 1)
    (ℓs ℓw : ℝ) (Bs Bw Aw Ew Aa Ea : ℕ)
    (hsmallrange : ∀ j q, q ∈ Q₀ (small j) → ℓs ≤ (q : ℝ) ∧ q ≤ Bs)
    (hwordrange : ∀ p ∈ Q₀ i,
      (ℓw ≤ (p : ℝ) ∧ p ≤ Bw) ∧ (2 * Aw ≤ p ∧ p ≤ Ew))
    (hlargerange : ∀ j p, p ∈ Q₀ (large j) → 2 * Aa ≤ p ∧ p ≤ Ea) :
    let χR := scheduledRetainedCharacters role χ (n + 1)
    let Q := Sum.elim (fun h : CopyScheduleH role (n + 1) => Q₀ (copyScheduleOrigin (n + 1) h.val))
      (fun y : CopyScheduleY role (n + 1) => Q₀ (copyScheduleOrigin (n + 1) y.val))
    let G := scheduledMatchedGraph role pivot (n + 1) e
    ∃ a b : CopyScheduleH role (n + 1) ⊕ CopyScheduleY role (n + 1),
      a ≠ b ∧ (G a a = 0 ∧ G b b = 0) ∧ G b a = 0 ∧
      (∀ q ∈ Q a, χR a q ^ G a b ≠ 1) ∧
      (((∀ q ∈ Q a, ℓs ≤ (q : ℝ) ∧ q ≤ Bs) ∧ (∀ p ∈ Q b, 2 * Aw ≤ p ∧ p ≤ Ew)) ∨
       ((∀ q ∈ Q a, ℓw ≤ (q : ℝ) ∧ q ≤ Bw) ∧ (∀ p ∈ Q b, 2 * Aa ≤ p ∧ p ≤ Ea))) := by
  intro χR Q G
  obtain ⟨j, sign, hedge⟩ := scheduledMatchedGraph_changed_code_split role pivot n e small large
    hsmall hlarge hp i i' hi hi' t t' h hh hh' hcode
  let a := scheduledPastAnchor role n (small j) j (hsmall j) sign
  let a' := scheduledPastAnchor role n (large j) j (hlarge j) sign
  have hwo : copyScheduleOrigin (n + 1) h.val = i := by rw [hh, copyScheduleOrigin_path]
  have hQs : Q (.inr a) = Q₀ (small j) := by
    change Q₀ (copyScheduleOrigin (n + 1) (copyScheduleAnchor (n + 1) j sign (small j))) = _
    rw [copyScheduleOrigin_anchor]
  have hQa : Q (.inr a') = Q₀ (large j) := by
    change Q₀ (copyScheduleOrigin (n + 1) (copyScheduleAnchor (n + 1) j sign (large j))) = _
    rw [copyScheduleOrigin_anchor]
  have hQw : Q (.inl h) = Q₀ i := by change Q₀ (copyScheduleOrigin (n + 1) h.val) = _; rw [hwo]
  have hχs : χR (.inr a) = χ (small j) := by
    change χ (copyScheduleOrigin (n + 1) (copyScheduleAnchor (n + 1) j sign (small j))) = _
    rw [copyScheduleOrigin_anchor]
  have hχw : χR (.inl h) = χ i := by change χ (copyScheduleOrigin (n + 1) h.val) = _; rw [hwo]
  rcases hedge with hedge | hedge
  · refine ⟨.inr a, .inl h, by simp, ⟨scheduledMatchedGraph_self _ _ _ _ _,
        scheduledMatchedGraph_self _ _ _ _ _⟩, hedge.2, ?_, Or.inl ?_⟩
    · intro q hq
      rw [hχs]
      exact signed_square_nonprincipal _ (hχsmall j q (hQs ▸ hq)) _ hedge.1
    · constructor
      · rw [hQs]
        exact hsmallrange j
      · rw [hQw]
        exact fun p hp => (hwordrange p hp).2
  · refine ⟨.inl h, .inr a', by simp, ⟨scheduledMatchedGraph_self _ _ _ _ _,
        scheduledMatchedGraph_self _ _ _ _ _⟩, hedge.2, ?_, Or.inr ?_⟩
    · intro q hq
      rw [hχw]
      exact signed_square_nonprincipal _ (hχword q (hQw ▸ hq)) _ hedge.1
    · constructor
      · rw [hQw]
        exact fun p hp => (hwordrange p hp).1
      · rw [hQa]
        exact hlargerange j

theorem selected_nonanchor_matching_witness {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : Equiv.Perm (CopyScheduleH role n))
    (he : e ∈ cellPreservingMatchings (selectedBulkLabel role n m bulk hbulk) \
      selectedAnchorMatchingSet role n m bulk hbulk) :
    ∃ (i i' : Fin m) (t t' : Fin n → Bool) (h : CopyScheduleH role n),
      h.val = copySchedulePath n t (bulk i) ∧
      (e.symm h).val = copySchedulePath n t' (bulk i') ∧
      finiteAnchorCode (fun _ => 1) t ≠ finiteAnchorCode (fun _ => 1) t' := by
  obtain ⟨hlabel, hn⟩ := Finset.mem_sdiff.mp he
  have hl := (mem_cellPreservingMatchings _ _).mp hlabel
  let e₀ : PartitionMatching (selectedBulkLabel role n m bulk hbulk)
      (selectedBulkLabel role n m bulk hbulk) := ⟨e, hl⟩
  have hncode : ¬ PreservesSelectedAnchorCode role n m bulk hbulk e₀ := by
    intro hc
    exact hn ((mem_selectedAnchorMatchingSet role n m bulk hbulk e).mpr ⟨hl, hc⟩)
  obtain ⟨x, hx⟩ := not_forall.mp hncode
  let f := separatedMatchingLeft (selectedSeparatedMatching role n m bulk hbulk e₀)
  let h := selectedBulkH role n m bulk hbulk (f x)
  have heh : e.symm h = selectedBulkH role n m bulk hbulk x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (selectedBulkMatching_slot role n m bulk hbulk e₀ x).symm
  refine ⟨(f x).2, x.2, scheduledPathEnumeration n (f x).1,
    scheduledPathEnumeration n x.1, h, rfl, ?_, hx⟩
  rw [heh]
  rfl


theorem selected_nonanchor_prime_ranges {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (pivot : ℕ → I) (n m : ℕ)
    (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : Equiv.Perm (CopyScheduleH role (n + 1)))
    (he : e ∈ cellPreservingMatchings (selectedBulkLabel role (n + 1) m bulk hbulk) \
      selectedAnchorMatchingSet role (n + 1) m bulk hbulk)
    (small large : Fin (n + 1) → I)
    (hsmall : ∀ j, role (small j) = .anchor j) (hlarge : ∀ j, role (large j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (Q₀ : I → Finset ℕ)
    (hχsmall : ∀ j q, q ∈ Q₀ (small j) → χ (small j) q ^ 2 ≠ 1)
    (hχbulk : ∀ i q, q ∈ Q₀ (bulk i) → χ (bulk i) q ^ 2 ≠ 1)
    (ℓs ℓw : ℝ) (Bs Bw Aw Ew Aa Ea : ℕ)
    (hsmallrange : ∀ j q, q ∈ Q₀ (small j) → ℓs ≤ (q : ℝ) ∧ q ≤ Bs)
    (hbulkrange : ∀ i p, p ∈ Q₀ (bulk i) →
      (ℓw ≤ (p : ℝ) ∧ p ≤ Bw) ∧ (2 * Aw ≤ p ∧ p ≤ Ew))
    (hlargerange : ∀ j p, p ∈ Q₀ (large j) → 2 * Aa ≤ p ∧ p ≤ Ea) :
    let χR := scheduledRetainedCharacters role χ (n + 1)
    let Q := Sum.elim (fun h : CopyScheduleH role (n + 1) => Q₀ (copyScheduleOrigin (n + 1) h.val))
      (fun y : CopyScheduleY role (n + 1) => Q₀ (copyScheduleOrigin (n + 1) y.val))
    let G := scheduledMatchedGraph role pivot (n + 1) e
    ∃ a b : CopyScheduleH role (n + 1) ⊕ CopyScheduleY role (n + 1),
      a ≠ b ∧ (G a a = 0 ∧ G b b = 0) ∧ G b a = 0 ∧
      (∀ q ∈ Q a, χR a q ^ G a b ≠ 1) ∧
      (((∀ q ∈ Q a, ℓs ≤ (q : ℝ) ∧ q ≤ Bs) ∧ (∀ p ∈ Q b, 2 * Aw ≤ p ∧ p ≤ Ew)) ∨
       ((∀ q ∈ Q a, ℓw ≤ (q : ℝ) ∧ q ≤ Bw) ∧ (∀ p ∈ Q b, 2 * Aa ≤ p ∧ p ≤ Ea))) := by
  obtain ⟨i, i', t, t', h, hh, hh', hc⟩ :=
    selected_nonanchor_matching_witness role (n + 1) m bulk hbulk e he
  exact scheduled_matched_code_prime_ranges_at role pivot n e small large hsmall hlarge hp
    (bulk i) (bulk i') (hbulk i) (hbulk i') t t' h hh hh' hc χ Q₀ hχsmall (hχbulk i)
    ℓs ℓw Bs Bw Aw Ew Aa Ea hsmallrange (hbulkrange i) hlargerange

end Ostmann

end OAI

end
