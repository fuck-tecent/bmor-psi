import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTwoCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledPrimePhase

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HarmonicBoxMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem pageAtModulus_one (z : Option PrimitiveRealZero) : pageAtModulus 1 z = none := by
  cases z with
  | none => rfl
  | some e =>
    simp [pageAtModulus, e.modulus_ne_one]

theorem selectedPrimeLogDensity_one (P : PublishedProgressionInput) (Q a : ℕ) (x : ℝ) :
    selectedPrimeLogDensity P Q 1 a x = x⁻¹ := by
  simp [selectedPrimeLogDensity, primeLogDensity, pageAtModulus_one, pageCoefficient]

theorem primeGiantMeasure_one_mass (P : PublishedProgressionInput) (Q a : ℕ)
    (u v : ℝ) (hu : 0 < u) :
    (primeGiantMeasure P Q 1 a u v).real Set.univ = ∫ x in Set.Ioc u v, (x : ℝ)⁻¹ := by
  rw [primeGiantMeasure, intervalDensityMeasure_mass u v _
    (selectedPrimeLogDensity_integrable P Q 1 a u v hu)
    (selectedPrimeLogDensity_nonneg P Q 1 a u v hu.le)]
  simp only [selectedPrimeLogDensity_one]

theorem bulkCellMixture_mass {C : Type*} [Fintype C]
    (Z : ℝ) (hZ : 0 ≤ Z) (μ : C → Measure ℝ) [∀ c, IsFiniteMeasure (μ c)] :
    (bulkCellMixture Z μ).real Set.univ = Z * ∑ c, (μ c).real Set.univ := by
  have h := (bulkConstant (σ := Unit) 1).average_cellMixture Z hZ μ () (fun _ => 0)
  simp only [bulkConstant_average_one, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at h
  exact_mod_cast h


theorem PublishedProgressionInput.harmonic_box_mass_le_two
    (P : PublishedProgressionInput) {C : Type*} [Fintype C]
    (Q : ℕ) (hQ : 2 ≤ Q) (u v : C → ℝ)
    (hu : ∀ c, 1 ≤ u c) (huv : ∀ c, u c ≤ v c) (hshort : ∀ c, v c ≤ u c + 1)
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hmass : (bulkCellMixture Z (fun c => primeLogCellMeasure 1 0 (u c) (v c))).real Set.univ ≤ 1)
    (herror : Z * ∑ c, bulkPrimeErrorFactor P Q (u c) ≤ 1) :
    Z * ∑ c, ∫ x in Set.Ioc (u c) (v c), (x : ℝ)⁻¹ ≤ 2 := by
  let _ : ∀ c, IsFiniteMeasure (primeGiantMeasure P Q 1 0 (u c) (v c)) :=
    fun c => finite_primeGiantMeasure P Q 1 0 (u c) (v c) (lt_of_lt_of_le zero_lt_one (hu c))
  have h := P.bulk_cell_page_mass_le_two Q hQ (fun _ => 1) (fun _ => 0) u v
    (fun _ => le_refl _) (fun _ => by omega) (fun _ => by simp) hu huv hshort Z hZ hmass herror
  rw [bulkCellMixture_mass Z hZ] at h
  simpa only [primeGiantMeasure_one_mass P Q 0 _ _ (lt_of_lt_of_le zero_lt_one (hu _))] using h

theorem harmonic_box_mass_log (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
    (∫ x in Set.Ioc u v, (x : ℝ)⁻¹) = Real.log (v / u) := by
  rw [← intervalIntegral.integral_of_le huv, integral_inv_of_pos hu (hu.trans_le huv)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalPrimeCellExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem primeSubsetPrior_cell_atom {C : Type*} [Fintype C]
    (P : Finset ℕ) (q : ℕ) (a : C → ℕ) (u v : C → ℝ) (c₀ c : C) (p : P)
    (hsep : ∀ c d, c ≠ d → ¬Nat.ModEq q (a c) (a d) ∨ v c ≤ u d ∨ v d ≤ u c) :
    (∑ t ∈ primeCellSupport q a u v, (t : ℝ)⁻¹)⁻¹ * primeCellAtomWeight q (a c) (u c) (v c) p =
      if primeCellLabel q a u v c₀ p = c then primeSubsetPrior P (primeCellSupport q a u v) p else 0 := by
  have hm : (p : ℕ) ∈ primeLogCellSet q (a c) (u c) (v c) ↔
      (p : ℕ) ∈ primeCellSupport q a u v ∧ primeCellLabel q a u v c₀ p = c := by
    rw [← primeCellLabel_fiber q a u v c₀ hsep c, Finset.mem_filter]
  unfold primeCellAtomWeight primeSubsetPrior
  by_cases hp : (p : ℕ) ∈ primeCellSupport q a u v <;>
    by_cases hc : primeCellLabel q a u v c₀ p = c <;>
      simp [hm, hp, hc, div_eq_mul_inv, mul_comm]

theorem sum_coordinate_delta {J C : Type*} [Fintype J] [Fintype C]
    (label : J → C) (w : J → ℝ) (F : (J → C) → ℂ) :
    (∑ c : J → C, ((∏ j, if label j = c j then w j else 0 : ℝ) : ℂ) * F c) =
      ((∏ j, w j : ℝ) : ℂ) * F label := by
  have hp (c : J → C) : (∏ j, if label j = c j then w j else 0) =
      if label = c then ∏ j, w j else 0 := by
    by_cases hc : label = c
    · subst c; simp
    · obtain ⟨j, hj⟩ : ∃ j, label j ≠ c j := by
        by_contra h
        exact hc (funext fun j => not_not.mp (not_exists.mp h j))
      rw [ite_eq_right hc]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  simp_rw [hp]
  simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]


theorem original_prime_cell_expansion {J C : Type*} [Fintype J] [Fintype C]
    (P : Finset ℕ) (q : J → ℕ) (a : J → C → ℕ) (u v : J → C → ℝ) (c₀ : C)
    (hP : ∀ j, primeCellSupport (q j) (a j) (u j) (v j) ⊆ P)
    (hsep : ∀ j c d, c ≠ d →
      ¬Nat.ModEq (q j) (a j c) (a j d) ∨ v j c ≤ u j d ∨ v j d ≤ u j c)
    (f : (J → C) → BulkIntegrand J) :
    let S := fun j => primeCellSupport (q j) (a j) (u j) (v j)
    let Z := fun j => (∑ p ∈ S j, (p : ℝ)⁻¹)⁻¹
    ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C,
      ∫ y, f c y ∂Measure.pi (fun j => primeLogCellMeasure (q j) (a j (c j)) (u j (c j)) (v j (c j))) =
    ∑ x : J → P, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) *
      f (fun j => primeCellLabel (q j) (a j) (u j) (v j) c₀ (x j)) (fun j => Real.log (x j : ℕ)) := by
  dsimp only
  have hcell (j : J) (c : C) : primeLogCellSet (q j) (a j c) (u j c) (v j c) ⊆ P := by
    intro p hp
    exact hP j (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hp⟩)
  simp_rw [BulkIntegrand.integral_prime_cell_product _ P _ _ _ _ (fun j => hcell j _)]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have hprod (c : J → C) :
      ((∏ j, (∑ p ∈ primeCellSupport (q j) (a j) (u j) (v j), (p : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) *
        (((∏ j, primeCellAtomWeight (q j) (a j (c j)) (u j (c j)) (v j (c j)) (x j) : ℝ) : ℂ) *
          f c (fun j => Real.log (x j : ℕ))) =
      ((∏ j, if primeCellLabel (q j) (a j) (u j) (v j) c₀ (x j) = c j then
        primeSubsetPrior P (primeCellSupport (q j) (a j) (u j) (v j)) (x j) else 0 : ℝ) : ℂ) *
          f c (fun j => Real.log (x j : ℕ)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    exact primeSubsetPrior_cell_atom P (q j) (a j) (u j) (v j) c₀ (c j) (x j) (hsep j)
  simp_rw [hprod]
  exact sum_coordinate_delta _ _ (fun c => f c (fun j => Real.log (x j : ℕ)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalBulkResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem sum_joint_cells_residues {J C R : Type*}
    [Fintype J] [Fintype C] [Fintype R] (F : (J → C × R) → ℂ) :
    (∑ a : J → C × R, F a) =
      ∑ c : J → C, ∑ z : J → R, F (fun j => (c j, z j)) := by
  let e := Equiv.arrowProdEquivProdArrow J (fun _ => C) (fun _ => R)
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type]
  rfl


theorem original_bulk_residue_expansion {J C : Type*} [Fintype J] [Fintype C]
    (P : Finset ℕ) (M : ℕ) [NeZero M] (u v : J → C → ℝ)
    (c₀ : C × (ZMod M)ˣ)
    (hP : ∀ j, primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ P)
    (hsep : ∀ j (c d : C × (ZMod M)ˣ), c ≠ d →
      ¬Nat.ModEq M c.2.val.val d.2.val.val ∨ v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (f : (J → C) → (J → (ZMod M)ˣ) → BulkIntegrand J) :
    let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ p ∈ S j, (p : ℝ)⁻¹)⁻¹
    let label := fun (x : J → P) j => primeCellLabel M
      (fun c : C × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z : J → (ZMod M)ˣ,
      ∫ y, f c z y ∂Measure.pi (fun j => primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j))) =
    ∑ x : J → P, ((∏ j, primeSubsetPrior P (S j) (x j) : ℝ) : ℂ) *
      f (fun j => (label x j).1) (fun j => (label x j).2) (fun j => Real.log (x j : ℕ)) := by
  have h := original_prime_cell_expansion P (fun _ : J => M)
    (fun _ (c : C × (ZMod M)ˣ) => c.2.val.val)
    (fun j c => u j c.1) (fun j c => v j c.1) c₀ hP hsep
    (fun a => f (fun j => (a j).1) (fun j => (a j).2))
  rw [sum_joint_cells_residues] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeBulkInsertion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def primeBulkValues {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) : σ → ℕ :=
  Function.extend slot (fun j => (x j : ℕ)) base

@[simp] theorem primeBulkValues_at {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) (j : J) :
    primeBulkValues base slot x (slot j) = (x j : ℕ) := slot.injective.extend_apply _ _ j

theorem primeBulkValues_off {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) (i : σ) (hi : i ∉ Set.range slot) :
    primeBulkValues base slot x i = base i := Function.extend_apply' _ _ i hi

theorem primeBulkValues_prime {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P)
    (hP : ∀ p ∈ P, p.Prime) (hbase : ∀ i ∉ Set.range slot, (base i).Prime) :
    ∀ i, (primeBulkValues base slot x i).Prime := by
  intro i
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨j, rfl⟩ := hi
    rw [primeBulkValues_at]
    exact hP _ (x j).property
  · rw [primeBulkValues_off base slot x i hi]
    exact hbase i hi

theorem primeBulkValues_injective_iff {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) :
    Function.Injective (primeBulkValues base slot x ∘ slot) ↔ Function.Injective x := by
  simp only [Function.comp_apply, primeBulkValues_at, Function.Injective]
  constructor
  · intro h i j hij
    exact h (congrArg Subtype.val hij)
  · intro h i j hij
    exact h (Subtype.ext hij)


theorem primeBulkValues_cross_of_deleted {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) (S deleted : J → Finset ℕ)
    (hx : ∀ j, (x j : ℕ) ∈ S j \ deleted j)
    (hdeleted : ∀ j i, i ∉ Set.range slot → base i ∈ deleted j) :
    ∀ i k, bulkIndexPredicate slot i ≠ bulkIndexPredicate slot k →
      primeBulkValues base slot x i ≠ primeBulkValues base slot x k := by
  have hc (j : J) (i : σ) (hi : i ∉ Set.range slot) :
      primeBulkValues base slot x (slot j) ≠ primeBulkValues base slot x i := by
    rw [primeBulkValues_at, primeBulkValues_off base slot x i hi]
    intro he
    exact (Finset.mem_sdiff.mp (hx j)).2 (he ▸ hdeleted j i hi)
  intro i k hik
  by_cases hi : i ∈ Set.range slot <;> by_cases hk : k ∈ Set.range slot
  · simp only [bulkIndexPredicate, hi, hk, decide_true, ne_eq, not_true_eq_false] at hik
  · obtain ⟨j, rfl⟩ := hi
    exact hc j k hk
  · obtain ⟨j, rfl⟩ := hk
    exact (hc j i hi).symm
  · simp only [bulkIndexPredicate, hi, hk, decide_false, ne_eq, not_true_eq_false] at hik

theorem primeBulkValues_outside_coprime {σ J : Type*} {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) (S deleted : J → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hx : ∀ j, (x j : ℕ) ∈ S j \ deleted j)
    (outside : List ℕ) (hout : ∀ p ∈ outside, p.Prime)
    (hdeleted : ∀ j p, p ∈ outside → p ∈ deleted j) :
    ∀ j p, p ∈ outside → (primeBulkValues base slot x (slot j)).Coprime p := by
  intro j p hp
  rw [primeBulkValues_at]
  apply (Nat.coprime_primes (hP _ (x j).property) (hout p hp)).mpr
  intro he
  exact (Finset.mem_sdiff.mp (hx j)).2 (he ▸ hdeleted j p hp)

theorem primeBulkValues_cell_label {σ J Cell : Type*} [Fintype Cell] {P : Finset ℕ}
    (base : σ → ℕ) (slot : J ↪ σ) (x : J → P) (q : ℕ) [NeZero q]
    (u v : J → Cell → ℝ) (c₀ : Cell × (ZMod q)ˣ) (deleted : J → Finset ℕ)
    (hx : ∀ j, (x j : ℕ) ∈ primeCellSupport q
      (fun c : Cell × (ZMod q)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) \ deleted j) :
    ∀ j, (primeBulkValues base slot x (slot j) : ZMod q) =
      ((primeCellLabel q (fun c : Cell × (ZMod q)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)).2 : ZMod q) := by
  intro j
  rw [primeBulkValues_at]
  exact unitPrimeCellLabel_lift q (u j) (v j) c₀ (x j) (Finset.mem_sdiff.mp (hx j)).1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FrozenPrimeDeletions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def frozenPrimeDeletions {σ J : Type*} [Fintype σ]
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : {i : σ // i ∉ Set.range slot} => base i) ∪ outside.toFinset

theorem mem_frozenPrimeDeletions_base {σ J : Type*} [Fintype σ]
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ) (i : σ) (hi : i ∉ Set.range slot) :
    base i ∈ frozenPrimeDeletions base slot outside := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

theorem mem_frozenPrimeDeletions_outside {σ J : Type*} [Fintype σ]
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ) (q : ℕ) (hq : q ∈ outside) :
    q ∈ frozenPrimeDeletions base slot outside :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr hq)

theorem frozenPrimeDeletions_card_le {σ J : Type*} [Fintype σ]
    (base : σ → ℕ) (slot : J ↪ σ) (outside : List ℕ) :
    (frozenPrimeDeletions base slot outside).card ≤ Fintype.card σ + outside.length := by
  have h₁ := Finset.card_image_le (s := Finset.univ)
    (f := fun i : {i : σ // i ∉ Set.range slot} => base i)
  have h₂ := Fintype.card_subtype_le (fun i : σ => i ∉ Set.range slot)
  have h₃ := List.toFinset_card_le outside
  have h₄ := Finset.card_union_le
    (Finset.univ.image (fun i : {i : σ // i ∉ Set.range slot} => base i)) outside.toFinset
  simp only [Finset.card_univ] at h₁
  exact h₄.trans (Nat.add_le_add (h₁.trans h₂) h₃)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedBulkPermutation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def selectedBulkPerm {B J : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) : Equiv.Perm B :=
  (selectedIndexEquiv slot).symm.trans
    ((e.sumCongr (Equiv.refl _)).trans (selectedIndexEquiv slot))

@[simp] theorem selectedBulkPerm_bulk {B J : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) (j : J) : selectedBulkPerm slot e (slot j) = slot (e j) := by
  change selectedIndexEquiv slot ((e.sumCongr (Equiv.refl _))
    ((selectedIndexEquiv slot).symm (selectedIndexEquiv slot (.inl j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem selectedBulkPerm_nonbulk {B J : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) (i : B) (hi : i ∉ Set.range slot) :
    selectedBulkPerm slot e i = i := by
  change selectedIndexEquiv slot ((e.sumCongr (Equiv.refl _))
    ((selectedIndexEquiv slot).symm (selectedIndexEquiv slot (.inr ⟨i, hi⟩)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem selectedBulkPerm_symm {B J : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) : (selectedBulkPerm slot e).symm = selectedBulkPerm slot e.symm := by
  ext i
  obtain ⟨j, rfl⟩ := (selectedIndexEquiv slot).surjective i
  cases j <;> simp [selectedBulkPerm]

@[simp] theorem selectedBulkPerm_one {B J : Type*} (slot : J ↪ B) :
    selectedBulkPerm slot 1 = 1 := by
  ext i
  simp [selectedBulkPerm]

@[simp] theorem selectedBulkPerm_mul {B J : Type*} (slot : J ↪ B)
    (e f : Equiv.Perm J) : selectedBulkPerm slot (e * f) =
      selectedBulkPerm slot e * selectedBulkPerm slot f := by
  ext i
  obtain ⟨j, rfl⟩ := (selectedIndexEquiv slot).surjective i
  cases j <;> simp [selectedBulkPerm, Equiv.Perm.mul_apply]

noncomputable def selectedBulkSample {B J A : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) (y : B → A) : B → A := y ∘ (selectedBulkPerm slot e).symm

@[simp] theorem selectedBulkSample_bulk {B J A : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) (y : B → A) (j : J) :
    selectedBulkSample slot e y (slot j) = y (slot (e.symm j)) := by
  simp [selectedBulkSample]

@[simp] theorem selectedBulkSample_nonbulk {B J A : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) (y : B → A) (i : B) (hi : i ∉ Set.range slot) :
    selectedBulkSample slot e y i = y i := by
  simp [selectedBulkSample, hi]

@[simp] theorem selectedBulkSample_one {B J A : Type*} (slot : J ↪ B) (y : B → A) :
    selectedBulkSample slot 1 y = y := by
  simp only [selectedBulkSample, selectedBulkPerm_one]
  rfl

theorem selectedBulkSample_mul {B J A : Type*} (slot : J ↪ B)
    (e f : Equiv.Perm J) (y : B → A) :
    selectedBulkSample slot (e * f) y = selectedBulkSample slot e (selectedBulkSample slot f y) := by
  simp only [selectedBulkSample, selectedBulkPerm_mul]
  rfl

theorem selectedBulkSample_prior {B J A : Type*} [Fintype B]
    (slot : J ↪ B) (e : Equiv.Perm J) (ν : B → A → ℝ)
    (hν : ∀ j k, ν (slot j) = ν (slot k)) (y : B → A) :
    (∏ i, ν i (selectedBulkSample slot e y i)) = ∏ i, ν i (y i) := by
  have hpres (i : B) : ν i = ν ((selectedBulkPerm slot e).symm i) := by
    obtain ⟨j, rfl⟩ := (selectedIndexEquiv slot).surjective i
    cases j with
    | inl j => simpa using hν j (e.symm j)
    | inr i => simp [i.property]
  calc
    _ = ∏ i, ν ((selectedBulkPerm slot e).symm i)
        (y ((selectedBulkPerm slot e).symm i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hpres i]
      rfl
    _ = _ := (selectedBulkPerm slot e).symm.prod_comp (fun i => ν i (y i))

theorem selectedBulkSample_sum {B J A : Type*} [Fintype B] [Fintype A]
    (slot : J ↪ B) (e : Equiv.Perm J) (ν : B → A → ℝ)
    (hν : ∀ j k, ν (slot j) = ν (slot k)) (F : (B → A) → ℂ) :
    (∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * F (selectedBulkSample slot e y)) =
      ∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * F y := by
  have h := (bulkArrayEquiv (A := A) (selectedBulkPerm slot e)).sum_comp
    (fun y => ((∏ i, ν i (y i) : ℝ) : ℂ) * F y)
  change (∑ y, ((∏ i, ν i (selectedBulkSample slot e y i) : ℝ) : ℂ) *
    F (selectedBulkSample slot e y)) = _ at h
  simpa only [selectedBulkSample_prior slot e ν hν] using h

theorem selectedBulkSample_bulk_leaves {B A : Type*} (n m : ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : B → A) :
    treeLeafMap (List.map (selectedBulkSample slot e y)) n (bulkSlotLeaves n m slot) =
      treeLeafMap (List.map y) n (bulkSlotLeaves n m (slot ∘ e.symm)) := by
  simp only [bulkSlotLeaves_map]
  congr 1
  funext j
  exact selectedBulkSample_bulk slot e y j

theorem treeLeafMap_congr_on_slots {B A : Type*} (n : ℕ)
    (small : TreeLeafTuple (List B) n) (x y : B → A)
    (h : ∀ i ∈ flattenMovingSlots n small, x i = y i) :
    treeLeafMap (List.map x) n small = treeLeafMap (List.map y) n small := by
  induction n with
  | zero => exact List.map_congr_left h
  | succ n ih =>
    apply Prod.ext
    · exact ih small.1 (fun i hi => h i (List.mem_append_left _ hi))
    · exact ih small.2 (fun i hi => h i (List.mem_append_right _ hi))

theorem selectedBulkSample_small_leaves {B J A : Type*} (n : ℕ)
    (small : TreeLeafTuple (List B) n) (slot : J ↪ B) (e : Equiv.Perm J) (y : B → A)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot) :
    treeLeafMap (List.map (selectedBulkSample slot e y)) n small =
      treeLeafMap (List.map y) n small :=
  treeLeafMap_congr_on_slots n small _ _ (fun i hi => selectedBulkSample_nonbulk slot e y i (hsmall i hi))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedPivotTuples.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def supportedPivotTuples (P : Finset ℕ) {r : ℕ}
    (Q : Fin r → Finset ℕ) : Finset (Fin r → P) :=
  (Finset.univ.filter Function.Injective).filter (fun x => ∀ i, (x i : ℕ) ∈ Q i)

theorem mem_supportedPivotTuples (P : Finset ℕ) {r : ℕ} (Q : Fin r → Finset ℕ) (x : Fin r → P) :
    x ∈ supportedPivotTuples P Q ↔ Function.Injective x ∧ ∀ i, (x i : ℕ) ∈ Q i := by
  simp only [supportedPivotTuples, Finset.mem_filter, Finset.mem_univ, true_and]

theorem scheduledCurrentAmplitude_restrict_cells {I A Z : Type*}
    [Fintype I] [Fintype A] [Fintype Z]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : I → ℕ → ℂ) (pivot : ℕ → I) (n r : ℕ)
    (e : Fin r ≃ CurrentPivotConstituent role n) (hist : A → FrequencyTree ℤ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : Fin r → Finset ℕ) (S : Finset (Fin r → P))
    (L : A → CopyScheduleH role n → ℕ) (U : Z → CopyScheduleY role n → ℕ)
    [∀ a h, Fact (L a h).Prime] [∀ z y, Fact (U z y).Prime]
    (center : ∀ p : ℕ, ZMod p) (W : Z → ℕ → A → ℂ) (μ : Z → ℝ) :
    scheduledCurrentAmplitude role χ κ pivot n r e hist P hP Q S L U center W μ =
      scheduledCurrentAmplitude role χ κ pivot n r e hist P hP Q
        (S.filter (fun x => ∀ i, (x i : ℕ) ∈ Q i)) L U center W μ := by
  unfold scheduledCurrentAmplitude
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hq : ∀ i, (x i : ℕ) ∈ Q i
  · rw [ite_eq_left hq]
  · rw [ite_eq_right hq]
    have hz : productPrior (fun i => primeSubsetPrior P (Q i)) x = 0 := by
      by_contra hn
      apply hq
      intro i
      exact primeSubsetPrior_support P (Q i) (x i)
        ((Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i))
    simp only [hz, Complex.ofReal_zero, zero_mul]

theorem constituentPrimeGuardedAmplitude_eq_supported_transfer {I D : Type*}
    [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    letI : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
      fun a h => ⟨hP _ (a.1 h).property⟩
    letI : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
      fun u y => ⟨hP _ (u y).property⟩
    constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q childBound pivotBound ranges leaf hist center =
      scheduledCurrentAmplitude ρ χ κ pivot n (size p) (pivotConstituentEquiv role size n p hp hu)
        (fun a => hist a.2) P hP (fun k => Q ⟨p, k⟩) (supportedPivotTuples P (fun k => Q ⟨p, k⟩))
        (fun a h => (a.1 h : ℕ)) (fun u y => (u y : ℕ)) center
        (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist)
        (fun u => ∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
    fun u y => ⟨hP _ (u y).property⟩
  rw [constituentPrimeGuardedAmplitude_eq_transfer role size χ κ pivot n p hp hu]
  apply scheduledCurrentAmplitude_restrict_cells

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPriorBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem constituentTransferWeight_prior_support {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0) :
    ∀ h, (a.1 h : ℕ) ∈ Q (copyScheduleOrigin n h.val) := by
  unfold constituentTransferWeight at hw
  split_ifs at hw
  · have hp := (mul_ne_zero_iff.mp hw).1
    have hp' : (∏ h, primeSubsetPrior P (Q (copyScheduleOrigin n h.val)) (a.1 h)) ≠ 0 := by
      intro hz
      exact hp (by simp only [hz, Complex.ofReal_zero])
    intro h
    exact primeSubsetPrior_support P _ (a.1 h) ((Finset.prod_ne_zero_iff.mp hp') h (Finset.mem_univ h))
  · exact False.elim (hw rfl)

theorem constituentTransferWeight_product_bounds {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (P : Finset ℕ) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D)
    (hw : constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0)
    (lo hi : (Σ i, Fin (size i)) → ℕ)
    (hcell : ∀ i q, q ∈ Q i → lo i ≤ q ∧ q ≤ hi i) :
    (∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n, lo (copyScheduleOrigin n h.val)) ≤
      (∏ h, (a.1 h : ℕ)) ∧
    (∏ h, (a.1 h : ℕ)) ≤
      ∏ h : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n, hi (copyScheduleOrigin n h.val) := by
  have hp := constituentTransferWeight_prior_support role size n P Q childBound pivotBound ranges leaf hist u M a hw
  exact ⟨Finset.prod_le_prod (fun h _ => (hcell _ _ (hp h)).1),
    Finset.prod_le_prod (fun h _ => (hcell _ _ (hp h)).2)⟩

theorem supportedPivotTuples_product_bounds (P : Finset ℕ) {r : ℕ}
    (Q : Fin r → Finset ℕ) (lo hi : Fin r → ℕ)
    (hcell : ∀ i q, q ∈ Q i → lo i ≤ q ∧ q ≤ hi i)
    (x : Fin r → P) (hx : x ∈ supportedPivotTuples P Q) :
    (∏ i, lo i) ≤ (∏ i, (x i : ℕ)) ∧ (∏ i, (x i : ℕ)) ≤ ∏ i, hi i := by
  have hc := (mem_supportedPivotTuples P Q x).mp hx
  exact ⟨Finset.prod_le_prod (fun i _ => (hcell _ _ (hc.2 i)).1),
    Finset.prod_le_prod (fun i _ => (hcell _ _ (hc.2 i)).2)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InsertedConstituentWords.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

abbrev InsertedConstituentVariable {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) :=
  Option (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
    CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n)

def insertedConstituentValues {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) :
    InsertedConstituentVariable role size n → ℕ
  | none => M
  | some (.inl h) => l h
  | some (.inr y) => u y

noncomputable def insertedConstituentWord {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n) :
    List (InsertedConstituentVariable role size n) :=
  match (scheduledPartitionEquiv role n).symm v with
  | .inl _ => [none]
  | .inr (.inl h) => List.ofFn (fun k => some (.inl (constituentH role size n h k)))
  | .inr (.inr y) => List.ofFn (fun k => some (.inr (constituentY role size n y k)))

theorem insertedConstituentWord_prod {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (v : CopyScheduleAtoms role n) :
    ((insertedConstituentWord role size n v).map (insertedConstituentValues role size n M l u)).prod =
      scheduledInsertedAtoms role n M
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun y => ∏ k, u (constituentY role size n y k)) v := by
  obtain ⟨a, rfl⟩ := (scheduledPartitionEquiv role n).surjective v
  rcases a with p | h | y <;>
    simp only [insertedConstituentWord, scheduledInsertedAtoms, Equiv.symm_apply_apply,
      List.map_singleton, List.prod_singleton, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply, insertedConstituentValues]

theorem insertedConstituentWord_length_le {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n S : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S)
    (v : CopyScheduleAtoms role n) : (insertedConstituentWord role size n v).length ≤ S := by
  obtain ⟨a, rfl⟩ := (scheduledPartitionEquiv role n).surjective v
  rcases a with p | h | y
  · simpa only [insertedConstituentWord, Equiv.symm_apply_apply, List.length_singleton] using hS
  · simpa only [insertedConstituentWord, Equiv.symm_apply_apply, List.length_ofFn] using
      hsize (copyScheduleOrigin n h.val)
  · simpa only [insertedConstituentWord, Equiv.symm_apply_apply, List.length_ofFn] using
      hsize (copyScheduleOrigin n y.val)

def insertedConstituentPerm {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) :
    Equiv.Perm (InsertedConstituentVariable role size n) :=
  Equiv.optionCongr (Equiv.sumCongr e (Equiv.refl _))

theorem insertedConstituentValues_perm {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) :
    insertedConstituentValues role size n M l u ∘ insertedConstituentPerm role size n e =
      insertedConstituentValues role size n M (l ∘ e) u := by
  funext v
  rcases v with _ | (h | y) <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InsertedConstituentFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical SchwartzMap FourierTransform

theorem inserted_full_fourier_eq_grouped {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun y => ∏ k, u (constituentY role size n y k))) t =
    groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
      childBound pivotBound ranges ψ X lo hi t (insertedConstituentValues role size n M l u) := by
  rw [groupedFullCoprimeFourierWeight_atom]
  congr 1
  funext v
  exact (insertedConstituentWord_prod role size n M l u v).symm

theorem inserted_full_fourier_permuted {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) :
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, l (e (constituentH role size n h k)))
        (fun y => ∏ k, u (constituentY role size n y k))) t =
    groupedFullCoprimeFourierWeight role n
      (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
      childBound pivotBound ranges ψ X lo hi t (insertedConstituentValues role size n M l u) := by
  rw [groupedFullCoprimeFourierWeight_atom]
  congr 1
  funext v
  rw [List.map_map]
  rw [insertedConstituentValues_perm]
  exact (insertedConstituentWord_prod role size n M (l ∘ e) u v).symm

theorem constituentUnweighted_fourier_eq_grouped {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (a : (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) × D) :
    constituentUnweightedTransferWeight role size n P childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M a =
    if Pairwise (fun i j =>
      (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)) j)) then
      groupedFullCoprimeFourierWeight role n (insertedConstituentWord role size n)
        childBound pivotBound ranges ψ X lo hi (hist a.2)
        (insertedConstituentValues role size n M (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ)))
    else 0 := by
  unfold constituentUnweightedTransferWeight
  rw [inserted_full_fourier_eq_grouped role size n childBound pivotBound ranges ψ X lo hi
    (hist a.2) M (fun h => (a.1 h : ℕ)) (fun y => (u y : ℕ))]

theorem constituentUnweighted_permuted_fourier_eq_grouped {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ) (P : Finset ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) (d : D) :
    constituentUnweightedTransferWeight role size n P childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M (l ∘ e, d) =
    if Pairwise (fun i j =>
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) i).Coprime
        (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) j)) then
      groupedFullCoprimeFourierWeight role n
        (fun v => (insertedConstituentWord role size n v).map (insertedConstituentPerm role size n e))
        childBound pivotBound ranges ψ X lo hi (hist d)
        (insertedConstituentValues role size n M (fun h => (l h : ℕ)) (fun y => (u y : ℕ)))
    else 0 := by
  let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n))
  let q := Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ))
  have he : Sum.elim (fun h => (l (e h) : ℕ)) (fun y => (u y : ℕ)) = q ∘ σ := by
    funext i
    cases i <;> rfl
  have hp : Pairwise (fun i j => (q (σ i)).Coprime (q (σ j))) ↔
      Pairwise (fun i j => (q i).Coprime (q j)) := by
    constructor
    · intro h i j hij
      simpa only [Equiv.apply_symm_apply] using h (σ.symm.injective.ne hij)
    · intro h i j hij
      exact h (σ.injective.ne hij)
  unfold constituentUnweightedTransferWeight
  simp only [Function.comp_apply, he]
  change (if Pairwise (fun i j => (q (σ i)).Coprime (q (σ j))) then _ else 0) = _
  rw [hp]
  congr 1
  exact inserted_full_fourier_permuted role size n childBound pivotBound ranges ψ X lo hi
    (hist d) M (fun h => (l h : ℕ)) (fun y => (u y : ℕ)) e

theorem insertedExpandedTemplate_size {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (S : ℕ) (hS : 1 ≤ S) (hsize : ∀ i, size i ≤ S) :
    (expandedRootTemplate role n (insertedConstituentWord role size n)
      childBound pivotBound).WordsBounded (2 * 3 ^ n * Fintype.card I * S + 4) := by
  exact expandedRootTemplate_size role n (insertedConstituentWord role size n)
    childBound pivotBound S hS (insertedConstituentWord_length_le role size n S hS hsize)


theorem inserted_full_fourier_coefficient {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, starRingEnd ℂ (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → ℕ)
    (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b) :
    let words := insertedConstituentWord role size n
    let q := insertedConstituentValues role size n M l u
    fullAtomTransferWeight role childBound pivotBound ranges
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) n
      (scheduledInsertedAtoms role n M
        (fun h => ∏ k, l (constituentH role size n h k))
        (fun y => ∏ k, u (constituentY role size n y k))) t =
      if ∀ c ∈ atomPairChecks words, c.Holds q then
        (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).primeUnitRangedCoefficient
          (expandedSchedulePrimes role n n [] (fun i => (words i).map Sum.inl))
          (expandedRootRanges role n words (totalAtomUnitRanges role))
          (expandedRootRanges role n words ranges)
          (expandedRootTemplate role n words childBound pivotBound) t ht q
      else 0 := by
  dsimp only
  rw [inserted_full_fourier_eq_grouped]
  exact groupedFullCoprimeFourierWeight_coefficient role n (insertedConstituentWord role size n)
    childBound pivotBound ranges ψ hreal X lo hi hlo hhi t ht _ hu

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentMatchedFourier.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem constituentCharacterCore_pair_fourier {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
    (d d' : D) :
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let σ := Equiv.sumCongr e (Equiv.refl (CopyScheduleY ρ n))
    let g := scheduledRetainedGraph ρ initialCompleteGraph pivot n
    let ν := scheduledRetainedUnary ρ (fun _ => χ) κ pivot n (hist d)
    let ω := scheduledRetainedUnary ρ (fun _ => χ) κ pivot n (hist d')
    constituentCharacterCore role size (fun _ => χ) κ pivot n P hP
        childBound pivotBound ranges (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M (l, d) *
      conj (constituentCharacterCore role size (fun _ => χ) κ pivot n P hP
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
    finiteEdgeWeight (dirichletGraphEdge (fun _ => χ)
      (graphDifference (retainedInternalGraph g) (transportGraph σ (retainedInternalGraph g))))
      (fun i x => externalPivotUnary (fun _ => χ) g ν M i x *
        conj (externalPivotUnary (fun _ => χ) g ω M (σ.symm i) x))
      (Sum.elim (fun h => (l h : ℕ)) (fun y => (u y : ℕ)))
    else 0 := by
  have h := constituentCharacterCore_common_matching role size χ κ pivot n P hP
    childBound pivotBound ranges (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) * normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)) hist u M l e d d'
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
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BiasedTailSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem positiveSummandTail_character_sum (A : Set ℕ) (lo hi p : ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℤ) :
    (∑ n ∈ positiveSummandTail A lo hi, orientedQuadraticValue ε t n p) =
      ε p * ∑ a ∈ summandTail A lo hi, (jacobiSym ((a : ℤ) - t p) p : ℝ) := by
  rw [positiveSummandTail, Finset.sum_image]
  · simp only [orientedQuadraticValue, Finset.mul_sum]
  · intro a ha b hb hab
    change (a : ℤ) = (b : ℤ) at hab
    exact_mod_cast hab

theorem negativeSummandTail_character_sum (B : Set ℕ) (lo hi p : ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℤ) :
    (∑ n ∈ negativeSummandTail B lo hi, orientedQuadraticValue ε t n p) =
      ε p * ∑ b ∈ summandTail B lo hi, (jacobiSym (-(b : ℤ) - t p) p : ℝ) := by
  rw [negativeSummandTail, Finset.sum_image]
  · simp only [orientedQuadraticValue, Finset.mul_sum]
  · intro a ha b hb hab
    exact_mod_cast neg_injective hab

noncomputable def stableTailPrimes (A B : Set ℕ) (N lo hi : ℕ) (P : Finset ℕ) (δ : ℝ) : Finset ℕ :=
  stableBiasPrimes P (tailSupport A N) (fun p => Finset.range p \ tailSupport A N p)
    (fun p => residueMass (summandTail A lo hi) (fun _ => 1 / ((summandTail A lo hi).card : ℝ)) p)
    (fun p => fiberMass (summandTail B lo hi) (fun _ => 1 / ((summandTail B lo hi).card : ℝ)) (negativeResidue p)) δ

theorem stable_tail_quadratic_bias {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (N lo hi : ℕ) (P : Finset ℕ) (δ E : ℝ) (hδ : 0 < δ) (hδU : δ ≤ 1)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2)
    (hdis : ∀ p ∈ P, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (hlo : ∀ p ∈ P, N + p ≤ lo)
    (hA₀ : (summandTail A lo hi).Nonempty) (hB₀ : (summandTail B lo hi).Nonempty)
    (t : ℕ → ℤ)
    (hbias : ∀ p ∈ P, δ ≤ |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|)
    (hbudget : (∑ p ∈ P, Real.log (p : ℝ) * tailCollisionDefect A N p
      (summandTail A lo hi) (summandTail B lo hi)
      (fun _ => 1 / ((summandTail A lo hi).card : ℝ))
      (fun _ => 1 / ((summandTail B lo hi).card : ℝ))) ≤ E) :
    ∃ ε : ℕ → ℝ,
      (∑ p ∈ P, Real.log (p : ℝ) / p) - 64 * E / δ ^ 2 ≤
        ∑ p ∈ stableTailPrimes A B N lo hi P δ, Real.log (p : ℝ) / p ∧
      ∀ p ∈ stableTailPrimes A B N lo hi P δ,
        (ε p = 1 ∨ ε p = -1) ∧
        (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
        ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3 ∧
        (positiveSummandTail A lo hi).card * (δ / 4) ≤
          ∑ n ∈ positiveSummandTail A lo hi, orientedQuadraticValue ε t n p ∧
        (negativeSummandTail B lo hi).card * (δ / 4) ≤
          ∑ n ∈ negativeSummandTail B lo hi, orientedQuadraticValue (fun p => -ε p) t n p := by
  let S := tailSupport A N
  let T := fun p => Finset.range p \ S p
  let μ := fun p => residueMass (summandTail A lo hi) (fun _ => 1 / ((summandTail A lo hi).card : ℝ)) p
  let ν := fun p => fiberMass (summandTail B lo hi) (fun _ => 1 / ((summandTail B lo hi).card : ℝ)) (negativeResidue p)
  have hS : ∀ p ∈ P, (S p).Nonempty := fun p hp => tailSupport_nonempty hA N p (hP p hp).pos
  have hT : ∀ p ∈ P, (T p).Nonempty := fun p hp => tailSupport_complement_nonempty hB (hP p hp).pos (hdis p hp)
  have hcard : ∀ p ∈ P, (S p).card + (T p).card = p := fun p _ => tailSupport_card_add_complement A N p
  have hf : ∀ p ∈ P, ∀ r ∈ S p, |quadraticResidueTest p (t p) r| ≤ 1 :=
    fun p _ r _ => quadraticResidueTest_abs_le p (t p) r
  have hg : ∀ p ∈ P, ∀ r ∈ T p, |quadraticResidueTest p (t p) r| ≤ 1 :=
    fun p _ r _ => quadraticResidueTest_abs_le p (t p) r
  have hsum : ∀ p ∈ P, (∑ r ∈ S p, quadraticResidueTest p (t p) r) +
      (∑ r ∈ T p, quadraticResidueTest p (t p) r) = 0 := by
    intro p hp
    let : Fact p.Prime := ⟨hP p hp⟩
    exact quadraticResidueTest_complement_sum_zero A N p (hodd p hp) (t p)
  obtain ⟨ε, hε⟩ := stable_prime_bias_orientations P S T μ ν
    (fun p => quadraticResidueTest p (t p)) δ hδ hδU hS hT hcard hf hg hsum hbias
  refine ⟨ε, stableBiasPrimes_weight P S T μ ν δ E hδ hP hS hT
    (fun p hp => (hcard p hp).le) hbudget, ?_⟩
  intro p hp
  have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
  let : Fact p.Prime := ⟨hP p hpP⟩
  have hst := stableBiasPrimes_pointwise P S T μ ν
    (fun p => quadraticResidueTest p (t p)) (fun p => quadraticResidueTest p (t p))
    δ hδ.le hδU hS hT hcard hf hg p hp
  have he := hε p hp
  refine ⟨he.1, hst.1, hst.2.1, ?_, ?_⟩
  · have hm : ∀ a ∈ summandTail A lo hi, a % p ∈ S p := by
      intro a ha
      obtain ⟨haA, halo, _⟩ := (mem_summandTail A lo hi a).mp ha
      exact mod_mem_tailSupport (hP p hpP).pos haA (lt_of_le_of_lt (hlo p hpP) halo)
    have hx := he.2.1
    rw [quadratic_positive_projection (summandTail A lo hi) (S p) p (t p) hm,
      ← mul_div_assoc] at hx
    have hc : (0 : ℝ) < (summandTail A lo hi).card := by exact_mod_cast hA₀.card_pos
    rw [positiveSummandTail_card, positiveSummandTail_character_sum]
    simpa only [mul_comm] using (le_div_iff₀ hc).mp hx
  · have hm : ∀ b ∈ summandTail B lo hi, negativeResidue p b ∈ T p := by
      intro b hb
      obtain ⟨hbB, hblo, _⟩ := (mem_summandTail B lo hi b).mp hb
      exact negativeResidue_mem_complement (hP p hpP).pos (hdis p hpP) hbB
        (lt_of_le_of_lt (hlo p hpP) hblo)
    have hx := he.2.2
    rw [quadratic_negative_projection (summandTail B lo hi) (T p) p (t p) hm,
      ← mul_div_assoc] at hx
    have hc : (0 : ℝ) < (summandTail B lo hi).card := by exact_mod_cast hB₀.card_pos
    rw [negativeSummandTail_card, negativeSummandTail_character_sum]
    simpa only [mul_comm] using (le_div_iff₀ hc).mp hx

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentArithmeticStep.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem constituentPrimeGuardedAmplitude_step {I D : Type*} [Fintype I] [Fintype D]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (hpivot : ∀ k, role (pivot k).1 = .pivot k)
    (n : ℕ) (p : I) (hp : role p = .pivot n) (hu : ∀ i, role i = .pivot n → i = p)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Q : (Σ i, Fin (size i)) → Finset ℕ)
    (hκ : ∀ i q, q ∈ P → ‖κ i q‖ ≤ 1)
    (hQP : ∀ i, Q i ⊆ P) (hQ : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹) ≠ 0)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
    (center : ∀ p : ℕ, ZMod p) (K V : ℕ) (T : Finset ℕ)
    (hST : ∀ x : Fin (size p) → P, Function.Injective x → (∀ i, (x i : ℕ) ∈ Q ⟨p, i⟩) → (∏ i, (x i : ℕ)) ∈ T)
    (hzero : ∀ x, fullAtomTransferWeight role childBound pivotBound ranges leaf 0 x (0 : ℤ) = 0)
    (hsmall : ∀ d s, s ∈ allFrequencyList n (hist d) → ∀ q ∈ P, s.natAbs < q)
    (hTpos : ∀ M ∈ T, 0 < M) (hTbound : ∀ M ∈ T, M ≤ pivotBound n)
    (hTfull : ∀ (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) d M, 0 < M → M ≤ pivotBound n →
      fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d) ≠ 0 → M ∈ T)
    (hcut : ∀ u, ∀ M ∈ T, ∀ a,
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      (frequencyRoot n (hist a.2)).natAbs ≤ childBound n ∧ (∏ h, (a.1 h : ℕ)) ≤ K)
    (hscale : ∀ M ∈ T, 2 * childBound n * K ≤ V * M)
    (hlarge : ∀ q ∈ P, V < q)
    (hgap : ∀ u, ∀ M ∈ T, ∀ a a',
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a' ≠ 0 →
      2 * pivotBound n * childBound n < ∏ h, (a'.1 h : ℕ))
    (hrange : ∀ u, ∀ M ∈ T, ∀ a a',
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a ≠ 0 →
      constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist u M a' ≠ 0 →
      ∀ b ∈ ranges (n + 1), b.Holds (copiedConstituentAtomValues role size n P u a.1 a'.1))
    (loss : ℝ) (hcost : (((size p).factorial : ℝ) *
      ∏ i : Fin (size p), (∑ q ∈ Q ⟨p, i⟩, (q : ℝ)⁻¹)⁻¹) ≤ Real.exp loss) :
    Real.exp (-loss) *
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot n P hP Q
        childBound pivotBound ranges leaf hist center‖ ^ 2 ≤
      (∑ u, (∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)) *
        ∑ M ∈ T, (constituentPivotDiagonal role size χ κ pivot n P hP Q
          childBound pivotBound ranges leaf hist center u M).re) +
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
        childBound pivotBound ranges leaf (copiedConstituentHistory hist V) center‖ := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let : ∀ (a : (CopyScheduleH ρ n → P) × D) h, Fact (a.1 h : ℕ).Prime :=
    fun a h => ⟨hP _ (a.1 h).property⟩
  let : ∀ (u : CopyScheduleY ρ n → P) y, Fact (u y : ℕ).Prime :=
    fun u y => ⟨hP _ (u y).property⟩
  let μ (u : CopyScheduleY ρ n → P) :=
    ∏ y, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) (u y)
  have hμ (u) : 0 ≤ μ u := Finset.prod_nonneg (fun _ _ => primeSubsetPrior_nonneg _ _ _)
  have hμsum : ∑ u, μ u = 1 := by
    rw [← Fintype.prod_sum]
    have hm (y : CopyScheduleY ρ n) :
        (∑ q : P, primeSubsetPrior P (Q (copyScheduleOrigin n y.val)) q) = 1 :=
      primeSubsetPrior_mass P _ (hQP _) (hQ _)
    simp only [hm, Finset.prod_const_one]
  have ht := scheduled_arithmetic_transfer ρ χ κ pivot hpivot n (size p)
    (pivotConstituentEquiv role size n p hp hu) (fun a => hist a.2) P hP hκ
    (fun k => Q ⟨p, k⟩) (fun k => hQP ⟨p, k⟩) (fun k => hQ ⟨p, k⟩)
    (supportedPivotTuples P (fun k => Q ⟨p, k⟩))
    (fun x hx => ((mem_supportedPivotTuples _ _ _).mp hx).1)
    T hTpos (fun x hx => hST x ((mem_supportedPivotTuples _ _ _).mp hx).1
      ((mem_supportedPivotTuples _ _ _).mp hx).2)
    (fun a h => (a.1 h : ℕ)) (fun u y => (u y : ℕ)) center
    (constituentTransferWeight role size n P Q childBound pivotBound ranges leaf hist)
    μ hμ hμsum.le (childBound n) K V (by
      intro u M hM a ha
      have hs := constituentTransferWeight_support role size n p hp P Q childBound pivotBound ranges leaf hist u M a ha
      exact ⟨hs.1, hs.2.1, (hcut u M hM a ha).1, (hcut u M hM a ha).2⟩) (by
      intro u x _ a ha i s hs
      let : Fact (x i : ℕ).Prime := ⟨hP _ (x i).property⟩
      exact constituentTransferWeight_frequency_unit role size n P Q childBound pivotBound ranges leaf hist
        hzero u (∏ i, (x i : ℕ)) a ha (x i) s hs (hsmall a.2 s hs _ (x i).property))
    hscale (fun a h => hlarge _ (a.1 h).property) (fun u y => hlarge _ (u y).property) loss hcost
  have hc := constituentPrimeGuardedAmplitude_eq_supported_transfer role size χ κ pivot n p hp hu
    P hP Q childBound pivotBound ranges leaf hist center
  have hn := constituentPrimeGuardedAmplitude_next role size χ κ pivot n p hp P hP Q
    childBound pivotBound ranges leaf hist center K V T hTpos hTbound hTfull
    hcut hscale hlarge hgap hrange
  rw [← hc, ← hn] at ht
  exact ht

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedPivotTopConditions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def TopPrimeCondition.HasVariable {V : Type*} : TopPrimeCondition (Option V) → Prop
  | .distinct none none => False
  | .external none _ => False
  | _ => True

def TopPrimeCondition.fixPivot {V : Type*} (M : ℕ) :
    (c : TopPrimeCondition (Option V)) → c.HasVariable → TopPrimeCondition V
  | .distinct none none, h => False.elim h
  | .distinct (some a) none, _ => .external a M
  | .distinct none (some b), _ => .external b M
  | .distinct (some a) (some b), _ => .distinct a b
  | .external none _, h => False.elim h
  | .external (some a) N, _ => .external a N

theorem TopPrimeCondition.fixPivot_holds {V : Type*} (M : ℕ)
    (c : TopPrimeCondition (Option V)) (hc : c.HasVariable) (x : V → ℕ) :
    (c.fixPivot M hc).Holds x ↔ c.Holds (fixedPivotPrimeValues M x) := by
  cases c with
  | distinct a b =>
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hc
      | some b =>
        exact Nat.coprime_comm
    | some a => cases b <;> rfl
  | external a N =>
    cases a with
    | none => exact False.elim hc
    | some a => rfl

theorem TopPrimeCondition.fixPivot_bounded {V : Type*} (M : ℕ) (R : ℝ) (hM : (M : ℝ) ≤ R)
    (c : TopPrimeCondition (Option V)) (hc : c.HasVariable) (hR : c.Bounded R) :
    (c.fixPivot M hc).Bounded R := by
  have hb : |((M : ℤ) : ℝ)| ≤ R := by
    simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ M from Nat.cast_nonneg M)] using hM
  cases c with
  | distinct a b =>
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hc
      | some b => exact hb
    | some a =>
      cases b with
      | none => exact hb
      | some b => trivial
  | external a N =>
    cases a with
    | none => exact False.elim hc
    | some a => exact hR

theorem atomPairChecks_hasVariable {I V : Type*} [Fintype I]
    (words : I → List (Option V))
    (hunique : ∀ i j, none ∈ words i → none ∈ words j → i = j) :
    ∀ c ∈ atomPairChecks words, c.HasVariable := by
  intro c hc
  obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
  by_cases hij : i = j
  · simp only [hij, ite_true, List.not_mem_nil] at hc
  rw [ite_eq_right hij] at hc
  obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
  cases v <;> cases w
  · exact False.elim (hij (hunique i j hv hw))
  all_goals trivial

theorem insertedConstituentWord_none {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ) (v : CopyScheduleAtoms role n)
    (hv : none ∈ insertedConstituentWord role size n v) :
    ∃ p : CurrentPivotConstituent role n, v = scheduledPartitionEquiv role n (.inl p) := by
  obtain ⟨a, rfl⟩ := (scheduledPartitionEquiv role n).surjective v
  rcases a with p | h | y
  · exact ⟨p, rfl⟩
  · simp only [insertedConstituentWord, Equiv.symm_apply_apply, List.mem_ofFn] at hv
    obtain ⟨k, hk⟩ := hv
    cases hk
  · simp only [insertedConstituentWord, Equiv.symm_apply_apply, List.mem_ofFn] at hv
    obtain ⟨k, hk⟩ := hv
    cases hk

theorem insertedConstituentWord_none_unique {I : Type*} (role : I → CopyScheduleRole)
    (size : I → ℕ) (n : ℕ)
    (hu : ∀ a b, role a = .pivot n → role b = .pivot n → a = b)
    (v w : CopyScheduleAtoms role n)
    (hv : none ∈ insertedConstituentWord role size n v)
    (hw : none ∈ insertedConstituentWord role size n w) : v = w := by
  obtain ⟨p, rfl⟩ := insertedConstituentWord_none role size n v hv
  obtain ⟨q, rfl⟩ := insertedConstituentWord_none role size n w hw
  have hpq : p = q := Subtype.ext (hu p.val q.val p.property q.property)
  rw [hpq]

theorem insertedAtomPairChecks_hasVariable {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (hu : ∀ a b, role a = .pivot n → role b = .pivot n → a = b) :
    ∀ c ∈ atomPairChecks (insertedConstituentWord role size n), c.HasVariable :=
  atomPairChecks_hasVariable _ (insertedConstituentWord_none_unique role size n hu)

theorem none_mem_option_map_iff {V : Type*} (e : Equiv.Perm V) (w : List (Option V)) :
    none ∈ w.map (Equiv.optionCongr e) ↔ none ∈ w := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := List.mem_map.mp h
    cases v with
    | none => exact hv
    | some v => cases he
  · intro h
    exact List.mem_map.mpr ⟨none, h, rfl⟩

theorem insertedPermutedAtomPairChecks_hasVariable {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
    (hu : ∀ a b, role a = .pivot n → role b = .pivot n → a = b)
    (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n)) :
    ∀ c ∈ atomPairChecks (fun i =>
      (insertedConstituentWord role size n i).map (insertedConstituentPerm role size n e)),
      c.HasVariable := by
  apply atomPairChecks_hasVariable
  intro i j hi hj
  apply insertedConstituentWord_none_unique role size n hu i j
  · exact (none_mem_option_map_iff _ _).mp hi
  · exact (none_mem_option_map_iff _ _).mp hj

noncomputable def fixedPivotCheckAt {V : Type*} (M : ℕ)
    (tests : List (TopPrimeCondition (Option V)))
    (h : ∀ c ∈ tests, c.HasVariable) (i : Fin tests.length) : TopPrimeCondition V :=
  (tests[i.val]).fixPivot M (h _ (List.getElem_mem i.isLt))

theorem fixedPivotCheckAt_all {V : Type*} (M : ℕ)
    (tests : List (TopPrimeCondition (Option V)))
    (h : ∀ c ∈ tests, c.HasVariable) (x : V → ℕ) :
    (∀ i, (fixedPivotCheckAt M tests h i).Holds x) ↔
      ∀ c ∈ tests, c.Holds (fixedPivotPrimeValues M x) := by
  constructor
  · intro hall c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (TopPrimeCondition.fixPivot_holds M _ _ x).mp (hall ⟨i, hi⟩)
  · intro hall i
    exact (TopPrimeCondition.fixPivot_holds M _ _ x).mpr (hall _ (List.getElem_mem i.isLt))

theorem fixedPivotCheckAt_bounded {V : Type*} (M : ℕ) (R : ℝ) (hM : (M : ℝ) ≤ R)
    (tests : List (TopPrimeCondition (Option V)))
    (h : ∀ c ∈ tests, c.HasVariable) (hR : ∀ c ∈ tests, c.Bounded R)
    (i : Fin tests.length) : (fixedPivotCheckAt M tests h i).Bounded R :=
  TopPrimeCondition.fixPivot_bounded M R hM _ _ (hR _ (List.getElem_mem i.isLt))

end Ostmann

end OAI

end
