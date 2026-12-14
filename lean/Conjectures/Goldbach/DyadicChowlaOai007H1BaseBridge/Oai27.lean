import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai09
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai22
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai26

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai27: 18 source units.
-/

namespace DyadicChowlaOai007

section MBoundsWeightedCenteredWord
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniform_weighted_centered_word_majorant {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        if LitConsistent (nonsingletonSlots label \ U) label target then
          designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
            (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
              (fun x => R x * |selectedMixedDifference (singletonLabels label)
                (singletonTarget label target base)
                (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
                  (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|)
        else 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := singleton_occurrence_exists label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hforce (U : Finset τ) (x : ι → Fin B) :
      R (forceCoordinates ((nonsingletonSlots label \ U).image label)
        (litForcedTarget (nonsingletonSlots label \ U) label target base) x) = R x := by
    apply hRdep
    intro i hi
    have hiT : i ∉ (nonsingletonSlots label \ U).image label := by
      intro hit
      obtain ⟨t, _, ht⟩ := mem_image.mp hit
      exact hi (mem_image.mpr ⟨t, mem_univ _, ht⟩)
    simp only [forceCoordinates_apply, hiT, ite_false]
  have hdelta (U : Finset τ) (x : ι → Fin B) :
      selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
        (fun y => R (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y) *
          G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x =
      R x * selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
        (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x := by
    simp_rw [hforce]
    exact selectedMixedDifference_invariant_factor _ _ hS _ x R _ hRdep
  have he : (fun x => R x * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x) =
      (fun x => (1 : ℝ) * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R x * G x)) := by
    funext x
    ring
  rw [he]
  apply (uniform_centered_word_majorant B p hp hpB label target base htarget
    1 (by norm_num) (fun x => R x * G x)).trans_eq
  apply sum_congr rfl
  intro U _
  split_ifs
  · simp only [one_mul, hdelta, abs_mul, abs_of_nonneg (hR _)]
  · rfl

end TwoPointCorrelations
end MBoundsWeightedCenteredWord

section MBoundsWeightedDivisorWord
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem uniform_weighted_divisor_word_average {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  have he := uniform_divisor_word_average B p hp hpB label offset 1 (fun z => R z * G z)
  have hl : (fun z : ι → Fin B => R z * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  have hr : (fun z : ι → Fin B => R z * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  rw [hl, hr]
  exact he

end TwoPointCorrelations
end MBoundsWeightedDivisorWord

section MWalksRetainedMainProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem tuple_weight_mul_retained_main_probability_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).probability
        (RetainedMainTests p S h B main) ≤
      ∏ q ∈ wordDivisorPrimeSupport main, (q : ℝ)⁻¹ := by
  have hrecord : recordedWitnessWord main (fun i : Fin 0 => i.elim0) = main := by
    simp [recordedWitnessWord]
  have hc : ∀ q ∈ wordDivisorPrimeSupport
      (recordedWitnessWord main (fun i : Fin 0 => i.elim0)), ∃ i, p i = q := by
    simpa only [hrecord] using hcover
  have hb := tuple_weight_mul_padding_hybrid_probability_le 0 B h p hinj hp hpB S main
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) hS hc
  have he (x : ι → Fin B) :
      (RetainedMainTests p S h B main x ∧
        ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
          ∀ j : Fin 0, AttachedResiduePositiveWord p h j.elim0 j.elim0 B y) ↔
      RetainedMainTests p S h B main x := by
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, x, (fun _ _ => rfl), (fun j => j.elim0)⟩
  simpa only [he, hrecord] using hb

end TwoPointCorrelations
end MWalksRetainedMainProbability

section MBoundsWeightedDesignationBound
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem weighted_designation_bound {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (main : List SignedStep) (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) (H C : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q)
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, R x ≠ 0 → RetainedMainTests p (univ.image label) h B main x) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => R x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
          extraReciprocalExponent (litOccurrences label (designationLit U) i).card
            (unlitOccurrences label (designationLit U) i).card) *
        ∏ q ∈ wordDivisorPrimeSupport main, (q : ℝ)⁻¹ := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  let delta := selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
    (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
      (litForcedTarget (nonsingletonSlots label \ U) label target base) y))
  let E := ∑ i ∈ nonsingletonLabels label,
    extraReciprocalExponent (litOccurrences label (designationLit U) i).card
      (unlitOccurrences label (designationLit U) i).card
  have hdelta (x : ι → Fin B) : |delta x| ≤ 2 ^ (singletonLabels label).card :=
    selectedMixedDifference_bound _ _ _ (fun _ => hG _) x
  have habs (x : ι → Fin B) : |R x * delta x| = R x * |delta x| := by
    rw [abs_mul, abs_of_nonneg (hR x)]
  have hav : μ.average (fun x => R x * |delta x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        μ.probability (RetainedMainTests p (univ.image label) h B main) := by
    have hf := μ.average_abs_le_support (fun x => R x * delta x)
      (RetainedMainTests p (univ.image label) h B main) (C * 2 ^ (singletonLabels label).card)
      (fun x => by rw [habs]; exact mul_le_mul (hRC x) (hdelta x) (abs_nonneg _) hC)
      (fun x hx => hretain x (fun hr => hx (by rw [hr, zero_mul])))
    simpa only [habs] using hf
  have hc := full_word_designated_reciprocal_bound_on_support label U hU p H hH hpH
  have hprob := tuple_weight_mul_retained_main_probability_le B h p hinj hp hpB
    (univ.image label) main hS hcover
  calc
    _ ≤ ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^ E) *
        ((C * 2 ^ (singletonLabels label).card) *
          μ.probability (RetainedMainTests p (univ.image label) h B main)) := by
      apply mul_le_mul hc hav
      · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · positivity
    _ = ((C * 2 ^ (singletonLabels label).card) * H⁻¹ ^ E) *
        ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
          μ.probability (RetainedMainTests p (univ.image label) h B main)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)

theorem uniform_weighted_word_lit_bound {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (main : List SignedStep) (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (H C : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q)
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y)
    (hretain : ∀ x, R x ≠ 0 → RetainedMainTests p (univ.image label) h B main x) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        if LitConsistent (nonsingletonSlots label \ U) label target then
          (C * 2 ^ (singletonLabels label).card) *
            H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
              extraReciprocalExponent (litOccurrences label (designationLit U) i).card
                (unlitOccurrences label (designationLit U) i).card) *
            ∏ q ∈ wordDivisorPrimeSupport main, (q : ℝ)⁻¹
        else 0 := by
  apply (uniform_weighted_centered_word_majorant B p hp hpB label target base
    htarget R G hR hRdep).trans
  apply sum_le_sum
  intro U hU
  split_ifs
  · exact weighted_designation_bound B h p hinj hp hpB main label target base U
      (mem_powerset.mp hU) H C hH hC hpH hS hcover R G hR hRC hG hretain
  · exact le_rfl

end TwoPointCorrelations
end MBoundsWeightedDesignationBound

section MBoundsWeightedTupleDesignation
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem weighted_designation_le_tuple_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ r ∈ P j, r.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hq : ∀ i, q i ≠ 0) (hsep : Disjoint (tuplePrimeSupport w) (paddingPrimeSupport q))
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : Fin R × Fin J → ι) (target : Fin R × Fin J → Fin B) (base : ι → Fin B)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ nonsingletonSlots label) (H C : ℝ)
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport (columnTupleWord w forward q))
    (hcover : ∀ r ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), ∃ i, p i = r)
    (weight G : (ι → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x) (hwC : ∀ x, weight x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, weight x ≠ 0 →
      RetainedMainTests p (univ.image label) h B (columnTupleWord w forward q) x) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => weight x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) * columnReciprocalWeight w *
        ∏ r ∈ paddingPrimeSupport q, (r : ℝ)⁻¹ := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hb := weighted_designation_bound B h p hinj hp hpB (columnTupleWord w forward q)
    label target base U hU H C hHp hC hpH hS hcover weight G hw hwC hG hretain
  have he : H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
      extraReciprocalExponent (litOccurrences label (designationLit U) i).card
        (unlitOccurrences label (designationLit U) i).card) ≤ 1 :=
    pow_le_one₀ (by positivity) ((inv_le_one₀ hHp).mpr hH)
  rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  apply hb.trans
  calc
    _ ≤ (C * 2 ^ (singletonLabels label).card) * 1 *
        ∏ r ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), (r : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_one, ← tupleWord_reciprocal w forward q hprime hdisjoint hq hsep]
      ring

end TwoPointCorrelations
end MBoundsWeightedTupleDesignation

section MWalksHighRankWeightedWords
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_weighted_high_rank_words
    (h : ℕ) (Cj Cm Cw : ℝ) (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (J R M Q D B H Z : ℕ)
      (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
      (F : Finset (ColumnPrimeAssignment J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (origin : ColumnPrimeAssignment J R P → (Fin R → ℕ) → ℤ)
      (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpZ : ∀ i, p i ≤ Z)
      (label : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → Fin R × Fin J → ι)
      (target : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → Fin R × Fin J → Fin Z)
      (base : ι → Fin Z) (U : Finset (Fin R × Fin J))
      (weight G : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → (ι → Fin Z) → ℝ)
      (cap : (ColumnPrimeAssignment J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, primeHarmonicMass (P l) ≤ L ^ (2 : ℕ)) →
      primeHarmonicMass Qp ≤ L ^ (2 : ℕ) → 1 ≤ primeHarmonicMass (P j) →
      (∀ l, ∀ r ∈ P l, r.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ r ∈ P j, H ≤ r) → (∀ r ∈ P j, r ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Squarefree (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (tupleColumnPattern a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ origin a.1 a.2 +
        wordDisplacement h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      Function.Injective p →
      (∀ a ∈ F, U ⊆ nonsingletonSlots (label a)) →
      (∀ a ∈ F, ∀ i ∈ nonsingletonLabels (label a), (H : ℝ) ≤ p i) →
      (∀ a ∈ F, Disjoint (tuplePrimeSupport a.1) (paddingPrimeSupport a.2)) →
      (∀ a ∈ F, ∀ i ∈ univ.image (label a),
        p i ∈ wordDivisorPrimeSupport (columnTupleWord a.1 forward a.2)) →
      (∀ a ∈ F, ∀ r ∈ wordDivisorPrimeSupport (columnTupleWord a.1 forward a.2), ∃ i, p i = r) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, |G a x| ≤ 1) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        RetainedMainTests p (univ.image (label a)) h Z (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, designatedReciprocal p (singletonLabels (label a))
        (nonsingletonSlots (label a) \ U) U (label a) *
        (FiniteLaw.independent (fun i => uniformResidueLaw Z (p i) (hp i) (hpZ i))).average
          (fun x => weight a x * |selectedMixedDifference (singletonLabels (label a))
            (singletonTarget (label a) (target a) base)
            (fun y => G a (forceCoordinates ((nonsingletonSlots (label a) \ U).image (label a))
              (litForcedTarget (nonsingletonSlots (label a) \ U) (label a) (target a) base) y)) x|)) ≤
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_actual_high_rank_decay h Cj Cm Cw hCj hCm hCw] with L hL hdecay
  intro ι _ _ J R M Q D B H Z P Qp F forward j perfect cut origin p hp hpZ label target base U
    weight G cap W hR hRL hJ hM hT hRp hmass hQmass hV hprime hdisjoint hlo hB hQ hD
    hBexp hH hq hd hsq hpool hcount hrank hlit hW hWexp hinj hU hpH hsep hseen hcover
    hcap hw hwcap hG hretain hcost
  have hHone : (1 : ℝ) ≤ H :=
    (Real.one_le_exp (Real.rpow_nonneg (by linarith) _)).trans hH
  apply le_trans _ (hdecay J R M Q D B H P Qp F forward j perfect cut origin
    (fun a => cap a * 2 ^ (singletonLabels (label a)).card) W
    hR hRL hJ hM hT hRp hmass hQmass hV (hprime j) hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hcost)
  apply sum_le_sum
  intro a ha
  have hb := weighted_designation_le_tuple_weight a.1 forward a.2 hprime hdisjoint
    (fun i => (hsq a ha i).ne_zero) (hsep a ha) Z h p hinj hp hpZ
    (label a) (target a) base U (hU a ha) H (cap a) hHone (hcap a ha) (hpH a ha)
    (hseen a ha) (hcover a ha) (weight a) (G a) (hw a ha) (hwcap a ha) (hG a ha) (hretain a ha)
  exact hb

end TwoPointCorrelations
end MWalksHighRankWeightedWords

section MWalksManyUnlitWeightedWords
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem eventually_many_unlit_weighted_words
    (C Couter Csingle : ℝ) (hC : 0 ≤ C) (hCe : 0 ≤ Couter) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (R J T S B h : ℕ) (P Q : Finset ℕ)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι)
      (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
      (target : (Fin R → SignedStep) → Fin R × Fin J → Fin B) (base : ι → Fin B)
      (weight G : (Fin R → SignedStep) → (ι → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (outer H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ outer → outer ≤ Real.exp (Couter * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).tuple) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      Function.Injective p →
      (∀ w ∈ F, ∀ i ∈ nonsingletonLabels (label w), H ≤ p i) →
      (∀ w ∈ F, ∀ i ∈ univ.image (label w), p i ∈ wordDivisorPrimeSupport (List.ofFn w)) →
      (∀ w ∈ F, ∀ q ∈ wordDivisorPrimeSupport (List.ofFn w), ∃ i, p i = q) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, |G w x| ≤ 1) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 →
        RetainedMainTests p (univ.image (label w)) h B (List.ofFn w) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        crudeTraceWeight R S (fun i => (w i).padding) L outer) →
      (∑ a ∈ largeUnlitCatalog F label L,
        if LitConsistent (nonsingletonSlots (label a.1) \ a.2) (label a.1) (target a.1) then
          designatedReciprocal p (singletonLabels (label a.1))
            (nonsingletonSlots (label a.1) \ a.2) a.2 (label a.1) *
          (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
            (fun x => weight a.1 x * |selectedMixedDifference (singletonLabels (label a.1))
              (singletonTarget (label a.1) (target a.1) base)
              (fun y => G a.1 (forceCoordinates ((nonsingletonSlots (label a.1) \ a.2).image (label a.1))
                (litForcedTarget (nonsingletonSlots (label a.1) \ a.2) (label a.1) (target a.1) base) y)) x|)
        else 0) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_many_unlit_numerical_words C Couter Csingle hC hCe hCs] with L hL hdecay
  intro ι _ _ R J T S B h P Q F label p hp hpB target base weight G cap outer H
    hR hRscale hS hextpos hext hslots hT hRpoly hP hQ hactual ht hq htP hqQ hd hpad
    hH hinj hpH hseen hcover hcap hw hwcap hG hretain hcost
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  apply le_trans _ (hdecay R J T S ι P Q F label outer H
    hR hRscale hS hextpos hext hslots hT hRpoly hP hQ hactual ht hq htP hqQ hd hpad hH)
  apply sum_le_sum
  intro a ha
  have haw : a.1 ∈ F := (mem_sigma.mp ha).1
  have hau : a.2 ⊆ nonsingletonSlots (label a.1) :=
    mem_powerset.mp (mem_filter.mp (mem_sigma.mp ha).2).1
  split_ifs
  · have hb := weighted_designation_bound B h p hinj hp hpB (List.ofFn a.1)
      (label a.1) (target a.1) base a.2 hau H (cap a.1) hHp (hcap a.1 haw)
      (hpH a.1 haw) (hseen a.1 haw) (hcover a.1 haw) (weight a.1) (G a.1)
      (hw a.1 haw) (hwcap a.1 haw) (hG a.1 haw) (hretain a.1 haw)
    rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
    apply hb.trans
    change (cap a.1 * 2 ^ (singletonLabels (label a.1)).card) *
        H⁻¹ ^ designationExtra (label a.1) a.2 *
        (∏ q ∈ wordDivisorPrimeSupport (List.ofFn a.1), (q : ℝ)⁻¹) ≤ _
    calc
      _ = (cap a.1 * 2 ^ (singletonLabels (label a.1)).card) *
          ((∏ q ∈ wordDivisorPrimeSupport (List.ofFn a.1), (q : ℝ)⁻¹) *
            H⁻¹ ^ designationExtra (label a.1) a.2) := by ring
      _ ≤ crudeTraceWeight R S (fun i => (a.1 i).padding) L outer *
          ((∏ q ∈ wordDivisorPrimeSupport (List.ofFn a.1), (q : ℝ)⁻¹) *
            H⁻¹ ^ designationExtra (label a.1) a.2) :=
        mul_le_mul_of_nonneg_right (hcost a.1 haw) (by positivity)
      _ = _ := by ring
  · have hc := crudeTraceWeight_nonneg R S (fun i => (a.1 i).padding) L outer
      (by linarith) hextpos
    positivity

end TwoPointCorrelations
end MWalksManyUnlitWeightedWords

section MWalksSelectedGoodHybrid
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma selected_difference_nonzero_hybrid {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S : Finset ι) (a x : ι → A) (G : (ι → A) → ℝ)
    (hG : selectedMixedDifference S a G x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ S → y i = x i) ∧ G y ≠ 0 := by
  obtain ⟨T, hT⟩ := exists_forced_value_ne_zero (fun i : S => a i)
    (fun z : S → A => G (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i) hG
  refine ⟨joinCoordinates S (forceCoordinates T (fun i : S => a i) (fun i : S => x i))
    (fun i : {i // i ∉ S} => x i), ?_, hT⟩
  intro i hi
  simp only [joinCoordinates, hi, dite_false]

theorem selected_forced_nonzero_hybrid {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S T M : Finset ι) (hS : S ⊆ M) (hT : T ⊆ M)
    (a b x : ι → A) (G weight : (ι → A) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ M → y i = z i) → weight y = weight z)
    (hG : selectedMixedDifference S a (fun y => G (forceCoordinates T b y)) x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ M → y i = x i) ∧
      (∀ i ∈ T, y i = b i) ∧ weight y = weight x ∧ G y ≠ 0 := by
  obtain ⟨z, hz, hGz⟩ := selected_difference_nonzero_hybrid S a x
    (fun y => G (forceCoordinates T b y)) hG
  have he : ∀ i, i ∉ M → forceCoordinates T b z i = x i := by
    intro i hi
    have hiT : i ∉ T := fun hit => hi (hT hit)
    have hiS : i ∉ S := fun his => hi (hS his)
    simpa only [forceCoordinates_apply, hiT, ite_false] using hz i hiS
  exact ⟨forceCoordinates T b z, he, (fun i hi => by simp only [forceCoordinates_apply, hi, ite_true]),
    hweight _ _ he, hGz⟩

theorem centered_word_nonzero_hybrid {ι τ A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (U : Finset τ)
    (G weight : (ι → A) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hL : LitConsistent (nonsingletonSlots label \ U) label target)
    (hG : selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
      (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
        (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ univ.image label → y i = x i) ∧
      (∀ t ∈ nonsingletonSlots label \ U, y (label t) = target t) ∧
      weight y = weight x ∧ G y ≠ 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := singleton_occurrence_exists label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hT : (nonsingletonSlots label \ U).image label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  obtain ⟨y, hy, hylit, hyw, hyG⟩ := selected_forced_nonzero_hybrid (singletonLabels label)
    ((nonsingletonSlots label \ U).image label) (univ.image label) hS hT
    (singletonTarget label target base) (litForcedTarget (nonsingletonSlots label \ U) label target base)
    x G weight hweight hG
  refine ⟨y, hy, ?_, hyw, hyG⟩
  intro t ht
  rw [hylit _ (mem_image.mpr ⟨t, ht, rfl⟩), litForcedTarget_at _ _ _ _ hL t ht]

end TwoPointCorrelations
end MWalksSelectedGoodHybrid

section MWalksWeightedWordEnvelope
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def centeredWordEnvelope {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] {A : Type*} [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ U ∈ (nonsingletonSlots label).powerset,
    if LitConsistent (nonsingletonSlots label \ U) label target then
      R x * |selectedMixedDifference (singletonLabels label)
        (singletonTarget label target base)
        (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|
    else 0

lemma centeredWordEnvelope_nonneg {ι τ A : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (hR : ∀ x, 0 ≤ R x) (x : ι → A) :
    0 ≤ centeredWordEnvelope label target base R G x := by
  apply sum_nonneg
  intro U _
  split_ifs
  · exact mul_nonneg (hR x) (abs_nonneg _)
  · exact le_rfl

lemma centeredWordEnvelope_le {ι τ A : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1) (x : ι → A) :
    centeredWordEnvelope label target base R G x ≤
      C * 2 ^ (Fintype.card τ + (singletonLabels label).card) := by
  have hi (U : Finset τ) :
      (if LitConsistent (nonsingletonSlots label \ U) label target then
        R x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|
      else 0) ≤ C * 2 ^ (singletonLabels label).card := by
    split_ifs
    · exact mul_le_mul (hRC x)
        (selectedMixedDifference_bound _ _ _ (fun _ => hG _) x)
        (abs_nonneg _) hC
    · positivity
  calc
    _ ≤ ∑ _U ∈ (nonsingletonSlots label).powerset,
        C * 2 ^ (singletonLabels label).card := sum_le_sum (fun U _ => hi U)
    _ = ((nonsingletonSlots label).powerset.card : ℝ) *
        (C * 2 ^ (singletonLabels label).card) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card τ * (C * 2 ^ (singletonLabels label).card) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (card_le_univ _)
    _ = _ := by rw [pow_add]; ring

lemma centeredWordEnvelope_ne_zero {ι τ A : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (x : ι → A)
    (hx : centeredWordEnvelope label target base R G x ≠ 0) :
    ∃ U ∈ (nonsingletonSlots label).powerset,
      LitConsistent (nonsingletonSlots label \ U) label target ∧ R x ≠ 0 ∧
      selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
        (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x ≠ 0 := by
  by_contra hn
  apply hx
  apply sum_eq_zero
  intro U hU
  split_ifs with hL
  · by_cases hRx : R x = 0
    · rw [hRx, zero_mul]
    · have hd : selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x = 0 := by
        by_contra hd
        exact hn ⟨U, hU, hL, hRx, hd⟩
      rw [hd, abs_zero, mul_zero]
  · rfl

theorem uniform_weighted_centered_word_envelope {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
        (FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
          (centeredWordEnvelope label target base R G) := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  apply (uniform_weighted_centered_word_majorant B p hp hpB label target base
    htarget R G hR hRdep).trans
  calc
    _ ≤ ∑ U ∈ (nonsingletonSlots label).powerset,
        (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * μ.average
          (fun x => if LitConsistent (nonsingletonSlots label \ U) label target then
            R x * |selectedMixedDifference (singletonLabels label)
              (singletonTarget label target base)
              (fun y => G (forceCoordinates ((nonsingletonSlots label \ U).image label)
                (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|
          else 0) := by
      apply sum_le_sum
      intro U hU
      split_ifs
      · apply mul_le_mul_of_nonneg_right
        · simpa only [inv_one, one_pow, mul_one] using
            full_word_designated_reciprocal_bound label U (mem_powerset.mp hU) p 1
              (by norm_num) (fun i => by exact_mod_cast hp i)
        · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · simp only [FiniteLaw.average_const, mul_zero, le_refl]
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp only [centeredWordEnvelope, FiniteLaw.average, mul_sum]
      rw [sum_comm]

end TwoPointCorrelations
end MWalksWeightedWordEnvelope

section MBoundsCenteredWitnessCatalog
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem centered_words_le_witness_catalog {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι] {D n : ℕ} (slots : ℕ → ℕ)
    (P Q : Finset ℕ) (F : Finset (List SignedStep))
    (p : ι → ℕ) (hinj : Function.Injective p) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (label : List SignedStep → τ → ι) (target : List SignedStep → τ → Fin B)
    (base : ι → Fin B) (R G : List SignedStep → (ι → Fin B) → ℝ)
    (C : List SignedStep → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < p (label main t))
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hG : ∀ main ∈ F, ∀ x, |G main x| ≤ 1)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ K)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hS : ∀ main ∈ F, ∀ i ∈ univ.image (label main), p i ∈ wordDivisorPrimeSupport main)
    (hsupport : ∀ main ∈ F, ∀ x,
      centeredWordEnvelope (label main) (target main) base (R main) (G main) x ≠ 0 →
      ∃ r : Fin (D + 1), ∃ d : WitnessRecord n r.val,
        ∃ e : PrimeWordEncoding r.val (slots r.val) P Q,
          EncodedPaddingWitnessEvent (univ.image (label main)) d e main p B h s J supply x) :
    (∑ main ∈ F,
      |(FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))).average
        (fun x => R main x * (∏ t,
          ((if x (label main t) = target main t then (1 : ℝ) else 0) -
            (p (label main t) : ℝ)⁻¹)) * G main x)|) ≤
      K * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : PrimeWordEncoding r.val (slots r.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (p i) (hp i) (hpB i))
  let envelope (main : List SignedStep) :=
    centeredWordEnvelope (label main) (target main) base (R main) (G main)
  calc
    _ ≤ ∑ main ∈ F, (∏ i ∈ univ.image (label main), (p i : ℝ)⁻¹) *
        μ.average (fun x => |envelope main x|) := by
      apply sum_le_sum
      intro main hm
      have hb := uniform_weighted_centered_word_envelope B p hp hpB (label main)
        (target main) base (htarget main hm) (R main) (G main) (hR main hm) (hRdep main hm)
      have he : (fun x => |envelope main x|) = envelope main := by
        funext x
        exact abs_of_nonneg (centeredWordEnvelope_nonneg _ _ _ _ _ (hR main hm) x)
      rw [he]
      exact hb
    _ ≤ _ := by
      apply weighted_supported_padding_averages_le_catalog slots F
        (fun main => univ.image (label main)) p hinj B h s J supply hp hpB hP hQ
        hcover hS envelope K hK _ hsupport
      intro main hm x
      rw [abs_of_nonneg (centeredWordEnvelope_nonneg _ _ _ _ _ (hR main hm) x)]
      exact (centeredWordEnvelope_le (label main) (target main) base (R main) (G main)
        (C main) (hC main hm) (hRC main hm) (hG main hm) x).trans (hcost main hm)

end TwoPointCorrelations
end MBoundsCenteredWitnessCatalog

section MWalksTupleResidueLabels
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma tuplePrimeAt_columnTupleWord_iff {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ q ∈ P j, q.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (q v : ℕ) :
    TuplePrimeAt (columnTupleWord w forward padding) q v ↔
      ∃ i : Fin R, ∃ j : Fin J, i.val = v ∧ (w j i).val = q := by
  constructor
  · intro hq
    have hv : v < R := by simpa only [columnTupleWord, List.length_ofFn] using hq.index_lt
    have hd := ((tuplePrimeAt_iff_getElem _ q v hq.index_lt).mp hq).2
    have hd' : q ∣ columnTuple w ⟨v, hv⟩ := by
      simpa only [columnTupleWord, List.getElem_ofFn] using hd
    have hmem : q ∈ (columnTuple w ⟨v, hv⟩).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq.1, hd', (columnTuple_squarefree w _ hprime hdisjoint).ne_zero⟩
    rw [columnTuple_primeFactors w _ hprime hdisjoint] at hmem
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    exact ⟨⟨v, hv⟩, j, rfl, hj⟩
  · rintro ⟨i, j, rfl, rfl⟩
    have hv : i.val < (columnTupleWord w forward padding).length := by
      simpa only [columnTupleWord, List.length_ofFn] using i.isLt
    apply (tuplePrimeAt_iff_getElem _ _ _ hv).mpr
    refine ⟨hprime j _ (w j i).property, ?_⟩
    have hd : (w j i).val ∣ columnTuple w i :=
      dvd_prod_of_mem (fun l => (w l i).val) (mem_univ j)
    simpa only [columnTupleWord, List.getElem_ofFn, Fin.eta] using hd

lemma tuple_label_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (c : ι) :
    c ∈ univ.image label ↔ p c ∈ tuplePrimeSupport w := by
  rw [mem_tuplePrimeSupport]
  constructor
  · rintro hc
    obtain ⟨⟨i, j⟩, _, hc⟩ := mem_image.mp hc
    exact ⟨j, i, (hlabel i j).symm.trans (congrArg p hc)⟩
  · rintro ⟨j, i, hi⟩
    exact mem_image.mpr ⟨(i, j), mem_univ _, hinj ((hlabel i j).trans hi)⟩

lemma tuple_singleton_position {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ q ∈ P j, q.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (c : singletonLabels label) (v : ℕ)
    (hv : TuplePrimeAt (columnTupleWord w forward padding) (p c) v) :
    v = (singletonRepresentative label c).1.val := by
  obtain ⟨i, j, hi, hj⟩ :=
    (tuplePrimeAt_columnTupleWord_iff w forward padding hprime hdisjoint (p c) v).mp hv
  have he : label (i, j) = c.val := hinj ((hlabel i j).trans hj)
  have ht := singleton_occurrence_unique label c (i, j) he
  exact hi.symm.trans (congrArg (fun t : Fin R × Fin J => t.1.val) ht)

end TwoPointCorrelations
end MWalksTupleResidueLabels

section MBoundsAmbientTupleLabels
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma columnPrimeValue_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun c : (j : Fin J) × P j => c.2.val) := by
  rintro ⟨j, p⟩ ⟨l, q⟩ hpq
  change p.val = q.val at hpq
  have hjl : j = l := by
    by_contra hne
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hne)) p.property (hpq.symm ▸ q.property)
  subst l
  exact congrArg (Sigma.mk j) (Subtype.ext hpq)

lemma tuple_label_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (t u : Fin R × Fin J) :
    label t = label u ↔ tupleSlotLabel w t = tupleSlotLabel w u := by
  rw [← hinj.eq_iff, ← (columnPrimeValue_injective hdisjoint).eq_iff]
  change p (label t) = p (label u) ↔ (w t.2 t.1).val = (w u.2 u.1).val
  rw [show p (label t) = (w t.2 t.1).val from hlabel t.1 t.2,
    show p (label u) = (w u.2 u.1).val from hlabel u.1 u.2]

lemma tuple_label_singletonSlots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    singletonSlots label = singletonSlots (tupleSlotLabel w) := by
  have he (t : Fin R × Fin J) : labelOccurrences label (label t) =
      labelOccurrences (tupleSlotLabel w) (tupleSlotLabel w t) := by
    ext u
    simp only [labelOccurrences, mem_filter, mem_univ, true_and]
    exact tuple_label_eq_iff w hdisjoint p hinj label hlabel u t
  ext t
  simp only [singletonSlots, singletonLabels, mem_filter, mem_univ, true_and, he]

lemma tuple_label_singleton_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (singletonLabels label).card = columnSingletonCount w := by
  calc
    _ = (singletonSlots label).card := (singleton_slot_count label).symm
    _ = (singletonSlots (tupleSlotLabel w)).card :=
      congrArg Finset.card (tuple_label_singletonSlots w hdisjoint p hinj label hlabel)
    _ = _ := (singleton_slot_count (tupleSlotLabel w)).trans (tupleSlotLabel_singletons w)

lemma tuple_label_perfectRows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (U : Finset (Fin R × Fin J)) :
    perfectRows label U = perfectRows (tupleSlotLabel w) U := by
  simp only [perfectRows, tuple_label_singletonSlots w hdisjoint p hinj label hlabel]

lemma tuple_label_reciprocal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) = columnReciprocalWeight w := by
  have he : (univ.image label).image p = tuplePrimeSupport w := by
    ext q
    simp only [mem_image, mem_univ, true_and, mem_tuplePrimeSupport]
    constructor
    · rintro ⟨i, ⟨t, rfl⟩, rfl⟩
      exact ⟨t.2, t.1, (hlabel t.1 t.2).symm⟩
    · rintro ⟨j, i, rfl⟩
      exact ⟨label (i, j), ⟨(i, j), rfl⟩, hlabel i j⟩
  rw [← tuplePrimeSupport_reciprocal w hdisjoint, ← he]
  exact (prod_image (g := p) (f := fun q : ℕ => (q : ℝ)⁻¹)
    (fun _ _ _ _ h => hinj h)).symm

theorem designatedReciprocal_le_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : ColumnPrimeAssignment J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (hp : ∀ i, 0 < p i)
    (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ nonsingletonSlots label) :
    designatedReciprocal p (singletonLabels label) (nonsingletonSlots label \ U) U label ≤
      columnReciprocalWeight w := by
  have hb := full_word_designated_reciprocal_bound label U hU p 1
    (by norm_num) (fun i => by exact_mod_cast hp i)
  rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  simpa only [inv_one, one_pow, mul_one, tuple_label_reciprocal w hdisjoint p hinj label hlabel]
    using hb

end TwoPointCorrelations
end MBoundsAmbientTupleLabels

section MBoundsSuppliedTupleWords
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma columnTupleWord_pairs {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs) :
    ∀ a ∈ columnTupleWord w forward padding, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i

lemma ProhibitedPrimeFamily.supplied_word_support_subset {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (word : List SignedStep)
    (hpairs : ∀ a ∈ word, (a.tuple, a.padding) ∈ data.pairs) :
    wordDivisorPrimeSupport word ⊆ data.P ∪ data.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hpair := hpairs a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (data.padding_squarefree _ hpair).ne_zero
    (data.tuple_squarefree _ hpair).ne_zero, mem_union] at hpa
  rcases hpa with hp | hp
  · exact mem_union_right _ (data.padding_pool _ hpair hp)
  · exact mem_union_left _ (data.tuple_pool _ hpair hp)

lemma supplied_tuple_support {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (padding : Fin R → ℕ) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    tuplePrimeSupport w ⊆ data.P ∧ paddingPrimeSupport padding ⊆ data.Q := by
  constructor
  · intro p hp
    obtain ⟨j, i, rfl⟩ := (mem_tuplePrimeSupport w p).mp hp
    apply data.tuple_pool _ (hpairs i)
    rw [columnTuple_primeFactors w i hprime hdisjoint]
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  · intro p hp
    obtain ⟨i, _, hp⟩ := mem_biUnion.mp hp
    exact data.padding_pool _ (hpairs i) hp

lemma supplied_tuple_padding_disjoint {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (padding : Fin R → ℕ) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Disjoint (tuplePrimeSupport w) (paddingPrimeSupport padding) := by
  have hs := supplied_tuple_support data w padding hpairs hprime hdisjoint
  exact data.disjoint.mono hs.1 hs.2

lemma supplied_tuple_label_pool {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (padding : Fin R → ℕ) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ i ∈ univ.image label, i.val ∈ data.P := by
  intro i hi
  apply (supplied_tuple_support data w padding hpairs hprime hdisjoint).1
  exact (tuple_label_support w Subtype.val Subtype.val_injective label hlabel i).mp hi

lemma supplied_tuple_label_seen {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ i ∈ univ.image label, i.val ∈ wordDivisorPrimeSupport (columnTupleWord w forward padding) := by
  intro i hi
  rw [tupleWord_primeSupport w forward padding hprime hdisjoint
    (fun i => (data.padding_squarefree _ (hpairs i)).ne_zero)]
  exact mem_union_left _ ((tuple_label_support w Subtype.val Subtype.val_injective label hlabel i).mp hi)

lemma supplied_tuple_label_cover {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ (k : Fin (columnTupleWord w forward padding).length) (p : ↥(data.P ∪ data.Q)),
      p.val ∈ ((columnTupleWord w forward padding).get k).tuple.primeFactors →
        p ∈ univ.image label := by
  intro k p hp
  have hk : k.val < R := by simpa only [columnTupleWord, List.length_ofFn] using k.isLt
  let i : Fin R := ⟨k.val, hk⟩
  have hi : ((columnTupleWord w forward padding).get k).tuple = columnTuple w i := by
    change ((List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))[k.val]).tuple = _
    simp only [List.getElem_ofFn]
    rfl
  rw [hi, columnTuple_primeFactors w i hprime hdisjoint] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(i, j), mem_univ _, Subtype.ext ((hlabel i j).trans hj)⟩

theorem supplied_tuple_padding_retained {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : ProhibitedPrimeFamily h J M) (w : ColumnPrimeAssignment J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : MainPaddingTests Subtype.val h B (columnTupleWord w forward padding) x) :
    RetainedMainTests Subtype.val (univ.image label) h B (columnTupleWord w forward padding) x := by
  apply mainPaddingTests_retained Subtype.val (univ.image label) h B
    (columnTupleWord w forward padding) x
    (fun a ha => (data.padding_squarefree _
      (columnTupleWord_pairs data w forward padding hpairs a ha)).ne_zero)
    (fun a ha => (data.tuple_squarefree _
      (columnTupleWord_pairs data w forward padding hpairs a ha)).ne_zero)
    (supplied_tuple_label_cover data w forward padding hprime hdisjoint label hlabel) hx

end TwoPointCorrelations
end MBoundsSuppliedTupleWords

section MBoundsNumericalTupleLabels
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ofFn_step_get {R : ℕ} (step : Fin R → SignedStep) (k : Fin (List.ofFn step).length) :
    (List.ofFn step).get k = step ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩ := by
  change (List.ofFn step)[k.val] = _
  simp only [List.getElem_ofFn]

lemma numerical_label_cover {h J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ k : Fin (List.ofFn step).length, ∀ p : ↥(data.P ∪ data.Q),
      p.val ∈ ((List.ofFn step).get k).tuple.primeFactors → p ∈ univ.image label := by
  intro k p hp
  rw [ofFn_step_get, hlabel] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(_, j), mem_univ _, Subtype.ext hj⟩

lemma numerical_label_pool {h J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ data.P := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply data.tuple_pool _ (hpairs i)
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

lemma numerical_word_pairs {h J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep)
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs) :
    ∀ a ∈ List.ofFn step, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i

lemma numerical_label_seen {h J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ wordDivisorPrimeSupport (List.ofFn step) := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply mem_biUnion.mpr
  refine ⟨step i, List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  rw [Nat.primeFactors_mul (data.padding_squarefree _ (hpairs i)).ne_zero
    (data.tuple_squarefree _ (hpairs i)).ne_zero]
  apply mem_union_right
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

lemma numerical_padding_retained {h J M R B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : MainPaddingTests Subtype.val h B (List.ofFn step) x) :
    RetainedMainTests Subtype.val (univ.image label) h B (List.ofFn step) x := by
  apply mainPaddingTests_retained Subtype.val _ h B (List.ofFn step) x
    (fun a ha => (data.padding_squarefree _ (numerical_word_pairs data step hpairs a ha)).ne_zero)
    (fun a ha => (data.tuple_squarefree _ (numerical_word_pairs data step hpairs a ha)).ne_zero)
    (numerical_label_cover data step label hlabel) hx

lemma numerical_singleton_position {h J M R : ℕ} (data : ProhibitedPrimeFamily h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val))
    (c : singletonLabels label) (v : ℕ)
    (hv : TuplePrimeAt (List.ofFn step) c.val.val v) :
    v = (singletonRepresentative label c).1.val := by
  have hvR : v < R := by simpa only [List.length_ofFn] using hv.index_lt
  let i : Fin R := ⟨v, hvR⟩
  have hd := ((tuplePrimeAt_iff_getElem _ _ _ hv.index_lt).mp hv).2
  have hd' : c.val.val ∣ (step i).tuple := by
    simpa only [List.getElem_ofFn] using hd
  have hm : c.val.val ∈ (step i).tuple.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hv.1, hd', (data.tuple_squarefree _ (hpairs i)).ne_zero⟩
  rw [hlabel] at hm
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  have he : label (i, j) = c.val := Subtype.ext hj
  exact congrArg (fun t : Fin R × Fin J => t.1.val)
    (singleton_occurrence_unique label c (i, j) he)

end TwoPointCorrelations
end MBoundsNumericalTupleLabels

section MWalksWitnessRecordBounds
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma mem_recordedWitnessWord {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (t : SignedStep) :
    t ∈ recordedWitnessWord main word ↔ t ∈ main ∨ ∃ i, t ∈ word i := by
  simp [recordedWitnessWord]

lemma recordedWitnessWord_length {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    (recordedWitnessWord main word).length = main.length + ∑ i, (word i).length := by
  simp [recordedWitnessWord, List.length_flatten, List.sum_ofFn]

lemma recordedWitnessWord_length_le {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (s : ℕ) (hlen : ∀ i, (word i).length ≤ s) :
    (recordedWitnessWord main word).length ≤ main.length + n * s := by
  rw [recordedWitnessWord_length]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin n, s := sum_le_sum (fun i _ => hlen i)
    _ = _ := by simp

theorem recordedWitnessWord_slots_le {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (J M : ℕ)
    (hmain : ∀ t ∈ main, t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M)
    (hword : ∀ i t, t ∈ word i →
      t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot (recordedWitnessWord main word).get) ≤
      (recordedWitnessWord main word).length * (J + M) := by
  have hvalid (t : SignedStep) (ht : t ∈ recordedWitnessWord main word) :
      t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M := by
    rcases (mem_recordedWitnessWord main word t).mp ht with ht | ⟨i, hi⟩
    · exact hmain t ht
    · exact hword i t hi
  exact actualPrimeSlot_card_le _ J M
    (fun i => (hvalid _ (List.get_mem _ i)).1)
    (fun i => (hvalid _ (List.get_mem _ i)).2)

end TwoPointCorrelations
end MWalksWitnessRecordBounds

section MBoundsSingletonEncodedSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

def WitnessStepAdmissible (P Q : Finset ℕ) (J M : ℕ) (t : SignedStep) : Prop :=
  Squarefree t.tuple ∧ Squarefree t.padding ∧
    t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M ∧
    t.tuple.primeFactors ⊆ P ∧ t.padding.primeFactors ⊆ Q

theorem selected_residue_has_encoded_witness {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hSmain : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : selectedMixedDifference S a
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (R.val * (J + M)) P Q,
        EncodedWitnessHybridEvent d e main p B h s J supply x := by
  have hsq (w) (t) (ht : t ∈ word w) := (hwordvalid w t ht).1
  obtain ⟨index, _hindex, hnum, y, hy, htests⟩ :=
    selected_residue_witnesses_and_hybrid S p hprime hinj B h s J n supply main word
      attachment a x hatt hminimal hlen hsq hdivsq hcard hsupport hpad hcover
      position hmain hnonzero hn
  let v := recordedWitnessWord main (fun i => word (index i))
  have hvlen : v.length ≤ D :=
    (recordedWitnessWord_length_le main (fun i => word (index i)) s
      (fun i => hlen (index i))).trans hD
  have hvalid (t) (ht : t ∈ v) : WitnessStepAdmissible P Q J M t := by
    rcases (mem_recordedWitnessWord main (fun i => word (index i)) t).mp ht with
      ht | ⟨i, hi⟩
    · exact hmainvalid t ht
    · exact hwordvalid (index i) t hi
  have hslots : Fintype.card (ActualPrimeSlot v.get) ≤ v.length * (J + M) := by
    exact recordedWitnessWord_slots_le main (fun i => word (index i)) J M
      (fun t ht => ⟨(hmainvalid t ht).2.2.1, (hmainvalid t ht).2.2.2.1⟩)
      (fun i t ht => ⟨(hwordvalid (index i) t ht).2.2.1,
        (hwordvalid (index i) t ht).2.2.2.1⟩)
  have hdisjoint (t) (ht : t ∈ v) (u) (hu : u ∈ v) :
      Disjoint t.tuple.primeFactors u.padding.primeFactors :=
    hPQ.mono (hvalid t ht).2.2.2.2.1 (hvalid u hu).2.2.2.2.2
  obtain ⟨d, e, he, hdecode, hem, hew, hea, heweight⟩ :=
    actual_witness_has_encoded_record main (fun i => word (index i))
      (fun i => attachment (index i)) (fun i => hatt (index i)) P Q (v.length * (J + M))
      h s J supply p hnum hslots (fun t ht => (hvalid t ht).1)
      (fun t ht => (hvalid t ht).2.1) (fun t ht => (hvalid t ht).2.2.2.2.1)
      (fun t ht => (hvalid t ht).2.2.2.2.2) hdisjoint hP
  refine ⟨⟨v.length, Nat.lt_succ_of_le hvlen⟩, d, e, he, ⟨hem, ?_, heweight⟩, y, ?_, ?_⟩
  · rw [hdecode]
    congr 1
    funext i
    simpa only [hdecode] using (hew i).symm
  · intro i hi
    exact hy i (fun his => hi (hSmain i his))
  · intro i
    rw [hew i, hea i]
    exact htests i

end TwoPointCorrelations
end MBoundsSingletonEncodedSupport

section MBoundsSingletonPaddingSupport
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem selected_residue_has_padding_witness {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (V : Finset ι) (hSV : S ⊆ V) (hretain : RetainedMainTests p V h B main x)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : selectedMixedDifference S a
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (R.val * (J + M)) P Q,
        EncodedPaddingWitnessEvent V d e main p B h s J supply x := by
  have hsq (w) (t) (ht : t ∈ word w) := (hwordvalid w t ht).1
  obtain ⟨index, _hindex, hnum, y, hy, htests⟩ :=
    selected_residue_witnesses_and_hybrid S p hprime hinj B h s J n supply main word
      attachment a x hatt hminimal hlen hsq hdivsq hcard hsupport hpad hcover
      position hmain hnonzero hn
  let v := recordedWitnessWord main (fun i => word (index i))
  have hvlen : v.length ≤ D :=
    (recordedWitnessWord_length_le main (fun i => word (index i)) s
      (fun i => hlen (index i))).trans hD
  have hvalid (t) (ht : t ∈ v) : WitnessStepAdmissible P Q J M t := by
    rcases (mem_recordedWitnessWord main (fun i => word (index i)) t).mp ht with
      ht | ⟨i, hi⟩
    · exact hmainvalid t ht
    · exact hwordvalid (index i) t hi
  have hslots : Fintype.card (ActualPrimeSlot v.get) ≤ v.length * (J + M) := by
    exact recordedWitnessWord_slots_le main (fun i => word (index i)) J M
      (fun t ht => ⟨(hmainvalid t ht).2.2.1, (hmainvalid t ht).2.2.2.1⟩)
      (fun i t ht => ⟨(hwordvalid (index i) t ht).2.2.1,
        (hwordvalid (index i) t ht).2.2.2.1⟩)
  have hdisjoint (t) (ht : t ∈ v) (u) (hu : u ∈ v) :
      Disjoint t.tuple.primeFactors u.padding.primeFactors :=
    hPQ.mono (hvalid t ht).2.2.2.2.1 (hvalid u hu).2.2.2.2.2
  obtain ⟨d, e, he, hdecode, hem, hew, hea, heweight⟩ :=
    actual_witness_has_encoded_record main (fun i => word (index i))
      (fun i => attachment (index i)) (fun i => hatt (index i)) P Q (v.length * (J + M))
      h s J supply p hnum hslots (fun t ht => (hvalid t ht).1)
      (fun t ht => (hvalid t ht).2.1) (fun t ht => (hvalid t ht).2.2.2.2.1)
      (fun t ht => (hvalid t ht).2.2.2.2.2) hdisjoint hP
  refine ⟨⟨v.length, Nat.lt_succ_of_le hvlen⟩, d, e, he, ⟨hem, ?_, heweight⟩, hretain, y, ?_, ?_⟩
  · rw [hdecode]
    congr 1
    funext i
    simpa only [hdecode] using (hew i).symm
  · intro i hi
    exact hy i (fun his => hi (hSV his))
  · intro i
    rw [hew i, hea i]
    exact htests i

theorem forced_selected_residue_has_padding_witness {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a b x : ι → Fin B) (lit : Finset ι) (hSlit : Disjoint S lit)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (V : Finset ι) (hSV : S ⊆ V) (hlitV : lit ⊆ V)
    (hretain : RetainedMainTests p V h B main x)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : selectedMixedDifference S a
      (fun z => witnessAvoidance (fun w y => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B y)) (forceCoordinates lit b z)) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : PrimeWordEncoding R.val (R.val * (J + M)) P Q,
        EncodedPaddingWitnessEvent V d e main p B h s J supply x := by
  let F : (ι → Fin B) → ℝ := witnessAvoidance (fun w z => decide
    (AttachedResiduePositiveWord p h (word w)
      (wordDisplacement h (main.take (attachment w))) B z))
  have hnz : selectedMixedDifference S a F (forceCoordinates lit b x) ≠ 0 := by
    rw [← selectedMixedDifference_force_disjoint S lit hSlit a b x F]
    exact hnonzero
  have hsame : ∀ i, i ∉ V → forceCoordinates lit b x i = x i := by
    intro i hi
    have hilit : i ∉ lit := fun hilit => hi (hlitV hilit)
    simp only [forceCoordinates_apply, hilit, ite_false]
  have hretain' : RetainedMainTests p V h B main (forceCoordinates lit b x) :=
    (retainedMainTests_congr p V h B main _ x hsame).mpr hretain
  obtain ⟨R, d, e, he⟩ := selected_residue_has_padding_witness S p hprime hinj
    B h s J n M D P Q supply main word attachment a (forceCoordinates lit b x)
    hatt hminimal hlen hdivsq hcard hsupport hpad hcover position hmain V hSV hretain'
    hmainvalid hwordvalid hP hPQ hD hnz hn
  exact ⟨R, d, e, (EncodedPaddingWitnessEvent.congr V d e main p B h s J supply
    (forceCoordinates lit b x) x hsame).mp he⟩

end TwoPointCorrelations
end MBoundsSingletonPaddingSupport

section MBoundsSingletonWordEnvelope
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem singleton_envelope_has_padding_witness {ι τ W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype W] [DecidableEq W]
    (label : τ → ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (B h s J n M D : ℕ)
    (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (target : τ → Fin B) (base x : ι → Fin B) (R : (ι → Fin B) → ℝ)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (ForwardProhibited h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ singletonLabels label, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ wordDivisorPrimeSupport (word w) → ∃ i, p i = q)
    (position : singletonLabels label → ℕ)
    (hmain : ∀ i : singletonLabels label, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hretain : R x ≠ 0 → RetainedMainTests p (univ.image label) h B main x)
    (hmainvalid : ∀ t ∈ main, WitnessStepAdmissible P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → WitnessStepAdmissible P Q J M t)
    (hP : ∀ q ∈ P, q.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hn : n * (s * J) < (singletonLabels label).card)
    (hne : centeredWordEnvelope label target base R
      (witnessAvoidance (fun w z => decide (AttachedResiduePositiveWord p h (word w)
        (wordDisplacement h (main.take (attachment w))) B z))) x ≠ 0) :
    ∃ r : Fin (D + 1), ∃ d : WitnessRecord n r.val,
      ∃ e : PrimeWordEncoding r.val (r.val * (J + M)) P Q,
        EncodedPaddingWitnessEvent (univ.image label) d e main p B h s J supply x := by
  obtain ⟨U, _hU, _hL, hRx, hd⟩ := centeredWordEnvelope_ne_zero label target base R _ x hne
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := singleton_occurrence_exists label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hlit : (nonsingletonSlots label \ U).image label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  exact forced_selected_residue_has_padding_witness (singletonLabels label) p hprime hinj
    B h s J n M D P Q supply main word attachment (singletonTarget label target base)
    (litForcedTarget (nonsingletonSlots label \ U) label target base) x
    ((nonsingletonSlots label \ U).image label) (singleton_disjoint_designated label U)
    hatt hminimal hlen hdivsq hcard hsupport hpad hcover position hmain
    (univ.image label) hS hlit (hretain hRx) hmainvalid hwordvalid hP hPQ hD hd hn

end TwoPointCorrelations
end MBoundsSingletonWordEnvelope

end DyadicChowlaOai007
