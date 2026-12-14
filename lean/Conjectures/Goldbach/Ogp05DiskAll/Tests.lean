import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.ProbPad
import Conjectures.Goldbach.Ogp05DiskAll.HighRank
import Conjectures.Goldbach.Ogp00ElliottAll.Trace24

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MBoundsMainPaddingTests

open Finset
open scoped Classical

def MainPaddingTests {ι : Type*} (p : ι → G) (h : G) (B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    (resDigit (p i) ((x i).val)) = -(gModMk (p i) ((wordDisplacement h (main.take k.val) : G)))

theorem mainPaddingTests_retained {ι : Type*} [DecidableEq ι]
    (p : ι → G) (S : Finset ι) (h : G) (B : ℕ) (main : List SignedStep) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : MainPaddingTests p h B main x) : RetainedMainTests p S h B main x := by
  intro i hi k hk
  rw [primeFactors_mul (hpad _ (List.get_mem main k))
    (htuple _ (List.get_mem main k)), mem_union] at hk
  rcases hk with hk | hk
  · exact hx k i hk
  · exact (hi (hcover k i hk)).elim

theorem mainPaddingTests_congr {ι : Type*} [DecidableEq ι]
    (p : ι → G) (S : Finset ι) (h : G) (B : ℕ) (main : List SignedStep)
    (hsep : ∀ (k : Fin main.length) i, p i ∈ (main.get k).padding.primeFactors → i ∉ S)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    MainPaddingTests p h B main x ↔ MainPaddingTests p h B main y := by
  constructor
  · intro hx k i hi
    rw [← hxy i (hsep k i hi)]
    exact hx k i hi
  · intro hy k i hi
    rw [hxy i (hsep k i hi)]
    exact hy k i hi

noncomputable def paddingWeightedFunction {ι : Type*} (p : ι → G)
    (h : G) (B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ) (x : ι → Fin B) : ℝ :=
  if MainPaddingTests p h B main x then R x else 0

lemma paddingWeightedFunction_nonneg {ι : Type*} (p : ι → G)
    (h : G) (B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ)
    (hR : ∀ x, 0 ≤ R x) (x : ι → Fin B) :
    0 ≤ paddingWeightedFunction p h B main R x := by
  unfold paddingWeightedFunction
  split_ifs
  · exact hR x
  · exact le_rfl

lemma paddingWeightedFunction_le {ι : Type*} (p : ι → G)
    (h : G) (B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hR : ∀ x, R x ≤ C) (x : ι → Fin B) :
    paddingWeightedFunction p h B main R x ≤ C := by
  unfold paddingWeightedFunction
  split_ifs
  · exact hR x
  · exact hC

theorem paddingWeightedFunction_retained {ι : Type*} [DecidableEq ι]
    (p : ι → G) (S : Finset ι) (h : G) (B : ℕ) (main : List SignedStep)
    (R : (ι → Fin B) → ℝ) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : paddingWeightedFunction p h B main R x ≠ 0) :
    RetainedMainTests p S h B main x := by
  apply mainPaddingTests_retained p S h B main x hpad htuple hcover
  by_contra hn
  exact hx (ite_eq_right hn)

theorem paddingWeightedFunction_invariant {ι : Type*} [DecidableEq ι]
    (p : ι → G) (S : Finset ι) (h : G) (B : ℕ) (main : List SignedStep)
    (R : (ι → Fin B) → ℝ)
    (hsep : ∀ (k : Fin main.length) i, p i ∈ (main.get k).padding.primeFactors → i ∉ S)
    (hR : ∀ x y, (∀ i, i ∉ S → x i = y i) → R x = R y)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    paddingWeightedFunction p h B main R x = paddingWeightedFunction p h B main R y := by
  unfold paddingWeightedFunction
  rw [mainPaddingTests_congr p S h B main hsep x y hxy, hR x y hxy]

end MBoundsMainPaddingTests

section MBoundsWeightedCenteredWord

open Finset
open scoped Classical

theorem uniform_weighted_centered_word_majorant {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → G) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < gnorm (p (label t)))
    (R Gfun : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun x)| ≤
      ∑ U ∈ (nonsingletonSlots label).powerset,
        if LitConsistent (nonsingletonSlots label \ U) label target then
          designatedReciprocal (fun i => gnorm (p i)) (singletonLabels label) (nonsingletonSlots label \ U) U label *
            (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
              (fun x => R x * |selectedMixedDifference (singletonLabels label)
                (singletonTarget label target base)
                (fun y => Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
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
          Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x =
      R x * selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
        (fun y => Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
          (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x := by
    simp_rw [hforce]
    exact selectedMixedDifference_invariant_factor _ _ hS _ x R _ hRdep
  have he : (fun x => R x * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun x) =
      (fun x => (1 : ℝ) * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * (R x * Gfun x)) := by
    funext x
    ring
  rw [he]
  apply (uniform_centered_word_majorant B (fun i => gnorm (p i)) hp hpB label target base htarget
    1 (by norm_num) (fun x => R x * Gfun x)).trans_eq
  apply sum_congr rfl
  intro U _
  split_ifs
  · simp only [one_mul, hdelta, abs_mul, abs_of_nonneg (hR _)]
  · rfl

end MBoundsWeightedCenteredWord

section MBoundsWeightedDivisorWord

open Finset
open scoped Classical

theorem uniform_weighted_divisor_word_average {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → G) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (label : τ → ι) (offset : τ → G) (R Gfun : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if (p (label t) : G) ∣ liftDigit (p (label t)) (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun z) =
    (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun z) := by
  have he := uniform_divisor_word_average B p hp hpB label offset 1 (fun z => R z * Gfun z)
  have hl : (fun z : ι → Fin B => R z * (∏ t,
      ((if (p (label t) : G) ∣ liftDigit (p (label t)) (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if (p (label t) : G) ∣ liftDigit (p (label t)) (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (gnorm (p (label t)) : ℝ)⁻¹)) * (R z * Gfun z)) := by
    funext z
    ring
  have hr : (fun z : ι → Fin B => R z * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * Gfun z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (gnorm (p (label t)) : ℝ)⁻¹)) * (R z * Gfun z)) := by
    funext z
    ring
  rw [hl, hr]
  exact he

end MBoundsWeightedDivisorWord

section MWalksRetainedMainProbability

open Finset
open scoped Classical

theorem tuple_weight_mul_retained_main_probability_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : ℕ) (h : G) (p : ι → G)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (S : Finset ι) (main : List SignedStep)
    (hS : ∀ i ∈ S, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q) :
    (∏ i ∈ S, (gnorm (p i) : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).probability
        (RetainedMainTests p S h B main) ≤
      ∏ q ∈ wordDivisorPrimeSupport main, (gnorm q : ℝ)⁻¹ := by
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

end MWalksRetainedMainProbability

section MBoundsWeightedDesignationBound

open Finset
open scoped Classical

theorem weighted_designation_bound {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (h : G) (p : ι → G) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (main : List SignedStep) (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (U : Finset τ) (hU : U ⊆ nonsingletonSlots label) (H C : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ gnorm (p i))
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport main)
    (hcover : ∀ q ∈ wordDivisorPrimeSupport main, ∃ i, p i = q)
    (R Gfun : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |Gfun x| ≤ 1)
    (hretain : ∀ x, R x ≠ 0 → RetainedMainTests p (univ.image label) h B main x) :
    designatedReciprocal (fun i => gnorm (p i)) (singletonLabels label) (nonsingletonSlots label \ U) U label *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
        (fun x => R x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
          extraReciprocalExponent (litOccurrences label (designationLit U) i).card
            (unlitOccurrences label (designationLit U) i).card) *
        ∏ q ∈ wordDivisorPrimeSupport main, (gnorm q : ℝ)⁻¹ := by
  let μ := FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))
  let delta := selectedMixedDifference (singletonLabels label) (singletonTarget label target base)
    (fun y => Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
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
  have hc := full_word_designated_reciprocal_bound_on_support label U hU (fun i => gnorm (p i)) H hH hpH
  have hprob := tuple_weight_mul_retained_main_probability_le B h p hinj hp hpB
    (univ.image label) main hS hcover
  calc
    _ ≤ ((∏ i ∈ univ.image label, (gnorm (p i) : ℝ)⁻¹) * H⁻¹ ^ E) *
        ((C * 2 ^ (singletonLabels label).card) *
          μ.probability (RetainedMainTests p (univ.image label) h B main)) := by
      apply mul_le_mul hc hav
      · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · positivity
    _ = ((C * 2 ^ (singletonLabels label).card) * H⁻¹ ^ E) *
        ((∏ i ∈ univ.image label, (gnorm (p i) : ℝ)⁻¹) *
          μ.probability (RetainedMainTests p (univ.image label) h B main)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)

end MBoundsWeightedDesignationBound

section MBoundsWeightedTupleDesignation

open Finset
open scoped Classical

theorem weighted_designation_le_tuple_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) (forward : Fin R → Bool) (q : Fin R → G)
    (hprime : ∀ j, ∀ r ∈ P j, IsPrimaryPrime r)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hq : ∀ i, q i ≠ 0) (hsep : Disjoint (tuplePrimeSupport w) (paddingPrimeSupport q))
    (B : ℕ) (h : G) (p : ι → G) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < gnorm (p i)) (hpB : ∀ i, gnorm (p i) ≤ B)
    (label : Fin R × Fin J → ι) (target : Fin R × Fin J → Fin B) (base : ι → Fin B)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ nonsingletonSlots label) (H C : ℝ)
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hpH : ∀ i ∈ nonsingletonLabels label, H ≤ gnorm (p i))
    (hS : ∀ i ∈ univ.image label, p i ∈ wordDivisorPrimeSupport (columnTupleWord w forward q))
    (hcover : ∀ r ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), ∃ i, p i = r)
    (weight Gfun : (ι → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x) (hwC : ∀ x, weight x ≤ C)
    (hG : ∀ x, |Gfun x| ≤ 1)
    (hretain : ∀ x, weight x ≠ 0 →
      RetainedMainTests p (univ.image label) h B (columnTupleWord w forward q) x) :
    designatedReciprocal (fun i => gnorm (p i)) (singletonLabels label) (nonsingletonSlots label \ U) U label *
      (FiniteLaw.independent (fun i => uniformResidueLaw B (gnorm (p i)) (hp i) (hpB i))).average
        (fun x => weight x * |selectedMixedDifference (singletonLabels label)
          (singletonTarget label target base)
          (fun y => Gfun (forceCoordinates ((nonsingletonSlots label \ U).image label)
            (litForcedTarget (nonsingletonSlots label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) * columnReciprocalWeight w *
        ∏ r ∈ paddingPrimeSupport q, (gnorm r : ℝ)⁻¹ := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hb := weighted_designation_bound B h p hinj hp hpB (columnTupleWord w forward q)
    label target base U hU H C hHp hC hpH hS hcover weight Gfun hw hwC hG hretain
  have he : H⁻¹ ^ (∑ i ∈ nonsingletonLabels label,
      extraReciprocalExponent (litOccurrences label (designationLit U) i).card
        (unlitOccurrences label (designationLit U) i).card) ≤ 1 :=
    pow_le_one₀ (by positivity) ((inv_le_one₀ hHp).mpr hH)
  rw [designation_sdiff_decidable (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  apply hb.trans
  calc
    _ ≤ (C * 2 ^ (singletonLabels label).card) * 1 *
        ∏ r ∈ wordDivisorPrimeSupport (columnTupleWord w forward q), (gnorm r : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_one, ← tupleWord_reciprocal w forward q hprime hdisjoint hq hsep]
      ring

end MBoundsWeightedTupleDesignation
