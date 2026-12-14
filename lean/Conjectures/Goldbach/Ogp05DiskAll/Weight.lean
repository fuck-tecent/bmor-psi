import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.StepCode
import Conjectures.Goldbach.Ogp00ElliottAll.Trace22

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

section MBoundsSplitBadWordSum

open Finset
open scoped Classical

lemma sum_reciprocal_assignments {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset G) :
    (∑ x : ι → P, ∏ i, (gnorm ((x i).val) : ℝ)⁻¹) = primeHarmonicMass P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, primeHarmonicMass] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (gnorm p.val : ℝ)⁻¹)).symm

lemma reciprocal_product_join {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : S → G) (b : {i // i ∉ S} → G) :
    (∏ i, (gnorm (joinCoordinates S a b i) : ℝ)⁻¹) =
      (∏ i : S, (gnorm (a i) : ℝ)⁻¹) * ∏ i : {i // i ∉ S}, (gnorm (b i) : ℝ)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinCoordinates_mem, joinCoordinates_notMem]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]

end MBoundsSplitBadWordSum


section MWalksColumnHarmonicSum

open Finset
open scoped Classical

abbrev ColumnPrimeAssignment (J R : ℕ) (P : Fin J → Finset G) :=
  (j : Fin J) → Fin R → P j

noncomputable def columnReciprocalWeight {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) : ℝ :=
  ∏ j, ∏ p ∈ univ.image (w j), (gnorm p.val : ℝ)⁻¹

lemma columnReciprocalWeight_nonneg {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) : 0 ≤ columnReciprocalWeight w := by
  unfold columnReciprocalWeight
  positivity

theorem same_column_patterns_reciprocal_sum {J R : ℕ} (P : Fin J → Finset G)
    (F : Finset (ColumnPrimeAssignment J R P)) (template : ColumnPrimeAssignment J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∏ j, primeHarmonicMass (P j) ^ (univ.image (template j)).card := by
  let C (j : Fin J) := univ.image (template j)
  let rep (j : Fin J) (c : C j) : Fin R := Classical.choose (mem_image.mp c.property)
  have hrep (j : Fin J) (c : C j) : template j (rep j c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify (j : Fin J) (i : Fin R) : C j :=
    ⟨template j i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : ColumnPrimeAssignment J R P) (hw : w ∈ F) (j : Fin J) (i : Fin R) :
      w j i = w j (rep j (classify j i)) :=
    (hpattern w hw j i _).mpr (hrep j (classify j i)).symm
  let encode (w : ColumnPrimeAssignment J R P) : (j : Fin J) → C j → P j :=
    fun j c => w j (rep j c)
  have hinj : Set.InjOn encode F := by
    intro w hw v hv he
    funext j i
    exact (hconstant w hw j i).trans
      ((congrFun (congrFun he j) (classify j i)).trans (hconstant v hv j i).symm)
  have hweight (w : ColumnPrimeAssignment J R P) (hw : w ∈ F) :
      columnReciprocalWeight w = ∏ j, ∏ c : C j, (gnorm (encode w j c).val : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro j _
    have himage : univ.image (fun c : C j => w j (rep j c)) = univ.image (w j) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨rep j c, mem_univ _, rfl⟩
      · rintro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨classify j i, mem_univ _, (hconstant w hw j i).symm⟩
    rw [← himage, prod_image]
    intro c _ d _ hcd
    apply Subtype.ext
    exact (hrep j c).symm.trans (((hpattern w hw j _ _).mp hcd).trans (hrep j d))
  calc
    _ = ∑ z ∈ F.image encode, ∏ j, ∏ c : C j, (gnorm (z j c).val : ℝ)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl hweight
    _ ≤ ∑ z : (j : Fin J) → C j → P j, ∏ j, ∏ c : C j, (gnorm (z j c).val : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      positivity
    _ = ∏ j, ∑ z : C j → P j, ∏ c, (gnorm (z c).val : ℝ)⁻¹ := by rw [Fintype.prod_sum]
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simpa only [Fintype.card_coe, C] using sum_reciprocal_assignments (ι := C j) (P j)

theorem covered_column_patterns_reciprocal_sum {J R : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset G) (F : Finset (ColumnPrimeAssignment J R P))
    (decode : Code → Fin J → Fin R → Fin R → Bool) (A : ℝ) (M : ℕ)
    (hA : 1 ≤ A) (hmass : ∀ j, primeHarmonicMass (P j) ≤ A)
    (hlabels : ∀ w ∈ F, (∑ j, (univ.image (w j)).card) ≤ M)
    (hcover : ∀ w ∈ F, ∃ c, ∀ j i k, decode c j i k = decide (w j i = w j k)) :
    (∑ w ∈ F, columnReciprocalWeight w) ≤ (Fintype.card Code : ℝ) * A ^ M := by
  let fiber (c : Code) := F.filter (fun w => ∀ j i k, decode c j i k = decide (w j i = w j k))
  have hsum : (∑ w ∈ F, columnReciprocalWeight w) ≤
      ∑ c, ∑ w ∈ fiber c, columnReciprocalWeight w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c, if ∀ j i k, decode c j i k = decide (w j i = w j k)
          then columnReciprocalWeight w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := hcover w hw
        exact le_trans (by simp only [ite_eq_left hc]; exact le_rfl)
          (single_le_sum (s := (univ : Finset Code))
            (f := fun d => if ∀ j i k, decode d j i k = decide (w j i = w j k)
              then columnReciprocalWeight w else 0)
            (fun d _ => ite_nonneg (columnReciprocalWeight_nonneg w) le_rfl) (mem_univ c))
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) : (∑ w ∈ fiber c, columnReciprocalWeight w) ≤ A ^ M := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ j i k, w j i = w j k ↔ v j i = v j k := by
        intro w hw j i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 j i k).symm.trans
          ((mem_filter.mp hv).2 j i k))
      apply (same_column_patterns_reciprocal_sum P (fiber c) v hp).trans
      calc
        _ ≤ ∏ j, A ^ (univ.image (v j)).card := by
          apply prod_le_prod₀
          · intro j _
            exact pow_nonneg (by unfold primeHarmonicMass; positivity) _
          · intro j _
            exact pow_le_pow_left₀ (by unfold primeHarmonicMass; positivity) (hmass j) _
        _ = A ^ (∑ j, (univ.image (v j)).card) := prod_pow_eq_pow_sum _ _ _
        _ ≤ A ^ M := pow_le_pow_right₀ hA (hlabels v (mem_filter.mp hv).1)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp)

end MWalksColumnHarmonicSum

section MBoundsCrudeColumnPatterns

open Finset
open scoped Classical

abbrev CrudeColumnPatternCode (J R : ℕ) := Fin J → Fin R → Fin R

def decodeCrudeColumnPattern {J R : ℕ} (c : CrudeColumnPatternCode J R)
    (j : Fin J) (i k : Fin R) : Bool := decide (c j i = c j k)

theorem crude_column_pattern_cover {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) :
    ∃ c : CrudeColumnPatternCode J R, ∀ j i k,
      decodeCrudeColumnPattern c j i k = decide (w j i = w j k) := by
  refine ⟨fun j => columnRepresentative (w j) ∅, ?_⟩
  intro j i k
  exact decide_eq_decide.mpr (columnRepresentative_eq_iff (w j) ∅ i k)

lemma card_crudeColumnPatternCode (J R : ℕ) :
    Fintype.card (CrudeColumnPatternCode J R) = R ^ (R * J) := by
  simp only [CrudeColumnPatternCode, Fintype.card_fun, Fintype.card_fin, pow_mul]

theorem crude_column_pattern_count_bound (J R : ℕ) (L C : ℝ)
    (hL : 0 < L) (hJ : (J : ℝ) ≤ C * Real.log L)
    (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (CrudeColumnPatternCode J R) : ℝ) ≤
      Real.exp (2 * C * R * (Real.log L) ^ 2) := by
  have hlog : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hR
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogL : 0 ≤ Real.log L := by
    have hp : (1 : ℝ) ≤ L ^ (2 : ℕ) := (by linarith : (1 : ℝ) ≤ R + 1).trans hR
    have hone : 1 ≤ L := by nlinarith
    exact Real.log_nonneg hone
  rw [card_crudeColumnPatternCode]
  push_cast
  calc
    _ ≤ ((R : ℝ) + 1) ^ (R * J) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = Real.exp (((R * J : ℕ) : ℝ) * Real.log ((R : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < R + 1)]
    _ ≤ Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * R * Real.log L by positivity)
      push_cast
      nlinarith

end MBoundsCrudeColumnPatterns

section MBoundsGoodColumnSum

open Finset Filter
open scoped Classical

lemma twice_observed_labels_le_slots_add_singletons
    {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) :
    2 * (univ.image label).card ≤ Fintype.card τ + (singletonLabels label).card := by
  have hlocal (i : ι) :
      2 * (if 0 < (labelOccurrences label i).card then 1 else 0) ≤
        (labelOccurrences label i).card +
          (if (labelOccurrences label i).card = 1 then 1 else 0) := by
    split_ifs <;> omega
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hlocal i)
  rw [← mul_sum, sum_add_distrib, total_label_occurrences] at hs
  have hused : (∑ i : ι, if 0 < (labelOccurrences label i).card then (1 : ℕ) else 0) =
      (univ.image label).card := by
    have hi (i : ι) : 0 < (labelOccurrences label i).card ↔ i ∈ univ.image label := by
      rw [card_pos]
      simp [labelOccurrences, filter_nonempty_iff, mem_image]
    simp only [hi]
    simp
  have hsingle : (∑ i : ι, if (labelOccurrences label i).card = 1 then (1 : ℕ) else 0) =
      (singletonLabels label).card := by simp [singletonLabels, sum_boole]
  rwa [hused, hsingle] at hs

def columnSingletonCount {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) : ℕ :=
  ∑ j, (singletonLabels (w j)).card

lemma column_observed_count {J R : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J R P) :
    2 * (∑ j, (univ.image (w j)).card) ≤ J * R + columnSingletonCount w := by
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin J))) =>
    twice_observed_labels_le_slots_add_singletons (w j))
  simpa only [← mul_sum, sum_add_distrib, Fintype.card_fin, sum_const,
    card_univ, smul_eq_mul, columnSingletonCount] using hs

lemma good_column_observed_count {J k S : ℕ} {P : Fin J → Finset G}
    (w : ColumnPrimeAssignment J (2 * k) P) (hs : columnSingletonCount w ≤ 2 * S) :
    (∑ j, (univ.image (w j)).card) ≤ J * k + S := by
  have h := column_observed_count w
  nlinarith

end MBoundsGoodColumnSum
