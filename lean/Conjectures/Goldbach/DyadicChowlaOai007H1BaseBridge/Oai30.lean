import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai05
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai23
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai29
import Mathlib.Algebra.Order.Floor.Semifield

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai30: 14 source units.
-/

namespace DyadicChowlaOai007

section MBoundsActualPaddingResidues
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma actualPaddingAvailability_lift (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    (fun p : Q => decide ((p.val : ℤ) ∣ n)) = paddingResidueAvailable Q B site z := by
  funext p
  have hd : (p.val : ℤ) ∣ n ↔ (p.val : ℤ) ∣ ((z p).val : ℤ) + site := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_natCast, hn p]
  simp only [paddingResidueAvailable, hd]

lemma actualPaddingWeight_lift (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    actualPaddingWeight Q n = paddingTiltWeight Q (paddingResidueAvailable Q B site z) := by
  rw [actualPaddingWeight_eq_tilt, actualPaddingAvailability_lift Q B site z n hn]

lemma actualPaddingDegree_lift (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    (actualPaddingDegree Q n : ℝ) = booleanCount (paddingResidueAvailable Q B site z) := by
  rw [actualPaddingDegree_eq_available, actualPaddingAvailability_lift Q B site z n hn,
    paddingAvailablePrimes_card, booleanCount_eq_card]
  rfl

lemma actualPaddingBin_lift (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (B : ℕ) (site : ℤ) (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val))
    (η c : ℝ) (j : ℤ) (hη : 0 < η) :
    integerPaddingBinMass Q n η c j =
      literalPaddingBinMass Q (paddingResidueAvailable Q B site z) η c j := by
  rw [← literalPaddingBinMass_integer Q hQ n η c j hη,
    actualPaddingAvailability_lift Q B site z n hn]

theorem ModFiveThetaInput.actual_padding_residue_bin_square (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (B : ℕ) (site : ℤ) (bins : Finset ℤ),
      1 ≤ L → 0 < η → η ≤ 1 →
      ∀ (hQB : ∀ p ∈ paddingPrimeSupply E L, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors (paddingPrimeSupply E L) →
      ∀ N : (paddingPrimeSupply E L → Fin B) → ℤ,
      (∀ z (p : paddingPrimeSupply E L),
        (N z : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.independent (fun p : paddingPrimeSupply E L =>
        uniformResidueLaw B p.val (paddingPrimeSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            (actualPaddingVertex (paddingPrimeSupply E L) (N z)) ^ 2 *
              ∑ j ∈ bins, (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
                (actualPaddingVertex (paddingPrimeSupply E L)) (N z)) ^ 2) /
                  paddingTiltNormalizer (paddingPrimeSupply E L) ≤ C / L := by
  obtain ⟨C, hC, hb⟩ := hP.padding_residue_bin_square E
  refine ⟨C, hC, ?_⟩
  intro L η c B site bins hL hη hηone hQB D hD N hN
  let Q := paddingPrimeSupply E L
  let μ := FiniteLaw.independent (fun p : Q =>
    uniformResidueLaw B p.val (paddingPrimeSupply_prime p.property).pos (hQB p p.property))
  calc
    _ ≤ μ.average (fun z => paddingTiltWeight Q (paddingResidueAvailable Q B site z) *
        ∑ j ∈ bins, (literalPaddingBinMass Q (paddingResidueAvailable Q B site z) η c j) ^ 2) /
          paddingTiltNormalizer Q := by
      apply div_le_div_of_nonneg_right _ (paddingTiltNormalizer_pos Q).le
      apply μ.average_mono
      intro z
      rw [actualPaddingVertex_sq, actualPaddingWeight_lift Q B site z (N z) (hN z)]
      apply mul_le_mul_of_nonneg_left _ (paddingTiltWeight_pos Q _).le
      apply sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (actualPaddingDensity_nonneg Q D (actualPaddingBin η c j) (N z))
      exact (actualPaddingDensity_le_integerBin Q D hD (N z) η c j).trans_eq
        (actualPaddingBin_lift Q (fun _ hp => paddingPrimeSupply_prime hp)
          B site z (N z) (hN z) η c j hη)
    _ ≤ C / L := hb L η c B site bins hL hη hηone hQB

theorem ModFiveThetaInput.eventually_actual_padding_degree_tail (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (site : ℤ)
      (hQB : ∀ p ∈ paddingPrimeSupply E L, p ≤ B)
      (N : (paddingPrimeSupply E L → Fin B) → ℤ),
      (∀ z (p : paddingPrimeSupply E L),
        (N z : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.independent (fun p : paddingPrimeSupply E L =>
        uniformResidueLaw B p.val (paddingPrimeSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            (actualPaddingVertex (paddingPrimeSupply E L) (N z)) ^ 2 *
              if ¬actualPaddingDegreeCut (paddingPrimeSupply E L) L (N z) then 1 else 0) /
                paddingTiltNormalizer (paddingPrimeSupply E L) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.eventually_padding_residue_degree_tail E] with L hL
  intro B site hQB N hN
  have he (z : paddingPrimeSupply E L → Fin B) :
      (actualPaddingVertex (paddingPrimeSupply E L) (N z)) ^ 2 *
          (if ¬actualPaddingDegreeCut (paddingPrimeSupply E L) L (N z) then 1 else 0) =
        paddingTiltWeight _ (paddingResidueAvailable _ B site z) *
          (if 400 * Real.log L < booleanCount (paddingResidueAvailable _ B site z)
            then 1 else 0) := by
    rw [actualPaddingVertex_sq, actualPaddingWeight_lift _ B site z (N z) (hN z)]
    simp only [actualPaddingDegreeCut, actualPaddingDegree_lift _ B site z (N z) (hN z), not_le]
  simp_rw [he]
  exact hL B site hQB

end TwoPointCorrelations
end MBoundsActualPaddingResidues

section MBoundsActualPaddingMarginal
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

lemma residue_average_padding_squares
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (D : Finset ℕ)
    (hD : D ⊆ retainedPrimeDivisors data.Q) (site : ℤ)
    (η c : ℝ) (bins : Finset ℤ) :
    (data.residueLaw B hB).average (fun x =>
      (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
        ∑ j ∈ bins, (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
          (actualPaddingVertex data.Q) (data.residueOrigin x + site)) ^ 2) =
    (data.paddingResidueLaw B hB).average (fun x =>
      (actualPaddingVertex data.Q (data.paddingResidueOrigin x + site)) ^ 2 *
        ∑ j ∈ bins, (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
          (actualPaddingVertex data.Q) (data.paddingResidueOrigin x + site)) ^ 2) := by
  apply data.residue_average_padding_shift hB site (fun n =>
    (actualPaddingVertex data.Q n) ^ 2 * ∑ j ∈ bins,
      (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
        (actualPaddingVertex data.Q) n) ^ 2)
  intro n m hnm
  rw [actualPaddingVertex_residue_congr data.Q n m hnm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [actualPaddingDensity_residue_congr data.Q data.primeQ D hD _ n m hnm]

lemma residue_average_padding_degree_tail
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (L : ℝ) :
    (data.residueLaw B hB).average (fun x =>
      (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
        if ¬actualPaddingDegreeCut data.Q L (data.residueOrigin x + site) then 1 else 0) =
    (data.paddingResidueLaw B hB).average (fun x =>
      (actualPaddingVertex data.Q (data.paddingResidueOrigin x + site)) ^ 2 *
        if ¬actualPaddingDegreeCut data.Q L (data.paddingResidueOrigin x + site) then 1 else 0) := by
  apply data.residue_average_padding_shift hB site (fun n =>
    (actualPaddingVertex data.Q n) ^ 2 *
      if ¬actualPaddingDegreeCut data.Q L n then 1 else 0)
  intro n m hnm
  rw [actualPaddingVertex_residue_congr data.Q n m hnm,
    actualPaddingDegreeCut_residue_congr data.Q L n m hnm]

end ProhibitedPrimeFamily

theorem ModFiveThetaInput.actual_family_padding_bin_square (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (h J M B : ℕ)
      (data : ProhibitedPrimeFamily h J M), data.Q = paddingPrimeSupply E L →
      ∀ (site : ℤ) (bins : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          ∑ j ∈ bins, (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
            (actualPaddingVertex data.Q) (data.residueOrigin x + site)) ^ 2) /
              paddingTiltNormalizer data.Q ≤ C / L := by
  obtain ⟨C, hC, hb⟩ := hP.actual_padding_residue_bin_square E
  refine ⟨C, hC, ?_⟩
  intro L η c h J M B data hQ site bins hL hη hηone hB D hD
  rw [data.residue_average_padding_squares hB D hD site η c bins]
  have hbQ : ∀ (Q : Finset ℕ), Q = paddingPrimeSupply E L →
      ∀ (hprime : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B)
        (N : (Q → Fin B) → ℤ),
      (∀ z (p : Q), (N z : ZMod p.val) =
        ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      D ⊆ retainedPrimeDivisors Q →
      (FiniteLaw.independent (fun p : Q => uniformResidueLaw B p.val
        (hprime p p.property).pos (hQB p p.property))).average (fun z =>
          (actualPaddingVertex Q (N z)) ^ 2 * ∑ j ∈ bins,
            (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
              (actualPaddingVertex Q) (N z)) ^ 2) / paddingTiltNormalizer Q ≤ C / L := by
    intro Q hQ hprime hQB N hN hD
    subst Q
    exact hb L η c B site bins hL hη hηone hQB D hD N hN
  apply hbQ data.Q hQ data.primeQ (fun p hp => hB p (mem_union_right _ hp))
    (fun z => data.paddingResidueOrigin z + site) _ hD
  intro z p
  rw [Int.cast_add, data.paddingResidueOrigin_spec z p]

theorem ModFiveThetaInput.eventually_actual_family_padding_degree_tail
    (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ),
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          if ¬actualPaddingDegreeCut data.Q L (data.residueOrigin x + site) then 1 else 0) /
            paddingTiltNormalizer data.Q ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.eventually_actual_padding_degree_tail E] with L hb
  intro h J M B data hQ hB site
  rw [data.residue_average_padding_degree_tail hB site L]
  have hbQ : ∀ (Q : Finset ℕ), Q = paddingPrimeSupply E L →
      ∀ (hprime : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B)
        (N : (Q → Fin B) → ℤ),
      (∀ z (p : Q), (N z : ZMod p.val) =
        ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.independent (fun p : Q => uniformResidueLaw B p.val
        (hprime p p.property).pos (hQB p p.property))).average (fun z =>
          (actualPaddingVertex Q (N z)) ^ 2 *
            if ¬actualPaddingDegreeCut Q L (N z) then 1 else 0) /
              paddingTiltNormalizer Q ≤ L ^ (-100 : ℝ) := by
    intro Q hQ hprime hQB N hN
    subst Q
    exact hb B site hQB N hN
  apply hbQ data.Q hQ data.primeQ (fun p hp => hB p (mem_union_right _ hp))
    (fun z => data.paddingResidueOrigin z + site)
  intro z p
  rw [Int.cast_add, data.paddingResidueOrigin_spec z p]

end TwoPointCorrelations
end MBoundsActualPaddingMarginal

section MBoundsActualPaddingCuts
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma FiniteLaw.weighted_large_bin_cut {A I : Type*} [Fintype A]
    (μ : FiniteLaw A) (bins : Finset I) (weight : A → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (ρ : A → I → ℝ)
    (hρ : ∀ a j, 0 ≤ ρ a j) (K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    μ.average (fun a => weight a *
      ∑ j ∈ bins, if K / L < ρ a j then ρ a j else 0) ≤
      (L / K) * μ.average (fun a => weight a * ∑ j ∈ bins, (ρ a j) ^ 2) := by
  calc
    _ ≤ μ.average (fun a => weight a *
        ∑ j ∈ bins, (L / K) * (ρ a j) ^ 2) := by
      apply μ.average_mono
      intro a
      apply mul_le_mul_of_nonneg_left _ (hw a)
      exact sum_le_sum (fun j _ => large_nonnegative_value (ρ a j) K L (hρ a j) hK hL)
    _ = _ := by
      simp only [← mul_sum, FiniteLaw.average]
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring

theorem ModFiveThetaInput.actual_family_padding_large_bin_cut (hP : ModFiveThetaInput)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c K : ℝ) (h J M B : ℕ)
      (data : ProhibitedPrimeFamily h J M), data.Q = paddingPrimeSupply E L →
      ∀ (site : ℤ) (bins : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 → 0 < K →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          ∑ j ∈ bins, if K / L < paddingDensity D actualPaddingCoefficient
            (actualPaddingBin η c j) (actualPaddingVertex data.Q) (data.residueOrigin x + site)
            then paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
              (actualPaddingVertex data.Q) (data.residueOrigin x + site) else 0) /
                paddingTiltNormalizer data.Q ≤ C / K := by
  obtain ⟨C, hC, hb⟩ := hP.actual_family_padding_bin_square E
  refine ⟨C, hC, ?_⟩
  intro L η c K h J M B data hQ site bins hL hη hηone hK hB D hD
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let μ := data.residueLaw B hB
  let ρ := fun (x : ↥(data.P ∪ data.Q) → Fin B) j => paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
    (actualPaddingVertex data.Q) (data.residueOrigin x + site)
  let w := fun (x : ↥(data.P ∪ data.Q) → Fin B) => (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2
  have hs := μ.weighted_large_bin_cut bins w (fun x => sq_nonneg _) ρ
    (fun x j => actualPaddingDensity_nonneg data.Q D _ _) K L hK hLp
  calc
    _ ≤ ((L / K) * μ.average (fun x => w x * ∑ j ∈ bins, (ρ x j) ^ 2)) /
        paddingTiltNormalizer data.Q :=
      div_le_div_of_nonneg_right hs (paddingTiltNormalizer_pos data.Q).le
    _ = (L / K) * (μ.average (fun x => w x * ∑ j ∈ bins, (ρ x j) ^ 2) /
        paddingTiltNormalizer data.Q) := by ring
    _ ≤ (L / K) * (C / L) := mul_le_mul_of_nonneg_left
      (hb L η c h J M B data hQ site bins hL hη hηone hB D hD)
      (div_nonneg hLp.le hK.le)
    _ = C / K := by field_simp

lemma actualPaddingDensity_sum_le_one (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : Finset ℕ)
    (hD : D ⊆ retainedPrimeDivisors Q) (n : ℤ)
    (η c : ℝ) (hη : 0 < η) (bins : Finset ℤ) :
    (∑ j ∈ bins, paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
      (actualPaddingVertex Q) n) ≤ 1 := by
  unfold paddingDensity
  rw [← sum_div, sum_comm, actualPaddingVertex_sq]
  apply (div_le_one (zero_lt_one.trans_le (actualPaddingWeight_one_le Q n))).mpr
  calc
    _ ≤ ∑ q ∈ D, if (q : ℤ) ∣ n then actualPaddingCoefficient q else 0 := by
      apply sum_le_sum
      intro q _
      have he (j : ℤ) : actualPaddingBin η c j q ↔ paddingBin η c (Real.log q) = j :=
        (paddingBin_eq_iff η c (Real.log q) j hη).symm
      simp only [he]
      by_cases hd : (q : ℤ) ∣ n
      · simp only [hd, and_true]
        simp only [sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact actualPaddingCoefficient_nonneg q
      · simp only [hd, and_false, ite_false, sum_const_zero, le_refl]
    _ ≤ ∑ q ∈ retainedPrimeDivisors Q,
        if (q : ℤ) ∣ n then actualPaddingCoefficient q else 0 := by
      apply sum_le_sum_of_subset_of_nonneg hD
      intro q _ _
      split_ifs
      · exact actualPaddingCoefficient_nonneg q
      · exact le_rfl
    _ = _ := (actualPaddingWeight_eq_divisor_sum Q hQ n).symm

lemma actualPadding_keep_loss (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ retainedPrimeDivisors Q) (n : ℤ)
    (L K η c : ℝ) (hη : 0 < η) (bins : Finset ℤ) :
    (∑ j ∈ bins, if ¬integerEdgeKeep D actualPaddingCoefficient (actualPaddingBin η c j)
      (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n then
        paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
          (actualPaddingVertex Q) n else 0) ≤
      (∑ j ∈ bins, if K / L < paddingDensity D actualPaddingCoefficient
        (actualPaddingBin η c j) (actualPaddingVertex Q) n then
          paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
            (actualPaddingVertex Q) n else 0) +
        if ¬actualPaddingDegreeCut Q L n then 1 else 0 := by
  by_cases hc : actualPaddingDegreeCut Q L n
  · simp only [integerEdgeKeep, hc, and_true, not_le, not_true_eq_false,
      ite_false, add_zero, le_refl]
  · have hs := actualPaddingDensity_sum_le_one Q hQ D hD n η c hη bins
    have hp : 0 ≤ ∑ j ∈ bins, if K / L < paddingDensity D actualPaddingCoefficient
        (actualPaddingBin η c j) (actualPaddingVertex Q) n then
          paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
            (actualPaddingVertex Q) n else 0 := by
      apply sum_nonneg
      intro j _
      split_ifs
      · exact actualPaddingDensity_nonneg Q D _ n
      · exact le_rfl
    simp only [integerEdgeKeep, hc, and_false, not_false_eq_true, ite_true]
    linarith

theorem ModFiveThetaInput.eventually_actual_padding_keep_loss
    (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (site : ℤ) (bins : Finset ℤ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          ∑ j ∈ bins, if ¬integerEdgeKeep D actualPaddingCoefficient
            (actualPaddingBin η c j) (actualPaddingVertex data.Q) L K
            (actualPaddingDegreeCut data.Q L) (data.residueOrigin x + site) then
              paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
                (actualPaddingVertex data.Q) (data.residueOrigin x + site) else 0) /
                  paddingTiltNormalizer data.Q ≤ C / K + L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := hP.actual_family_padding_large_bin_cut E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP.eventually_actual_family_padding_degree_tail E,
    eventually_ge_atTop (1 : ℝ)] with L ht hL
  intro η c K h J M B data hQ site bins hη hηone hK hB D hD
  let μ := data.residueLaw B hB
  let ρ := fun (x : ↥(data.P ∪ data.Q) → Fin B) j => paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
    (actualPaddingVertex data.Q) (data.residueOrigin x + site)
  let w := fun (x : ↥(data.P ∪ data.Q) → Fin B) => (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2
  let bad := fun (x : ↥(data.P ∪ data.Q) → Fin B) => if ¬actualPaddingDegreeCut data.Q L
    (data.residueOrigin x + site) then (1 : ℝ) else 0
  have hp := fun (x : ↥(data.P ∪ data.Q) → Fin B) => actualPadding_keep_loss data.Q data.primeQ D hD
    (data.residueOrigin x + site) L K η c hη bins
  calc
    _ ≤ (μ.average (fun x => w x *
          ∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) +
        μ.average (fun x => w x * bad x)) / paddingTiltNormalizer data.Q := by
      apply div_le_div_of_nonneg_right _ (paddingTiltNormalizer_pos data.Q).le
      calc
        _ ≤ μ.average (fun x => w x *
            ((∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) + bad x)) := by
          apply μ.average_mono
          intro x
          exact mul_le_mul_of_nonneg_left (hp x) (sq_nonneg _)
        _ = _ := by simp only [FiniteLaw.average, mul_add, sum_add_distrib]
    _ = μ.average (fun x => w x *
          ∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) / paddingTiltNormalizer data.Q +
        μ.average (fun x => w x * bad x) / paddingTiltNormalizer data.Q := add_div _ _ _
    _ ≤ C / K + L ^ (-100 : ℝ) := add_le_add
      (hb L η c K h J M B data hQ site bins hL hη hηone hK hB D hD)
      (ht h J M B data hQ hB site)

end TwoPointCorrelations
end MBoundsActualPaddingCuts

section MBoundsBinCutoffGeometry
namespace TwoPointCorrelations

lemma actualPaddingBin_cutoff (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (η X : ℝ) (hX : 0 < X) (j : ℤ)
    (hb : actualPaddingBin η (Real.log d) j q) :
    X * Real.exp (-η) ≤ (X * Real.exp ((j : ℝ) * η)) / (d * q : ℕ) ∧
      (X * Real.exp ((j : ℝ) * η)) / (d * q : ℕ) ≤ X := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hu : (0 : ℝ) < (d * q : ℕ) := by exact_mod_cast Nat.mul_pos hd hq
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hdR.ne' hqR.ne']
    ring
  have hl : Real.exp ((j : ℝ) * η) ≤ (d * q : ℕ) := by
    calc
      _ ≤ Real.exp (Real.log (d * q : ℕ)) := Real.exp_le_exp.mpr (by rw [hlog]; exact hb.1)
      _ = _ := Real.exp_log hu
  have hh : (d * q : ℕ) ≤ Real.exp (((j : ℝ) + 1) * η) := by
    calc
      _ = Real.exp (Real.log (d * q : ℕ)) := (Real.exp_log hu).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hlog]; exact hb.2.le)
  constructor
  · apply (le_div_iff₀ hu).mpr
    have he : Real.exp (-η) * Real.exp (((j : ℝ) + 1) * η) =
        Real.exp ((j : ℝ) * η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ (X * Real.exp (-η)) * Real.exp (((j : ℝ) + 1) * η) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [mul_assoc, he]
  · apply (div_le_iff₀ hu).mpr
    exact mul_le_mul_of_nonneg_left hl hX.le

lemma floor_cutoff_weight_norm_le (T : ℝ) (hT : 0 < T) :
    ‖(⌊T⌋₊ : ℂ) / (T : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  exact (div_le_one hT).mpr (Nat.floor_le hT.le)

end TwoPointCorrelations
end MBoundsBinCutoffGeometry

section MBoundsMaskedWeightPeriodicity
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma centeredTuple_eq_of_prime_residues (P : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) :
    centeredTuple P n = centeredTuple P m := by
  unfold centeredTuple
  apply prod_congr rfl
  intro p hp
  have he : (p : ℤ) ∣ n ↔ (p : ℤ) ∣ m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
  simp only [he]

lemma ProhibitedPrimeFamily.prohibitedSite_congr {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s : ℕ) (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) m := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  let x (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨(n : ZMod p.val).val, (ZMod.val_lt _).trans_le (hB _ p.property)⟩
  have hn (p : ↥(data.P ∪ data.Q)) : (n : ZMod p.val) = ((x p).val : ZMod p.val) :=
    (ZMod.natCast_zmod_val _).symm
  exact (data.deletedEvent_iff s B x n hn).symm.trans
    (data.deletedEvent_iff s B x m (fun p => (hnm p).symm.trans (hn p)))

lemma maskedSignedIntegerWeight_residue_congr {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (t : SignedStep) (htuple : t.tuple.primeFactors ⊆ data.P) (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t n =
    maskedSignedIntegerWeight Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t m := by
  have hQ : ∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p) :=
    fun p hp => hnm ⟨p, mem_union_right _ hp⟩
  have hshift : ∀ p : ↥(data.P ∪ data.Q),
      ((n + t.displacement h : ℤ) : ZMod p.val) =
        ((m + t.displacement h : ℤ) : ZMod p.val) := by
    intro p
    simp only [Int.cast_add, hnm p]
  have hkeep (a b : ℤ) (hab : ∀ p ∈ data.Q, (a : ZMod p) = (b : ZMod p)) :
      integerEdgeKeep Q u (eligible t.tuple) g L K (extra t.tuple) a ↔
        integerEdgeKeep Q u (eligible t.tuple) g L K (extra t.tuple) b := by
    unfold integerEdgeKeep
    rw [paddingDensity_eq_of_prime_residues data.Q Q u (eligible t.tuple) g hsq hpool a b hab
      (hg a b hab), hextra t.tuple a b hab]
  have hcenter : centeredTuple t.tuple.primeFactors n = centeredTuple t.tuple.primeFactors m :=
    centeredTuple_eq_of_prime_residues _ n m
      (fun p hp => hnm ⟨p, mem_union_left _ (htuple hp)⟩)
  have hperiod : ∀ q ∈ Q, ∀ z,
      centeredTuple t.tuple.primeFactors (z + (h * q * t.tuple : ℕ)) =
        centeredTuple t.tuple.primeFactors z :=
    fun q _ z => centeredTuple_padding_periodic _ h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q z
  have hedge : signedIntegerWeight Q u (eligible t.tuple) g (centeredTuple t.tuple.primeFactors)
      L K (extra t.tuple) h t n =
      signedIntegerWeight Q u (eligible t.tuple) g (centeredTuple t.tuple.primeFactors)
        L K (extra t.tuple) h t m := by
    rw [signedIntegerWeight_departure Q u _ g _ L K _ h t n hperiod,
      signedIntegerWeight_departure Q u _ g _ L K _ h t m hperiod]
    by_cases hq : t.padding ∈ Q
    · have hd := squarefree_divisor_congr data.Q t.padding (hsq _ hq) (hpool _ hq) n m hQ
      have hQs : ∀ p ∈ data.Q,
          ((n + t.displacement h : ℤ) : ZMod p) =
            ((m + t.displacement h : ℤ) : ZMod p) :=
        fun p hp => hshift ⟨p, mem_union_right _ hp⟩
      simp only [hq, true_and, hd, hkeep n m hQ, hkeep _ _ hQs, hcenter,
        hg n m hQ, hg _ _ hQs]
    · simp only [hq, false_and, ite_false]
  dsimp only [maskedSignedIntegerWeight, vertexIndicator]
  simp only [data.prohibitedSite_congr hB s n m hnm,
    data.prohibitedSite_congr hB s _ _ hshift, hedge]
  split_ifs <;> rfl

lemma scalarWalkProduct_residue_congr (P : Finset ℕ) (h : ℕ)
    (weight : SignedStep → ℤ → ℝ) (w : List SignedStep)
    (hw : ∀ t ∈ w, ∀ n m : ℤ, (∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) →
      weight t n = weight t m) (n m : ℤ)
    (hnm : ∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) :
    scalarWalkProduct h weight n w = scalarWalkProduct h weight m w := by
  induction w generalizing n m with
  | nil => rfl
  | cons t w ih =>
      rw [scalarWalkProduct, scalarWalkProduct, hw t (List.mem_cons_self ..) n m hnm,
        ih (fun a ha => hw a (List.mem_cons_of_mem t ha))]
      intro p hp
      simp only [Int.cast_add, hnm p hp]

end TwoPointCorrelations
end MBoundsMaskedWeightPeriodicity

section MBoundsNumericalBins
namespace TwoPointCorrelations

open Finset
open scoped Classical

def numericalBinEligible (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    actualPaddingBin η (Real.log d) j q

lemma numericalBinEligible_bin (L η : ℝ) (j : ℤ) (d q : ℕ)
    (he : numericalBinEligible L η j d q) : actualPaddingBin η (Real.log d) j q := he.2.2.2

lemma numericalBinEligible_pair (L η : ℝ) (hη : 0 < η) (j : ℤ)
    (hj : j ∈ paddingBinIndices L η) (d q : ℕ) (he : numericalBinEligible L η j d q) :
    PaddingPairEligible L η d q := by
  refine ⟨he.2.2.1, ?_⟩
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast he.1.ne'
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast he.2.1.ne'
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hd hq]
    ring
  have hb : paddingBin η 0 (Real.log (d * q : ℕ)) = j := by
    apply (paddingBin_eq_iff η 0 (Real.log (d * q : ℕ)) j hη).mpr
    simpa only [actualPaddingBin, hlog, add_zero] using he.2.2.2
  rw [hb]
  exact hj

lemma numericalBin_mass (D Q : Finset ℕ) (hD : ∀ d ∈ D, 0 < d)
    (hQ : ∀ p ∈ Q, p.Prime) (L η : ℝ) (hL : 1 ≤ L) :
    (∑ j ∈ paddingBinIndices L η, ∑ d ∈ D,
      ∑ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        if numericalBinEligible L η j d q then
          actualPaddingCoefficient q / (d * q : ℕ) else 0) =
      totalPaddingBinMass D Q L η := by
  unfold totalPaddingBinMass boundedPaddingDivisors
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d hd
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  have hqp := retainedPrimeDivisor_pos Q hQ hq
  have hr : q.primeFactors.card ≤ ⌊100 * Real.log L⌋₊ ↔
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L :=
    Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hL))
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (hD d hd).ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqp.ne'
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hd0 hq0]
    ring
  simp only [hr, numericalBinEligible, hD d hd, hqp, true_and, actualPaddingBin,
    actualPaddingCoefficient, hlog]
  split_ifs <;> simp_all

end TwoPointCorrelations
end MBoundsNumericalBins

section MBoundsPaddingActiveState
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingActiveState {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (n : ℤ) : Finset (Fin m) :=
  activeState (fun i => decide (((e i).val : ℤ) ∣ n))

lemma paddingActiveState_image {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (paddingActiveState Q e n).image (fun i => (e i).val) =
      Q.filter (fun p : ℕ => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(e i).property, by simpa [paddingActiveState, activeState] using hi⟩
  · intro hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hpQ⟩
    apply mem_image.mpr
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [paddingActiveState, activeState, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    simpa only [hi] using hd

lemma paddingActiveState_card {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (paddingActiveState Q e n).card = actualPaddingDegree Q n := by
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hh := congrArg Finset.card (paddingActiveState_image Q e n)
  rw [card_image_of_injective _ hi] at hh
  exact hh

lemma actualPaddingVertex_sq_activeState {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (actualPaddingVertex Q n) ^ 2 = (5 : ℝ) ^ (paddingActiveState Q e n).card := by
  rw [actualPaddingVertex_sq, actualPaddingWeight, paddingActiveState_card]

lemma retainedPadding_dvd_iff_activeState {m : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (e : Fin m ≃ Q) (q : ℕ)
    (hq : q ∈ retainedPrimeDivisors Q) (n : ℤ) :
    (q : ℤ) ∣ n ↔ q.primeFactors ⊆
      (paddingActiveState Q e n).image (fun i => (e i).val) := by
  rw [paddingActiveState_image, ← paddingAvailablePrimes_integer]
  exact (padding_literal_support_iff_dvd Q hQ n q hq).symm

lemma paddingActiveState_residue {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (z : ∀ i, ZMod (e i).val) (n : ℤ)
    (hn : ∀ i, (n : ZMod (e i).val) = z i) :
    paddingActiveState Q e n = activeState (fun i => decide (z i = 0)) := by
  ext i
  simp only [paddingActiveState, activeState, mem_filter, mem_univ, true_and,
    decide_eq_true_eq]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hn i]

lemma actualPaddingVertex_sq_residue_state {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (z : ∀ i, ZMod (e i).val) (n : ℤ)
    (hn : ∀ i, (n : ZMod (e i).val) = z i) :
    (actualPaddingVertex Q n) ^ 2 =
      (5 : ℝ) ^ (activeState (fun i => decide (z i = 0))).card := by
  rw [actualPaddingVertex_sq_activeState Q e n, paddingActiveState_residue Q e z n hn]

lemma retainedPadding_dvd_iff_residue_state {m : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (e : Fin m ≃ Q) (q : ℕ)
    (hq : q ∈ retainedPrimeDivisors Q) (z : ∀ i, ZMod (e i).val) (n : ℤ)
    (hn : ∀ i, (n : ZMod (e i).val) = z i) :
    (q : ℤ) ∣ n ↔ q.primeFactors ⊆
      (activeState (fun i => decide (z i = 0))).image (fun i => (e i).val) := by
  rw [← paddingActiveState_residue Q e z n hn]
  exact retainedPadding_dvd_iff_activeState Q hQ e q hq n

end TwoPointCorrelations
end MBoundsPaddingActiveState

section MBoundsActualPaddingIntegerBounds
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma uniformAverage_pi_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] (f : (i : ι) → β i → ℝ) :
    uniformAverage (fun x : ∀ i, β i => ∏ i, f i (x i)) =
      ∏ i, uniformAverage (f i) := by
  simp only [uniformAverage, Fintype.card_pi, Nat.cast_prod]
  rw [← Fintype.prod_sum, prod_div_distrib]

lemma uniformAverage_padding_factor (p : ℕ) [NeZero p] (site : ℤ) :
    uniformAverage (fun z : ZMod p => if z + (site : ZMod p) = 0 then (5 : ℝ) else 1) =
      1 + 4 / (p : ℝ) := by
  have he (z : ZMod p) : z + (site : ZMod p) = 0 ↔ z = -(site : ZMod p) := by
    constructor <;> intro h <;> linear_combination h
  have hf (z : ZMod p) :
      (if z = -(site : ZMod p) then (5 : ℝ) else 1) =
        1 + if z = -(site : ZMod p) then (4 : ℝ) else 0 := by
    split_ifs <;> norm_num
  simp only [he, hf, uniformAverage, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true, ZMod.card]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

noncomputable def primeStateTruncatedWeight {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (M : ℕ) (site : ℤ) (z : ∀ i, ZMod (s i)) : ℝ :=
  let S := activeState (fun i => decide (z i + (site : ZMod (s i)) = 0))
  if S.card ≤ M then (5 : ℝ) ^ S.card else 0

lemma activeState_five_pow {m : ℕ} (x : BooleanCube m) :
    (5 : ℝ) ^ (activeState x).card = ∏ i, if x i then (5 : ℝ) else 1 := by
  rw [← prod_const]
  simp only [activeState, prod_filter]

lemma primeStateTruncatedWeight_average_le {m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (M : ℕ) (site : ℤ) :
    uniformAverage (primeStateTruncatedWeight s M site) ≤
      ∏ i, (1 + 4 / (s i : ℝ)) := by
  calc
    _ ≤ uniformAverage (fun z : ∀ i, ZMod (s i) =>
        (5 : ℝ) ^ (activeState (fun i => decide (z i + (site : ZMod (s i)) = 0))).card) := by
      unfold uniformAverage
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro z _
      dsimp only [primeStateTruncatedWeight]
      split_ifs
      · exact le_rfl
      · positivity
    _ = uniformAverage (fun z : ∀ i, ZMod (s i) =>
        ∏ i, if z i + (site : ZMod (s i)) = 0 then (5 : ℝ) else 1) := by
      simp only [activeState_five_pow, decide_eq_true_eq]
    _ = _ := by
      rw [uniformAverage_pi_product
        (fun i (z : ZMod (s i)) => if z + (site : ZMod (s i)) = 0 then (5 : ℝ) else 1)]
      simp only [uniformAverage_padding_factor]

lemma padding_state_coefficient_bound (L : ℝ) (r : ℕ)
    (hL : 4800 ≤ L) (hr : (r : ℝ) ≤ 400 * Real.log L) :
    (5 : ℝ) ^ r ≤ Real.exp (L ^ 4) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : 2000 * L ≤ L ^ 4 := by
    have h1 := mul_nonneg hL0 (show 0 ≤ L - 2000 by linarith)
    have h2 := mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 1 by nlinarith)
    nlinarith
  calc
    _ ≤ (Real.exp 5) ^ r := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (5 : ℝ)]) r
    _ = Real.exp (r * 5) := by rw [Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem BravermanDepth22Input.eventually_prime_state_weight (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => primeStateTruncatedWeight s
        ⌊400 * Real.log L⌋₊ site (fun i => (a + x.val : ZMod (s i)))) ≤
          (∏ i, (1 + 4 / (s i : ℝ))) + Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.eventually_active_state_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcompare, eventually_ge_atTop (4800 : ℝ)] with L hcompare hL
  intro m s _ hm hmL hcop hs site a N hN
  let M : ℕ := ⌊400 * Real.log L⌋₊
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hM : (M : ℝ) ≤ 400 * Real.log L := Nat.floor_le hlog
  let f : (Fin 1 → Finset (Fin m)) → ℝ := fun S => (5 : ℝ) ^ (S 0).card
  have hf : ∀ b : Fin 1 → boundedActiveStates m M,
      |f (fun r => (b r).val)| ≤ Real.exp (L ^ 4) := by
    intro b
    dsimp [f]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) _)]
    apply padding_state_coefficient_bound L _ hL
    exact (Nat.cast_le.mpr (mem_boundedActiveStates.mp (b 0).property)).trans hM
  have hc := hcompare m s hm (by linarith) hcop hs 1 m m M hmL hM
    (by norm_num; linarith)
    (fun i => i) (fun i z => decide (z + (site : ZMod (s i)) = 0))
    (fun _ i => i) f hf a N hN
  have he (z : ∀ i, ZMod (s i)) :
      (if ∀ r : Fin 1,
        (activeState (fun i => residueCircuitInputs s (fun i => i)
          (fun i z => decide (z + (site : ZMod (s i)) = 0)) z i)).card ≤ M
        then f (fun _ => activeState (fun i => residueCircuitInputs s (fun i => i)
          (fun i z => decide (z + (site : ZMod (s i)) = 0)) z i)) else 0) =
      primeStateTruncatedWeight s M site z := by
    simp only [residueCircuitInputs, f, primeStateTruncatedWeight, forall_const]
  dsimp only at hc
  simp only [he] at hc
  have hb := primeStateTruncatedWeight_average_le s M site
  linarith [(le_abs_self
    (uniformAverage (fun x : Fin N => primeStateTruncatedWeight s M site
      (fun i => (a + x.val : ZMod (s i)))) -
        uniformAverage (primeStateTruncatedWeight s M site))).trans hc]

lemma primeStateTruncatedWeight_actual {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    [∀ i, NeZero (e i).val] (M : ℕ) (site n : ℤ) :
    primeStateTruncatedWeight (fun i => (e i).val) M site
      (fun i => (n : ZMod (e i).val)) =
      if actualPaddingDegree Q (n + site) ≤ M then actualPaddingWeight Q (n + site) else 0 := by
  have hs : activeState (fun i => decide ((n : ZMod (e i).val) +
      (site : ZMod (e i).val) = 0)) = paddingActiveState Q e (n + site) := by
    apply (paddingActiveState_residue Q e _ (n + site) _).symm
    intro i
    exact Int.cast_add n site
  simp only [primeStateTruncatedWeight, hs, paddingActiveState_card, actualPaddingWeight]

lemma primeSet_card_le_exp (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (L : ℝ) (hupper : ∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) :
    (Q.card : ℝ) ≤ Real.exp L := by
  have hs : Q ⊆ Icc 1 ⌊Real.exp L⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(hQ p hp).one_lt.le,
      (Nat.le_floor_iff (Real.exp_pos L).le).mpr (hupper p hp)⟩
  have hc : Q.card ≤ ⌊Real.exp L⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hs
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos L).le)

lemma paddingTiltNormalizer_one_le (Q : Finset ℕ) : 1 ≤ paddingTiltNormalizer Q := by
  calc
    1 = ∏ _p : Q, (1 : ℝ) := by simp
    _ ≤ paddingTiltNormalizer Q := by
      apply prod_le_prod₀
      · intro p _
        exact zero_le_one
      · intro p _
        exact le_add_of_nonneg_right (by positivity)

theorem BravermanDepth22Input.eventually_actual_padding_weight (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let T := uniformAverage (fun x : Fin N =>
        (actualPaddingVertex Q (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
          if actualPaddingDegreeCut Q L (((a + x.val : ℕ) : ℤ) + site) then 1 else 0)
      T ≤ paddingTiltNormalizer Q + Real.exp (-(L ^ 9)) ∧
        T ≤ 2 * paddingTiltNormalizer Q := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_prime_state_weight
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro Q hQ hupper site a N hN
  have hL0 : 0 ≤ L := by linarith
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hmain : uniformAverage (fun x : Fin N =>
      (actualPaddingVertex Q (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
        if actualPaddingDegreeCut Q L (((a + x.val : ℕ) : ℤ) + site) then 1 else 0) ≤
      paddingTiltNormalizer Q + Real.exp (-(L ^ 9)) := by
    by_cases hne : Q.Nonempty
    · let m := Fintype.card Q
      let e : Fin m ≃ Q := (Fintype.equivFin Q).symm
      let s := fun i : Fin m => (e i).val
      let (i : Fin m) : NeZero (s i) := ⟨(hQ _ (e i).property).ne_zero⟩
      have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hmL : (m : ℝ) ≤ Real.exp L := by
        simpa only [m, Fintype.card_coe] using primeSet_card_le_exp Q hQ L hupper
      have hcop : Pairwise (fun i j => (s i).Coprime (s j)) := by
        intro i j hij
        apply (Nat.coprime_primes (hQ _ (e i).property) (hQ _ (e j).property)).mpr
        intro he
        exact hij (e.injective (Subtype.ext he))
      have hs (i : Fin m) : (s i : ℝ) ≤ Real.exp L := hupper _ (e i).property
      have hh := hb m s hm hmL hcop hs site a N hN
      have heval (x : Fin N) : primeStateTruncatedWeight s ⌊400 * Real.log L⌋₊ site
          (fun i => (a + x.val : ZMod (s i))) =
          (actualPaddingVertex Q (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
            if actualPaddingDegreeCut Q L (((a + x.val : ℕ) : ℤ) + site) then 1 else 0 := by
        have hx := primeStateTruncatedWeight_actual Q e ⌊400 * Real.log L⌋₊ site
          ((a + x.val : ℕ) : ℤ)
        simp only [Nat.cast_add, Int.cast_add, Int.cast_natCast] at hx
        rw [hx]
        simp only [Nat.le_floor_iff hlog, actualPaddingVertex_sq,
          actualPaddingDegreeCut, Nat.cast_add]
        split_ifs <;> simp
      have hnorm : (∏ i, (1 + 4 / (s i : ℝ))) = paddingTiltNormalizer Q :=
        e.prod_comp (fun p : Q => 1 + 4 / (p.val : ℝ))
      simpa only [heval, hnorm] using hh
    · have hQempty : Q = ∅ := not_nonempty_iff_eq_empty.mp hne
      subst Q
      have hNpos : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
      let : NeZero N := ⟨by omega⟩
      have hf (x : Fin N) :
          (actualPaddingVertex ∅ (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
            (if actualPaddingDegreeCut ∅ L (((a + x.val : ℕ) : ℤ) + site)
              then (1 : ℝ) else 0) = 1 := by
        simp only [actualPaddingVertex_sq, actualPaddingWeight, actualPaddingDegree,
          filter_empty, card_empty, pow_zero, actualPaddingDegreeCut, Nat.cast_zero,
          hlog, ite_true, mul_one]
      simp only [hf, uniformAverage_const]
      have hnorm : paddingTiltNormalizer ∅ = 1 := by simp [paddingTiltNormalizer]
      rw [hnorm]
      linarith [Real.exp_pos (-(L ^ 9))]
  dsimp only
  refine ⟨hmain, ?_⟩
  have he : Real.exp (-(L ^ 9)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hL0 _))
  have hS := paddingTiltNormalizer_one_le Q
  linarith

theorem BravermanDepth22Input.eventually_actual_padding_weight_sum
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ {ι : Type*} [DecidableEq ι] (offsets : Finset ι) (site : ι → ℤ)
        (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      (∑ i ∈ offsets, uniformAverage (fun x : Fin N =>
        (actualPaddingVertex Q (((a + x.val : ℕ) : ℤ) + site i)) ^ 2 *
          if actualPaddingDegreeCut Q L (((a + x.val : ℕ) : ℤ) + site i)
            then 1 else 0)) ≤
        2 * (offsets.card : ℝ) * paddingTiltNormalizer Q := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_actual_padding_weight
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro Q hQ hupper ι _ offsets site a N hN
  calc
    _ ≤ ∑ _i ∈ offsets, 2 * paddingTiltNormalizer Q := by
      apply sum_le_sum
      intro i _
      exact (hb Q hQ hupper (site i) a N hN).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end TwoPointCorrelations
end MBoundsActualPaddingIntegerBounds

section MBoundsPaddingStateWeights
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingStateDensity {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (S : Finset (Fin m)) : ℝ :=
  (∑ q ∈ Q, if eligible q ∧ q.primeFactors ⊆ S.image (fun i => (e i).val)
    then actualPaddingCoefficient q else 0) / (5 : ℝ) ^ S.card

noncomputable def paddingStateKeep {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (L K : ℝ) (S : Finset (Fin m)) : Prop :=
  paddingStateDensity Qp Q e eligible S ≤ K / L ∧ (S.card : ℝ) ≤ 400 * Real.log L

noncomputable def paddingStateDeparture {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧
      t.padding.primeFactors ⊆ S.image (fun i => (e i).val) ∧
      paddingStateKeep Qp Q e (eligible t) L K S ∧
      paddingStateKeep Qp Q e (eligible t) L K T
    then L * actualPaddingCoefficient t.padding / (5 : ℝ) ^ S.card else 0

lemma paddingDensity_eq_state {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (n : ℤ) :
    paddingDensity Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) n =
      paddingStateDensity Qp Q e eligible (paddingActiveState Qp e n) := by
  unfold paddingDensity paddingStateDensity
  rw [actualPaddingVertex_sq_activeState Qp e n]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [retainedPadding_dvd_iff_activeState Qp hQp e q (hQ hq) n]

lemma integerEdgeKeep_eq_state {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (L K : ℝ) (n : ℤ) :
    integerEdgeKeep Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (actualPaddingDegreeCut Qp L) n ↔
      paddingStateKeep Qp Q e eligible L K (paddingActiveState Qp e n) := by
  simp only [integerEdgeKeep, paddingStateKeep, paddingDensity_eq_state Qp Q hQp hQ e,
    actualPaddingDegreeCut, paddingActiveState_card]

lemma retainedEdgeDeparture_eq_state {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ retainedPrimeDivisors Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ)
    (h : ℕ) (t : SignedStep) (n : ℤ) :
    retainedEdgeDeparture Q actualPaddingCoefficient eligible (actualPaddingVertex Qp) L K
      (fun _ => actualPaddingDegreeCut Qp L) h t n =
      paddingStateDeparture Qp Q e eligible L K t
        (paddingActiveState Qp e n) (paddingActiveState Qp e (n + t.displacement h)) := by
  unfold retainedEdgeDeparture paddingStateDeparture
  by_cases hq : t.padding ∈ Q
  · simp only [retainedPadding_dvd_iff_activeState Qp hQp e t.padding (hQ hq) n,
      integerEdgeKeep_eq_state Qp Q hQp hQ e,
      actualPaddingVertex_sq_activeState Qp e n]
  · simp only [hq, false_and, ite_false]

lemma paddingStateDeparture_nonneg {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    0 ≤ paddingStateDeparture Qp Q e eligible L K t S T := by
  unfold paddingStateDeparture
  split_ifs
  · exact div_nonneg (mul_nonneg hL (actualPaddingCoefficient_nonneg _)) (by positivity)
  · exact le_rfl

lemma paddingStateDeparture_le {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    paddingStateDeparture Qp Q e eligible L K t S T ≤ L * actualPaddingCoefficient t.padding := by
  unfold paddingStateDeparture
  split_ifs
  · exact div_le_self (mul_nonneg hL (actualPaddingCoefficient_nonneg _))
      (one_le_pow₀ (by norm_num))
  · exact mul_nonneg hL (actualPaddingCoefficient_nonneg _)

end TwoPointCorrelations
end MBoundsPaddingStateWeights

section MBoundsPrimeDegreeCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeSubsetIndex (U S : Finset ℕ) (hS : S ⊆ U) :
    Fin (Fintype.card S) → Fin (Fintype.card U) :=
  fun i => (Fintype.equivFin U)
    ⟨((Fintype.equivFin S).symm i).val, hS ((Fintype.equivFin S).symm i).property⟩

lemma primeSubsetIndex_value (U S : Finset ℕ) (hS : S ⊆ U)
    (i : Fin (Fintype.card S)) :
    ((Fintype.equivFin U).symm (primeSubsetIndex U S hS i)).val =
      ((Fintype.equivFin S).symm i).val := by
  simp only [primeSubsetIndex, Equiv.symm_apply_apply]

noncomputable def primeSiteBits (U : Finset ℕ) (n : ℤ) :
    BooleanCube (Fintype.card U) :=
  fun i => decide ((((Fintype.equivFin U).symm i).val : ℤ) ∣ n)

lemma primeSubsetIndex_bits (U S : Finset ℕ) (hS : S ⊆ U) (n : ℤ) :
    (fun i => primeSiteBits U n (primeSubsetIndex U S hS i)) = primeSiteBits S n := by
  funext i
  simp only [primeSiteBits, primeSubsetIndex_value]

lemma primeSiteBits_card (U : Finset ℕ) (n : ℤ) :
    (activeState (primeSiteBits U n)).card = actualPaddingDegree U n :=
  paddingActiveState_card U (Fintype.equivFin U).symm n

noncomputable def degreeDivisorCircuit {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) : AC0Circuit m :=
  AC0Circuit.conjunction (fun b : Bool => if b then
    AC0Circuit.relabel pindex (degreeThresholdCircuit n r) else
    AC0Circuit.relabel qindex (degreeSubsetCircuit univ))

lemma degreeDivisorCircuit_eval {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ)
    (x : BooleanCube m) :
    (degreeDivisorCircuit pindex qindex r).eval x = true ↔
      (∀ i, x (qindex i) = true) ∧ r ≤ (activeState (fun i => x (pindex i))).card := by
  rw [degreeDivisorCircuit, AC0Circuit.conjunction_eval]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true,
    AC0Circuit.relabel_eval, degreeThresholdCircuit_eval, degreeSubsetCircuit_eval]
  have he : (univ : Finset (Fin t)) ⊆ activeState (fun i => x (qindex i)) ↔
      ∀ i, x (qindex i) = true := by
    simp only [subset_iff, mem_univ, activeState, mem_filter, true_and, forall_const]
  rw [he]

lemma degreeDivisorCircuit_depth {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) :
    (degreeDivisorCircuit pindex qindex r).depth ≤ 3 := by
  apply AC0Circuit.conjunction_depth
  intro b
  cases b
  · exact (AC0Circuit.relabel_depth _ _).trans ((degreeSubsetCircuit_depth _).trans (by omega))
  · exact (AC0Circuit.relabel_depth _ _).trans (degreeThresholdCircuit_depth _ _)

lemma degreeDivisorCircuit_size {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) :
    (degreeDivisorCircuit pindex qindex r).size ≤
      3 + t + (r + 1) * (n + 1) ^ r := by
  rw [degreeDivisorCircuit, AC0Circuit.conjunction_size]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have hq := AC0Circuit.relabel_size qindex (degreeSubsetCircuit (univ : Finset (Fin t)))
  have hp := AC0Circuit.relabel_size pindex (degreeThresholdCircuit n r)
  have hd := degreeThresholdCircuit_size_le n r
  simp only [degreeSubsetCircuit_size, card_univ, Fintype.card_fin] at hq
  omega

lemma degreeDivisorCircuit_size_exp {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) (L : ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (ht : (t : ℝ) ≤ 100 * Real.log L) (hr : (r : ℝ) ≤ 400 * Real.log L + 1) :
    ((degreeDivisorCircuit pindex qindex r).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrL : (r : ℝ) ≤ 401 * L := by nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
    nlinarith
  have hprod : ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r ≤
      Real.exp (1203 * L ^ 2) := by
    calc
      _ ≤ Real.exp (r : ℝ) * (Real.exp (2 * L)) ^ r :=
        mul_le_mul (Real.add_one_le_exp (r : ℝ))
          (pow_le_pow_left₀ (by positivity) hn' r) (by positivity) (by positivity)
      _ = Real.exp ((r : ℝ) * (1 + 2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_right hrL (show 0 ≤ 1 + 2 * L by positivity)
        have hs := mul_nonneg hL0 (show 0 ≤ L - 1 by linarith)
        nlinarith)
  have hsmall : 3 + (t : ℝ) ≤ Real.exp (1203 * L ^ 2) := by
    have he := Real.add_one_le_exp (1203 * L ^ 2)
    nlinarith [sq_nonneg (L - 1)]
  have hc : ((degreeDivisorCircuit pindex qindex r).size : ℝ) ≤
      3 + t + ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r := by
    exact_mod_cast degreeDivisorCircuit_size pindex qindex r
  calc
    _ ≤ 2 * Real.exp (1203 * L ^ 2) := by linarith
    _ ≤ Real.exp (1 + 1203 * L ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hh := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1204 by linarith)
      nlinarith)

lemma prime_divisor_all_bits (U Q : Finset ℕ) (hQU : Q ⊆ U)
    (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ) (hq : q ∈ retainedPrimeDivisors Q) (n : ℤ) :
    (∀ i : Fin (Fintype.card q.primeFactors),
      primeSiteBits U n (primeSubsetIndex U q.primeFactors
        ((retainedPrimeDivisor_factors Q hQ hq).trans hQU) i) = true) ↔
      (q : ℤ) ∣ n := by
  rw [← padding_literal_support_iff_dvd Q hQ n q hq, paddingAvailablePrimes_integer]
  constructor
  · intro hb p hp
    let i := (Fintype.equivFin q.primeFactors) ⟨p, hp⟩
    have hi := hb i
    simp only [primeSiteBits, primeSubsetIndex_value, i, Equiv.symm_apply_apply,
      decide_eq_true_eq] at hi
    exact mem_filter.mpr ⟨retainedPrimeDivisor_factors Q hQ hq hp, hi⟩
  · intro hb i
    have hh := hb ((Fintype.equivFin q.primeFactors).symm i).property
    simpa only [primeSiteBits, primeSubsetIndex_value, decide_eq_true_eq] using (mem_filter.mp hh).2

lemma degreeDivisorCircuit_integer (U P Q : Finset ℕ) (hPU : P ⊆ U)
    (hQU : Q ⊆ U) (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ)
    (hq : q ∈ retainedPrimeDivisors Q) (T : ℝ) (hT : 0 ≤ T) (n : ℤ) :
    (degreeDivisorCircuit (primeSubsetIndex U P hPU)
      (primeSubsetIndex U q.primeFactors ((retainedPrimeDivisor_factors Q hQ hq).trans hQU))
      (⌊T⌋₊ + 1)).eval (primeSiteBits U n) = true ↔
        (q : ℤ) ∣ n ∧ T < (actualPaddingDegree P n : ℝ) := by
  rw [degreeDivisorCircuit_eval, prime_divisor_all_bits U Q hQU hQ q hq n,
    primeSubsetIndex_bits, primeSiteBits_card, ← Nat.lt_iff_add_one_le, Nat.floor_lt hT]

end TwoPointCorrelations
end MBoundsPrimeDegreeCircuit

section MBoundsPaddingCutCircuit
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def activePredicateCircuit (n M : ℕ) (E : Finset (Fin n) → Prop) :
    AC0Circuit n :=
  AC0Circuit.disjunction (fun S : (boundedActiveStates n M).filter E =>
    activeStateCircuit S.val)

lemma activePredicateCircuit_eval (n M : ℕ) (E : Finset (Fin n) → Prop)
    (x : BooleanCube n) :
    (activePredicateCircuit n M E).eval x = true ↔
      (activeState x).card ≤ M ∧ E (activeState x) := by
  rw [activePredicateCircuit, AC0Circuit.disjunction_eval]
  constructor
  · rintro ⟨S, hS⟩
    have he := (activeStateCircuit_eval S.val x).mp hS
    have hm := mem_filter.mp S.property
    simpa only [he] using (And.intro (mem_boundedActiveStates.mp hm.1) hm.2)
  · intro hx
    refine ⟨⟨activeState x, mem_filter.mpr ⟨mem_boundedActiveStates.mpr hx.1, hx.2⟩⟩, ?_⟩
    exact (activeStateCircuit_eval _ _).mpr rfl

lemma activePredicateCircuit_depth (n M : ℕ) (E : Finset (Fin n) → Prop) :
    (activePredicateCircuit n M E).depth ≤ 2 :=
  AC0Circuit.disjunction_depth _ (fun S => activeStateCircuit_depth S.val)

lemma activePredicateCircuit_size (n M : ℕ) (E : Finset (Fin n) → Prop) :
    (activePredicateCircuit n M E).size ≤ 1 + (M + 1) * (n + 1) ^ (M + 1) := by
  rw [activePredicateCircuit, AC0Circuit.disjunction_size]
  simp only [activeStateCircuit_size, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard := (card_filter_le (boundedActiveStates n M) E).trans (boundedActiveStates_card n M)
  calc
    _ ≤ 1 + ((M + 1) * (n + 1) ^ M) * (1 + n) := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by rw [pow_succ]; ring

noncomputable def stateDivisorCircuit {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) : AC0Circuit m :=
  AC0Circuit.conjunction (fun b : Bool => if b then
    AC0Circuit.relabel qindex (activePredicateCircuit n M E) else
    AC0Circuit.relabel dindex (degreeSubsetCircuit univ))

lemma stateDivisorCircuit_eval {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) (x : BooleanCube m) :
    (stateDivisorCircuit qindex dindex M E).eval x = true ↔
      (∀ i, x (dindex i) = true) ∧
        (activeState (fun i => x (qindex i))).card ≤ M ∧
          E (activeState (fun i => x (qindex i))) := by
  rw [stateDivisorCircuit, AC0Circuit.conjunction_eval]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true,
    AC0Circuit.relabel_eval, activePredicateCircuit_eval, degreeSubsetCircuit_eval]
  have he : (univ : Finset (Fin t)) ⊆ activeState (fun i => x (dindex i)) ↔
      ∀ i, x (dindex i) = true := by
    simp only [subset_iff, mem_univ, activeState, mem_filter, true_and, forall_const]
  rw [he]

lemma stateDivisorCircuit_depth {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) :
    (stateDivisorCircuit qindex dindex M E).depth ≤ 3 := by
  apply AC0Circuit.conjunction_depth
  intro b
  cases b
  · exact (AC0Circuit.relabel_depth _ _).trans ((degreeSubsetCircuit_depth _).trans (by omega))
  · exact (AC0Circuit.relabel_depth _ _).trans (activePredicateCircuit_depth _ _ _)

lemma stateDivisorCircuit_size {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) :
    (stateDivisorCircuit qindex dindex M E).size ≤
      3 + t + (M + 1) * (n + 1) ^ (M + 1) := by
  rw [stateDivisorCircuit, AC0Circuit.conjunction_size]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have hq := AC0Circuit.relabel_size qindex (activePredicateCircuit n M E)
  have hd := AC0Circuit.relabel_size dindex (degreeSubsetCircuit (univ : Finset (Fin t)))
  have hs := activePredicateCircuit_size n M E
  simp only [degreeSubsetCircuit_size, card_univ, Fintype.card_fin] at hd
  omega

lemma stateDivisorCircuit_size_exp {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) (L : ℝ) (hL : 4800 ≤ L)
    (hn : (n : ℝ) ≤ Real.exp L) (ht : (t : ℝ) ≤ 100 * Real.log L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) :
    ((stateDivisorCircuit qindex dindex M E).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hML : (M : ℝ) + 1 ≤ 401 * L := by nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
    nlinarith
  have hprod : ((M : ℝ) + 1) * ((n : ℝ) + 1) ^ (M + 1) ≤
      Real.exp (1203 * L ^ 2) := by
    have heM : (M : ℝ) + 1 ≤ Real.exp ((M : ℝ) + 1) := by
      linarith [Real.add_one_le_exp ((M : ℝ) + 1)]
    calc
      _ ≤ Real.exp ((M : ℝ) + 1) * (Real.exp (2 * L)) ^ (M + 1) :=
        mul_le_mul heM
          (pow_le_pow_left₀ (by positivity) hn' _) (by positivity) (by positivity)
      _ = Real.exp (((M : ℝ) + 1) * (1 + 2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_right hML (show 0 ≤ 1 + 2 * L by positivity)
        have hs := mul_nonneg hL0 (show 0 ≤ L - 1 by linarith)
        nlinarith)
  have hsmall : 3 + (t : ℝ) ≤ Real.exp (1203 * L ^ 2) := by
    have he := Real.add_one_le_exp (1203 * L ^ 2)
    nlinarith [sq_nonneg (L - 1)]
  have hc : ((stateDivisorCircuit qindex dindex M E).size : ℝ) ≤
      3 + t + ((M : ℝ) + 1) * ((n : ℝ) + 1) ^ (M + 1) := by
    exact_mod_cast stateDivisorCircuit_size qindex dindex M E
  calc
    _ ≤ 2 * Real.exp (1203 * L ^ 2) := by linarith
    _ ≤ Real.exp (1 + 1203 * L ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hh := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1204 by linarith)
      nlinarith)

lemma stateDivisorCircuit_integer (U Q : Finset ℕ) (hQU : Q ⊆ U)
    (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ) (hq : q ∈ retainedPrimeDivisors Q)
    (M : ℕ) (E : Finset (Fin (Fintype.card Q)) → Prop) (n : ℤ) :
    (stateDivisorCircuit (primeSubsetIndex U Q hQU)
      (primeSubsetIndex U q.primeFactors ((retainedPrimeDivisor_factors Q hQ hq).trans hQU))
      M E).eval (primeSiteBits U n) = true ↔
        (q : ℤ) ∣ n ∧ actualPaddingDegree Q n ≤ M ∧
          E (paddingActiveState Q (Fintype.equivFin Q).symm n) := by
  rw [stateDivisorCircuit_eval, prime_divisor_all_bits U Q hQU hQ q hq n,
    primeSubsetIndex_bits, primeSiteBits_card]
  rfl

end TwoPointCorrelations
end MBoundsPaddingCutCircuit

section MBoundsPrimeDegreeTail
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def primeSelection (P S : Finset ℕ) (hSP : S ⊆ P) : Finset P :=
  S.attach.image (fun p => (⟨p.val, hSP p.property⟩ : P))

lemma primeSelection_card (P S : Finset ℕ) (hSP : S ⊆ P) :
    (primeSelection P S hSP).card = S.card := by
  have hi : Function.Injective (fun p : S => (⟨p.val, hSP p.property⟩ : P)) := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun r : P => r.val) hpq)
  simp only [primeSelection, card_image_of_injective _ hi, card_attach]

noncomputable def positivePrimeWeight (S : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ S, ((if (p : ℤ) ∣ n then 1 else 0) + 1 / (p : ℝ))

noncomputable def positivePrimeNormalizer (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, 2 / (p : ℝ)

lemma positivePrimeWeight_nonneg (S : Finset ℕ) (n : ℤ) :
    0 ≤ positivePrimeWeight S n := by
  apply prod_nonneg
  intro p _
  split_ifs <;> positivity

lemma abs_centeredTuple_le_positivePrimeWeight (S : Finset ℕ) (n : ℤ) :
    |centeredTuple S n| ≤ positivePrimeWeight S n := by
  rw [centeredTuple, abs_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p _
  have hi : 0 ≤ (if (p : ℤ) ∣ n then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hp : 0 ≤ (p : ℝ)⁻¹ := by positivity
  simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hi, abs_of_nonneg hp, one_div] using
    abs_sub_le (if (p : ℤ) ∣ n then (1 : ℝ) else 0) 0 (p : ℝ)⁻¹

lemma positivePrimeWeight_eq_selection (P S : Finset ℕ) (hSP : S ⊆ P) (n : ℤ) :
    positivePrimeWeight S n =
      positiveCenterWeight (fun p : P => 1 / (p.val : ℝ)) (primeSelection P S hSP)
        (fun p => decide ((p.val : ℤ) ∣ n)) := by
  rw [positiveCenterWeight_eq]
  unfold primeSelection
  rw [prod_image]
  · simp only [positivePrimeWeight, decide_eq_true_eq]
    exact (prod_attach S (fun p : ℕ =>
      (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ))).symm
  · intro p _ q _ hpq
    exact Subtype.ext (congrArg (fun r : P => r.val) hpq)

lemma positivePrimeNormalizer_eq_selection (P S : Finset ℕ) (hSP : S ⊆ P) :
    positivePrimeNormalizer S =
      positiveCenterNormalizer (fun p : P => 1 / (p.val : ℝ)) (primeSelection P S hSP) := by
  rw [positiveCenterNormalizer_eq]
  unfold primeSelection
  rw [prod_image]
  · simp only [positivePrimeNormalizer, mul_one_div]
    exact (prod_attach S (fun p : ℕ => (2 : ℝ) / p)).symm
  · intro p _ q _ hpq
    exact Subtype.ext (congrArg (fun r : P => r.val) hpq)

lemma positivePrimeNormalizer_squarefree (d : ℕ) (hd : Squarefree d) :
    positivePrimeNormalizer d.primeFactors = (2 : ℝ) ^ d.primeFactors.card / d := by
  unfold positivePrimeNormalizer
  rw [prod_div_distrib, prod_const]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

lemma actualPrimeDegree_eq_count (P : Finset ℕ) (n : ℤ) :
    (actualPaddingDegree P n : ℝ) =
      booleanCount (fun p : P => decide ((p.val : ℤ) ∣ n)) := by
  rw [actualPaddingDegree_eq_available, paddingAvailablePrimes_card, booleanCount_eq_card]
  rfl

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

lemma residue_average_prime_availability
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
    (F : (data.P → Bool) → ℝ) :
    (data.residueLaw B hB).average (fun x =>
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.residueOrigin x + site))) =
      (paddingOriginalLaw data.P (fun p hp => (data.primeP p hp).two_le)).average F := by
  let e : data.P → ↥(data.P ∪ data.Q) := fun p => ⟨p.val, mem_union_left _ p.property⟩
  have he : Function.Injective e := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun r : ↥(data.P ∪ data.Q) => r.val) hpq)
  calc
    _ = (data.residueLaw B hB).average (fun x =>
        F (paddingResidueAvailable data.P B site (fun p => x (e p)))) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply congrArg F
      funext p
      change decide ((p.val : ℤ) ∣ data.residueOrigin x + site) =
        decide ((p.val : ℤ) ∣ (x (e p)).val + site)
      have hdiv : (p.val : ℤ) ∣ data.residueOrigin x + site ↔
          (p.val : ℤ) ∣ (x (e p)).val + site := data.residueOrigin_divisibility x (e p) site
      simp only [hdiv]
    _ = (FiniteLaw.independent (fun p : data.P => uniformResidueLaw B p.val
        (data.primeP p p.property).pos (hB p (mem_union_left _ p.property)))).average
          (fun z => F (paddingResidueAvailable data.P B site z)) :=
      FiniteLaw.independent_average_embedding e he
        (fun p => uniformResidueLaw B p.val (data.prime p).pos (hB p p.property))
        (fun z => F (paddingResidueAvailable data.P B site z))
    _ = _ := padding_residue_average data.P B (fun p hp => (data.primeP p hp).two_le)
      (fun p hp => hB p (mem_union_left _ hp)) site F

lemma positive_prime_mean (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (site : ℤ) :
    (data.residueLaw B hB).average
      (fun x => positivePrimeWeight S (data.residueOrigin x + site)) =
        positivePrimeNormalizer S := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := primeSelection data.P S hSP
  have hq0 (p : data.P) : 0 ≤ q p := by dsimp [q]; positivity
  have hq1 (p : data.P) : q p ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (data.primeP p p.property).pos)).mpr
    exact_mod_cast (data.primeP p p.property).one_lt.le
  simp_rw [positivePrimeWeight_eq_selection data.P S hSP]
  rw [data.residue_average_prime_availability hB site (positiveCenterWeight q T)]
  exact (positive_center_tilt_total q T hq0 hq1).trans
    (positivePrimeNormalizer_eq_selection data.P S hSP).symm

theorem positive_prime_degree_tail (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      positivePrimeWeight S (data.residueOrigin x + site) *
        if 6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then 1 else 0) ≤
      positivePrimeNormalizer S * Real.exp (-2 * W * S.card) := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := primeSelection data.P S hSP
  have hq0 (p : data.P) : 0 ≤ q p := by dsimp [q]; positivity
  have hq1 (p : data.P) : q p ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (data.primeP p p.property).pos)).mpr
    exact_mod_cast (data.primeP p p.property).one_lt.le
  have hm : (∑ p : data.P, q p) ≤ 2 * W * T.card := by
    rw [primeSelection_card]
    change (∑ p : data.P, 1 / (p.val : ℝ)) ≤ 2 * W * S.card
    rw [sum_coe_sort data.P (fun p : ℕ => 1 / (p : ℝ))]
    exact hmass
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      positivePrimeWeight S (data.residueOrigin x + site) *
        (if 6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then (1 : ℝ) else 0) =
      positiveCenterWeight q T (fun p : data.P =>
        decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) *
        (if 6 * W * T.card < booleanCount (fun p : data.P =>
          decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) then 1 else 0) := by
    rw [positivePrimeWeight_eq_selection data.P S hSP,
      actualPrimeDegree_eq_count, primeSelection_card]
  simp_rw [he]
  rw [data.residue_average_prime_availability hB site (fun a =>
    positiveCenterWeight q T a * if 6 * W * T.card < booleanCount a then 1 else 0)]
  have ht := positive_center_weighted_degree_tail q T hq0 hq1 W hW hm
  rw [primeSelection_card, ← positivePrimeNormalizer_eq_selection] at ht
  simpa only [paddingOriginalLaw, paddingOriginalPrimeLaw, T, q, primeSelection_card] using ht

theorem positive_tuple_degree_tail (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (d : ℕ) (hd : Squarefree d) (hdP : d.primeFactors ⊆ data.P)
    (hdJ : d.primeFactors.card = J) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * J) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
        if 6 * W * J < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then 1 else 0) ≤
      ((2 : ℝ) ^ J / d) * Real.exp (-2 * W * J) := by
  have ht := data.positive_prime_degree_tail hB d.primeFactors hdP W hW
    (by simpa only [hdJ] using hmass) site
  simpa only [positivePrimeNormalizer_squarefree d hd, hdJ] using ht

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsPrimeDegreeTail

section MBoundsActualCenterDegree
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma actualPaddingDegree_biUnion {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    actualPaddingDegree (univ.biUnion P) n = ∑ j, actualPaddingDegree (P j) n := by
  have he : (univ.biUnion P).filter (fun p : ℕ => (p : ℤ) ∣ n) =
      univ.biUnion (fun j => (P j).filter (fun p : ℕ => (p : ℤ) ∣ n)) := by
    ext p
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    aesop
  unfold actualPaddingDegree
  rw [he, card_biUnion]
  intro j _ l _ hjl
  exact (hdisjoint j l (Ne.symm hjl)).mono (filter_subset _ _) (filter_subset _ _)

lemma prime_band_indicator_sum {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    (∑ j : Fin J, ∑ p : P j, if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) =
      (actualPaddingDegree (univ.biUnion P) n : ℝ) := by
  rw [actualPaddingDegree_biUnion P hdisjoint, Nat.cast_sum]
  simp [actualPrimeDegree_eq_count, booleanCount]

theorem actual_centeredTuple_square_sum_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (hdegree : (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d : (j : Fin J) → P j,
      |centeredTuple (∏ j, (d j).val).primeFactors n| ^ 2) ≤ (8 * W) ^ J := by
  have hd : (∑ j : Fin J, ∑ p : P j,
      if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) ≤ 6 * W * J := by
    rw [actualPaddingDegree_biUnion P hdisjoint, Nat.cast_sum] at hdegree
    simpa [actualPrimeDegree_eq_count, booleanCount] using hdegree
  have hb := familyCenter_square_sum_le (fun j (p : P j) => p.val)
    (fun j p => hprime j _ p.property) (fun _ _ => 0) n W
    (fun j => hV j) (by simpa only [zero_add, Fintype.card_fin] using hd)
  simpa only [familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property)
    _ (selectedPrimeValues_injective _ hdisjoint), familyTuple, Fintype.card_fin] using hb

end TwoPointCorrelations
end MBoundsActualCenterDegree

section MBoundsDivisorEndpointSymmetry
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma dvd_add_multiple_iff (d : ℕ) (n c : ℤ) :
    (d : ℤ) ∣ n + (d : ℤ) * c ↔ (d : ℤ) ∣ n := by
  have hc : (d : ℤ) ∣ (d : ℤ) * c := dvd_mul_right _ _
  constructor
  · intro hn
    simpa only [add_sub_cancel_right] using dvd_sub hn hc
  · intro hn
    exact dvd_add hn hc

lemma positivePrimeWeight_add_multiple (d : ℕ) (n c : ℤ) :
    positivePrimeWeight d.primeFactors (n + (d : ℤ) * c) =
      positivePrimeWeight d.primeFactors n := by
  unfold positivePrimeWeight
  apply prod_congr rfl
  intro p hp
  have hpd : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hc : (p : ℤ) ∣ (d : ℤ) * c := dvd_mul_of_dvd_left hpd c
  have he : (p : ℤ) ∣ n + (d : ℤ) * c ↔ (p : ℤ) ∣ n := by
    constructor
    · intro hn
      simpa only [add_sub_cancel_right] using dvd_sub hn hc
    · intro hn
      exact dvd_add hn hc
  simp only [he]

lemma positive_divisor_endpoint (d q : ℕ) (n c : ℤ) (bad : ℤ → Prop) :
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
      (if (q : ℤ) ∣ n ∧ bad (n + (d * q : ℕ) * c) then 1 else 0) =
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors (n + (d * q : ℕ) * c) *
      (if (q : ℤ) ∣ n + (d * q : ℕ) * c ∧ bad (n + (d * q : ℕ) * c) then 1 else 0) := by
  have hd : (d * q : ℕ) * c = (d : ℤ) * ((q : ℤ) * c) := by push_cast; ring
  have hq : (d * q : ℕ) * c = (q : ℤ) * ((d : ℤ) * c) := by push_cast; ring
  rw [hd, positivePrimeWeight_add_multiple]
  have he : (q : ℤ) ∣ n + (d : ℤ) * ((q : ℤ) * c) ↔ (q : ℤ) ∣ n := by
    rw [← hd, hq]
    exact dvd_add_multiple_iff q n ((d : ℤ) * c)
  simp only [he]

end TwoPointCorrelations
end MBoundsDivisorEndpointSymmetry

end DyadicChowlaOai007
