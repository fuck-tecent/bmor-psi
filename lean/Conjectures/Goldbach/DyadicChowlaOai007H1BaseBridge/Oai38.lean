import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai04
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai16
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai37
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.GCD.BigOperators

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai38: 19 source units.
-/

namespace DyadicChowlaOai007

section MBoundsQuantitativeRoughBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem quantitative_rough_real_bin (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y l : ℕ), Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y : ℝ) →
      ∀ [NeZero l] (a : ZMod l) (M τ : ℝ), 0 < τ → τ < 2 →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖roughShiftAverage (progressionSequence liouville l a) liouville Z h Y‖ ≤
        C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := rough_liouville_shifts hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro Y l hY _ a M τ hτ hτtwo Z hZ
  by_cases hz : Z.Nonempty
  · obtain ⟨z, hz⟩ := hz
    have hzdata := hZ z hz
    have hzm : 0 < τ * M := (Real.exp_pos _).trans_le (hzdata.2.2.1.trans hzdata.2.1)
    have hMpos : 0 < M := by
      rcases mul_pos_iff.mp hzm with hpos | hneg
      · exact hpos.2
      · linarith [hneg.1]
    have hceil : (Nat.ceil M : ℝ) ≤ z := by exact_mod_cast Nat.ceil_le.mpr hzdata.1
    have hlow : (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ Nat.ceil M := by
      have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      nlinarith [hzdata.2.1, hzdata.2.2.1]
    have hupp : (Nat.ceil M : ℝ) ≤ Real.exp (2 * L) := hceil.trans hzdata.2.2.2.1
    apply hb Y (Nat.ceil M) l hlow hupp hY a Z
    intro z hz
    have hzD : Nat.ceil M ≤ z := Nat.ceil_le.mpr (hZ z hz).1
    have hMceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hzupper : (z : ℝ) < 2 * (Nat.ceil M : ℝ) := by
      nlinarith [(hZ z hz).2.1]
    have hzupperNat : z < Nat.ceil M + Nat.ceil M := by
      have ht : z < 2 * Nat.ceil M := by exact_mod_cast hzupper
      omega
    exact ⟨hzD, hzupperNat, (hZ z hz).2.2.2.2⟩
  · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hz
    subst Z
    simp only [roughShiftAverage, roughShiftProfile, sum_empty, positivePrefix, sum_const_zero,
      zero_div, norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hL) _)

end TwoPointCorrelations
end MBoundsQuantitativeRoughBins

section MBoundsQuantitativeResidueBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma sum_modulus_fibres (l : ℕ) [NeZero l] (Z : Finset ℕ)
    (F : ZMod l → ℕ → ℂ) :
    (∑ r : ZMod l, ∑ z ∈ Z.filter (fun z : ℕ => (z : ZMod l) = r), F r z) =
      ∑ z ∈ Z, F (z : ZMod l) z := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp

noncomputable def residueScaledRoughProfile (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  ∑ z ∈ Z, (z : ℂ)⁻¹ *
    (progressionSequence liouville l (b * (z : ZMod l)) n * liouville (n + h * z))

noncomputable def residueScaledRoughAverage (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h Y : ℕ) : ℂ :=
  positivePrefix (residueScaledRoughProfile l b Z h) Y / (Y : ℂ)

lemma residueScaledRoughProfile_partition (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h n : ℕ) :
    residueScaledRoughProfile l b Z h n =
      ∑ r : ZMod l, roughShiftProfile (progressionSequence liouville l (b * r))
        liouville (Z.filter (fun z : ℕ => (z : ZMod l) = r)) h n := by
  exact (sum_modulus_fibres l Z (fun r z => (z : ℂ)⁻¹ *
    (progressionSequence liouville l (b * r) n * liouville (n + h * z)))).symm

lemma residueScaledRoughAverage_partition (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h Y : ℕ) :
    residueScaledRoughAverage l b Z h Y =
      ∑ r : ZMod l, roughShiftAverage (progressionSequence liouville l (b * r))
        liouville (Z.filter (fun z : ℕ => (z : ZMod l) = r)) h Y := by
  simp only [residueScaledRoughAverage, positivePrefix, residueScaledRoughProfile_partition,
    roughShiftAverage]
  rw [sum_comm, sum_div]

theorem quantitative_residue_bin (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y l : ℕ), Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y : ℝ) →
      ∀ [NeZero l] (b : ZMod l) (M τ : ℝ), 0 < τ → τ < 2 →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖residueScaledRoughAverage l b Z h Y‖ ≤ (l : ℝ) * C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := quantitative_rough_real_bin hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro Y l hY _ b M τ hτ hτtwo Z hZ
  rw [residueScaledRoughAverage_partition]
  calc
    _ ≤ ∑ r : ZMod l, ‖roughShiftAverage (progressionSequence liouville l (b * r))
        liouville (Z.filter (fun z : ℕ => (z : ZMod l) = r)) h Y‖ := norm_sum_le _ _
    _ ≤ ∑ _r : ZMod l, C * L ^ (-21 / 20 : ℝ) := by
      apply sum_le_sum
      intro r _
      exact hb Y l hY (b * r) M τ hτ hτtwo _ (fun z hz => hZ z (mem_filter.mp hz).1)
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

end TwoPointCorrelations
end MBoundsQuantitativeResidueBins

section MBoundsQuantitativeDivisorBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma finite_rescaled_prefix_bound_at (U : Finset ℕ) (a : ℕ → ℂ)
    (F : ℕ → ℕ → ℂ) (X : ℕ) (E : ℝ) (hX : 0 < X) (hE : 0 ≤ E)
    (hU : ∀ u ∈ U, 0 < u)
    (hF : ∀ u ∈ U, ‖positivePrefix (F u) (X / u) / ((X / u : ℕ) : ℂ)‖ ≤ E) :
    ‖(∑ u ∈ U, a u * positivePrefix (F u) (X / u)) / (X : ℂ)‖ ≤
      E * ∑ u ∈ U, ‖a u‖ / (u : ℝ) := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  rw [sum_div]
  calc
    _ ≤ ∑ u ∈ U, ‖a u * positivePrefix (F u) (X / u) / (X : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ U, E * (‖a u‖ / (u : ℝ)) := by
      apply sum_le_sum
      intro u hu
      have hup : (0 : ℝ) < u := by exact_mod_cast hU u hu
      have hb := prefix_norm_of_average_bound (F u) (X / u) E (hF u hu)
      have hratio : ((X / u : ℕ) : ℝ) ≤ (X : ℝ) / u := Nat.cast_div_le
      have hprefix : ‖positivePrefix (F u) (X / u)‖ ≤ ((X : ℝ) / u) * E :=
        hb.trans (mul_le_mul_of_nonneg_right hratio hE)
      rw [norm_div, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (‖a u‖ * (((X : ℝ) / u) * E)) / X := by gcongr
        _ = _ := by field_simp
    _ = _ := by rw [mul_sum]

theorem quantitative_residue_bin_family (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (X l : ℕ) [NeZero l], 0 < X →
      ∀ (U : Finset ℕ) (a : ℕ → ℂ) (b : ℕ → ZMod l)
        (M : ℕ → ℝ) (τ : ℝ) (Z : ℕ → Finset ℕ),
      0 < τ → τ < 2 → (∀ u ∈ U, 0 < u) →
      (∀ u ∈ U, Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ ((X / u : ℕ) : ℝ)) →
      (∀ u ∈ U, ∀ z ∈ Z u, M u ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M u ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖(∑ u ∈ U, a u * positivePrefix (residueScaledRoughProfile l (b u) (Z u) h) (X / u)) /
        (X : ℂ)‖ ≤
        ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) * (∑ u ∈ U, ‖a u‖ / (u : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := quantitative_residue_bin hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro X l _ hX U a b M τ Z hτ hτtwo hU hY hZ
  exact finite_rescaled_prefix_bound_at U a
    (fun u => residueScaledRoughProfile l (b u) (Z u) h) X _ hX (by positivity) hU
    (fun u hu => hb (X / u) l (hY u hu) (b u) (M u) τ hτ hτtwo (Z u) (hZ u hu))

end TwoPointCorrelations
end MBoundsQuantitativeDivisorBins

section MBoundsLiouvilleDivisorExtraction
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma unit_progression_cancel (l : ℕ) (b : ZMod l) (u z v : ℕ)
    (hu : IsUnit (u : ZMod l)) :
    ((u * v : ℕ) : ZMod l) = b * ((u * z : ℕ) : ZMod l) ↔
      (v : ZMod l) = b * (z : ZMod l) := by
  simp only [Nat.cast_mul]
  rw [show b * ((u : ZMod l) * z) = (u : ZMod l) * (b * z) by ring,
    hu.mul_right_inj]

lemma liouville_pair_dilate (u v z h : ℕ) (hu : 0 < u) :
    liouville (u * v) * liouville (u * v + h * (u * z)) =
      liouville v * liouville (v + h * z) := by
  rw [show u * v + h * (u * z) = u * (v + h * z) by ring]
  simp only [liouville_mul]
  calc
    _ = liouville u ^ 2 * (liouville v * liouville (v + h * z)) := by ring
    _ = _ := by rw [liouville_sq hu.ne', one_mul]

lemma liouville_progression_dilate (l : ℕ) [NeZero l] (b : ZMod l)
    (u v z h : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l)) :
    progressionSequence liouville l (b * ((u * z : ℕ) : ZMod l)) (u * v) *
        liouville (u * v + h * (u * z)) =
      progressionSequence liouville l (b * (z : ZMod l)) v * liouville (v + h * z) := by
  simp only [progressionSequence, unit_progression_cancel l b u z v hunit]
  split_ifs
  · exact liouville_pair_dilate u v z h hu
  · simp only [zero_mul]

noncomputable def partialLiouvilleProfile (l : ℕ) [NeZero l] (b : ZMod l)
    (u : ℕ) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  natDivisibilityIndicator u n * ∑ z ∈ Z, (z : ℂ)⁻¹ *
    (progressionSequence liouville l (b * ((u * z : ℕ) : ZMod l)) n *
      liouville (n + h * (u * z)))

lemma partialLiouvilleProfile_prefix (l : ℕ) [NeZero l] (b : ZMod l)
    (u : ℕ) (Z : Finset ℕ) (h X : ℕ) (hu : 0 < u)
    (hunit : IsUnit (u : ZMod l)) :
    positivePrefix (partialLiouvilleProfile l b u Z h) X =
      positivePrefix (residueScaledRoughProfile l b Z h) (X / u) := by
  unfold partialLiouvilleProfile
  rw [divisibility_positivePrefix _ u X hu]
  congr 1
  funext v
  apply sum_congr rfl
  intro z _
  rw [liouville_progression_dilate l b u v z h hu hunit]

lemma natDivisibilityIndicator_mul (a b n : ℕ) (hab : a.Coprime b) :
    natDivisibilityIndicator a n * natDivisibilityIndicator b n =
      natDivisibilityIndicator (a * b) n := by
  have he : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [natDivisibilityIndicator, he]
  split_ifs <;> simp_all

end TwoPointCorrelations
end MBoundsLiouvilleDivisorExtraction

section MBoundsFullDivisibility
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def fullLiouvilleProfile (l : ℕ) [NeZero l] (b : ZMod l)
    (u h n : ℕ) : ℂ :=
  natDivisibilityIndicator u n *
    (progressionSequence liouville l (b * (u : ZMod l)) n * liouville (n + h * u))

lemma fullLiouvilleProfile_prefix (l : ℕ) [NeZero l] (b : ZMod l)
    (u h N : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l)) :
    positivePrefix (fullLiouvilleProfile l b u h) N =
      positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h)) (N / u) := by
  unfold fullLiouvilleProfile
  rw [divisibility_positivePrefix _ u N hu]
  congr 1
  funext v
  simpa only [Nat.cast_one, mul_one] using liouville_progression_dilate l b u v 1 h hu hunit

lemma progressionLiouvilleProfile_oneBounded (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) :
    OneBounded (fun n => progressionSequence liouville l b n * liouville (n + h)) := by
  intro n hn
  dsimp only [progressionSequence]
  split_ifs
  · rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (liouville_oneBounded n hn)
        (liouville_oneBounded (n + h) (by omega)) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  · simp only [zero_mul, norm_zero, zero_le_one]

lemma fullLiouvilleProfile_real_prefix (l : ℕ) [NeZero l] (b : ZMod l)
    (u h : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l)) (T : ℝ) (hT : 0 < T) :
    positivePrefix (fullLiouvilleProfile l b u h) ⌊T⌋₊ / (T : ℂ) =
      (1 / (u : ℂ)) *
        (positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h))
          ⌊T / u⌋₊ / ((T / u : ℝ) : ℂ)) := by
  rw [fullLiouvilleProfile_prefix l b u h _ hu hunit, Nat.floor_div_natCast]
  push_cast
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

lemma fullLiouvilleProfile_bin_error (l : ℕ) [NeZero l] (b : ZMod l)
    (u h : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l))
    (X T η : ℝ) (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : X * Real.exp (-η) ≤ T / u) (hhi : T / u ≤ X) :
    ‖positivePrefix (fullLiouvilleProfile l b u h) ⌊T⌋₊ / (T : ℂ) -
      (1 / (u : ℂ)) *
        (positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤ (1 / (u : ℝ)) * (2 * η + 1 / X) := by
  have hY : 0 < T / u := (mul_pos hX (Real.exp_pos _)).trans_le hlo
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hT : 0 < T := by
    rcases div_pos_iff.mp hY with hp | hn
    · exact hp.1
    · linarith [hn.2]
  rw [fullLiouvilleProfile_real_prefix l b u h hu hunit T hT, ← mul_sub, norm_mul]
  have hc := real_prefix_log_bin _ (progressionLiouvilleProfile_oneBounded l b h)
    X (T / u) η hX hη hlo hhi
  simpa only [norm_div, norm_one, Complex.norm_natCast] using
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))

lemma full_divisibility_bin_sum_error (l : ℕ) [NeZero l] (b : ZMod l)
    (h : ℕ) (U : Finset ℕ) (weight : ℕ → ℝ)
    (hweight : ∀ u ∈ U, 0 ≤ weight u) (hu : ∀ u ∈ U, 0 < u)
    (hunit : ∀ u ∈ U, IsUnit (u : ZMod l)) (X T η : ℝ)
    (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : ∀ u ∈ U, X * Real.exp (-η) ≤ T / u)
    (hhi : ∀ u ∈ U, T / u ≤ X) :
    ‖(∑ u ∈ U, (weight u : ℂ) *
        (positivePrefix (fullLiouvilleProfile l b u h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ u ∈ U, weight u / (u : ℝ) : ℝ) : ℂ) *
        (positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      (∑ u ∈ U, weight u / (u : ℝ)) * (2 * η + 1 / X) := by
  let F := positivePrefix
    (fun n => progressionSequence liouville l b n * liouville (n + h)) ⌊X⌋₊ / (X : ℂ)
  have he : (∑ u ∈ U, (weight u : ℂ) *
      (positivePrefix (fullLiouvilleProfile l b u h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ u ∈ U, weight u / (u : ℝ) : ℝ) : ℂ) * F =
      ∑ u ∈ U, (weight u : ℂ) *
        ((positivePrefix (fullLiouvilleProfile l b u h) ⌊T⌋₊ / (T : ℂ)) -
          (1 / (u : ℂ)) * F) := by
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    ring
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u ∈ U, weight u * ((1 / (u : ℝ)) * (2 * η + 1 / X)) := by
      apply sum_le_sum
      intro u huU
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight u huU)]
      exact mul_le_mul_of_nonneg_left
        (fullLiouvilleProfile_bin_error l b u h (hu u huU) (hunit u huU) X T η hX hη
          (hlo u huU) (hhi u huU)) (hweight u huU)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      ring

end TwoPointCorrelations
end MBoundsFullDivisibility

section MBoundsFullDivisibilityFamily
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma full_divisibility_family_error {ι : Type*} (l : ℕ) [NeZero l] (b : ZMod l)
    (h : ℕ) (U : Finset ι) (u : ι → ℕ) (weight : ι → ℝ)
    (hweight : ∀ i ∈ U, 0 ≤ weight i) (hu : ∀ i ∈ U, 0 < u i)
    (hunit : ∀ i ∈ U, IsUnit (u i : ZMod l)) (X T η : ℝ)
    (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : ∀ i ∈ U, X * Real.exp (-η) ≤ T / u i)
    (hhi : ∀ i ∈ U, T / u i ≤ X) :
    ‖(∑ i ∈ U, (weight i : ℂ) *
        (positivePrefix (fullLiouvilleProfile l b (u i) h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ i ∈ U, weight i / (u i : ℝ) : ℝ) : ℂ) *
        (positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      (∑ i ∈ U, weight i / (u i : ℝ)) * (2 * η + 1 / X) := by
  let F := positivePrefix
    (fun n => progressionSequence liouville l b n * liouville (n + h)) ⌊X⌋₊ / (X : ℂ)
  have he : (∑ i ∈ U, (weight i : ℂ) *
      (positivePrefix (fullLiouvilleProfile l b (u i) h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ i ∈ U, weight i / (u i : ℝ) : ℝ) : ℂ) * F =
      ∑ i ∈ U, (weight i : ℂ) *
        ((positivePrefix (fullLiouvilleProfile l b (u i) h) ⌊T⌋₊ / (T : ℂ)) -
          (1 / (u i : ℂ)) * F) := by
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ U, weight i * ((1 / (u i : ℝ)) * (2 * η + 1 / X)) := by
      apply sum_le_sum
      intro i hiU
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight i hiU)]
      exact mul_le_mul_of_nonneg_left
        (fullLiouvilleProfile_bin_error l b (u i) h (hu i hiU) (hunit i hiU) X T η hX hη
          (hlo i hiU) (hhi i hiU)) (hweight i hiU)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring

end TwoPointCorrelations
end MBoundsFullDivisibilityFamily

section MBoundsFullNumericalBins
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def numericalBinPairs (D R : Finset ℕ) (L η : ℝ) (j : ℤ) : Finset (ℕ × ℕ) :=
  (D ×ˢ R).filter (fun e => numericalBinEligible L η j e.1 e.2)

noncomputable def numericalBinHarmonicMass (D R : Finset ℕ) (L η : ℝ) (j : ℤ) : ℝ :=
  ∑ e ∈ numericalBinPairs D R L η j, actualPaddingCoefficient e.2 / (e.1 * e.2 : ℕ)

noncomputable def fullNumericalBin (D R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ e ∈ numericalBinPairs D R L η j, (actualPaddingCoefficient e.2 : ℂ) *
    (positivePrefix (fullLiouvilleProfile l b (e.2 * e.1) h) ⌊T⌋₊ / (T : ℂ))

lemma numericalBinHarmonicMass_nonneg (D R : Finset ℕ) (L η : ℝ) (j : ℤ) :
    0 ≤ numericalBinHarmonicMass D R L η j := by
  apply sum_nonneg
  intro e _
  exact div_nonneg (actualPaddingCoefficient_nonneg _) (Nat.cast_nonneg _)

lemma fullNumericalBin_error (D R : Finset ℕ) (L η X : ℝ)
    (hX : 0 < X) (hη : 0 ≤ η) (j : ℤ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ d ∈ D, ∀ q ∈ R, IsUnit ((q * d : ℕ) : ZMod l)) :
    ‖fullNumericalBin D R L η j l b h (X * Real.exp ((j : ℝ) * η)) -
      (numericalBinHarmonicMass D R L η j : ℂ) *
        (positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      numericalBinHarmonicMass D R L η j * (2 * η + 1 / X) := by
  have he (e : ℕ × ℕ) (he : e ∈ numericalBinPairs D R L η j) :
      e.1 ∈ D ∧ e.2 ∈ R ∧ numericalBinEligible L η j e.1 e.2 := by
    simpa only [numericalBinPairs, mem_filter, mem_product, and_assoc] using he
  have hb := full_divisibility_family_error l b h (numericalBinPairs D R L η j)
    (fun e => e.2 * e.1) (fun e => actualPaddingCoefficient e.2)
    (fun e _ => actualPaddingCoefficient_nonneg e.2)
    (fun e he' => Nat.mul_pos (he e he').2.2.2.1 (he e he').2.2.1)
    (fun e he' => hunit e.1 (he e he').1 e.2 (he e he').2.1)
    X (X * Real.exp ((j : ℝ) * η)) η hX hη
    (fun e he' => by
      simpa only [Nat.mul_comm] using (actualPaddingBin_cutoff e.1 e.2
        (he e he').2.2.1 (he e he').2.2.2.1 η X hX j (he e he').2.2.2.2.2).1)
    (fun e he' => by
      simpa only [Nat.mul_comm] using (actualPaddingBin_cutoff e.1 e.2
        (he e he').2.2.1 (he e he').2.2.2.1 η X hX j (he e he').2.2.2.2.2).2)
  simpa only [fullNumericalBin, numericalBinHarmonicMass, Nat.mul_comm] using hb

lemma numericalBinHarmonicMass_total (D Q : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hQ : ∀ p ∈ Q, p.Prime)
    (L η : ℝ) (hL : 1 ≤ L) :
    (∑ j ∈ paddingBinIndices L η,
      numericalBinHarmonicMass D (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊) L η j) =
      totalPaddingBinMass D Q L η := by
  simp only [numericalBinHarmonicMass, numericalBinPairs, sum_filter, sum_product]
  exact numericalBin_mass D Q hD hQ L η hL

theorem fullNumericalBins_error (D Q : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hQ : ∀ p ∈ Q, p.Prime)
    (L η X : ℝ) (hL : 1 ≤ L) (hX : 0 < X) (hη : 0 ≤ η)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ d ∈ D, ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
      IsUnit ((q * d : ℕ) : ZMod l)) :
    ‖(∑ j ∈ paddingBinIndices L η,
        fullNumericalBin D (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊) L η j l b h
          (X * Real.exp ((j : ℝ) * η))) -
      (totalPaddingBinMass D Q L η : ℂ) *
        (positivePrefix (fun n => progressionSequence liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      totalPaddingBinMass D Q L η * (2 * η + 1 / X) := by
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let F := positivePrefix
    (fun n => progressionSequence liouville l b n * liouville (n + h)) ⌊X⌋₊ / (X : ℂ)
  have hm := numericalBinHarmonicMass_total D Q hD hQ L η hL
  have he : (∑ j ∈ paddingBinIndices L η,
      fullNumericalBin D R L η j l b h (X * Real.exp ((j : ℝ) * η))) -
      (totalPaddingBinMass D Q L η : ℂ) * F =
      ∑ j ∈ paddingBinIndices L η,
        (fullNumericalBin D R L η j l b h (X * Real.exp ((j : ℝ) * η)) -
          (numericalBinHarmonicMass D R L η j : ℂ) * F) := by
    rw [← hm]
    push_cast
    rw [sum_sub_distrib, sum_mul]
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ j ∈ paddingBinIndices L η,
        ‖fullNumericalBin D R L η j l b h (X * Real.exp ((j : ℝ) * η)) -
          (numericalBinHarmonicMass D R L η j : ℂ) * F‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ paddingBinIndices L η,
        numericalBinHarmonicMass D R L η j * (2 * η + 1 / X) :=
      sum_le_sum (fun j _ => fullNumericalBin_error D R L η X hX hη j l b h hunit)
    _ = _ := by rw [← sum_mul, hm]

end TwoPointCorrelations
end MBoundsFullNumericalBins

section MBoundsWeightedShiftRight
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

lemma backwardWindowPolynomial_eq_forward_neg (g : ℕ → ℂ) (Q v : ℕ)
    (θ : AddCircle (1 : ℝ)) :
    backwardWindowPolynomial g Q v θ = forwardWindowPolynomial g Q v (-θ) := by
  simp only [backwardWindowPolynomial, forwardWindowPolynomial, fourierPolynomial,
    fourier_apply, smul_neg, neg_smul]

theorem weighted_rough_convolution_sum_bound_right (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U)
    (hV : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hG : ∀ θ, (∑ v ∈ range Y,
      ‖backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ‖) ≤ K) :
    ‖∑ v ∈ range Y, ∫ θ,
      weightedRoughFourier Z c h θ * forwardWindowPolynomial f D (v + 1) θ *
        backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤
      ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * D * K / ε ^ 4) * V := by
  have he : (∑ v ∈ range Y, ∫ θ,
      weightedRoughFourier Z c h θ * forwardWindowPolynomial f D (v + 1) θ *
        backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle) =
      ∑ v ∈ range Y, ∫ θ,
        weightedRoughFourier Z c h θ * backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ *
          forwardWindowPolynomial f D (v + 1) θ ∂AddCircle.haarAddCircle := by
    apply sum_congr rfl
    intro v _
    apply integral_congr_ae
    exact Eventually.of_forall (fun θ => by ring)
  rw [he]
  have hh := fourier_region_bound (range Y) (weightedRoughFourier Z c h)
    (fun v => backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1))
    (fun v => forwardWindowPolynomial f D (v + 1))
    (continuous_fourierPolynomial _ _ _)
    (fun v _ => continuous_backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1))
    (fun v _ => continuous_forwardWindowPolynomial f D (v + 1))
    ε U D K hε hU (by positivity) hK hB
    (fun v _ θ => norm_forwardWindowPolynomial_le f hf D (v + 1) θ) hG
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hε.le
    calc
      _ = ∑ v ∈ range Y,
          Real.sqrt (∫ θ, ‖forwardWindowPolynomial f D (v + 1) θ‖ ^ 2
            ∂AddCircle.haarAddCircle) *
          Real.sqrt (∫ θ, ‖backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ‖ ^ 2
            ∂AddCircle.haarAddCircle) := sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ _ := by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
          rough_window_energy_sum_bound f g hf hg D ((2 * h + 1) * D) Y
  · exact mul_le_mul_of_nonneg_left hV (by positivity)

theorem weighted_rough_shift_average_bound_right (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U)
    (hV : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hG : ∀ θ, (∑ v ∈ range Y,
      ‖backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ‖) ≤ K) :
    ‖weightedRoughShiftAverage f g Z c h Y‖ ≤
      2 * (D : ℝ) / Y * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) +
      (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * D * K / ε ^ 4) * V) / ((Y : ℝ) * D) := by
  let u := weightedRoughShiftProfile f g Z c h
  have he := norm_normalized_translation_error u Y D hY hD
    (∑ z ∈ Z, ‖c z / (z : ℂ)‖) (sum_nonneg (fun _ _ => by positivity))
    (fun n hn => norm_weightedRoughShiftProfile_le f g hf hg Z c h n hn)
  have hc := normalized_translated_weightedRoughShift_bound f g Z c D h Y hD hY hZ _
    (weighted_rough_convolution_sum_bound_right f g hf hg Z c D h Y ε U V K hε hU hK hB hV hG)
  calc
    _ = ‖translatedPrefixAverage u Y D / (Y : ℂ) -
        (translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ := by
      congr 1
      dsimp [weightedRoughShiftAverage, u]
      ring
    _ ≤ ‖translatedPrefixAverage u Y D / (Y : ℂ)‖ +
        ‖(translatedPrefixAverage u Y D - positivePrefix u Y) / (Y : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add hc he

theorem weighted_rough_shift_parameter_bound_right (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (c : ℕ → ℂ) (D h Y : ℕ)
    (hD : 0 < D) (hY : 0 < Y) (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (q η U V K : ℝ) (hq : 0 ≤ q) (hη : 0 < η)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hmass : (∑ z ∈ Z, ‖c z / (z : ℂ)‖) ≤ 1)
    (hendpoint : (D : ℝ) / Y ≤ η) (hgap : q ^ 6 ≤ η ^ 5)
    (hB : ∀ θ, ‖weightedRoughFourier Z c h θ‖ ≤ U * q)
    (hfourth : (∫ θ, ‖weightedRoughFourier Z c h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * q ^ 4)
    (hG : ∀ θ, (∑ v ∈ range Y,
      ‖backwardWindowPolynomial g ((2 * h + 1) * D) (v + 1) θ‖) ≤
      K * Y * ((2 * (h : ℝ) + 1) * D) * q) :
    ‖weightedRoughShiftAverage f g Z c h Y‖ ≤
      (2 + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K) * η := by
  have he : 2 * (D : ℝ) / Y * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) ≤ 2 * η := by
    calc
      _ = 2 * ((D : ℝ) / Y) * (∑ z ∈ Z, ‖c z / (z : ℂ)‖) := by ring
      _ ≤ 2 * η * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hendpoint (by norm_num)) hmass
        (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := mul_one _
  have hraw := weighted_rough_shift_average_bound_right f g hf hg Z c D h Y hD hY hZ
    η (U * q) (V / D * q ^ 4) (K * Y * ((2 * (h : ℝ) + 1) * D) * q)
    hη (by positivity) (by positivity) hB hfourth hG
  have hlow := rough_low_term_bound D h Y hD hY η hη.le
  have hhigh : (((U * q) * D * (K * Y * ((2 * (h : ℝ) + 1) * D) * q) / η ^ 4) *
      (V / D * q ^ 4)) / ((Y : ℝ) * D) =
      ((2 * (h : ℝ) + 1) * U * V * K) * (q ^ 6 / η ^ 4) := by
    convert weighted_shift_high_identity D h Y hD hY q η U V K hη using 1
    ring
  have hfrac : q ^ 6 / η ^ 4 ≤ η := by
    apply (div_le_iff₀ (pow_pos hη 4)).mpr
    convert hgap using 1
    ring
  have ht := mul_le_mul_of_nonneg_left hfrac
    (show 0 ≤ (2 * (h : ℝ) + 1) * U * V * K by positivity)
  apply hraw.trans
  rw [add_div, hhigh]
  nlinarith only [he, hlow, ht]

end TwoPointCorrelations
end MBoundsWeightedShiftRight

section MBoundsQualitativeRightShifts
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma progressionSequence_mod_one (g : ℕ → ℂ) :
    progressionSequence g 1 (0 : ZMod 1) = g := by
  funext n
  simp only [progressionSequence, Subsingleton.elim (n : ZMod 1) 0, ite_true]

lemma long_window_exp_bound (B C₀ : ℝ) (D h : ℕ) (hB : 1 ≤ B)
    (hD : (D : ℝ) ≤ Real.exp (C₀ * B)) :
    (((2 * h + 1) * D : ℕ) : ℝ) ≤
      Real.exp ((C₀ + (2 * (h : ℝ) + 1)) * B) := by
  have ht : 0 < 2 * (h : ℝ) + 1 := by positivity
  have hexp : 2 * (h : ℝ) + 1 ≤ Real.exp ((2 * (h : ℝ) + 1) * B) := by
    have he := Real.add_one_le_exp ((2 * (h : ℝ) + 1) * B)
    nlinarith only [he, ht, hB]
  calc
    _ = (2 * (h : ℝ) + 1) * D := by push_cast; rfl
    _ ≤ Real.exp ((2 * (h : ℝ) + 1) * B) * Real.exp (C₀ * B) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem qualitative_rough_shifts_right (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (P : Finset ℕ) (D : ℕ),
      (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ b g : ℕ → ℂ,
      OneBounded b → Multiplicative g → OneBounded g →
      (∀ p, Nat.Prime p → p ∉ P → g p = f p) →
      ∀ (l : ℕ) [NeZero l] (a : ZMod l) (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖weightedRoughShiftAverage (progressionSequence b l a) g Z c h Y‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) := by
  obtain ⟨U, V, hU, hV, hfourier⟩ := hM.qualitative_rough_fourier
  obtain ⟨K, hK, hwindows⟩ := hMRT.qualitative_window_scale hfnp hf
    (C₀ + (2 * (h : ℝ) + 1)) (by
      have ht : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith only [hC₀, ht])
  let C := 2 + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hfourier, hwindows, eventually_qualitative_frequency_gap,
    eventually_qualitative_interval_lower, eventually_ge_atTop (Real.exp 1)] with
    B hfour hwin hgap hlower hB
  intro P D hDlower hDupper
  have hDten : 10 ≤ D := hlower D hDlower
  have hDpos : 0 < D := by omega
  have hB₁ : 1 ≤ B := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB
  have hBpos : 0 < B := zero_lt_one.trans_le hB₁
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB₁
  have hη : 0 < B ^ (-10001 / 10000 : ℝ) := Real.rpow_pos_of_pos hBpos _
  let Q := (2 * h + 1) * D
  have hDQ : D ≤ Q := Nat.le_mul_of_pos_left D (by omega)
  have hQten : 10 ≤ Q := hDten.trans hDQ
  have hQlower : (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ Q :=
    hDlower.trans (by exact_mod_cast hDQ)
  have hQupper : (Q : ℝ) ≤ Real.exp ((C₀ + (2 * (h : ℝ) + 1)) * B) :=
    long_window_exp_bound B C₀ D h hB₁ hDupper
  filter_upwards [hwin P Q hQten hQlower hQupper,
    eventually_fixed_interval_endpoint D _ hη] with Y hy hend
  intro b g hbounded hmult hg heq l _ a Z c hZ hc
  have hfourZ := hfour D h hDlower hh Z c hZ hc
  have hZinterval : ∀ z ∈ Z, D ≤ z ∧ z < D + D :=
    fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩
  have hZend : ∀ z ∈ Z, z ≤ 2 * D := by
    intro z hz
    have ht := (hZ z hz).2.1
    omega
  apply weighted_rough_shift_parameter_bound_right (progressionSequence b l a) g
    (hbounded.progressionSequence l a) hg Z c D h Y hDpos hend.1 hZend
    (Real.log B / B ^ (9999 / 10000 : ℝ)) (B ^ (-10001 / 10000 : ℝ)) U V K
    (by positivity) hη hU.le hV.le hK.le
    (rough_coefficient_mass_le_one Z c D hDpos hZinterval hc)
    hend.2 hgap hfourZ.1 hfourZ.2
  intro θ
  have hG := hy g hmult hg heq 1 (0 : ZMod 1) (-θ)
  simp only [progressionSequence_mod_one] at hG
  simp_rw [backwardWindowPolynomial_eq_forward_neg]
  convert hG using 1
  dsimp [Q]
  push_cast
  ring

end TwoPointCorrelations
end MBoundsQualitativeRightShifts

section MBoundsQualitativeRightBins
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem qualitative_rough_shifts_real_bins_right (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (P : Finset ℕ) (M τ : ℝ), 1 < τ → τ < 2 →
      Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ M →
      M ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ b g : ℕ → ℂ,
      OneBounded b → Multiplicative g → OneBounded g →
      (∀ p, Nat.Prime p → p ∉ P → g p = f p) →
      ∀ (l : ℕ) [NeZero l] (a : ZMod l) (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖weightedRoughShiftAverage (progressionSequence b l a) g Z c h Y‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) := by
  obtain ⟨C, hC, hrough⟩ := qualitative_rough_shifts_right hM hMRT hfnp hf h hh
    (C₀ + 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop 1] with B hb hB
  intro P M τ hτ₁ hτ₂ hMlower hMupper
  have hτpos : 0 < τ := zero_lt_one.trans hτ₁
  have hMpos : 0 < M := (div_pos (Real.exp_pos _) hτpos).trans_le hMlower
  have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  have hDlower : (1 / 2 : ℝ) * Real.exp (B ^ (9999 / 10000 : ℝ)) ≤ Nat.ceil M := by
    have ht := (div_le_iff₀ hτpos).mp hMlower
    nlinarith only [ht, hτ₂, hMpos, hMc]
  have hDupper := ceil_exp_scale_bound B C₀ M hB hC₀ hMpos.le hMupper
  filter_upwards [hb P (Nat.ceil M) hDlower hDupper] with Y hy
  intro b g hbounded hmult hg heq l _ a Z c hZ hc
  apply hy b g hbounded hmult hg heq l a Z c _ hc
  intro z hz
  have hzw := rough_bin_ceil_window M τ hMpos hτ₂ z ⟨(hZ z hz).1, (hZ z hz).2.1⟩
  exact ⟨hzw.1, hzw.2, (hZ z hz).2.2⟩

end TwoPointCorrelations
end MBoundsQualitativeRightBins

section MBoundsQualitativeDivisorTransferRight
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

def RoughBinData.AdmissibleRight (d : RoughBinData) (f : ℕ → ℂ) (P : Finset ℕ)
    (M τ P₀ : ℝ) : Prop :=
  OneBounded d.left ∧ Multiplicative d.right ∧ OneBounded d.right ∧
  (∀ p, Nat.Prime p → p ∉ P → d.right p = f p) ∧
  (∀ z ∈ d.support, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧ HasNoPrimeFactorBelow P₀ z) ∧
  (∀ z ∈ d.support, ‖d.coefficient z‖ ≤ 1)

theorem qualitative_divisor_transfer_right (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (U : Finset ℕ) (a : ℕ → ℂ) (H τ : ℝ) (P : ℕ → Finset ℕ)
        (l : ℕ) [NeZero l] (residue : ℕ → ZMod l),
      1 < τ → τ < 2 → (∀ u ∈ U, 0 < u) →
      (∀ u ∈ U, Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ H / (u : ℝ)) →
      (∀ u ∈ U, H / (u : ℝ) ≤ Real.exp (C₀ * B)) →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → RoughBinData,
      (∀ u ∈ U, (d u).AdmissibleRight f (P u) (H / (u : ℝ)) τ
        (Real.exp (B ^ (9999 / 10000 : ℝ)))) →
      ‖(∑ u ∈ U, a u * positivePrefix
        (weightedRoughShiftProfile (progressionSequence (d u).left l (residue u))
          (d u).right (d u).support (d u).coefficient h) (X / u)) / (X : ℂ)‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) * (∑ u ∈ U, ‖a u‖ / (u : ℝ)) := by
  obtain ⟨C, hC, hrough⟩ := qualitative_rough_shifts_real_bins_right hM hMRT hfnp hf h hh C₀ hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop 1] with B hb hB
  intro U a H τ P l _ residue hτ₁ hτ₂ hU hMlower hMupper
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let F : ℕ → RoughBinData → ℕ → ℂ := fun u d =>
    weightedRoughShiftProfile (progressionSequence d.left l (residue u))
      d.right d.support d.coefficient h
  let Valid : ℕ → RoughBinData → Prop := fun u d =>
    d.AdmissibleRight f (P u) (H / (u : ℝ)) τ (Real.exp (B ^ (9999 / 10000 : ℝ)))
  have hF : ∀ u ∈ U, ∀ᶠ Y : ℕ in atTop,
      ∀ d : RoughBinData, Valid u d → ‖positivePrefix (F u d) Y / (Y : ℂ)‖ ≤
        C * B ^ (-10001 / 10000 : ℝ) := by
    intro u hu
    filter_upwards [hb (P u) (H / (u : ℝ)) τ hτ₁ hτ₂ (hMlower u hu) (hMupper u hu)]
      with Y hy
    intro d hd
    exact hy d.left d.right hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      l (residue u) d.support d.coefficient hd.2.2.2.2.1 hd.2.2.2.2.2
  exact finite_rescaled_prefix_bound U a F Valid
    (C * B ^ (-10001 / 10000 : ℝ)) (by positivity) hU hF

end TwoPointCorrelations
end MBoundsQualitativeDivisorTransferRight

section MBoundsRoughCutoffAverage
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical FourierTransform

noncomputable def roughPairCoefficient (c : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (Y : ℕ) (i : ℕ × ℕ) : ℂ :=
  if ((i.1 + 1 : ℕ) : ZMod l) = a then (c i.2 / (i.2 : ℂ)) / (Y : ℂ) else 0

lemma weightedRoughShiftAverage_eq_pairSum (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (Z : Finset ℕ) (c : ℕ → ℂ) (h Y : ℕ) :
    weightedRoughShiftAverage (progressionSequence f l a) g Z c h Y =
      ∑ i ∈ (range Y).product Z,
        roughPairCoefficient c l a Y i * f (i.1 + 1) * g (i.1 + 1 + h * i.2) := by
  unfold weightedRoughShiftAverage positivePrefix weightedRoughShiftProfile
  rw [sum_div]
  calc
    _ = ∑ n ∈ range Y, ∑ z ∈ Z,
        roughPairCoefficient c l a Y (n, z) * f (n + 1) * g (n + 1 + h * z) := by
      apply sum_congr rfl
      intro n _
      rw [sum_div]
      apply sum_congr rfl
      intro z _
      unfold roughPairCoefficient progressionSequence
      by_cases hn : ((n + 1 : ℕ) : ZMod l) = a
      · simp only [hn, ite_true]
        ring
      · simp only [hn, ite_false, zero_mul, mul_zero, zero_div]
    _ = _ := (Finset.sum_product (range Y) Z
      (fun i => roughPairCoefficient c l a Y i * f (i.1 + 1) * g (i.1 + 1 + h * i.2))).symm

noncomputable def cutoffRoughAverage (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (P Q : Finset ℕ) (μ σ ν τ : ℝ) (w₁ w₂ : ℝ → ℂ)
    (Z : Finset ℕ) (c : ℕ → ℂ) (h Y : ℕ) : ℂ :=
  weightedRoughShiftAverage
    (progressionSequence (fun n => f n * primeCountCutoff P μ σ w₁ n) l a)
    (fun n => g n * primeCountCutoff Q ν τ w₂ n) Z c h Y

lemma cutoffRoughAverage_fourier (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (P Q : Finset ℕ) (μ σ ν τ : ℝ) (φ₁ φ₂ : ℝ → ℂ)
    (hc₁ : Continuous φ₁) (hc₂ : Continuous φ₂)
    (hi₁ : Integrable φ₁) (hi₂ : Integrable φ₂)
    (hF₁ : Integrable (𝓕 φ₁)) (hF₂ : Integrable (𝓕 φ₂))
    (Z : Finset ℕ) (c : ℕ → ℂ) (h Y : ℕ) :
    cutoffRoughAverage f g l a P Q μ σ ν τ (𝓕 φ₁) (𝓕 φ₂) Z c h Y =
      weightedRoughShiftAverage
        (progressionSequence (fun n => f n * φ₁ (((finitePrimeDivisorCount P n : ℝ) - μ) / σ)) l a)
        (fun n => g n * φ₂ (((finitePrimeDivisorCount Q n : ℝ) - ν) / τ)) Z c h Y := by
  simp only [cutoffRoughAverage, primeCountCutoff_fourier P μ σ φ₁ hc₁ hi₁ hF₁,
    primeCountCutoff_fourier Q ν τ φ₂ hc₂ hi₂ hF₂]

theorem norm_cutoffRoughAverage_le (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (P Q : Finset ℕ) (μ σ ν τ : ℝ) (w₁ w₂ : ℝ → ℂ)
    (hw₁ : Integrable w₁) (hw₂ : Integrable w₂)
    (Z : Finset ℕ) (c : ℕ → ℂ) (h Y : ℕ) (E : ℝ)
    (hbound : ∀ t s, ‖weightedRoughShiftAverage
      (progressionSequence (twistByPrimePhase f P (t / σ)) l a)
      (twistByPrimePhase g Q (s / τ)) Z c h Y‖ ≤ E) :
    ‖cutoffRoughAverage f g l a P Q μ σ ν τ w₁ w₂ Z c h Y‖ ≤
      E * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
  have heq : cutoffRoughAverage f g l a P Q μ σ ν τ w₁ w₂ Z c h Y =
      ∑ i ∈ (range Y).product Z,
        (roughPairCoefficient c l a Y i * f (i.1 + 1) * g (i.1 + 1 + h * i.2)) *
          primeCountCutoff P μ σ w₁ (i.1 + 1) *
          primeCountCutoff Q ν τ w₂ (i.1 + 1 + h * i.2) := by
    rw [cutoffRoughAverage, weightedRoughShiftAverage_eq_pairSum]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq]
  apply norm_primeCountCutoff_pair_sum_le ((range Y).product Z)
    (roughPairCoefficient c l a Y) (fun i => i.1 + 1) (fun i => i.1 + 1 + h * i.2)
    f g P Q μ σ ν τ w₁ w₂ hw₁ hw₂ E
  intro t s
  simpa only [weightedRoughShiftAverage_eq_pairSum] using hbound t s

theorem qualitative_cutoff_rough_shifts (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f) (hfm : Multiplicative f)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
      ∀ (M τ : ℝ), 1 < τ → τ < 2 →
      Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ M → M ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ g : ℕ → ℂ, OneBounded g →
      ∀ (l : ℕ) [NeZero l] (a : ZMod l) (Q : Finset ℕ) (μ σ ν ρ : ℝ)
        (w₁ w₂ : ℝ → ℂ), Integrable w₁ → Integrable w₂ →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖cutoffRoughAverage f g l a P Q μ σ ν ρ w₁ w₂ Z c h Y‖ ≤
        (C * B ^ (-10001 / 10000 : ℝ)) * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
  obtain ⟨C, hC, hrough⟩ := qualitative_rough_shifts_real_bins hM hMRT hfnp hf h hh C₀ hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough] with B hb
  intro P hP M τ hτ₁ hτ₂ hMlower hMupper
  filter_upwards [hb P M τ hτ₁ hτ₂ hMlower hMupper] with Y hy
  intro g hg l _ a Q μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c hZ hc
  apply norm_cutoffRoughAverage_le f g l a P Q μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c h Y
  intro t s
  exact hy (twistByPrimePhase f P (t / σ)) (twistByPrimePhase g Q (s / ρ))
    (hfm.twistByPrimePhase P hP _) (hf.twistByPrimePhase P _)
    (hg.twistByPrimePhase Q _) (fun p hp hout => twistByPrimePhase_prime_outside f P hP _ hp hout)
    l a Z c hZ hc

theorem qualitative_cutoff_rough_shifts_right (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {g : ℕ → ℂ}
    (hgnp : UniformlyNonpretentious g) (hg : OneBounded g) (hgm : Multiplicative g)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, Nat.Prime p) →
      ∀ (M τ : ℝ), 1 < τ → τ < 2 →
      Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ M → M ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ f : ℕ → ℂ, OneBounded f →
      ∀ (l : ℕ) [NeZero l] (a : ZMod l) (P : Finset ℕ) (μ σ ν ρ : ℝ)
        (w₁ w₂ : ℝ → ℂ), Integrable w₁ → Integrable w₂ →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖cutoffRoughAverage f g l a P Q μ σ ν ρ w₁ w₂ Z c h Y‖ ≤
        (C * B ^ (-10001 / 10000 : ℝ)) * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
  obtain ⟨C, hC, hrough⟩ := qualitative_rough_shifts_real_bins_right hM hMRT hgnp hg h hh C₀ hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough] with B hb
  intro Q hQ M τ hτ₁ hτ₂ hMlower hMupper
  filter_upwards [hb Q M τ hτ₁ hτ₂ hMlower hMupper] with Y hy
  intro f hf l _ a P μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c hZ hc
  apply norm_cutoffRoughAverage_le f g l a P Q μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c h Y
  intro t s
  exact hy (twistByPrimePhase f P (t / σ)) (twistByPrimePhase g Q (s / ρ))
    (hf.twistByPrimePhase P _) (hgm.twistByPrimePhase Q hQ _)
    (hg.twistByPrimePhase Q _) (fun p hp hout => twistByPrimePhase_prime_outside g Q hQ _ hp hout)
    l a Z c hZ hc

end TwoPointCorrelations
end MBoundsRoughCutoffAverage

section MBoundsCutoffDivisorTransfer
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

theorem qualitative_cutoff_rough_shifts_either (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f g : ℕ → ℂ}
    (hf : OneBounded f) (hg : OneBounded g)
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hnp : UniformlyNonpretentious f ∨ UniformlyNonpretentious g)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ Q, Nat.Prime p) →
      ∀ (M τ : ℝ), 1 < τ → τ < 2 →
      Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ M → M ≤ Real.exp (C₀ * B) →
      ∀ᶠ Y : ℕ in atTop, ∀ (l : ℕ) [NeZero l] (a : ZMod l) (μ σ ν ρ : ℝ)
        (w₁ w₂ : ℝ → ℂ), Integrable w₁ → Integrable w₂ →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ),
      (∀ z ∈ Z, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        HasNoPrimeFactorBelow (Real.exp (B ^ (9999 / 10000 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ‖cutoffRoughAverage f g l a P Q μ σ ν ρ w₁ w₂ Z c h Y‖ ≤
        (C * B ^ (-10001 / 10000 : ℝ)) * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
  rcases hnp with hnp | hnp
  · obtain ⟨C, hC, hb⟩ := qualitative_cutoff_rough_shifts hM hMRT hnp hf hfm h hh C₀ hC₀
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb] with B hb
    intro P Q hP _ M τ hτ₁ hτ₂ hMlower hMupper
    filter_upwards [hb P hP M τ hτ₁ hτ₂ hMlower hMupper] with Y hy
    intro l _ a μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c hZ hc
    exact hy g hg l a Q μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c hZ hc
  · obtain ⟨C, hC, hb⟩ := qualitative_cutoff_rough_shifts_right hM hMRT hnp hg hgm h hh C₀ hC₀
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb] with B hb
    intro P Q _ hQ M τ hτ₁ hτ₂ hMlower hMupper
    filter_upwards [hb Q hQ M τ hτ₁ hτ₂ hMlower hMupper] with Y hy
    intro l _ a μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c hZ hc
    exact hy f hf l a P μ σ ν ρ w₁ w₂ hw₁ hw₂ Z c hZ hc

structure RoughCoefficients where
  support : Finset ℕ
  coefficient : ℕ → ℂ

def RoughCoefficients.InBin (d : RoughCoefficients) (M τ P₀ : ℝ) : Prop :=
  (∀ z ∈ d.support, M < (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧ HasNoPrimeFactorBelow P₀ z) ∧
  (∀ z ∈ d.support, ‖d.coefficient z‖ ≤ 1)

noncomputable def cutoffRoughProfile (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (P Q : Finset ℕ) (μ σ ν ρ : ℝ) (w₁ w₂ : ℝ → ℂ)
    (d : RoughCoefficients) (h : ℕ) : ℕ → ℂ :=
  weightedRoughShiftProfile
    (progressionSequence (fun n => f n * primeCountCutoff P μ σ w₁ n) l a)
    (fun n => g n * primeCountCutoff Q ν ρ w₂ n) d.support d.coefficient h

theorem qualitative_cutoff_divisor_transfer (hM : PrimeReciprocalInput)
    (hMRT : MRTShortExponentialInput) {f g : ℕ → ℂ}
    (hf : OneBounded f) (hg : OneBounded g)
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hnp : UniformlyNonpretentious f ∨ UniformlyNonpretentious g)
    (h : ℕ) (hh : 0 < h) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ (U : Finset ℕ) (a : ℕ → ℂ) (H τ : ℝ) (P Q : ℕ → Finset ℕ),
      (∀ u ∈ U, ∀ p ∈ P u, Nat.Prime p) →
      (∀ u ∈ U, ∀ p ∈ Q u, Nat.Prime p) →
      1 < τ → τ < 2 → (∀ u ∈ U, 0 < u) →
      (∀ u ∈ U, Real.exp (B ^ (9999 / 10000 : ℝ)) / τ ≤ H / (u : ℝ)) →
      (∀ u ∈ U, H / (u : ℝ) ≤ Real.exp (C₀ * B)) →
      ∀ (l : ℕ) [NeZero l] (residue : ℕ → ZMod l) (μ σ ν ρ : ℕ → ℝ)
        (w₁ w₂ : ℝ → ℂ), Integrable w₁ → Integrable w₂ →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → RoughCoefficients,
      (∀ u ∈ U, (d u).InBin (H / (u : ℝ)) τ
        (Real.exp (B ^ (9999 / 10000 : ℝ)))) →
      ‖(∑ u ∈ U, a u * positivePrefix
        (cutoffRoughProfile f g l (residue u) (P u) (Q u) (μ u) (σ u) (ν u) (ρ u)
          w₁ w₂ (d u) h) (X / u)) / (X : ℂ)‖ ≤
        ((C * B ^ (-10001 / 10000 : ℝ)) * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖)) *
          (∑ u ∈ U, ‖a u‖ / (u : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := qualitative_cutoff_rough_shifts_either hM hMRT hf hg hfm hgm hnp h hh C₀ hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 0] with B hb hB
  intro U a H τ P Q hP hQ hτ₁ hτ₂ hU hMlower hMupper l _ residue μ σ ν ρ w₁ w₂ hw₁ hw₂
  let F : ℕ → RoughCoefficients → ℕ → ℂ := fun u d =>
    cutoffRoughProfile f g l (residue u) (P u) (Q u) (μ u) (σ u) (ν u) (ρ u) w₁ w₂ d h
  let Valid : ℕ → RoughCoefficients → Prop := fun u d =>
    d.InBin (H / (u : ℝ)) τ (Real.exp (B ^ (9999 / 10000 : ℝ)))
  have hF : ∀ u ∈ U, ∀ᶠ Y : ℕ in atTop, ∀ d : RoughCoefficients,
      Valid u d → ‖positivePrefix (F u d) Y / (Y : ℂ)‖ ≤
        (C * B ^ (-10001 / 10000 : ℝ)) * (∫ t, ‖w₁ t‖) * (∫ s, ‖w₂ s‖) := by
    intro u hu
    filter_upwards [hb (P u) (Q u) (hP u hu) (hQ u hu) (H / (u : ℝ)) τ
      hτ₁ hτ₂ (hMlower u hu) (hMupper u hu)] with Y hy
    intro d hd
    exact hy l (residue u) (μ u) (σ u) (ν u) (ρ u) w₁ w₂ hw₁ hw₂
      d.support d.coefficient hd.1 hd.2
  exact finite_rescaled_prefix_bound U a F Valid _
    (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hB _))
      (integral_nonneg (fun _ => norm_nonneg _))) (integral_nonneg (fun _ => norm_nonneg _))) hU hF

end TwoPointCorrelations
end MBoundsCutoffDivisorTransfer

section MBoundsNonrawRoughData
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def nonrawRoughSupport (T : Finset ℕ) (H τ : ℝ) (u : ℕ) : Finset ℕ :=
  (retainedPrimeDivisors T).filter (fun w =>
    1 < w ∧ H < ((u * w : ℕ) : ℝ) ∧ ((u * w : ℕ) : ℝ) ≤ τ * H ∧ u.Coprime w)

noncomputable def nonrawRoughData (T : Finset ℕ) (H τ : ℝ)
    (a : ℕ → ℂ) (θ : ℂ) (u : ℕ) : RoughCoefficients where
  support := nonrawRoughSupport T H τ u
  coefficient w := a (u * w) * (-θ) ^ w.primeFactors.card

noncomputable def activeNonrawDivisors (S T : Finset ℕ) (H τ : ℝ) : Finset ℕ :=
  (retainedPrimeDivisors S).filter (fun u => (nonrawRoughSupport T H τ u).Nonempty)

lemma nonraw_support_primeFactors {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p)
    {H τ : ℝ} {u w : ℕ} (hw : w ∈ nonrawRoughSupport T H τ u) :
    w.primeFactors ⊆ T :=
  retainedPrimeDivisor_factors T hT (mem_filter.mp hw).1

lemma nonraw_support_rough {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p)
    {H τ P₀ : ℝ} (hlarge : ∀ p ∈ T, P₀ ≤ (p : ℝ)) {u w : ℕ}
    (hw : w ∈ nonrawRoughSupport T H τ u) : HasNoPrimeFactorBelow P₀ w := by
  intro p hp hp₀ hdiv
  have hwpos : 0 < w := lt_trans Nat.zero_lt_one (mem_filter.mp hw).2.1
  have hpw : p ∈ w.primeFactors := hp.mem_primeFactors hdiv hwpos.ne'
  have hplarge := hlarge p (nonraw_support_primeFactors hT hw hpw)
  exact (not_lt_of_ge hplarge) hp₀

lemma nonraw_support_bin {T : Finset ℕ} {H τ : ℝ} {u w : ℕ} (hu : 0 < u)
    (hw : w ∈ nonrawRoughSupport T H τ u) :
    H / (u : ℝ) < (w : ℝ) ∧ (w : ℝ) ≤ τ * (H / (u : ℝ)) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hlo : H < (u : ℝ) * w := by simpa only [Nat.cast_mul] using (mem_filter.mp hw).2.2.1
  have hhi : (u : ℝ) * w ≤ τ * H := by simpa only [Nat.cast_mul] using (mem_filter.mp hw).2.2.2.1
  constructor
  · apply (div_lt_iff₀ hu').mpr
    nlinarith only [hlo]
  · calc
      _ ≤ (τ * H) / (u : ℝ) := (le_div_iff₀ hu').mpr (by nlinarith only [hhi])
      _ = _ := by ring

lemma nonrawRoughData_inBin {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p)
    (H τ P₀ : ℝ) (hlarge : ∀ p ∈ T, P₀ ≤ (p : ℝ))
    (a : ℕ → ℂ) (ha : OneBounded a) (θ : ℂ) (hθ : ‖θ‖ ≤ 1)
    (u : ℕ) (hu : 0 < u) :
    (nonrawRoughData T H τ a θ u).InBin (H / (u : ℝ)) τ P₀ := by
  constructor
  · intro w hw
    exact ⟨(nonraw_support_bin hu hw).1, (nonraw_support_bin hu hw).2,
      nonraw_support_rough hT hlarge hw⟩
  · intro w hw
    have hwpos : 0 < w := lt_trans Nat.zero_lt_one (mem_filter.mp hw).2.1
    change ‖a (u * w) * (-θ) ^ w.primeFactors.card‖ ≤ 1
    rw [norm_mul, norm_pow, norm_neg]
    exact (mul_le_mul (ha _ (Nat.mul_pos hu hwpos))
      (pow_le_one₀ (norm_nonneg θ) hθ) (by positivity) zero_le_one).trans_eq (one_mul 1)

lemma activeNonrawDivisor_pos {S T : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {H τ : ℝ} {u : ℕ} (hu : u ∈ activeNonrawDivisors S T H τ) : 0 < u :=
  retainedPrimeDivisor_pos S hS (mem_filter.mp hu).1

lemma activeNonrawDivisor_lower {S T : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    {H τ P₀ : ℝ} (hτ : 0 < τ) (hlarge : ∀ p ∈ T, P₀ ≤ (p : ℝ))
    {u : ℕ} (hu : u ∈ activeNonrawDivisors S T H τ) :
    P₀ / τ ≤ H / (u : ℝ) := by
  obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
  have hw₁ : 1 < w := (mem_filter.mp hw).2.1
  obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd hw₁.ne'
  have hwpos : 0 < w := lt_trans Nat.zero_lt_one hw₁
  have hpT := nonraw_support_primeFactors hT hw (hp.mem_primeFactors hpw hwpos.ne')
  have hpw' : (p : ℝ) ≤ w := by exact_mod_cast Nat.le_of_dvd hwpos hpw
  have hPw : P₀ ≤ (w : ℝ) := (hlarge p hpT).trans hpw'
  have hub : (0 : ℝ) < u := by exact_mod_cast activeNonrawDivisor_pos hS hu
  have hhi : (u : ℝ) * w ≤ τ * H := by simpa only [Nat.cast_mul] using (mem_filter.mp hw).2.2.2.1
  apply (div_le_div_iff₀ hτ hub).mpr
  have hmul := mul_le_mul_of_nonneg_left hPw hub.le
  nlinarith only [hhi, hmul]

lemma nonraw_support_same_core {C T : Finset ℕ}
    (hC : ∀ p ∈ C, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (hdisj : Disjoint C T) {H τ : ℝ} {u w : ℕ}
    (hw : w ∈ nonrawRoughSupport T H τ u) :
    ∀ p ∈ C, p ∣ u * w ↔ p ∣ u := by
  intro p hp
  have hnot : ¬p ∣ w := by
    intro hpw
    have hwpos : 0 < w := lt_trans Nat.zero_lt_one (mem_filter.mp hw).2.1
    have hpT := nonraw_support_primeFactors hT hw ((hC p hp).mem_primeFactors hpw hwpos.ne')
    exact disjoint_left.mp hdisj hp hpT
  simp only [(hC p hp).dvd_mul, hnot, or_false]

lemma nonraw_cutoff_dilation {C T : Finset ℕ}
    (hC : ∀ p ∈ C, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (hdisj : Disjoint C T) {H τ : ℝ} {u w : ℕ}
    (hw : w ∈ nonrawRoughSupport T H τ u) (μ σ : ℝ) (F : ℝ → ℂ) (n : ℕ) :
    primeCountCutoff (C.filter (fun p => ¬p ∣ u * w)) μ σ F (u * n) =
      primeCountCutoff (C.filter (fun p => ¬p ∣ u)) μ σ F n :=
  primeCountCutoff_same_core_factors C hC (u * w) u n
    (nonraw_support_same_core hC hT hdisj hw) μ σ F

end TwoPointCorrelations
end MBoundsNonrawRoughData

section MBoundsPrimeSubsetSplitting
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma primeSubset_products_coprime (U W : Finset ℕ)
    (hU : ∀ p ∈ U, Nat.Prime p) (hW : ∀ p ∈ W, Nat.Prime p) :
    Nat.Coprime (∏ p ∈ U, p) (∏ p ∈ W, p) ↔ Disjoint U W := by
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h
    apply disjoint_left.mpr
    intro p hpU hpW
    have hpp := Nat.coprime_prod_right_iff.mp (h p hpU) p hpW
    exact (Nat.coprime_primes (hU p hpU) (hW p hpW)).mp hpp rfl
  · intro hd p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hU p hp) (hW q hq)).mpr
    intro heq
    subst q
    exact disjoint_left.mp hd hp hq

lemma retainedPrimeDivisors_avoiding (U T : Finset ℕ)
    (hU : ∀ p ∈ U, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p) :
    (retainedPrimeDivisors T).filter (fun w => Nat.Coprime (∏ p ∈ U, p) w) =
      retainedPrimeDivisors (T \ U) := by
  ext w
  constructor
  · intro hw
    obtain ⟨W, hWT, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
    have hsub : W ⊆ T := mem_powerset.mp hWT
    have hd := (primeSubset_products_coprime U W hU (fun p hp => hT p (hsub hp))).mp
      (mem_filter.mp hw).2
    apply mem_image.mpr
    refine ⟨W, mem_powerset.mpr ?_, rfl⟩
    intro p hp
    exact mem_sdiff.mpr ⟨hsub hp, fun hpU => disjoint_left.mp hd hpU hp⟩
  · intro hw
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hw
    have hsub : W ⊆ T \ U := mem_powerset.mp hW
    have hWT : W ⊆ T := fun p hp => (mem_sdiff.mp (hsub hp)).1
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨W, mem_powerset.mpr hWT, rfl⟩, ?_⟩
    apply (primeSubset_products_coprime U W hU (fun p hp => hT p (hWT hp))).mpr
    apply disjoint_left.mpr
    intro p hpU hpW
    exact (mem_sdiff.mp (hsub hpW)).2 hpU

lemma nonrawRoughSupport_of_primeSubset (U T : Finset ℕ)
    (hU : ∀ p ∈ U, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (H τ : ℝ) :
    nonrawRoughSupport T H τ (∏ p ∈ U, p) =
      (retainedPrimeDivisors (T \ U)).filter (fun w =>
        1 < w ∧ H < (((∏ p ∈ U, p) * w : ℕ) : ℝ) ∧
          (((∏ p ∈ U, p) * w : ℕ) : ℝ) ≤ τ * H) := by
  rw [← retainedPrimeDivisors_avoiding U T hU hT]
  ext w
  simp only [nonrawRoughSupport, mem_filter]
  tauto

lemma primeSubset_core_retained (C D W : Finset ℕ)
    (hCW : Disjoint C W) : (D \ W) ∩ C = D ∩ C := by
  ext p
  simp only [mem_inter, mem_sdiff]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, fun hpW => disjoint_left.mp hCW h.2 hpW⟩, h.2⟩

theorem nonraw_subset_sum (U T : Finset ℕ)
    (hU : ∀ p ∈ U, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p)
    (H τ : ℝ) (θ : ℂ) (F : ℕ → ℂ) :
    (∑ W ∈ (T \ U).powerset,
      if 1 < (∏ p ∈ W, p) ∧ H < (((∏ p ∈ U, p) * (∏ p ∈ W, p) : ℕ) : ℝ) ∧
          (((∏ p ∈ U, p) * (∏ p ∈ W, p) : ℕ) : ℝ) ≤ τ * H
      then ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) * F (∏ p ∈ W, p)
      else 0) =
      ∑ w ∈ nonrawRoughSupport T H τ (∏ p ∈ U, p),
        ((-θ) ^ w.primeFactors.card / (w : ℂ)) * F w := by
  symm
  rw [nonrawRoughSupport_of_primeSubset U T hU hT, sum_filter,
    retainedPrimeDivisors, sum_image (primeSubset_product_injective (T \ U)
      (fun p hp => hT p (mem_sdiff.mp hp).1))]
  apply sum_congr rfl
  intro W hW
  rw [Nat.primeFactors_prod (fun p hp => hT p
    (mem_sdiff.mp (mem_powerset.mp hW hp)).1)]

end TwoPointCorrelations
end MBoundsPrimeSubsetSplitting

section MBoundsNonrawReindex
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma primeSubset_product_one_lt_iff (W : Finset ℕ)
    (hW : ∀ p ∈ W, Nat.Prime p) :
    1 < (∏ p ∈ W, p) ↔ W.Nonempty := by
  constructor
  · intro h
    by_contra he
    have hzero : W = ∅ := not_nonempty_iff_eq_empty.mp he
    simp only [hzero, prod_empty, lt_self_iff_false] at h
  · exact primeSubset_product_one_lt W hW

theorem nonraw_prime_reindex (S T : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ S)
    (H τ : ℝ) (θ : ℂ) (G : ℕ → ℕ → ℂ) :
    (∑ D ∈ S.powerset, ∑ W ∈ (D ∩ T).powerset,
      if W.Nonempty ∧ H < ((∏ p ∈ D, p : ℕ) : ℝ) ∧
          ((∏ p ∈ D, p : ℕ) : ℝ) ≤ τ * H
      then ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
        G (∏ p ∈ D \ W, p) (∏ p ∈ D, p)
      else 0) =
      ∑ u ∈ retainedPrimeDivisors S, ∑ w ∈ nonrawRoughSupport T H τ u,
        ((-θ) ^ w.primeFactors.card / (w : ℂ)) * G u (u * w) := by
  let F : Finset ℕ → Finset ℕ → ℂ := fun U W =>
    if 1 < (∏ p ∈ W, p) ∧
        H < (((∏ p ∈ U, p) * (∏ p ∈ W, p) : ℕ) : ℝ) ∧
        (((∏ p ∈ U, p) * (∏ p ∈ W, p) : ℕ) : ℝ) ≤ τ * H
    then ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
      G (∏ p ∈ U, p) ((∏ p ∈ U, p) * (∏ p ∈ W, p))
    else 0
  calc
    _ = ∑ D ∈ S.powerset, ∑ W ∈ (D ∩ T).powerset, F (D \ W) W := by
      apply sum_congr rfl
      intro D hD
      apply sum_congr rfl
      intro W hW
      have hWD : W ⊆ D := (mem_powerset.mp hW).trans inter_subset_left
      have hprime : ∀ p ∈ W, Nat.Prime p := fun p hp => hS p (mem_powerset.mp hD (hWD hp))
      dsimp only [F]
      simp only [primeSubset_factorization D W hWD,
        primeSubset_product_one_lt_iff W hprime]
    _ = ∑ U ∈ S.powerset, ∑ W ∈ (T \ U).powerset, F U W :=
      centerBand_reindex_retained S T hT F
    _ = ∑ U ∈ S.powerset, ∑ w ∈ nonrawRoughSupport T H τ (∏ p ∈ U, p),
        ((-θ) ^ w.primeFactors.card / (w : ℂ)) *
          G (∏ p ∈ U, p) ((∏ p ∈ U, p) * w) := by
      apply sum_congr rfl
      intro U hU
      exact nonraw_subset_sum U T (fun p hp => hS p (mem_powerset.mp hU hp))
        (fun p hp => hS p (hT hp)) H τ θ
        (fun w => G (∏ p ∈ U, p) ((∏ p ∈ U, p) * w))
    _ = _ := by
      symm
      rw [retainedPrimeDivisors, sum_image (primeSubset_product_injective S hS)]

noncomputable def centerDifference (S T C : Finset ℕ) (a : ℕ → ℂ)
    (A H τ : ℝ) (θ : ℂ) (x : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ D ∈ S.powerset,
    if H < ((∏ p ∈ D, p : ℕ) : ℝ) ∧ ((∏ p ∈ D, p : ℕ) : ℝ) ≤ τ * H
    then a (∏ p ∈ D, p) * (A : ℂ) ^ (D ∩ C).card * F (∏ p ∈ D, p) *
      (natDivisibilityIndicator (∏ p ∈ D \ T, p) x *
          (∏ p ∈ D ∩ T, (natDivisibilityIndicator p x - θ / (p : ℂ))) -
        natDivisibilityIndicator (∏ p ∈ D, p) x)
    else 0

theorem centerDifference_eq_nonraw_sum (S T C : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ S) (hCT : Disjoint C T)
    (a : ℕ → ℂ) (A H τ : ℝ) (θ : ℂ) (x : ℕ) (F : ℕ → ℂ) :
    centerDifference S T C a A H τ θ x F =
      ∑ u ∈ retainedPrimeDivisors S, (A : ℂ) ^ (u.primeFactors ∩ C).card *
        ∑ w ∈ nonrawRoughSupport T H τ u,
          ((nonrawRoughData T H τ a θ u).coefficient w / (w : ℂ)) *
            F (u * w) * natDivisibilityIndicator u x := by
  let G : ℕ → ℕ → ℂ := fun u d =>
    (A : ℂ) ^ (u.primeFactors ∩ C).card * a d * F d * natDivisibilityIndicator u x
  calc
    _ = ∑ D ∈ S.powerset, ∑ W ∈ (D ∩ T).powerset,
        if W.Nonempty ∧ H < ((∏ p ∈ D, p : ℕ) : ℝ) ∧
            ((∏ p ∈ D, p : ℕ) : ℝ) ≤ τ * H
        then ((-θ) ^ W.card / ((∏ p ∈ W, p : ℕ) : ℂ)) *
          G (∏ p ∈ D \ W, p) (∏ p ∈ D, p)
        else 0 := by
      unfold centerDifference
      apply sum_congr rfl
      intro D hD
      have hprimeD : ∀ p ∈ D, Nat.Prime p := fun p hp => hS p (mem_powerset.mp hD hp)
      by_cases hb : H < ((∏ p ∈ D, p : ℕ) : ℝ) ∧ ((∏ p ∈ D, p : ℕ) : ℝ) ≤ τ * H
      · simp only [hb, ite_true, and_true]
        rw [partialCenterBand_nonraw_expansion D T hprimeD θ x, sum_filter, mul_sum]
        apply sum_congr rfl
        intro W hW
        have hWT : W ⊆ T := (mem_powerset.mp hW).trans inter_subset_right
        have hcore : ((∏ p ∈ D \ W, p : ℕ).primeFactors ∩ C).card = (D ∩ C).card := by
          rw [Nat.primeFactors_prod (fun p hp => hprimeD p (mem_sdiff.mp hp).1),
            primeSubset_core_retained C D W (hCT.mono_right hWT)]
        by_cases hne : W.Nonempty
        · simp only [hne, ite_true, G, hcore]
          ring
        · simp only [hne, ite_false, mul_zero]
      · simp only [hb, ite_false, and_false, sum_const_zero]
    _ = ∑ u ∈ retainedPrimeDivisors S, ∑ w ∈ nonrawRoughSupport T H τ u,
        ((-θ) ^ w.primeFactors.card / (w : ℂ)) * G u (u * w) :=
      nonraw_prime_reindex S T hS hT H τ θ G
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      dsimp only [G, nonrawRoughData]
      ring

end TwoPointCorrelations
end MBoundsNonrawReindex

section MBoundsNonrawPrefix
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrefix_finset_sum (U : Finset ℕ) (F : ℕ → ℕ → ℂ) (X : ℕ) :
    positivePrefix (fun n => ∑ u ∈ U, F u n) X =
      ∑ u ∈ U, positivePrefix (F u) X := by
  unfold positivePrefix
  exact sum_comm

lemma positivePrefix_const_mul (c : ℂ) (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix (fun n => c * F n) X = c * positivePrefix F X := by
  simp only [positivePrefix, mul_sum]

theorem centerDifference_prefix (S T C : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : T ⊆ S) (hCT : Disjoint C T)
    (a : ℕ → ℂ) (A H τ : ℝ) (θ : ℂ) (F : ℕ → ℕ → ℂ) (X : ℕ) :
    positivePrefix (fun x => centerDifference S T C a A H τ θ x (F x)) X =
      ∑ u ∈ retainedPrimeDivisors S, (A : ℂ) ^ (u.primeFactors ∩ C).card *
        ∑ w ∈ nonrawRoughSupport T H τ u,
          ((nonrawRoughData T H τ a θ u).coefficient w / (w : ℂ)) *
            positivePrefix (fun z => F (u * z) (u * w)) (X / u) := by
  have hpoint (x : ℕ) : centerDifference S T C a A H τ θ x (F x) =
      ∑ u ∈ retainedPrimeDivisors S, (A : ℂ) ^ (u.primeFactors ∩ C).card *
        ∑ w ∈ nonrawRoughSupport T H τ u,
          ((nonrawRoughData T H τ a θ u).coefficient w / (w : ℂ)) *
            (natDivisibilityIndicator u x * F x (u * w)) := by
    rw [centerDifference_eq_nonraw_sum S T C hS hT hCT a A H τ θ x (F x)]
    apply sum_congr rfl
    intro u _
    congr 1
    apply sum_congr rfl
    intro w _
    ring
  calc
    _ = positivePrefix (fun x =>
        ∑ u ∈ retainedPrimeDivisors S, (A : ℂ) ^ (u.primeFactors ∩ C).card *
          ∑ w ∈ nonrawRoughSupport T H τ u,
            ((nonrawRoughData T H τ a θ u).coefficient w / (w : ℂ)) *
              (natDivisibilityIndicator u x * F x (u * w))) X := by
      congr 1
      funext x
      exact hpoint x
    _ = ∑ u ∈ retainedPrimeDivisors S, (A : ℂ) ^ (u.primeFactors ∩ C).card *
        ∑ w ∈ nonrawRoughSupport T H τ u,
          ((nonrawRoughData T H τ a θ u).coefficient w / (w : ℂ)) *
            positivePrefix (fun x => natDivisibilityIndicator u x * F x (u * w)) X := by
      rw [positivePrefix_finset_sum]
      apply sum_congr rfl
      intro u _
      rw [positivePrefix_const_mul, positivePrefix_finset_sum]
      congr 1
      apply sum_congr rfl
      intro w _
      exact positivePrefix_const_mul _ _ _
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      congr 1
      apply sum_congr rfl
      intro w _
      rw [divisibility_positivePrefix _ u X (retainedPrimeDivisor_pos S hS hu)]

end TwoPointCorrelations
end MBoundsNonrawPrefix

section MWalksCanonicalPartialWindows
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma partial_bin_window (q t z : ℕ) (hq : 0 < q) (ht : 0 < t) (hz : 0 < z)
    (η : ℝ) (j : ℤ) (hbin : actualPaddingBin η (Real.log (t * z : ℕ)) j q) :
    Real.exp ((j : ℝ) * η) / (q * t : ℕ) ≤ (z : ℝ) ∧
      (z : ℝ) ≤ Real.exp η * (Real.exp ((j : ℝ) * η) / (q * t : ℕ)) := by
  have hd := Nat.mul_pos ht hz
  have hc := actualPaddingBin_cutoff (t * z) q hd hq η 1 (by norm_num) j hbin
  have hu : (0 : ℝ) < (q * t : ℕ) := by exact_mod_cast Nat.mul_pos hq ht
  have hv : (0 : ℝ) < (t * z * q : ℕ) := by exact_mod_cast Nat.mul_pos hd hq
  simp only [one_mul] at hc
  constructor
  · apply (div_le_iff₀ hu).mpr
    have hh := (div_le_iff₀ hv).mp hc.2
    push_cast at hh ⊢
    nlinarith
  · have hh := (le_div_iff₀ hv).mp hc.1
    have he : Real.exp η * Real.exp (-η) = 1 := by
      rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos η).le
    have heq : Real.exp η * (Real.exp (-η) * (t * z * q : ℕ)) = (t * z * q : ℕ) := by
      rw [← mul_assoc, he, one_mul]
    rw [heq] at hm
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hu).mpr
    push_cast at hm ⊢
    nlinarith

theorem ModFiveThetaInput.eventually_partial_extracted_windows (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      ∀ (I : Finset (Fin J)) (q : ℕ),
      q ∈ boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊ →
      ∀ (y : (j : {j // j ∉ I}) → P j) (T : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ T →
        Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤
          ((⌊T⌋₊ / (q * ∏ j, (y j).val) : ℕ) : ℝ) := by
  filter_upwards [hP.eventually_canonical_tuple_slices E W hW,
    eventually_ge_atTop (1000 : ℝ)] with L hs hL
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands E A W J
  have hp := centeredPrimeBands_prime E A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hend := primeSupplyScale_endpoint W L (by linarith) (by linarith)
  intro I q hq y T hT
  have hqp : 0 < q := retainedPrimeDivisor_pos _ (fun _ hp => paddingPrimeSupply_prime hp)
    (mem_filter.mp hq).1
  have htp : 0 < ∏ j, (y j).val := prod_pos fun j _ => (hp j _ (y j).property).pos
  have ht : ((∏ j, (y j).val : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
    apply retainedTuple_le_full_bound P I hp hs.1 _ _ y
    intro d hd
    exact (show (d : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by
      exact_mod_cast centeredPrimeTuple_upper E A W L J hA hW hend hd).trans
        (Nat.floor_le (Real.exp_pos _).le)
  have hqbound := boundedPaddingDivisor_real_upper E L (by linarith) q hq
  apply extracted_window_lower L T _ hL (Nat.mul_pos hqp htp) hT
  calc
    _ = (q : ℝ) * ((∏ j, (y j).val : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.exp (100 * L ^ 2) * Real.exp (2 * L) :=
      mul_le_mul hqbound ht (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

end TwoPointCorrelations
end MWalksCanonicalPartialWindows

section MWalksTupleCenterExpansion
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma indexed_indicator_product {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (I : Finset (Fin J)) (n : ℕ) :
    (∏ i ∈ I, natDivisibilityIndicator (p i) n) =
      natDivisibilityIndicator (∏ i ∈ I, p i) n := by
  have hi : ∀ i ∈ I, ∀ j ∈ I, p i = p j → i = j := fun _ _ _ _ he => hinj he
  have hp : ∀ r ∈ I.image p, r.Prime := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact hprime i
  calc
    _ = ∏ r ∈ I.image p, natDivisibilityIndicator r n := (prod_image hi).symm
    _ = natDivisibilityIndicator (∏ r ∈ I.image p, r) n :=
      natDivisibilityIndicator_product _ hp n
    _ = _ := by rw [prod_image hi]

lemma tupleCenter_expansion {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p) (n : ℕ) :
    (∏ j, (natDivisibilityIndicator (p j) n - 1 / (p j : ℂ))) =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        ((-1 : ℂ) ^ I.card / ((∏ i : I, p i : ℕ) : ℂ)) *
          natDivisibilityIndicator (∏ j : {j // j ∉ I}, p j) n := by
  rw [prod_sub]
  apply sum_congr rfl
  intro I _
  rw [indexed_indicator_product p hprime hinj (univ \ I) n]
  have hI : (∏ i ∈ I, p i) = ∏ i : I, p i := prod_subtype I (by simp) p
  have hc : (∏ j ∈ univ \ I, p j) = ∏ j : {j // j ∉ I}, p j :=
    prod_subtype (univ \ I) (by simp) p
  rw [hc, prod_div_distrib]
  simp only [prod_const_one, ← Nat.cast_prod, hI]
  ring

lemma tupleCenter_expansion_zero {J : ℕ} (p : Fin J → ℕ) (n : ℕ) :
    ((-1 : ℂ) ^ (∅ : Finset (Fin J)).card /
      ((∏ i : (∅ : Finset (Fin J)), p i : ℕ) : ℂ)) *
        natDivisibilityIndicator (∏ j : {j // j ∉ (∅ : Finset (Fin J))}, p j) n =
      natDivisibilityIndicator (∏ j, p j) n := by
  have he : (∏ j : {j // j ∉ (∅ : Finset (Fin J))}, p j) = ∏ j, p j := by
    exact (prod_subtype univ (by simp) p).symm
  simp only [card_empty, pow_zero, Fintype.prod_empty, Nat.cast_one, div_one, one_mul, he]

lemma tupleCenter_nonraw_expansion {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p) (n : ℕ) :
    (∏ j, (natDivisibilityIndicator (p j) n - 1 / (p j : ℂ))) -
        natDivisibilityIndicator (∏ j, p j) n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        ((-1 : ℂ) ^ I.card / ((∏ i : I, p i : ℕ) : ℂ)) *
          natDivisibilityIndicator (∏ j : {j // j ∉ I}, p j) n := by
  let F := fun I : Finset (Fin J) =>
    ((-1 : ℂ) ^ I.card / ((∏ i : I, p i : ℕ) : ℂ)) *
      natDivisibilityIndicator (∏ j : {j // j ∉ I}, p j) n
  have hfilter : (univ : Finset (Fin J)).powerset.filter Finset.Nonempty =
      (univ : Finset (Fin J)).powerset.erase ∅ := by
    ext I
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [tupleCenter_expansion p hprime hinj n, hfilter]
  change (∑ I ∈ (univ : Finset (Fin J)).powerset, F I) - _ =
    ∑ I ∈ (univ : Finset (Fin J)).powerset.erase ∅, F I
  rw [← sum_erase_add _ F (empty_mem_powerset _)]
  have he : F ∅ = natDivisibilityIndicator (∏ j, p j) n := tupleCenter_expansion_zero p n
  rw [he]
  ring

lemma centeredTuple_nat_eq {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (x : (j : Fin J) → P j) (n : ℕ) :
    (centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) : ℂ) =
      ∏ j, (natDivisibilityIndicator (x j).val n - 1 / ((x j).val : ℂ)) := by
  have he : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) x (n : ℤ) =
      centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) := by
    simpa only [familyTuple] using familyCenter_zero_eq_centeredTuple
      (fun j (p : P j) => p.val) (fun j p => hprime j _ p.property) x
      (selectedPrimeValues_injective x hdisjoint) (n : ℤ)
  rw [← he]
  simp only [familyCenter, zero_add, Complex.ofReal_prod, Complex.ofReal_sub,
    Complex.ofReal_inv, Complex.ofReal_natCast, natDivisibilityIndicator, one_div,
    Int.natCast_dvd_natCast]
  apply prod_congr rfl
  intro j _
  split_ifs <;> simp

end TwoPointCorrelations
end MWalksTupleCenterExpansion

end DyadicChowlaOai007
