import Mathlib
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai39
import Conjectures.Erdos.EpsMrtShortExponential

/-
SPDX-License-Identifier: Apache-2.0
The affine correlation argument below adapts OpenAI's TwoPoint development
from https://github.com/openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/TwoPoint. The sections identify the original files.
Modified for toolchain 4.36, using the community ports of the analytic inputs
and the graph estimates. The last section proves the finite cap.
-/

section BoundsAffineTransfer
namespace DyadicChowlaOai007

open scoped BigOperators

namespace TwoPointCorrelations

def residuePrefix (u : ℕ → ℂ) (l b N : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc 0 N, if m % l = b % l then u m else 0

lemma progression_interval_image (l b N : ℕ) (hl : 0 < l) :
    (Finset.Icc 1 N).image (fun n => l * n + b) =
      (Finset.Ioc b (l * N + b)).filter (fun m => m % l = b % l) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨n, ⟨hn, hnN⟩, rfl⟩
    constructor
    · constructor
      · have : 0 < l * n := Nat.mul_pos hl hn
        omega
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left l hnN) b
    · simp
  · rintro ⟨⟨hbm, hmN⟩, hmod⟩
    have hdvd : l ∣ m - b := Nat.ModEq.dvd' hmod.symm
    obtain ⟨n, hn⟩ := hdvd
    have heq : l * n + b = m := by omega
    refine ⟨n, ⟨?_, ?_⟩, heq⟩
    · by_contra h
      have hn0 : n = 0 := by omega
      subst n
      simp only [Nat.mul_zero, zero_add] at heq
      omega
    · exact Nat.le_of_mul_le_mul_left (by omega : l * n ≤ l * N) hl

theorem affine_sum_eq_residue_prefix (u : ℕ → ℂ) (l b N : ℕ) (hl : 0 < l) :
    (∑ n ∈ Finset.Icc 1 N, u (l * n + b)) =
      residuePrefix u l b (l * N + b) - residuePrefix u l b b := by
  have hinj : Set.InjOn (fun n : ℕ => l * n + b) (Finset.Icc 1 N) := by
    intro n hn m hm hnm
    exact Nat.eq_of_mul_eq_mul_left hl (Nat.add_right_cancel hnm)
  have hsum : (∑ n ∈ Finset.Icc 1 N, u (l * n + b)) =
      ∑ m ∈ (Finset.Ioc b (l * N + b)).filter (fun m => m % l = b % l), u m := by
    rw [← progression_interval_image l b N hl, Finset.sum_image hinj]
  have hsplit := Finset.sum_Ioc_consecutive
    (fun m => if m % l = b % l then u m else 0)
    (Nat.zero_le b) (Nat.le_add_left b (l * N))
  unfold residuePrefix
  rw [hsum, Finset.sum_filter]
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hsplit)

theorem liouville_affine_sum_endpoints (a₁ a₂ b₁ b₂ N : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (horder : a₂ * b₁ ≤ a₁ * b₂) :
    affineSum liouville liouville a₁ a₂ b₁ b₂ N =
      liouville (a₁ * a₂) *
        (residuePrefix (fun m => liouville m * liouville (m + (a₁ * b₂ - a₂ * b₁)))
            (a₁ * a₂) (a₂ * b₁) (a₁ * a₂ * N + a₂ * b₁) -
          residuePrefix (fun m => liouville m * liouville (m + (a₁ * b₂ - a₂ * b₁)))
            (a₁ * a₂) (a₂ * b₁) (a₂ * b₁)) := by
  unfold affineSum
  simp_rw [liouville_affine_ordered a₁ a₂ b₁ b₂ _ ha₁.ne' ha₂.ne' horder]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simpa only [mul_assoc] using affine_sum_eq_residue_prefix
    (fun m => liouville m * liouville (m + (a₁ * b₂ - a₂ * b₁)))
    (a₁ * a₂) (a₂ * b₁) N (Nat.mul_pos ha₁ ha₂)

theorem affineSum_swap (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) :
    affineSum f g a₁ a₂ b₁ b₂ N = affineSum g f a₂ a₁ b₂ b₁ N := by
  unfold affineSum
  apply Finset.sum_congr rfl
  intro n hn
  exact mul_comm _ _

theorem liouville_affine_sum_endpoints_all (a₁ a₂ b₁ b₂ N : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let l := a₁ * a₂
    let b := min (a₂ * b₁) (a₁ * b₂)
    let h := Nat.dist (a₁ * b₂) (a₂ * b₁)
    affineSum liouville liouville a₁ a₂ b₁ b₂ N =
      liouville l *
        (residuePrefix (fun m => liouville m * liouville (m + h)) l b (l * N + b) -
          residuePrefix (fun m => liouville m * liouville (m + h)) l b b) := by
  dsimp
  rcases le_total (a₂ * b₁) (a₁ * b₂) with hle | hle
  · rw [min_eq_left hle, Nat.dist_eq_sub_of_le_right hle]
    exact liouville_affine_sum_endpoints a₁ a₂ b₁ b₂ N ha₁ ha₂ hle
  · rw [affineSum_swap, min_eq_right hle, Nat.dist_eq_sub_of_le hle]
    simpa only [Nat.mul_comm a₁ a₂] using
      liouville_affine_sum_endpoints a₂ a₁ b₂ b₁ N ha₂ ha₁ hle

end TwoPointCorrelations
end DyadicChowlaOai007
end BoundsAffineTransfer

section BoundsQuantitativeCenteringAssembly
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def progressionLiouvilleMean (h l b : ℕ) [NeZero l] (X : ℝ) : ℂ :=
  positivePrefix (fun n => progressionSequence liouville l (b : ZMod l) n * liouville (n + h))
    ⌊X⌋₊ / (X : ℂ)

noncomputable def canonicalRawBin (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    canonicalUncutPrefix h l b E W L (numericalBinEligible L η j) ⌊T⌋₊

theorem quantitative_centering_assembly (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (hMRT : MRTLiouvilleShortInput)
    (h : ℕ) (hh : 0 < h) (l : ℕ) [NeZero l] (E : Finset ℕ)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ _hL : 1 ≤ L,
      ∀ X : ℝ, Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ η : ℝ, 0 < η → η < Real.log 2 → ∀ b : ℕ,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
      ‖(∑ j ∈ paddingBinIndices L η, canonicalRawBin h l b E W L η X j) -
          (S₀ : ℂ) * progressionLiouvilleMean h l b X‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q *
          (∏ i, primeHarmonicMass (P i)) + S₀ * (2 * η + 1 / X) := by
  obtain ⟨C, hC, hb⟩ := quantitative_canonical_centering_bins hP hM hMRT h hh l E hEl W hW
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro hL X hX η hη hηlog b
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let S₀ := totalPaddingBinMass D Q L η
  let bins := paddingBinIndices L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let F := progressionLiouvilleMean h l b X
  let raw := fun j => canonicalRawBin h l b E W L η X j
  let full := fun j => fullNumericalBin D R L η j l (b : ZMod l) h (T j)
  let err := fun j => tupleNonrawBin P R actualPaddingCoefficient (numericalBinEligible L η j)
    l (b : ZMod l) h (T j)
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hq : ∀ p ∈ Q, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hR : ∀ q ∈ R, 0 < q := fun q hq' =>
    retainedPrimeDivisor_pos Q hq (mem_filter.mp hq').1
  have hD : ∀ d ∈ D, 0 < d := by
    intro d hd'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    exact prod_pos fun i _ => (hp i _ (x i).property).pos
  have hunit : ∀ d ∈ D, ∀ q ∈ R, IsUnit ((q * d : ℕ) : ZMod l) := by
    intro d hd' q hq'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    apply (ZMod.isUnit_iff_coprime _ l).mpr
    exact Nat.coprime_mul_iff_left.mpr
      ⟨paddingPrimeDivisor_coprime E L l hEl (mem_filter.mp hq').1,
        Nat.coprime_prod_left_iff.mpr (fun i _ =>
          centeredPrimeBands_coprime E _ W J l hEl i (x i).property)⟩
  have hident (j : ℤ) : raw j - full j = err j :=
    weighted_uncut_sub_full_bin P hp hd R hR L η j h l b hh (T j)
  have hsum : (∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j) = ∑ j ∈ bins, err j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => hident j)
  have he := hb X hX η hη hηlog (numericalBinEligible L η)
    (fun j d q he => numericalBinEligible_bin L η j d q he) (b : ZMod l)
  have hf := fullNumericalBins_error D Q hD hq L η X hL
    ((Real.exp_pos _).trans_le hX) hη.le l (b : ZMod l) h hunit
  change ‖(∑ j ∈ bins, raw j) - (S₀ : ℂ) * F‖ ≤ _
  have ht := norm_add_le ((∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j))
    ((∑ j ∈ bins, full j) - (S₀ : ℂ) * F)
  rw [sub_add_sub_cancel, hsum] at ht
  exact ht.trans (add_le_add ((norm_sum_le _ _).trans he) hf)

end TwoPointCorrelations

end DyadicChowlaOai007
end BoundsQuantitativeCenteringAssembly

section Statements
namespace DyadicChowlaOai007

open Filter

namespace TwoPointCorrelations

def LiouvilleLogSaving : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
    0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ‖affineSum liouville liouville a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤
        C * X / Real.rpow (Real.log X) c

end TwoPointCorrelations
end DyadicChowlaOai007
end Statements

section BoundsWeightedRetainedBins
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_canonical_weighted_bin_sum_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
        (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
        (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ‖∑ j ∈ bins, v j * canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
        (6 * bins.card * (l : ℝ) ^ 2 / L) * (R / W ^ J) +
          6 * bins.card * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_actual_retained_bin_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  filter_upwards [hb h l hh hl E hE hEl W hW,
    hprime.eventually_canonical_retained_mass E W hW] with L hb hm
  intro hL η hη hηone bins eligible he b N v hN hv
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let S := paddingTiltNormalizer (paddingPrimeSupply E L)
  let V := ∏ j, primeHarmonicMass (P j)
  let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hmass := hm hL η hη
  have hbound (j : ℤ) (hj : j ∈ bins) :
      ‖v j * canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ ≤
        3 * (l : ℝ) ^ 2 * S * R / L + 3 * Real.exp (-L) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ :=
        mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
      _ = ‖canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j)‖ := one_mul _
      _ ≤ _ := hb hL η hη hηone (eligible j) (he j hj) b (N j) (hN j hj)
  exact retained_bin_sum_mass_lower bins
    (fun j => v j * canonicalRetainedPrefix h l b E W L (eligible j) hL hW hE (N j))
    S V (totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η)
    L l R (Real.exp (-L)) W J (paddingTiltNormalizer_one_le _) hW hmass.1
    (by linarith) hmass.2 (by positivity) (Real.exp_pos _).le hbound

end TwoPointCorrelations

end DyadicChowlaOai007
end BoundsWeightedRetainedBins

section BoundsProgressionMeanIdentity
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma progressionLiouvilleMean_eq (h l b : ℕ) [NeZero l] (X : ℝ) :
    progressionLiouvilleMean h l b X =
      progressionSum liouville liouville h l b ⌊X⌋₊ / (X : ℂ) := by
  unfold progressionLiouvilleMean
  rw [positivePrefix_eq_Icc]
  congr 1
  simp only [progressionSum, sum_filter]
  apply sum_congr rfl
  intro n _
  simp only [progressionSequence, ZMod.natCast_eq_natCast_iff']
  split_ifs <;> simp only [zero_mul]

lemma primeFactors_exclusions (h l : ℕ) (hh : 0 < h) (hl : 0 < l) :
    (∀ p, p.Prime → p ∣ h → p ∈ (h * l).primeFactors) ∧
      (∀ p, p.Prime → p ∣ l → p ∈ (h * l).primeFactors) := by
  have hn : h * l ≠ 0 := (Nat.mul_pos hh hl).ne'
  constructor
  · intro p hp hph
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hph l, hn⟩
  · intro p hp hpl
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpl h, hn⟩

end TwoPointCorrelations

end DyadicChowlaOai007
end BoundsProgressionMeanIdentity

section BoundsFinalCorrelationBound
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

lemma quantitative_deletion_small (L W C : ℝ) (J : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hC : 0 ≤ C)
    (hJ : 60 * (J : ℝ) ≤ Real.log L)
    (hr : Real.exp (-L ^ (9 / 10 : ℝ)) ≤ Real.exp (-(J : ℝ))) :
    (2 : ℝ) ^ J * (C / Real.exp (4 * J) + L ^ (-100 : ℝ) +
      Real.exp (-2 * W * J)) + 2 * Real.exp (-L ^ (9 / 10 : ℝ)) ≤
        (C + 4) * Real.exp (-(J : ℝ)) := by
  obtain ⟨_, hk, hl, hw⟩ := quantitative_small_terms L W J hL hW hJ
  have hc := mul_le_mul_of_nonneg_left hk hC
  have he : (2 : ℝ) ^ J * (C / Real.exp (4 * J)) =
      C * ((2 : ℝ) ^ J * Real.exp (-4 * (J : ℝ))) := by
    rw [show (4 : ℝ) * J = -(-4 * (J : ℝ)) by ring, Real.exp_neg]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  rw [← he] at hc
  nlinarith

lemma reciprocal_cutoff_saving (L W X : ℝ) (A : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hA : A ≠ 0)
    (hX : Real.exp (L ^ A) ≤ X) :
    1 / X ≤ Real.exp (-(primeSupplyCount W L : ℝ)) := by
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hJ := primeSupplyCount_le_log W L hW hL
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : L ≤ L ^ A := le_self_pow₀ hL hA
  calc
    1 / X ≤ 1 / Real.exp (L ^ A) := one_div_le_one_div_of_le (Real.exp_pos _) hX
    _ = Real.exp (-(L ^ A)) := by rw [Real.exp_neg, one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma correlation_normalized_bound (raw retained F : ℂ)
    (S₀ M η Cret Cdel Ccenter Xinv : ℝ)
    (hS : 0 < S₀) (_hM : 0 ≤ M) (hη : 0 ≤ η)
    (_hretC : 0 ≤ Cret) (hdelC : 0 ≤ Cdel) (hcenterC : 0 ≤ Ccenter)
    (hmass : M / 2 ≤ S₀) (hX : Xinv ≤ η)
    (hret : ‖retained‖ / S₀ ≤ Cret * η)
    (hdel : ‖raw - retained‖ ≤ 2 * M * ((Cdel + 4) * η))
    (hcenter : ‖raw - (S₀ : ℂ) * F‖ ≤
      Ccenter * η * M + S₀ * (2 * η + Xinv)) :
    ‖F‖ ≤ (Cret + 4 * Cdel + 2 * Ccenter + 19) * η := by
  have hr := (div_le_iff₀ hS).mp hret
  have hmc : Ccenter * η * M ≤ 2 * Ccenter * η * S₀ := by
    have hx := mul_le_mul_of_nonneg_left (show M ≤ 2 * S₀ by linarith)
      (mul_nonneg hcenterC hη)
    nlinarith
  have hmd : 2 * M * ((Cdel + 4) * η) ≤
      4 * (Cdel + 4) * η * S₀ := by
    have hx := mul_le_mul_of_nonneg_left (show M ≤ 2 * S₀ by linarith)
      (show 0 ≤ 2 * ((Cdel + 4) * η) by positivity)
    nlinarith
  have ht : ‖(S₀ : ℂ) * F‖ ≤
      ‖raw - (S₀ : ℂ) * F‖ + ‖raw - retained‖ + ‖retained‖ := by
    calc
      _ = ‖raw - (raw - (S₀ : ℂ) * F)‖ := by congr 1; ring
      _ ≤ ‖raw‖ + ‖raw - (S₀ : ℂ) * F‖ := norm_sub_le _ _
      _ ≤ (‖raw - retained‖ + ‖retained‖) + ‖raw - (S₀ : ℂ) * F‖ := by
        gcongr
        calc
          ‖raw‖ = ‖(raw - retained) + retained‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS] at ht
  have hxe := mul_le_mul_of_nonneg_left hX hS.le
  have hf : S₀ * ‖F‖ ≤ S₀ * ((Cret + 4 * Cdel + 2 * Ccenter + 19) * η) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hS).mp hf

end TwoPointCorrelations

end DyadicChowlaOai007
end BoundsFinalCorrelationBound

section QuantitativeAffineTransfer
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical Topology

lemma progressionSum_eq_residuePrefix (f g : ℕ → ℂ) (h l b N : ℕ) :
    progressionSum f g h l b N =
      residuePrefix (fun n => f n * g (n + h)) l b N := by
  have hs : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  simp only [progressionSum, residuePrefix, sum_filter, hs]

lemma liouville_affine_norm_le (a₁ a₂ b₁ b₂ N : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ‖affineSum liouville liouville a₁ a₂ b₁ b₂ N‖ ≤ N := by
  unfold affineSum
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hnpos := (mem_Icc.mp hn).1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (liouville_oneBounded _ (by nlinarith))).trans
          (liouville_oneBounded _ (by nlinarith))
    _ = _ := by simp

lemma eventually_log_power_le_self (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, (Real.log X) ^ c ≤ X := by
  have hb := (isLittleO_log_rpow_rpow_atTop c (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with X hb hX
  simpa only [Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX) _),
    abs_of_nonneg (zero_le_one.trans hX), one_mul] using hb

lemma affine_cutoff_log_bound (c X : ℝ) (l b : ℕ)
    (hc : 0 ≤ c) (hX : 4 ≤ X) (hl : 0 < l) :
    ((l * ⌊X⌋₊ + b : ℕ) : ℝ) /
        (Real.log ((l * ⌊X⌋₊ + b : ℕ) : ℝ)) ^ c ≤
      ((l + b : ℕ) : ℝ) * (2 : ℝ) ^ c * X / (Real.log X) ^ c := by
  let Y : ℝ := (l * ⌊X⌋₊ + b : ℕ)
  have hXp : 0 < X := by linarith
  have hYlower : X / 2 ≤ Y := by
    have hf := Nat.lt_floor_add_one X
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hn : (0 : ℝ) ≤ ⌊X⌋₊ := Nat.cast_nonneg _
    have hh : (⌊X⌋₊ : ℝ) ≤ Y := by
      dsimp only [Y]
      push_cast
      nlinarith [show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
    linarith
  have hYupper : Y ≤ ((l + b : ℕ) : ℝ) * X := by
    have hf := Nat.floor_le hXp.le
    have hXone : 1 ≤ X := by linarith
    dsimp only [Y]
    push_cast
    nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l,
      show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog4 : 2 * Real.log 2 ≤ Real.log X := by
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [← he]
    exact Real.log_le_log (by norm_num) hX
  have hlogY : Real.log X / 2 ≤ Real.log Y := by
    have hh := Real.log_le_log (by positivity : 0 < X / 2) hYlower
    rw [Real.log_div hXp.ne' (by norm_num)] at hh
    linarith
  have hden : (Real.log X / 2) ^ c ≤ (Real.log Y) ^ c :=
    Real.rpow_le_rpow (by positivity) hlogY hc
  change Y / (Real.log Y) ^ c ≤ _
  calc
    _ ≤ (((l + b : ℕ) : ℝ) * X) / (Real.log X / 2) ^ c :=
      div_le_div₀ (by positivity) hYupper (Real.rpow_pos_of_pos (by positivity) _) hden
    _ = _ := by
      rw [Real.div_rpow hlogX.le (by norm_num)]
      rw [div_div_eq_mul_div]
      ring

lemma real_log_saving_extend (F : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (htrivial : ∀ X : ℝ, 3 ≤ X → ‖F X‖ ≤ X)
    (hlarge : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ‖F X‖ ≤ C * X / (Real.log X) ^ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ‖F X‖ ≤ C * X / (Real.log X) ^ c := by
  obtain ⟨C, hC, hb⟩ := hlarge
  obtain ⟨B, hB⟩ := eventually_atTop.1 hb
  let Z : ℝ := max B 3
  let K : ℝ := C + (Real.log Z) ^ c + 1
  have hZ : 3 ≤ Z := le_max_right _ _
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro X hX
  have hXp : 0 < X := by linarith
  have hlogX : 0 < (Real.log X) ^ c := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  by_cases hx : Z ≤ X
  · apply (hB X ((le_max_left _ _).trans hx)).trans
    apply div_le_div_of_nonneg_right _ hlogX.le
    have hCK : C ≤ K := by
      dsimp only [K]
      have hp := Real.rpow_nonneg hlogZ.le c
      linarith
    exact mul_le_mul_of_nonneg_right hCK hXp.le
  · have hxl : (Real.log X) ^ c ≤ (Real.log Z) ^ c :=
      Real.rpow_le_rpow (Real.log_pos (by linarith)).le
        (Real.log_le_log hXp (le_of_not_ge hx)) hc.le
    apply (htrivial X hX).trans
    apply (le_div_iff₀ hlogX).mpr
    have hk : (Real.log X) ^ c ≤ K := by
      dsimp only [K]
      linarith
    nlinarith

theorem liouvilleLogSaving_of_progression
    (hprog : ∃ c : ℝ, 0 < c ∧ ∀ h l b : ℕ, 0 < h → 0 < l →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        ‖progressionSum liouville liouville h l b ⌊X⌋₊‖ ≤
          C * X / (Real.log X) ^ c) : LiouvilleLogSaving := by
  obtain ⟨c, hc, hprog⟩ := hprog
  refine ⟨c, hc, ?_⟩
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ hneq
  let l := a₁ * a₂
  let b := min (a₂ * b₁) (a₁ * b₂)
  let h := Nat.dist (a₁ * b₂) (a₂ * b₁)
  have hl : 0 < l := Nat.mul_pos ha₁ ha₂
  have hh : 0 < h := Nat.dist_pos_of_ne hneq
  obtain ⟨C, hC, hp⟩ := hprog h l b hh hl
  let u : ℕ → ℂ := fun m => liouville m * liouville (m + h)
  let d : ℝ := ‖residuePrefix u l b b‖
  have hd : 0 ≤ d := norm_nonneg _
  have hsample : Tendsto (fun X : ℝ => ((l * ⌊X⌋₊ + b : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
      (eventually_ge_atTop ⌈max B 0⌉₊)] with X hX
    have hn : ⌊X⌋₊ ≤ l * ⌊X⌋₊ + b := by nlinarith
    have hb : B ≤ (⌈max B 0⌉₊ : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    exact hb.trans (by exact_mod_cast hX.trans hn)
  apply real_log_saving_extend _ c hc
    (fun X hX => (liouville_affine_norm_le a₁ a₂ b₁ b₂ ⌊X⌋₊ ha₁ ha₂).trans
      (Nat.floor_le (by linarith)))
  refine ⟨C * ((l + b : ℕ) : ℝ) * (2 : ℝ) ^ c + d, by
    have hlb : (0 : ℝ) < (l + b : ℕ) := by exact_mod_cast (by omega : 0 < l + b)
    positivity, ?_⟩
  filter_upwards [hsample.eventually hp, eventually_log_power_le_self c,
    eventually_ge_atTop (4 : ℝ)] with X hp hlog hX
  have hY := affine_cutoff_log_bound c X l b hc.le hX hl
  have hXp : 0 < X := by linarith
  have hden : 0 < (Real.log X) ^ c := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hboundary : d ≤ d * (X / (Real.log X) ^ c) := by
    have hr : 1 ≤ X / (Real.log X) ^ c := (one_le_div hden).mpr hlog
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hd
  have hprefix : ‖residuePrefix u l b (l * ⌊X⌋₊ + b)‖ ≤
      C * ((l * ⌊X⌋₊ + b : ℕ) : ℝ) /
        (Real.log ((l * ⌊X⌋₊ + b : ℕ) : ℝ)) ^ c := by
    simpa only [Nat.floor_natCast, progressionSum_eq_residuePrefix, u] using hp
  rw [liouville_affine_sum_endpoints_all a₁ a₂ b₁ b₂ ⌊X⌋₊ ha₁ ha₂]
  change ‖liouville l * (residuePrefix u l b (l * ⌊X⌋₊ + b) -
    residuePrefix u l b b)‖ ≤ _
  calc
    _ ≤ ‖residuePrefix u l b (l * ⌊X⌋₊ + b) - residuePrefix u l b b‖ :=
      (norm_mul_le _ _).trans (by
        exact mul_le_of_le_one_left (norm_nonneg _) (liouville_oneBounded l hl))
    _ ≤ ‖residuePrefix u l b (l * ⌊X⌋₊ + b)‖ + d := norm_sub_le _ _
    _ ≤ C * (((l + b : ℕ) : ℝ) * (2 : ℝ) ^ c * X / (Real.log X) ^ c) +
        d * (X / (Real.log X) ^ c) :=
      by exact add_le_add (hprefix.trans (by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hY hC.le)) hboundary
    _ = _ := by ring

end TwoPointCorrelations

end DyadicChowlaOai007
end QuantitativeAffineTransfer

section WalksRetainedFinalScale
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Filter
open scoped Classical

lemma retained_spectral_scale (L W : ℝ) (J : ℕ) (l : ℕ) (B : ℝ)
    (hL : 0 < L) (hW : 0 < W) (_hB : 0 ≤ B)
    (hbins : B ≤ 101 * L / Real.exp (-(J : ℝ)))
    (hchoice : Real.exp 5 * ((2 * Real.exp 150) / Real.sqrt W) ≤ Real.exp (-1))
    (herr : L / Real.exp (-(J : ℝ)) * Real.exp (-L) ≤ Real.exp (-(J : ℝ))) :
    (6 * B * (l : ℝ) ^ 2 / L) *
      ((Real.exp 1 * (2 * (Real.exp (4 * J) *
        (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) +
      6 * B * Real.exp (-L) ≤
        (1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606) * Real.exp (-(J : ℝ)) := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hratio : (2 * Real.exp 150 * Real.sqrt W) / W =
      (2 * Real.exp 150) / Real.sqrt W := by
    apply (div_eq_div_iff hW.ne' hs.ne').mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hW.le]
  have hspec := quantitative_spectral_term (2 * Real.exp 150) W J (by positivity) hW hchoice
  have hmain : (6 * B * (l : ℝ) ^ 2 / L) *
      ((Real.exp 1 * (2 * (Real.exp (4 * J) *
        (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) ≤
      1212 * Real.exp 1 * (l : ℝ) ^ 2 * Real.exp (-(J : ℝ)) := by
    calc
      _ ≤ (6 * (101 * L / Real.exp (-(J : ℝ))) * (l : ℝ) ^ 2 / L) *
          ((Real.exp 1 * (2 * (Real.exp (4 * J) *
            (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) := by
        gcongr
      _ = (1212 * Real.exp 1 * (l : ℝ) ^ 2) *
          (Real.exp (5 * J) * ((2 * Real.exp 150) / Real.sqrt W) ^ J) := by
        have he : Real.exp (5 * (J : ℝ)) =
            Real.exp (4 * J) * Real.exp (J : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hr : (Real.exp 1 * (2 * (Real.exp (4 * J) *
            (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J =
            2 * Real.exp 1 * Real.exp (4 * J) *
              ((2 * Real.exp 150) / Real.sqrt W) ^ J := by
          calc
            _ = (2 * Real.exp 1 * Real.exp (4 * J)) *
                ((2 * Real.exp 150 * Real.sqrt W) ^ J / W ^ J) := by ring
            _ = _ := by rw [← div_pow, hratio]
        rw [hr, he, Real.exp_neg]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hspec (by positivity)
  have herror : 6 * B * Real.exp (-L) ≤ 606 * Real.exp (-(J : ℝ)) := by
    calc
      _ ≤ 6 * (101 * L / Real.exp (-(J : ℝ))) * Real.exp (-L) := by gcongr
      _ = 606 * (L / Real.exp (-(J : ℝ)) * Real.exp (-L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left herr (by norm_num)
  nlinarith

theorem ModFiveThetaInput.eventually_canonical_retained_saving
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ ∃ hW : 10 ≤ W,
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
        (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
        (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E),
      ∀ᶠ L : ℝ in atTop, ∀ hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      ‖∑ j ∈ bins, canonicalRetainedPrefix h l b E W L (eligible j) hL
        (by linarith) hE (N j)‖ /
          totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
        (1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606) * Real.exp (-(J : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_canonical_bin_sum_uniform hBr
  obtain ⟨W, hW, hchoice⟩ := exists_fixed_spectral_parameter (2 * Real.exp 150) (by positivity)
  refine ⟨A, W, hA, hW, ?_⟩
  intro h l hh hl E hE hEl
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hb h l hh hl E hE hEl W hWone, eventually_bin_error_saving W hWone,
    eventually_ge_atTop (1 : ℝ)] with L hb herr hL
  intro hL'
  dsimp only
  intro eligible he b N hN
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (by
    dsimp only [J]
    exact neg_nonpos.mpr (Nat.cast_nonneg _))
  have hbound := hb hL' η hη hηone (paddingBinIndices L η) eligible he b N hN
  apply hbound.trans
  exact retained_spectral_scale L W J l (paddingBinIndices L η).card (by linarith)
    (by linarith) (Nat.cast_nonneg _) (paddingBinIndices_card_linear L η hL hη hηone)
    hchoice herr

theorem ModFiveThetaInput.eventually_canonical_retained_weighted_saving
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ ∃ hW : 10 ≤ W,
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
        (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
        (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E),
      ∀ᶠ L : ℝ in atTop, ∀ hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      ‖∑ j ∈ bins, v j * canonicalRetainedPrefix h l b E W L (eligible j) hL
        (by linarith) hE (N j)‖ /
          totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
        (1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606) * Real.exp (-(J : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_canonical_weighted_bin_sum_uniform hBr
  obtain ⟨W, hW, hchoice⟩ := exists_fixed_spectral_parameter (2 * Real.exp 150) (by positivity)
  refine ⟨A, W, hA, hW, ?_⟩
  intro h l hh hl E hE hEl
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hb h l hh hl E hE hEl W hWone, eventually_bin_error_saving W hWone,
    eventually_ge_atTop (1 : ℝ)] with L hb herr hL
  intro hL'
  dsimp only
  intro eligible he b N v hN hv
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (by
    dsimp only [J]
    exact neg_nonpos.mpr (Nat.cast_nonneg _))
  have hbound := hb hL' η hη hηone (paddingBinIndices L η) eligible he b N v hN hv
  apply hbound.trans
  exact retained_spectral_scale L W J l (paddingBinIndices L η).card (by linarith)
    (by linarith) (Nat.cast_nonneg _) (paddingBinIndices_card_linear L η hL hη hηone)
    hchoice herr

end TwoPointCorrelations

end DyadicChowlaOai007
end WalksRetainedFinalScale

section BoundsQuantitativeFixedScale
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem quantitative_fixed_scale (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧
      ∀ (h l : ℕ) [NeZero l], 0 < h →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
        ∀ X : ℝ, Real.exp (L ^ A) ≤ X → ∀ b : ℕ,
          ‖progressionLiouvilleMean h l b X‖ ≤
            C * Real.exp (-(primeSupplyCount W L : ℝ)) := by
  obtain ⟨As, W, hAs, hW, hs⟩ :=
    hP.eventually_canonical_retained_weighted_saving hBr
  obtain ⟨Ad, hAd, hd⟩ := hBr.eventually_canonical_shifted_source_deletion_uniform hP
  let A := As + Ad
  have hA : 1000 ≤ A := by dsimp only [A]; omega
  have hWone : 1 ≤ W := by linarith
  refine ⟨A, W, hA, hW, ?_⟩
  intro h l _ hh
  have hl : 0 < l := NeZero.pos l
  let E := (h * l).primeFactors
  have hE : ∀ p, p.Prime → p ∣ h → p ∈ E := by
    intro p hp hph
    exact Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_left hph l, (Nat.mul_pos hh hl).ne'⟩
  have hEl : ∀ p, p.Prime → p ∣ l → p ∈ E := by
    intro p hp hpl
    exact Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_right hpl h, (Nat.mul_pos hh hl).ne'⟩
  obtain ⟨Cd, hCd, hd⟩ := hd h E hE W 3 hW (by norm_num)
  obtain ⟨Cc, hCc, hc⟩ := quantitative_centering_assembly hP hM hMRT h hh l E hEl W hWone
  let Cs : ℝ := 1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606
  refine ⟨Cs + 4 * Cd + 2 * Cc + 19, by dsimp only [Cs]; positivity, ?_⟩
  filter_upwards [hs h l hh hl E hE hEl, hd, hc,
    hP.eventually_canonical_retained_mass E W hWone,
    eventually_quantitative_final_windows W (by linarith),
    eventually_rare_error_saving W hWone,
    eventually_ge_atTop (101 : ℝ)] with L hs hd hc hm hw hr hlarge
  intro X hX b
  have hL : 1 ≤ L := by linarith
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let S := paddingTiltNormalizer Q
  let V := ∏ i, primeHarmonicMass (P i)
  let M := S * V
  let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
  let bins := paddingBinIndices L η
  let eligible := numericalBinEligible L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let N := fun j : ℤ => ⌊T j⌋₊
  let v := fun j : ℤ => (N j : ℂ) / (T j : ℂ)
  let raw := ∑ j ∈ bins, v j * canonicalUncutPrefix h l b E W L (eligible j) (N j)
  let retained := ∑ j ∈ bins,
    v j * canonicalRetainedPrefix h l b E W L (eligible j) hL hWone hE (N j)
  let cost := fun site => canonicalShiftedSourceDeletion h E W L η (Real.exp (4 * J))
    hL hWone hE bins (fun d => Real.log d) eligible site (fun _ => 1) N
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hwindow := hw.2.2.2.2 A hA X hX
  have hN (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hwindow.2 j hj)
  have hv : ∀ j ∈ bins, ‖v j‖ ≤ 1 := by
    intro j _
    exact floor_cutoff_weight_norm_le (T j) (mul_pos hXpos (Real.exp_pos _))
  have he : ∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q := by
    intro j hj d q hdq
    exact numericalBinEligible_pair L η hη j hj d q hdq
  have hb : ∀ j ∈ bins, ∀ d q, eligible j d q →
      actualPaddingBin η (Real.log d) j q := by
    intro j _ d q hdq
    exact numericalBinEligible_bin L η j d q hdq
  have hbins : (bins.card : ℝ) ≤ Real.exp (3 * Real.log L) :=
    paddingBinIndices_card_polynomial L W hlarge hWone
  have hm' := hm hL η hη
  have hV : 1 ≤ V := (one_le_pow₀ hWone).trans hm'.1
  have hM : 0 < M := mul_pos (paddingTiltNormalizer_pos Q) (by linarith)
  have hmass : M / 2 ≤ S₀ := hm'.2
  have hS₀ : 0 < S₀ := (half_pos hM).trans_le hmass
  have hret : ‖retained‖ / S₀ ≤ Cs * η :=
    hs hL eligible he b N v (hN As (by dsimp only [A]; omega)) hv
  have hdelete : ‖raw - retained‖ ≤ cost (fun _ _ _ => 0) +
      cost (fun _ d q => (h * q * d : ℕ)) :=
    canonical_weighted_correlation_deletion h l b E W L η hL hWone hE bins
      (fun d => Real.log d) eligible N v hb hv
  have hd' (site : ℤ → ℕ → ℕ → ℤ) : cost site / M ≤ (Cd + 4) * η := by
    have hx := hd hL η (Real.exp (4 * J)) hη hηone (Real.exp_pos _) bins
      (fun d => Real.log d) eligible hbins he hb site (fun _ => 1) N
      (hN Ad (by dsimp only [A]; omega))
    exact hx.trans (quantitative_deletion_small L W Cd J hL hWone hCd.le
      (primeSupplyCount_final_budget L W hL hWone) hr)
  have hdel : ‖raw - retained‖ ≤ 2 * M * ((Cd + 4) * η) := by
    have h₁ := (div_le_iff₀ hM).mp (hd' (fun _ _ _ => 0))
    have h₂ := (div_le_iff₀ hM).mp (hd' (fun _ d q => (h * q * d : ℕ)))
    nlinarith
  have hcenter : ‖raw - (S₀ : ℂ) * progressionLiouvilleMean h l b X‖ ≤
      Cc * η * M + S₀ * (2 * η + 1 / X) := by
    have hx := hc hL X hwindow.1 η hη hw.2.2.2.1 b
    change ‖raw - (S₀ : ℂ) * progressionLiouvilleMean h l b X‖ ≤ _ at hx
    have hsmall := (quantitative_small_terms L W J hL hWone
      (primeSupplyCount_final_budget L W hL hWone)).1
    have hinv : η⁻¹ = Real.exp (J : ℝ) := by
      dsimp only [η]
      rw [Real.exp_neg, inv_inv]
    rw [← hinv] at hsmall
    have hcsmall := mul_le_mul_of_nonneg_left hsmall hCc.le
    have hcsmall' := mul_le_mul_of_nonneg_right hcsmall hM.le
    dsimp only [M] at hcsmall'
    nlinarith
  exact correlation_normalized_bound raw retained (progressionLiouvilleMean h l b X)
    S₀ M η Cs Cd Cc (1 / X) hS₀ hM.le hη.le (by dsimp only [Cs]; positivity)
    hCd.le hCc.le hmass (reciprocal_cutoff_saving L W X A hL hWone (by omega) hX)
    hret hdel hcenter

end TwoPointCorrelations

end DyadicChowlaOai007
end BoundsQuantitativeFixedScale

section BoundsConditionalLiouville
namespace DyadicChowlaOai007

namespace TwoPointCorrelations

open Filter

theorem conditional_liouville_progression (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ h l b : ℕ, 0 < h → 0 < l →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        ‖progressionSum liouville liouville h l b ⌊X⌋₊‖ ≤
          C * X / (Real.log X) ^ c := by
  obtain ⟨A, W, hA, hW, hb⟩ := quantitative_fixed_scale hP hBr hM hMRT
  have hAp : 0 < A := by omega
  have hWp : 0 < W := by linarith
  let c : ℝ := 1 / (1200 * W * A)
  refine ⟨c, log_saving_exponent_pos W A hWp hAp, ?_⟩
  intro h l b hh hl
  let : NeZero l := ⟨by omega⟩
  obtain ⟨C, hC, hb⟩ := hb h l hh
  refine ⟨C * Real.exp 1, by positivity, ?_⟩
  filter_upwards [(final_log_scale_tendsto A hAp).eventually hb,
    eventually_ge_atTop (Real.exp 1)] with X hb hX
  have hXone : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hX
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hm := hb X (by rw [final_log_scale_exact X A hXone (by omega)]) b
  rw [progressionLiouvilleMean_eq, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hXp] at hm
  have hs := mul_le_mul_of_nonneg_left (primeSupplyCount_log_saving X W A hX hWp hAp) hC.le
  have hm' := (div_le_iff₀ hXp).mp (hm.trans hs)
  change ‖progressionSum liouville liouville h l b ⌊X⌋₊‖ ≤ _
  convert hm' using 1; ring

theorem conditional_liouvilleLogSaving (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hMRT : MRTLiouvilleShortInput) : LiouvilleLogSaving :=
  liouvilleLogSaving_of_progression (conditional_liouville_progression hP hBr hM hMRT)

end TwoPointCorrelations

end DyadicChowlaOai007
end BoundsConditionalLiouville

namespace NearCap
open DyadicChowlaOai007.TwoPointCorrelations
open Filter Finset
open scoped ComplexConjugate

theorem affine_bound : LiouvilleLogSaving :=
  conditional_liouvilleLogSaving OAI.TwoPointCorrelations.modFiveThetaInput
    bravermanDepth22Input OAI.TwoPointCorrelations.primeReciprocalInput
    OAI.TwoPointCorrelations.mrtLiouvilleShortInput

noncomputable def sign (h j : ℕ) : ℂ := (-1:ℂ)^(j+h).primeFactorsList.length

lemma sign_eq (h j : ℕ) (hj : 1 ≤ j) : sign h j = liouville (1 * j + h) := by
  have hn : j + h ≠ 0 := by omega
  simp [sign, liouville, ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply]

lemma small_pair (h k : ℕ) (hne : h ≠ k) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ‖∑ j ∈ Icc 1 X, sign h j * sign k j‖ ≤ d * X := by
  obtain ⟨c, hc, ha⟩ := affine_bound
  obtain ⟨C, _, hC⟩ := ha 1 1 h k Nat.zero_lt_one Nat.zero_lt_one (by simpa using hne.symm)
  have ht : Tendsto (fun X : ℕ => (Real.log X) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop (C / d)), eventually_ge_atTop 3] with X ht hx
  have hx' : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hp := Real.rpow_pos_of_pos (Real.log_pos (show (1:ℝ) < X by linarith)) c
  have hb := hC X hx'
  rw [Nat.floor_natCast] at hb
  unfold affineSum at hb
  have hs : (∑ j ∈ Icc 1 X, sign h j * sign k j) =
      ∑ j ∈ Icc 1 X, liouville (1 * j + h) * liouville (1 * j + k) := by
    refine sum_congr rfl fun j hj => ?_
    rw [sign_eq h j (mem_Icc.mp hj).1, sign_eq k j (mem_Icc.mp hj).1]
  rw [hs]
  refine hb.trans ((div_le_iff₀ hp).mpr ?_)
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht) (Nat.cast_nonneg X)
  linarith

lemma row_bound (K : Finset ℕ) (X : ℕ) (d δ : ℝ) (hd : 0 ≤ d) (hcard : K.card * d ≤ δ)
    (hc : ∀ h ∈ K, ∀ k ∈ K, h ≠ k →
      ‖∑ j ∈ Icc 1 X, sign h j * sign k j‖ ≤ d * X)
    (h : ℕ) (hh : h ∈ K) :
    ∑ k ∈ K, ‖∑ j ∈ Icc 1 X, sign h j * sign k j‖ ≤ (1+δ) * X := by
  calc
    _ ≤ ∑ k ∈ K, ((if h = k then (X:ℝ) else 0) + d * X) := by
      refine sum_le_sum fun k hk => ?_
      by_cases he : h = k
      · subst k
        rw [ite_eq_left rfl]
        apply (norm_sum_le _ _).trans
        simp [sign, mul_nonneg hd (Nat.cast_nonneg X)]
      · rw [ite_eq_right he, zero_add]
        exact hc h hh k hk he
    _ = (X:ℝ) + K.card * (d * X) := by
      rw [sum_add_distrib, sum_ite_eq_of_mem K h (fun _ => (X:ℝ)) hh, sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg X)]

lemma gram_bound (K : Finset ℕ) (X : ℕ) (δ : ℝ) (a : ℕ → ℂ)
    (ha : ∀ h ∈ K, ‖a h‖ = 1)
    (hr : ∀ h ∈ K, ∑ k ∈ K, ‖∑ j ∈ Icc 1 X, sign h j * sign k j‖ ≤ (1+δ) * X) :
    ∑ j ∈ Icc 1 X, ‖∑ h ∈ K, a h * sign h j‖^2 ≤ K.card * ((1+δ) * X) := by
  let B := fun j => ∑ h ∈ K, a h * sign h j
  have he : (∑ j ∈ Icc 1 X, B j * conj (B j)) =
      ∑ h ∈ K, ∑ k ∈ K, a k * conj (a h) * (∑ j ∈ Icc 1 X, sign h j * sign k j) := by
    simp only [B, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    have es : conj (sign h j) = sign h j := by simp [sign]
    rw [es]
    ring
  have en : ‖∑ j ∈ Icc 1 X, B j * conj (B j)‖ = ∑ j ∈ Icc 1 X, ‖B j‖^2 := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun i _ => sq_nonneg ‖B i‖))]
  change (∑ j ∈ Icc 1 X, ‖B j‖^2) ≤ _
  rw [← en, he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _h ∈ K, (1+δ) * (X:ℝ) := by
      refine sum_le_sum fun h hh => (norm_sum_le _ _).trans (le_trans ?_ (hr h hh))
      refine sum_le_sum fun k hk => ?_
      simp [ha h hh, ha k hk]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma cap (K : Finset ℕ) (X : ℕ) (hx : 0 < X) (ε δ : ℝ) (hε : 0 < ε)
    (w : ℕ → ℂ) (hw : (∑ j ∈ Icc 1 X, ‖w j‖^2) ≤ (X:ℝ))
    (hK : ∀ h ∈ K, ε * X ≤ ‖∑ j ∈ Icc 1 X, w j * sign h j‖)
    (hr : ∀ h ∈ K, ∑ k ∈ K, ‖∑ j ∈ Icc 1 X, sign h j * sign k j‖ ≤ (1+δ) * X)
    (hδ : 0 < δ) :
    (K.card:ℝ) * ε^2 ≤ 1+δ := by
  by_cases hn : K.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    simp
    linarith
  let S := fun h => ∑ j ∈ Icc 1 X, w j * sign h j
  let a := fun h => conj (S h) / (‖S h‖:ℂ)
  have hs (h : ℕ) (hh : h ∈ K) : 0 < ‖S h‖ := lt_of_lt_of_le (by positivity) (hK h hh)
  have ha (h : ℕ) (hh : h ∈ K) : ‖a h‖ = 1 := by
    simp [a, (hs h hh).ne']
  let B := fun j => ∑ h ∈ K, a h * sign h j
  have hb := gram_bound K X δ a ha hr
  have he : ∑ j ∈ Icc 1 X, w j * B j = ∑ h ∈ K, (‖S h‖:ℂ) := by
    simp only [B, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h hh => ?_
    calc
      _ = S h * a h := by
        simp only [S, Finset.sum_mul]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        dsimp only [a]
        rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hne : (‖S h‖:ℂ) ≠ 0 := by exact_mod_cast (hs h hh).ne'
        field_simp
  have hlo : (K.card:ℝ) * (ε * X) ≤ ∑ j ∈ Icc 1 X, ‖w j‖ * ‖B j‖ := by
    calc
      _ = ∑ _h ∈ K, ε * (X:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ K, ‖S h‖ := sum_le_sum hK
      _ = ‖∑ j ∈ Icc 1 X, w j * B j‖ := by
        rw [he, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ _ := by simpa only [norm_mul] using norm_sum_le (Icc 1 X) (fun j => w j * B j)
  have hi := (pow_le_pow_left₀ (by positivity) hlo 2).trans
    ((sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun j => ‖w j‖) (fun j => ‖B j‖)).trans
      (mul_le_mul hw hb (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg X)))
  have hp : 0 < (K.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  apply le_of_mul_le_mul_left _ (show 0 < (K.card:ℝ) * (X:ℝ)^2 by positivity)
  linarith only [hi]

end NearCap

open NearCap Filter Finset

theorem Conjectures.Goldbach.LiouvilleShiftsNearBesselCap : (by
  classical
  exact
    ∀ H : Finset ℕ, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ w : ℕ → ℂ,
        (∑ j ∈ Finset.Icc 1 X, ‖w j‖^2) ≤ (X:ℝ) →
        let S := fun h : ℕ => ∑ j ∈ Finset.Icc 1 X, w j * (-1:ℂ)^(j+h).primeFactorsList.length
        ((H.filter fun h => ε*X ≤ ‖S h‖).card:ℝ) * ε^2 ≤ 1+δ) := by
  classical
  intro H ε δ hε hδ
  let d := δ / ((H.card:ℝ) + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hp : ∀ᶠ X : ℕ in atTop, ∀ h ∈ H, ∀ k ∈ H, h ≠ k →
      ‖∑ j ∈ Icc 1 X, sign h j * sign k j‖ ≤ d * X := by
    refine (eventually_all_finset H).mpr fun h _ => (eventually_all_finset H).mpr fun k _ => ?_
    by_cases he : h = k
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    · exact (small_pair h k he d hd).mono fun _ hb _ => hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and (eventually_gt_atTop 0))
  refine ⟨N, ?_⟩
  intro X hX w hw S
  let K := H.filter fun h => ε * X ≤ ‖S h‖
  have hsub : K ⊆ H := filter_subset _ _
  have hk : (K.card:ℝ) * d ≤ δ := by
    have hs : (K.card:ℝ) ≤ H.card := by exact_mod_cast card_le_card hsub
    dsimp only [d]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  exact cap K X (hN X hX).2 ε δ hε w hw
    (fun _ hh => (mem_filter.mp hh).2)
    (row_bound K X d δ hd.le hk (fun h hh k hh' => (hN X hX).1 h (hsub hh) k (hsub hh'))) hδ
