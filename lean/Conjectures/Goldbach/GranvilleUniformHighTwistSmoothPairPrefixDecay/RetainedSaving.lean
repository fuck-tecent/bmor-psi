import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedSpectral
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedBin

/-!
Summation of spectral bounds for a fixed shift and two moving weights.
Adapted from OpenAI Math Family 007 (commit 231fff3d, Apache License 2.0)
via DyadicChowlaOai007H1BaseBridge.StridedSpectral.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter
open scoped Classical

theorem eventually_retained_weighted_saving
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ ∃ hW : 10 ≤ W,
      ∀ (h : ℕ) (_hh : 0 < h) (E : Finset ℕ)
        (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L),
        let J := primeSupplyCount W L
        let η := Real.exp (-(J : ℝ))
        let bins := paddingBinIndices L η
        ∀ (N : ℤ → ℕ) (v : ℤ → ℂ),
          (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
          (∀ j ∈ bins, ‖v j‖ ≤ 1) →
        ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
        let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
        ‖∑ j ∈ bins, v j * canonicalRetainedPrefix f g h E W L
          (numericalBinEligible L η j) hL (by linarith) hE (N j)‖ /
            totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
          (324 * (1212 * Real.exp 1 + 606)) * Real.exp (-(J : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := eventually_retained_bin_uniform hprime hBr
  obtain ⟨W, hW, hchoice⟩ := exists_fixed_spectral_parameter (2 * Real.exp 150) (by positivity)
  refine ⟨A, W, hA, hW, ?_⟩
  intro h hh E hE
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hb h hh E hE W hWone, hprime.eventually_canonical_retained_mass E W hWone,
    eventually_bin_error_saving W hWone] with L hb hm herr
  intro hL
  dsimp only
  intro N v hN hv f g hf hg
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let bins := paddingBinIndices L η
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let S := paddingTiltNormalizer (paddingPrimeSupply E L)
  let V := ∏ j, primeHarmonicMass (P j)
  let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let pref := fun j => canonicalRetainedPrefix f g h E W L (numericalBinEligible L η j)
    hL hWone hE (N j)
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hmass := hm hL η hη
  have hbound (j : ℤ) (hj : j ∈ bins) :
      ‖v j * pref j‖ ≤
        3 * (1 : ℝ) ^ 2 * S * (324 * R) / L + 3 * (324 * Real.exp (-L)) := by
    rw [norm_mul]
    calc
      _ ≤ ‖pref j‖ := mul_le_of_le_one_left (norm_nonneg _) (hv j hj)
      _ ≤ 324 * (3 * S * R / L + 3 * Real.exp (-L)) :=
        hb hL η hη hηone j hj (N j) (hN j hj) f g hf hg
      _ = _ := by ring
  have hsum := retained_bin_sum_mass_lower bins (fun j => v j * pref j)
    S V (totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η)
    L 1 (324 * R) (324 * Real.exp (-L)) W J (paddingTiltNormalizer_one_le _) hWone hmass.1
    (by linarith) hmass.2 (by positivity) (by positivity) hbound
  apply hsum.trans
  have hs := strided_retained_spectral_scale L W J bins.card (by linarith)
    (by linarith) (Nat.cast_nonneg _) (paddingBinIndices_card_linear L η hL hη hηone)
    hchoice herr
  calc
    _ = 324 * ((6 * bins.card * (1 : ℝ) ^ 2 / L) * (R / W ^ J) +
      6 * bins.card * Real.exp (-L)) := by ring
    _ ≤ 324 * ((1212 * Real.exp 1 + 606) * Real.exp (-(J : ℝ))) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
