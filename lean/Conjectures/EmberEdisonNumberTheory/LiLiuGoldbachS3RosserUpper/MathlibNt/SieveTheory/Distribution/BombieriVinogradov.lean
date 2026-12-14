import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Liu.LogarithmicIntegral_LiuTrueLiPan

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Distribution.BombieriVinogradov (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory.BombieriVinogradov

open Real Finset Filter
open scoped Classical BigOperators

noncomputable def trueLogarithmicIntegral (x : ℝ) : ℝ :=
  LiuWeight.liuLogarithmicIntegral (2 / Real.log 2) x

def primesInAP (x q l : ℕ) : ℕ :=
  ((range (x + 1)).filter (fun p => p.Prime ∧ p ≡ l [MOD q])).card

noncomputable def standardPrimeAPError (x q l : ℕ) : ℝ :=
  (primesInAP x q l : ℝ) - trueLogarithmicIntegral x / Nat.totient q

noncomputable def standardPrimeAPMaxError (x q : ℕ) : ℝ :=
  let S := AnalyticNumberTheory.Sieve.unitResidues q
  if h : S.Nonempty then
    (S.image (fun l => |standardPrimeAPError x q l|)).max'
      (Finset.image_nonempty.mpr h)
  else 0

theorem standardPrimeAPMaxError_one (x : ℕ) :
    standardPrimeAPMaxError x 1 = |standardPrimeAPError x 1 0| := by
  simp [standardPrimeAPMaxError, AnalyticNumberTheory.Sieve.unitResidues]

theorem abs_standardPrimeAPError_le_max {x q l : ℕ}
    (hl : l ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |standardPrimeAPError x q l| ≤ standardPrimeAPMaxError x q := by
  unfold standardPrimeAPMaxError
  dsimp only
  have hS : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty := ⟨l, hl⟩
  rw [dif_pos hS]
  exact Finset.le_max' ((AnalyticNumberTheory.Sieve.unitResidues q).image
    (fun l => |standardPrimeAPError x q l|)) _
    (Finset.mem_image.mpr ⟨l, hl, rfl⟩)

noncomputable def standardPrimeAPPrefixMaxError (x q : ℕ) : ℝ :=
  ((range (x + 1)).image (fun y => standardPrimeAPMaxError y q)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

theorem standardPrimeAPMaxError_le_prefixMaxError (x q : ℕ) :
    standardPrimeAPMaxError x q ≤ standardPrimeAPPrefixMaxError x q := by
  unfold standardPrimeAPPrefixMaxError
  exact Finset.le_max'
    ((range (x + 1)).image (fun y => standardPrimeAPMaxError y q)) _
    (Finset.mem_image.mpr ⟨x, by simp, rfl⟩)

theorem standardPrimeAPMaxError_nonneg (x q : ℕ) :
    0 ≤ standardPrimeAPMaxError x q := by
  by_cases hS : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty
  · obtain ⟨l, hl⟩ := hS
    exact (abs_nonneg _).trans (abs_standardPrimeAPError_le_max hl)
  · simp [standardPrimeAPMaxError, hS]

theorem standardPrimeAPPrefixMaxError_nonneg (x q : ℕ) :
    0 ≤ standardPrimeAPPrefixMaxError x q :=
  (standardPrimeAPMaxError_nonneg x q).trans
    (standardPrimeAPMaxError_le_prefixMaxError x q)

theorem sum_standardPrimeAPMaxError_le_prefixMaxError
    (x : ℕ) (S : Finset ℕ) :
    (∑ q ∈ S, standardPrimeAPMaxError x q) ≤
      ∑ q ∈ S, standardPrimeAPPrefixMaxError x q := by
  exact Finset.sum_le_sum fun q _ => standardPrimeAPMaxError_le_prefixMaxError x q

theorem primesInAP_modEq_N_eq (N d : ℕ) :
    primesInAP N d (N % d) =
      ((Finset.range (N + 1)).filter
        (fun p => p.Prime ∧ p ≡ N [MOD d])).card := by
  simp only [primesInAP, Nat.ModEq, Nat.mod_mod]
  rfl

def StandardBombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, 2 ≤ N →
        ∑ q ∈ Finset.Icc 1 (LiuWeight.panModulusCutoff N B),
          standardPrimeAPPrefixMaxError N q ≤
            C * (N : ℝ) / Real.log N ^ A

theorem endpoint_bound (hBV : StandardBombieriVinogradov) :
    ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
        ∀ᶠ N : ℕ in atTop, 2 ≤ N →
          ∑ q ∈ Finset.Icc 1 (LiuWeight.panModulusCutoff N B),
            standardPrimeAPMaxError N q ≤
              C * (N : ℝ) / Real.log N ^ A := by
  intro A hA
  rcases hBV A hA with ⟨B, hB, C, hC, hprefix⟩
  refine ⟨B, hB, C, hC, ?_⟩
  filter_upwards [hprefix] with N hN
  intro hN₂
  exact (sum_standardPrimeAPMaxError_le_prefixMaxError N _).trans (hN hN₂)

end MathlibNt.SieveTheory.BombieriVinogradov
