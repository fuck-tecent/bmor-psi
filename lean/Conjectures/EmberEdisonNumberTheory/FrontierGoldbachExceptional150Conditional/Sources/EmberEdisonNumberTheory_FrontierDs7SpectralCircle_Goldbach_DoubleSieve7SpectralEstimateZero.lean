import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7SpectralCircle_Goldbach_DoubleSieve7SpectralEstimateRamanujan

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7SpectralEstimateZero (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7

open Finset

noncomputable section

def reducedModulusAverage (M R : ℕ) (f d : ℤ) (W : ℕ → ℂ) : ℂ :=
  ∑ h ∈ Icc 1 M, if hh : h = 0 then 0 else
    let _ : NeZero h := ⟨hh⟩
    if h.Coprime R then W h * reducedKloosterman (h := h) R f d else 0

private theorem norm_reducedModulusAverage_le {M R : ℕ} {f d : ℤ} {W : ℕ → ℂ} {U : ℝ}
    (hU : 0 ≤ U) (hW : ∀ h ∈ Icc 1 M, ‖W h‖ ≤ U) {B : ℕ → ℝ}
    (hB₀ : ∀ h, 0 ≤ B h)
    (hB : ∀ h [NeZero h], h.Coprime R → ‖reducedKloosterman (h := h) R f d‖ ≤ B h) :
    ‖reducedModulusAverage M R f d W‖ ≤ U * ∑ h ∈ Icc 1 M, B h := by
  unfold reducedModulusAverage
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun h hh => ?_
  have hp := (mem_Icc.mp hh).1
  have hne : h ≠ 0 := by omega
  let : NeZero h := ⟨hne⟩
  rw [dif_neg hne]
  by_cases hc : h.Coprime R
  · rw [if_pos hc, norm_mul]
    exact mul_le_mul (hW h hh) (hB h hc) (norm_nonneg _) hU
  · rw [if_neg hc, norm_zero]
    exact mul_nonneg hU (hB₀ h)

theorem reducedModulusAverage_zero_zero_le {M R : ℕ} {W : ℕ → ℂ} {U : ℝ}
    (hU : 0 ≤ U) (hW : ∀ h ∈ Icc 1 M, ‖W h‖ ≤ U) :
    ‖reducedModulusAverage M R 0 0 W‖ ≤ U * (M : ℝ) ^ 2 := by
  refine (norm_reducedModulusAverage_le hU hW (B := fun h => (h : ℝ)) (fun _ => by positivity) ?_).trans ?_
  · intro h _ _
    rw [reducedKloosterman_zeroDeterminant, ramanujanCharacter_zero, Complex.norm_natCast]
    exact Nat.cast_le.mpr (Nat.totient_le _)
  · apply mul_le_mul_of_nonneg_left _ hU
    calc
      _ ≤ ∑ _h ∈ Icc 1 M, (M : ℝ) := sum_le_sum (fun h hh => Nat.cast_le.mpr (mem_Icc.mp hh).2)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, pow_two]

theorem reducedModulusAverage_zeroDeterminant_le {M R : ℕ} {f : ℤ} {W : ℕ → ℂ} {U : ℝ}
    (hf : f ≠ 0) (hU : 0 ≤ U) (hW : ∀ h ∈ Icc 1 M, ‖W h‖ ≤ U) :
    ‖reducedModulusAverage M R f 0 W‖ ≤ U * ((M : ℝ) * (f.natAbs.divisors.card : ℝ)) := by
  refine (norm_reducedModulusAverage_le hU hW (commonDivisorWeight_nonneg · _) ?_).trans
    (mul_le_mul_of_nonneg_left (sum_commonDivisorWeight_le M f.natAbs) hU)
  intro h _ _
  rw [reducedKloosterman_zeroDeterminant]
  exact norm_ramanujanCharacter_le hf

theorem reducedModulusAverage_zeroFrequency_le {M R : ℕ} {d : ℤ} {W : ℕ → ℂ} {U : ℝ}
    (hd : d ≠ 0) (hU : 0 ≤ U) (hW : ∀ h ∈ Icc 1 M, ‖W h‖ ≤ U) :
    ‖reducedModulusAverage M R 0 d W‖ ≤ U * ((M : ℝ) * (d.natAbs.divisors.card : ℝ)) := by
  refine (norm_reducedModulusAverage_le hU hW (commonDivisorWeight_nonneg · _) ?_).trans
    (mul_le_mul_of_nonneg_left (sum_commonDivisorWeight_le M d.natAbs) hU)
  intro h _ hc
  rw [reducedKloosterman_zeroFrequency hc.symm]
  exact norm_ramanujanCharacter_le hd

end

end Goldbach.DS7
