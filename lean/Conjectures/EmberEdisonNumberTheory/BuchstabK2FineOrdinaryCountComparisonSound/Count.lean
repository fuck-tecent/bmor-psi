import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryArith.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertArith
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching). Adapted for Goldbach Proofs.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean
-/

/-! Soundness of the decimal-scaled count comparison. -/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

lemma checkSciCount18_sound {c : ℕ} {h : SciHi18}
    (hok : checkSciCount18 c h = true) :
    SciHi18.MemUpper (c : ℝ) h := by
  unfold checkSciCount18 at hok
  by_cases hm : 0 ≤ h.mant
  · have hmb : bleInt 0 h.mant = true := by rw [bleInt_eq]; exact decide_eq_true hm
    rw [hmb] at hok
    simp only [↓reduceIte] at hok
    refine ⟨hm, ?_⟩
    unfold SciHi18.val
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have htoNat : ((h.mant.toNat : ℕ) : ℝ) = (h.mant : ℝ) := by
      have : (h.mant.toNat : ℤ) = h.mant := Int.toNat_of_nonneg hm
      exact_mod_cast this
    by_cases he : 0 ≤ h.exp10
    · have heb : bleInt 0 h.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true he
      rw [heb] at hok
      simp only [↓reduceIte, Nat.ble_eq] at hok
      have hR : (c : ℝ) ≤ ((h.mant.toNat : ℕ) : ℝ) * (10 : ℝ) ^ h.exp10.toNat := by
        exact_mod_cast hok
      have he_eq : (h.exp10.toNat : ℤ) = h.exp10 := Int.toNat_of_nonneg he
      rw [htoNat, ← zpow_natCast, he_eq] at hR
      exact hR
    · have heb : bleInt 0 h.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false he
      rw [heb] at hok
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hok
      have hR : (c : ℝ) * (10 : ℝ) ^ (-h.exp10).toNat ≤ ((h.mant.toNat : ℕ) : ℝ) := by
        exact_mod_cast hok
      have hneg : ((-h.exp10).toNat : ℤ) = -h.exp10 := Int.toNat_of_nonneg (by lia)
      have hpow : (10 : ℝ) ^ h.exp10 = ((10 : ℝ) ^ (-h.exp10).toNat)⁻¹ := by
        calc (10 : ℝ) ^ h.exp10 = (10 : ℝ) ^ (-((-h.exp10).toNat : ℤ)) := by congr 1; linarith [hneg]
          _ = ((10 : ℝ) ^ (-h.exp10).toNat)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 _)]
      rwa [htoNat] at hR
  · have hmb : bleInt 0 h.mant = false := by rw [bleInt_eq]; exact decide_eq_false hm
    rw [hmb] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
