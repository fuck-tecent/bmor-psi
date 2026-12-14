import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SieveRangePiecesAuxModes

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.SieveRangePiecesModeHelpers (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.SieveRangePieces
open Finset
open scoped Classical
noncomputable section

theorem mode_pos (N j : ℕ) (hj : j ≤ U_N N) : 0 < modeWeight N j := by
  unfold modeWeight
  rw [← Nat.cast_sub hj, ← Nat.cast_min]
  positivity

theorem least_le {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) :
    srLeast X n ≤ Y X + 1 := by
  unfold srLeast
  split_ifs
  · rfl
  · exact (Nat.minFac_le hn).trans (by omega)

theorem phi_eq_cmp {X n v : ℕ} (hn : 1 ≤ n) (hv : v ≤ Y X + 1) :
    (srPhi v n : ℂ) = if v ≤ srLeast X n then 1 else 0 := by
  by_cases hn1 : n = 1
  · simp [hn1, srPhi, srLeast, hv]
  have hmin : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd _, by omega⟩
  have he : (∀ q ∈ n.primeFactors, v ≤ q) ↔ v ≤ n.minFac := by
    refine ⟨fun h => h _ hmin, fun h q hq => h.trans ?_⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.minFac_le_of_dvd hp.two_le hd
  simp only [srPhi, srLeast, if_neg hn1, show 0 < n from hn, true_and, he]
  split_ifs <;> norm_num

theorem modes_log {X V : ℕ} (hX : 3 ≤ X) (hV : 0 < V) (hle : V ≤ srCmpMod X) :
    6 * (1 + Real.log V) ≤ 12 * L X := by
  have hx : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hg : (srCmpMod X : ℝ) ≤ (2 * x X) ^ 2 := by
    unfold srCmpMod Y x at *
    push_cast
    nlinarith only [hx, sq_nonneg ((X : ℝ) - 3)]
  have hl := Real.log_le_log (Nat.cast_pos.mpr hV) ((Nat.cast_le.mpr hle).trans hg)
  rw [Real.log_pow] at hl
  unfold L
  norm_num at hl
  linarith only [hl]
end
end Goldbach.SieveRangePieces
