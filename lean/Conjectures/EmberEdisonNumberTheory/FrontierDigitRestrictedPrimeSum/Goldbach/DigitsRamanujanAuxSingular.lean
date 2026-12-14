import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DigitsRamanujanAuxSingular (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Digits
namespace Ram

lemma card_coprime_window (g N : ℕ) (hgN : g ≤ N) :
    ((range g).filter (fun l => Nat.Coprime (N - l) g)).card = Nat.totient g := by
  rw [← Nat.filter_coprime_Ico_eq_totient g (N + 1 - g)]
  have hsum : N + 1 - g + g = N + 1 := by omega
  rw [hsum]
  refine Finset.card_nbij' (fun l => N - l) (fun x => N - x) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hl ⊢
    exact ⟨⟨by omega, by omega⟩, Nat.coprime_comm.mp hl.2⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx ⊢
    have hxx : N - (N - x) = x := by omega
    exact ⟨by omega, by rw [hxx]; exact Nat.coprime_comm.mp hx.2⟩
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl
    show N - (N - l) = l
    omega
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
    show N - (N - x) = x
    omega

lemma totient_le_card_erase (g b N : ℕ) (hgN : g ≤ N) :
    Nat.totient g ≤
      ((((range g).erase b).filter (fun l => Nat.Coprime (N - l) g)).card) + 1 := by
  rw [Finset.filter_erase]
  have h := Finset.pred_card_le_card_erase
    (s := (range g).filter (fun l => Nat.Coprime (N - l) g)) (a := b)
  rw [card_coprime_window g N hgN] at h
  omega

lemma real_ineq (g φ c : ℝ) (hg : 3 ≤ g) (hφ : 2 ≤ φ) (hc : φ ≤ c + 1) :
    1 / 2 ≤ g / φ * c / (g - 1) := by
  have hφ0 : 0 < φ := by linarith
  have hg1 : 0 < g - 1 := by linarith
  rw [div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
  nlinarith

end Ram
end Digits

end Goldbach
