import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ACInputAux1 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.ACInput

open Finset
open scoped Pointwise

theorem card_three_sub_two_le {B : Finset ℤ} (hB : B.Nonempty) {D : ℝ}
    (hD : ((B - B).card : ℝ) ≤ D * (B.card : ℝ)) :
    (((B + B + B) - (B + B)).card : ℝ) ≤ D ^ 5 * (B.card : ℝ) := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 3 2
  rw [three'_nsmul, two_nsmul] at h
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have h2 : (((B + B + B) - (B + B)).card : ℝ) ≤
      (((B - B).card : ℝ) / (B.card : ℝ)) ^ 5 * (B.card : ℝ) := by
    have h1 := NNRat.cast_mono (K := ℝ) h
    push_cast at h1
    exact h1
  have hq : ((B - B).card : ℝ) / (B.card : ℝ) ≤ D := by
    rw [div_le_iff₀ hBpos]; exact hD
  have hq0 : 0 ≤ ((B - B).card : ℝ) / (B.card : ℝ) := by positivity
  exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 5) hBpos.le)

theorem sum_card_ge {B T : Finset ℤ} {a₀ d : ℤ} {H : ℕ}
    (hT : ∀ j : ℕ, j < H → ∀ b ∈ B, b - (a₀ + d * (j : ℤ)) ∈ T) :
    H * B.card ≤
      ∑ t ∈ T, ((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card := by
  calc H * B.card = ∑ _j ∈ range H, B.card := by simp
    _ ≤ ∑ j ∈ range H, (T.filter (fun t : ℤ => t + a₀ + d * (j : ℤ) ∈ B)).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine Finset.card_le_card_of_injOn (fun b : ℤ => b - (a₀ + d * (j : ℤ))) ?_ ?_
        · intro b hb
          have hb' : b ∈ B := hb
          have h1 : b - (a₀ + d * (j : ℤ)) ∈ T := hT j (Finset.mem_range.1 hj) b hb'
          have h2 : b - (a₀ + d * (j : ℤ)) + a₀ + d * (j : ℤ) ∈ B := by
            have e : b - (a₀ + d * (j : ℤ)) + a₀ + d * (j : ℤ) = b := by ring
            rw [e]; exact hb'
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1, h2⟩)
        · intro b₁ _ b₂ _ h
          simpa using h
    _ = ∑ t ∈ T, ((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm

theorem exists_dense_translate {B : Finset ℤ} (hB : B.Nonempty) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ((B - B).card : ℝ) ≤ D * (B.card : ℝ)) (a₀ d : ℤ) (H : ℕ)
    (hP : ∀ j : ℕ, j < H → a₀ + d * (j : ℤ) ∈ (B + B) - (B + B)) :
    ∃ z : ℤ, (H : ℝ) ≤
      D ^ 5 * (((range H).filter (fun j : ℕ => z + d * (j : ℤ) ∈ B)).card : ℝ) := by
  have hTne : ((B + B + B) - (B + B)).Nonempty := ((hB.add hB).add hB).sub (hB.add hB)
  have hTcard := card_three_sub_two_le hB hD
  have hmem : ∀ j : ℕ, j < H → ∀ b ∈ B,
      b - (a₀ + d * (j : ℤ)) ∈ (B + B + B) - (B + B) := by
    intro j hj b hb
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.1 (hP j hj)
    have e : b - (a₀ + d * (j : ℤ)) = (y + b) - x := by rw [← hxy]; ring
    rw [e]
    exact Finset.sub_mem_sub (Finset.add_mem_add hy hb) hx
  have hsum := sum_card_ge (B := B) (a₀ := a₀) (d := d) (H := H) hmem
  have hsumR : (H : ℝ) * (B.card : ℝ) ≤ ∑ t ∈ (B + B + B) - (B + B),
      (((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card : ℝ) := by
    exact_mod_cast hsum
  have hle : ∑ _t ∈ (B + B + B) - (B + B), (H : ℝ) ≤ ∑ t ∈ (B + B + B) - (B + B),
      D ^ 5 * (((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc ((((B + B + B) - (B + B)).card : ℝ)) * (H : ℝ)
        ≤ (D ^ 5 * (B.card : ℝ)) * (H : ℝ) :=
          mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg H)
      _ = D ^ 5 * ((H : ℝ) * (B.card : ℝ)) := by ring
      _ ≤ D ^ 5 * ∑ t ∈ (B + B + B) - (B + B),
            (((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsumR (pow_nonneg hD0 5)
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hTne hle
  exact ⟨t + a₀, ht⟩

theorem exists_translate_of_homogeneous {S : Finset ℤ} {d : ℤ} {L : ℕ} (hLd : L = 0 ∨ d ≠ 0)
    (hmem : ∀ j : ℤ, |j| ≤ (L : ℤ) → j * d ∈ S) :
    ∃ a₀ d' : ℤ, d' ≠ 0 ∧ ∀ j : ℕ, j < 2 * L + 1 → a₀ + d' * (j : ℤ) ∈ S := by
  by_cases hd : d = 0
  · have hL : L = 0 := hLd.resolve_right (fun h => h hd)
    subst hL
    refine ⟨0, 1, one_ne_zero, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h := hmem 0 (by simp)
    simpa using h
  · refine ⟨-(L : ℤ) * d, d, hd, ?_⟩
    intro j hj
    have h := hmem ((j : ℤ) - (L : ℤ)) (by rw [abs_le]; constructor <;> omega)
    have e : -(L : ℤ) * d + d * (j : ℤ) = ((j : ℤ) - (L : ℤ)) * d := by ring
    rw [e]
    exact h

end Goldbach.ACInput
