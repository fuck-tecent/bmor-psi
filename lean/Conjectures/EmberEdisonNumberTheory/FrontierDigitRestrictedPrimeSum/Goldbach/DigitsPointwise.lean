import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsPointwiseAuxSine

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DigitsPointwise (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open Goldbach.Digits

namespace DigitsPointwise

theorem digitSum_succ (hs : dg_split) (g b n : ℕ) (θ : ℝ) :
    digitSum g b (n + 1) θ = digitPoly g b θ * digitSum g b n ((g : ℝ) * θ) := by
  have h := hs g b 1 n θ
  rw [Nat.add_comm n 1, h.1, h.2, pow_one]

theorem norm_digitPoly_le_pred (hs : dg_split) (hd : dg_digits) (g b : ℕ) (hg : 2 ≤ g)
    (hb : b < g) (θ : ℝ) : ‖digitPoly g b θ‖ ≤ (g : ℝ) - 1 := by
  have h := (hd g b 1 hg hb).2.2.2 θ
  rw [(hs g b 0 0 θ).2, pow_one] at h
  exact h

theorem norm_digitSum_le_of_good (hs : dg_split) (hd : dg_digits) (g b : ℕ) (hg : 2 ≤ g)
    (hb : b < g) (c : ℝ) (hc : 0 ≤ c) :
    ∀ (n : ℕ) (θ : ℝ), (∃ j < n, ‖digitPoly g b ((g : ℝ) ^ j * θ)‖ ≤ c * ((g : ℝ) - 1)) →
      ‖digitSum g b n θ‖ ≤ c * ((g : ℝ) - 1) ^ n := by
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  intro n
  induction n with
  | zero =>
    rintro θ ⟨j, hj, -⟩
    exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    rintro θ ⟨j, hj, hjθ⟩
    rw [digitSum_succ hs, norm_mul]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have h1 : ‖digitPoly g b θ‖ ≤ c * ((g : ℝ) - 1) := by simpa using hjθ
      have h2 := (hd g b n hg hb).2.2.2 ((g : ℝ) * θ)
      calc ‖digitPoly g b θ‖ * ‖digitSum g b n ((g : ℝ) * θ)‖
          ≤ (c * ((g : ℝ) - 1)) * ((g : ℝ) - 1) ^ n :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hc hg1)
        _ = c * ((g : ℝ) - 1) ^ (n + 1) := by ring
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e1 : (g : ℝ) ^ (j' + 1) * θ = (g : ℝ) ^ j' * ((g : ℝ) * θ) := by ring
      rw [e1] at hjθ
      have h1 := ih ((g : ℝ) * θ) ⟨j', by omega, hjθ⟩
      have h2 := norm_digitPoly_le_pred hs hd g b hg hb θ
      calc ‖digitPoly g b θ‖ * ‖digitSum g b n ((g : ℝ) * θ)‖
          ≤ ((g : ℝ) - 1) * (c * ((g : ℝ) - 1) ^ n) :=
            mul_le_mul h2 h1 (norm_nonneg _) hg1
        _ = c * ((g : ℝ) - 1) ^ (n + 1) := by ring

theorem norm_digitSum_le_blocks (hs : dg_split) (hd : dg_digits) (g b q : ℕ) (hg : 43 ≤ g)
    (hb : b < g) (hq : 0 < q) :
    ∀ (n : ℕ) (θ : ℝ), (∀ j : ℕ, FarInt (1 / (q : ℝ)) ((g : ℝ) ^ j * θ)) →
      ‖digitSum g b n θ‖ ≤ ((g : ℝ) - 1) ^ n * (7 / 10 : ℝ) ^ (n / (Nat.log g q + 1)) := by
  have hg2 : 2 ≤ g := by omega
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro θ hθ
    by_cases hn : n < Nat.log g q + 1
    · rw [Nat.div_eq_of_lt hn, pow_zero, mul_one]
      exact (hd g b n hg2 hb).2.2.2 θ
    · have hn' : Nat.log g q + 1 ≤ n := not_lt.mp hn
      obtain ⟨n', rfl⟩ : ∃ n', n = (Nat.log g q + 1) + n' :=
        ⟨n - (Nat.log g q + 1), by omega⟩
      have hblock : ‖digitSum g b (Nat.log g q + 1) θ‖
          ≤ 7 / 10 * ((g : ℝ) - 1) ^ (Nat.log g q + 1) := by
        apply norm_digitSum_le_of_good hs hd g b hg2 hb (7 / 10) (by norm_num)
        obtain ⟨j, hj, hjf⟩ := exists_good_index g q hg2 hq θ hθ
        exact ⟨j, by omega, norm_digitPoly_le_of_far g b hg hb _ hjf⟩
      have hθ' : ∀ j : ℕ, FarInt (1 / (q : ℝ))
          ((g : ℝ) ^ j * ((g : ℝ) ^ (Nat.log g q + 1) * θ)) := by
        intro j
        have h := hθ (j + (Nat.log g q + 1))
        rwa [pow_add, mul_assoc] at h
      have hrest := ih n' (by omega) _ hθ'
      have hdiv : (Nat.log g q + 1 + n') / (Nat.log g q + 1)
          = n' / (Nat.log g q + 1) + 1 := Nat.add_div_left _ (Nat.succ_pos _)
      rw [(hs g b (Nat.log g q + 1) n' θ).1, norm_mul, hdiv]
      calc ‖digitSum g b (Nat.log g q + 1) θ‖
            * ‖digitSum g b n' ((g : ℝ) ^ (Nat.log g q + 1) * θ)‖
          ≤ (7 / 10 * ((g : ℝ) - 1) ^ (Nat.log g q + 1))
            * (((g : ℝ) - 1) ^ n' * (7 / 10 : ℝ) ^ (n' / (Nat.log g q + 1))) :=
            mul_le_mul hblock hrest (norm_nonneg _)
              (mul_nonneg (by norm_num) (pow_nonneg hg1 _))
        _ = ((g : ℝ) - 1) ^ (Nat.log g q + 1 + n')
            * (7 / 10 : ℝ) ^ (n' / (Nat.log g q + 1) + 1) := by ring

end DigitsPointwise

theorem dg_pointwise_of (hs : dg_split) (hd : dg_digits) : dg_pointwise := by
  intro g b k q h hg hb hsq hqg hc
  have hg2 : 2 ≤ g := by omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    linarith
  have hmain := DigitsPointwise.norm_digitSum_le_blocks hs hd g b q hg hb hq0 k ((h : ℝ) / q)
    (DigitsPointwise.farInt_pow_mul g q h hsq hqg hc)
  refine hmain.trans ?_
  have hdiv : k / (Nat.log g q + 2) ≤ k / (Nat.log g q + 1) :=
    Nat.div_le_div_left (by omega) (by omega)
  have hpow : (7 / 10 : ℝ) ^ (k / (Nat.log g q + 1)) ≤ (7 / 10 : ℝ) ^ (k / (Nat.log g q + 2)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hg1 k)

end Goldbach
