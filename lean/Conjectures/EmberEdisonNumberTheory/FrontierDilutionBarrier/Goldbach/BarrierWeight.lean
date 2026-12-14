import Conjectures.EmberEdisonNumberTheory.FrontierDilutionBarrier.Goldbach.BarrierDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.BarrierWeight (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace BarrierWeightAux

lemma primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  unfold primeLog
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl 0

lemma primeLog_of_prime {n : ℕ} (h : n.Prime) : primeLog n = Real.log n := by
  unfold primeLog
  rw [if_pos h]

lemma support_of_ne_zero {N : ℕ} {σ : Fin N → Fin 6} {n : ℕ}
    (h : barrierWeight N σ n ≠ 0) : n < N ∧ n.Prime ∧ 2 * n ≠ N := by
  by_contra hc
  apply h
  unfold barrierWeight
  rw [if_neg hc]

lemma paired_of_ne_zero {N : ℕ} {σ : Fin N → Fin 6} {n : ℕ}
    (h : barrierWeight N σ n ≠ 0) (hp : (N - n).Prime) :
    barrierChoice N σ (min n (N - n)) % 3 = (if n ≤ N - n then 0 else 1) := by
  have hs := support_of_ne_zero h
  by_contra hc
  apply h
  unfold barrierWeight
  rw [if_pos hs, if_pos hp, if_neg hc]

end BarrierWeightAux

open BarrierWeightAux

theorem barrier_weight_basic_of : barrier_weight_basic := by
  intro N σ
  unfold IsBarrierWeight
  refine ⟨?_, ?_, ?_⟩
  ·
    intro n hn
    obtain ⟨h1, h2, -⟩ := support_of_ne_zero hn
    exact ⟨h2, h1⟩
  ·
    intro n
    by_cases hs : n < N ∧ n.Prime ∧ 2 * n ≠ N
    · have hpr : n.Prime := hs.2.1
      rw [primeLog_of_prime hpr]
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      unfold barrierWeight
      rw [if_pos hs]
      split_ifs <;> constructor <;> linarith
    · unfold barrierWeight
      rw [if_neg hs]
      exact ⟨le_refl 0, by linarith [primeLog_nonneg n]⟩
  ·
    intro a b hab
    by_contra hne
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
    have hNa : N - a = b := by omega
    have hNb : N - b = a := by omega
    obtain ⟨-, hap, h2a⟩ := support_of_ne_zero ha
    obtain ⟨-, hbp, -⟩ := support_of_ne_zero hb
    have pa := paired_of_ne_zero ha (by rw [hNa]; exact hbp)
    have pb := paired_of_ne_zero hb (by rw [hNb]; exact hap)
    rw [hNa] at pa
    rw [hNb, min_comm b a] at pb
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h.le] at pa
      rw [if_neg (not_le.mpr h)] at pb
      omega
    · subst h
      omega
    · rw [if_neg (not_le.mpr h)] at pa
      rw [if_pos h.le] at pb
      omega

end Goldbach
