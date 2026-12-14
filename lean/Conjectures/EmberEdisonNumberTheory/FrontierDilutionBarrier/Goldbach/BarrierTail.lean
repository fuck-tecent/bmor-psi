import Conjectures.EmberEdisonNumberTheory.FrontierDilutionBarrier.Goldbach.BarrierDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.BarrierTail (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

theorem barrier_tail_aux_one (hH : barrier_hoeffding) (N : ℕ) (hN : 2 ≤ N) (y : ℕ)
    (X : Fin N → Fin 6 → ℝ) (b : Fin N → ℝ)
    (hX : ∀ i, ∑ k, X i k = 0) (hb : ∀ i k, |X i k| ≤ b i)
    (hV : ∑ i, b i ^ 2 ≤ 12 * ((y : ℝ) + 1) * Real.log N) :
    ((univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ ∑ i, X i (σ i)).card : ℝ) ≤
      (6 : ℝ) ^ N / (N : ℝ) ^ 6 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hV0 : 0 < 12 * ((y : ℝ) + 1) * Real.log N := by positivity
  have ht0 : 0 ≤ 12 * Real.sqrt ((y : ℝ) + 1) * Real.log N := by positivity
  refine (hH N X b (12 * ((y : ℝ) + 1) * Real.log N)
    (12 * Real.sqrt ((y : ℝ) + 1) * Real.log N) hX hb hV hV0 ht0).trans (le_of_eq ?_)
  have hsq : Real.sqrt ((y : ℝ) + 1) ^ 2 = (y : ℝ) + 1 := Real.sq_sqrt hy1.le
  have hfrac : -((12 * Real.sqrt ((y : ℝ) + 1) * Real.log N) ^ 2) /
      (2 * (12 * ((y : ℝ) + 1) * Real.log N)) = -(6 * Real.log N) := by
    rw [neg_div, neg_inj, div_eq_iff (by positivity)]
    linear_combination (144 * Real.log N ^ 2) * hsq
  have hexp6 : Real.exp (6 * Real.log N) = (N : ℝ) ^ 6 := by
    have h := Real.exp_nat_mul (Real.log N) 6
    rw [Real.exp_log hN0] at h
    simpa using h
  rw [hfrac, Real.exp_neg, hexp6, div_eq_mul_inv]

theorem barrier_tail_aux_abs (hH : barrier_hoeffding) (N : ℕ) (hN : 2 ≤ N) (y : ℕ)
    (X : Fin N → Fin 6 → ℝ) (b : Fin N → ℝ)
    (hX : ∀ i, ∑ k, X i k = 0) (hb : ∀ i k, |X i k| ≤ b i)
    (hV : ∑ i, b i ^ 2 ≤ 12 * ((y : ℝ) + 1) * Real.log N) :
    ((univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ |∑ i, X i (σ i)|).card : ℝ) ≤
      2 * ((6 : ℝ) ^ N / (N : ℝ) ^ 6) := by
  have h1 := barrier_tail_aux_one hH N hN y X b hX hb hV
  have h2 := barrier_tail_aux_one hH N hN y (fun i k => -X i k) b
    (fun i => by simp [Finset.sum_neg_distrib, hX i]) (fun i k => by simpa using hb i k) hV
  have hsub : (univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ |∑ i, X i (σ i)|) ⊆
      (univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ ∑ i, X i (σ i)) ∪
      (univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ ∑ i, -X i (σ i)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_union, Finset.sum_neg_distrib] at hσ ⊢
    rcases le_abs.mp hσ with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcast := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hcast
  linarith

theorem barrier_tail_of : barrier_hoeffding → barrier_decompose → barrier_tail := by
  intro hH hD N hN c hc y hy
  have hcr : ∀ n, |(c n).re| ≤ 1 := fun n => (Complex.abs_re_le_norm (c n)).trans (hc n)
  have hci : ∀ n, |(c n).im| ≤ 1 := fun n => (Complex.abs_im_le_norm (c n)).trans (hc n)
  obtain ⟨Xr, br, dr, hXr, hbr, hVr, hdr, hsr⟩ := hD N hN (fun n => (c n).re) hcr y hy
  obtain ⟨Xi, bi, di, hXi, hbi, hVi, hdi, hsi⟩ := hD N hN (fun n => (c n).im) hci y hy
  have h1 := barrier_tail_aux_abs hH N hN y Xr br hXr hbr hVr
  have h2 := barrier_tail_aux_abs hH N hN y Xi bi hXi hbi hVi
  have hre : ∀ σ : Fin N → Fin 6,
      (barrierDev (barrierWeight N σ) c y).re = ∑ i, Xr i (σ i) + dr := by
    intro σ
    rw [← hsr σ]
    unfold barrierDev
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun n _ => Complex.re_ofReal_mul _ _)
  have him : ∀ σ : Fin N → Fin 6,
      (barrierDev (barrierWeight N σ) c y).im = ∑ i, Xi i (σ i) + di := by
    intro σ
    rw [← hsi σ]
    unfold barrierDev
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl (fun n _ => Complex.im_ofReal_mul _ _)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hs1 : 1 ≤ Real.sqrt ((y : ℝ) + 1) := by
    rw [Real.one_le_sqrt]
    have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    linarith
  have hsL := mul_nonneg (sub_nonneg.mpr hs1) hL.le
  have hsub : (univ.filter fun σ : Fin N → Fin 6 =>
        barrierBound N y < ‖barrierDev (barrierWeight N σ) c y‖) ⊆
      (univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ |∑ i, Xr i (σ i)|) ∪
      (univ.filter fun σ : Fin N → Fin 6 =>
        12 * Real.sqrt ((y : ℝ) + 1) * Real.log N ≤ |∑ i, Xi i (σ i)|) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_union] at hσ ⊢
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨hr, hi⟩ := hcon
    have hnorm := Complex.norm_le_abs_re_add_abs_im (barrierDev (barrierWeight N σ) c y)
    rw [hre σ, him σ] at hnorm
    have e1 := abs_add_le (∑ i, Xr i (σ i)) dr
    have e2 := abs_add_le (∑ i, Xi i (σ i)) di
    unfold barrierBound at hσ
    linarith
  have hcast := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hcast
  calc _ ≤ _ := hcast
    _ ≤ 2 * ((6 : ℝ) ^ N / (N : ℝ) ^ 6) + 2 * ((6 : ℝ) ^ N / (N : ℝ) ^ 6) := add_le_add h1 h2
    _ = 4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6 := by ring

end Goldbach
