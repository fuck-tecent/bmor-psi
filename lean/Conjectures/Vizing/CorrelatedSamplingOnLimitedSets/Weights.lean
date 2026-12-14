import Mathlib

open Finset
open scoped Classical

namespace LimitedRows

private theorem sum_fixed {α : Type} [Fintype α] [DecidableEq α] (p : Fin 3 → ℝ)
    (hp : ∑ a, p a = 1) (I : Finset α) (q : α → Fin 3) :
    (∑ f : α → Fin 3, if ∀ i ∈ I, f i = q i then ∏ i, p (f i) else 0) =
      ∏ i ∈ I, p (q i) := by
  let r (i : α) (a : Fin 3) := if i ∈ I then (if a = q i then p a else 0) else p a
  have hr (f : α → Fin 3) :
      (∏ i, r i (f i)) = if ∀ i ∈ I, f i = q i then ∏ i, p (f i) else 0 := by
    by_cases hf : ∀ i ∈ I, f i = q i
    · rw [ite_eq_left hf]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · simp [r, hi, hf i hi]
      · simp [r, hi]
    · rw [ite_eq_right hf]
      push Not at hf
      obtain ⟨i, hi, hfi⟩ := hf
      exact Finset.prod_eq_zero (mem_univ i) (by simp [r, hi, hfi])
  have hsum (i : α) : (∑ a, r i a) = if i ∈ I then p (q i) else 1 := by
    by_cases hi : i ∈ I <;> simp [r, hi, hp]
  simp_rw [← hr]
  rw [← Fintype.prod_sum r]
  simp_rw [hsum]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem weights (α : Type) [Fintype α] [DecidableEq α] {θ : ℝ} (hθ : 1 / 2 ≤ θ) (h1 : θ ≤ 1) :
    ∃ w : (α → Fin 3) → ℝ, (∀ f, 0 ≤ w f) ∧ (∑ f, w f) = 1 ∧
      (∀ i : α, ∀ a : Fin 3, a ≠ 0 → (∑ f, if f i = a then w f else 0) = 1 - θ) ∧
      (∀ i j : α, i ≠ j → ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
        (∑ f, if f i = a ∧ f j = b then w f else 0) = (1 - θ)^2) := by
  let p (a : Fin 3) := if a = 0 then 2 * θ - 1 else 1 - θ
  have hp : ∑ a, p a = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [p]
    ring
  have hp0 (a : Fin 3) : 0 ≤ p a := by
    dsimp [p]
    split <;> linarith
  refine ⟨fun f => ∏ i, p (f i), fun f => prod_nonneg (fun i _ => hp0 (f i)), ?_, ?_, ?_⟩
  · rw [← Fintype.prod_sum (fun _ : α => p)]
    simp [hp]
  · intro i a ha
    simpa [p, ha] using sum_fixed p hp ({i} : Finset α) (fun _ => a)
  · intro i j hij a b ha hb
    let q (k : α) := if k = i then a else b
    simpa [Finset.forall_mem_insert, q, hij, hij.symm, p, ha, hb, pow_two]
      using sum_fixed p hp ({i,j} : Finset α) q

end LimitedRows
