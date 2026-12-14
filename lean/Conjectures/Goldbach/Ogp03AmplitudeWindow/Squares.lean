import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Point

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


def bad (P : Finset ℕ) (n : ℕ) : ℝ := if simple P n then 0 else 1

lemma bad_nn (P : Finset ℕ) (n : ℕ) : 0 ≤ bad P n := by
  unfold bad
  split <;> simp

lemma bad_le (P : Finset ℕ) (n : ℕ) :
    bad P n ≤ ∑ p ∈ P, if p^2 ∣ n then (1:ℝ) else 0 := by
  unfold bad
  split
  · exact sum_nonneg fun _ _ => by split <;> simp
  next h =>
    unfold simple at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    exact (show (1:ℝ) ≤ if p^2 ∣ n then 1 else 0 by simp [hd]).trans
      (single_le_sum (f:=fun p:ℕ => if p^2 ∣ n then (1:ℝ) else 0) (fun _ _ => by split <;> simp) hp)

lemma bad_sum {P S : Finset ℕ} {N : ℕ} {Z : ℝ} (hZ : 4 ≤ Z)
    (hp : ∀ p ∈ P, Z ≤ (p:ℝ)) (hs : ∀ n ∈ S, 0 < n ∧ n ≤ N) :
    (∑ n ∈ S, bad P n) ≤ N * (2/Z) := by
  refine (sum_le_sum (s:=S) (fun n _ => bad_le P n)).trans ?_
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (ChowlaLiouvilleTop.sum_inv_sq_tail_le P hZ hp) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,mul_one]
  have hsub : S.filter (fun n => p^2 ∣ n) ⊆
      (range N.succ).filter (fun n => n ≠ 0 ∧ p^2 ∣ n) := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := hs n hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl.ne',hd⟩
  have hcard := card_le_card hsub
  rw [Nat.card_multiples'] at hcard
  refine ((Nat.cast_le (α:=ℝ)).mpr hcard).trans ?_
  have hi := Nat.cast_div_le (m:=N) (n:=p^2) (α:=ℝ)
  rw [Nat.cast_pow] at hi
  exact hi

lemma bad_shift {P S : Finset ℕ} {N h : ℕ} {Z : ℝ} (hZ : 4 ≤ Z)
    (hp : ∀ p ∈ P, Z ≤ (p:ℝ)) (hs : ∀ n ∈ S, 0 < n ∧ n+h ≤ N) :
    (∑ n ∈ S, (bad P n + bad P (n+h))) ≤ 2 * (N * (2/Z)) := by
  rw [sum_add_distrib,two_mul]
  refine add_le_add (bad_sum hZ hp fun n hn => ⟨(hs n hn).1,by have := (hs n hn).2; omega⟩) ?_
  have hi : Set.InjOn (fun n : ℕ => n+h) ↑S := fun _ _ _ _ hh => Nat.add_right_cancel hh
  rw [← sum_image (f:=bad P) hi]
  refine bad_sum hZ hp fun n hn => ?_
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  have hx := hs m hm
  exact ⟨by omega,hx.2⟩
end Ogp.Amp
