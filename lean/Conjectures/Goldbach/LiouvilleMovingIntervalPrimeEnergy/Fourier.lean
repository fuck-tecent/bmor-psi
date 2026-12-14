import Mathlib

namespace MovingPrime

open Finset AddChar ZMod
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ} [NeZero N]

private def tr (X : ℕ) (f : ℕ → ℂ) (k : ZMod N) : ℂ :=
  ∑ p ∈ Icc 1 X, f p * stdAddChar ((p : ZMod N) * k)

private lemma mono_char (k : ZMod N) (m : ℕ) :
    stdAddChar ((m:ZMod N) * k) =
    Complex.exp (2 * Real.pi * Complex.I * (((m:ℝ) * ((k.val:ℝ)/N) : ℝ):ℂ)) := by
  have h : (m:ZMod N) * k = (((m:ℤ) * (k.val:ℤ):ℤ):ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private lemma orth (p m : ℕ) (hp : p < N) (hm : m < N) :
    (∑ k : ZMod N, stdAddChar ((p:ZMod N) * k) * conj (stdAddChar ((m:ZMod N) * k))) =
      if p = m then (N:ℂ) else 0 := by
  have h1 (t : ZMod N) : ∑ i, stdAddChar (t * i) = if t = 0 then ↑N else 0 := by
    split_ifs with h
    · simp only [h, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)
  have h2 (x : ZMod N) : conj (stdAddChar x) = stdAddChar (-x) := by
    rw [stdAddChar_apply, stdAddChar_apply, ← Circle.coe_inv_eq_conj, map_neg_eq_inv]
  have h3 : (p:ZMod N) - m = 0 ↔ p = m := by
    rw [sub_eq_zero]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    simpa only [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hm] using
      congrArg ZMod.val eq
  simp only [h2, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, h1, h3]

private lemma energy (X : ℕ) (lt : X < N) (f : ℕ → ℂ) :
    (∑ k : ZMod N, ‖tr X f k‖^2) = (N:ℝ) * ∑ p ∈ Icc 1 X, ‖f p‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', tr, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  have pl : p < N := lt_of_le_of_lt (mem_Icc.mp hp).2 lt
  rw [sum_eq_single_of_mem p hp]
  · have h := orth p p pl pl
    simp only [ite_true] at h
    calc
      _ = f p * conj (f p) *
          ∑ k : ZMod N, stdAddChar ((p:ZMod N) * k) * conj (stdAddChar ((p:ZMod N) * k)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [h]; ring
  · intro m hm ne
    have h := orth m p (lt_of_le_of_lt (mem_Icc.mp hm).2 lt) pl
    rw [ite_eq_right ne] at h
    calc
      _ = f m * conj (f p) *
          ∑ k : ZMod N, stdAddChar ((m:ZMod N) * k) * conj (stdAddChar ((p:ZMod N) * k)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [h,mul_zero]

private def conv (X : ℕ) (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 X).filter (fun p => p < n ∧ n-p ≤ X), f p * g (n-p)

private lemma tr_conv (X : ℕ) (f g : ℕ → ℂ) (k : ZMod N) :
    tr (2*X) (conv X f g) k = tr X f k * tr X g k := by
  unfold tr conv
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter, Finset.mul_sum]
  refine sum_bij' (fun n _ => n-p) (fun m _ => p+m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter,mem_Icc] at hn ⊢
    omega
  · intro m hm
    simp only [mem_Icc,mem_filter] at hp hm ⊢
    omega
  · intro n hn
    simp only [mem_filter,mem_Icc] at hn
    omega
  · intro m _
    omega
  · intro n hn
    have e : (n:ZMod N) = p + ((n-p:ℕ):ZMod N) := by
      rw [← Nat.cast_add,Nat.add_sub_of_le (mem_filter.mp hn).2.1.le]
    rw [e,add_mul,map_add_eq_mul]
    ring

theorem fourier (X : ℕ) (f g : ℕ → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (B : ℝ) (hg : ∀ α : ℝ, ‖∑ m ∈ Finset.Icc 1 X, g m *
      Complex.exp (2 * Real.pi * Complex.I * (((m:ℝ)*α:ℝ):ℂ))‖ ≤ B) :
    (∑ n ∈ Finset.Icc 1 (2*X), ‖∑ p ∈ (Finset.Icc 1 X).filter
      (fun p => p < n ∧ n-p ≤ X), f p * g (n-p)‖^2) ≤ (X:ℝ) * B^2 := by
  let M := 2*X+1
  have pos : 0 < M := Nat.succ_pos _
  let : NeZero M := ⟨pos.ne'⟩
  have bound (k : ZMod M) : ‖tr X g k‖ ≤ B := by
    unfold tr
    simp only [mono_char]
    exact hg _
  have sf : ∑ p ∈ Icc 1 X, ‖f p‖^2 ≤ (X:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ Icc 1 X, (1:ℝ)^2 :=
        Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hf p) _
      _ = _ := by simp
  change ∑ n ∈ Icc 1 (2*X), ‖conv X f g n‖^2 ≤ _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by exact_mod_cast pos)
  rw [← energy (2*X) (show 2*X < M by exact Nat.lt_succ_self _)]
  calc
    _ ≤ ∑ k : ZMod M, ‖tr X f k‖^2 * B^2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [tr_conv,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound k) _)
        (sq_nonneg _)
    _ = (M:ℝ) * (∑ p ∈ Icc 1 X, ‖f p‖^2) * B^2 := by
      rw [← Finset.sum_mul,energy X (show X < M by unfold M; omega)]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sf (Nat.cast_nonneg M))
        (sq_nonneg _)

end
end MovingPrime

