import Mathlib

open Finset
open scoped BigOperators ComplexConjugate

private theorem sum_powers_eq_zero {m : ℕ} {z : ℂ} (hm : z ^ m = 1) (hz : z ≠ 1) :
    ∑ k ∈ range m, z ^ k = 0 := by
  rw [geom_sum_eq hz, hm, sub_self, zero_div]

private theorem weighted_sum_powers {m : ℕ} {z : ℂ} (hm : z ^ m = 1) (hz : z ≠ 1) :
    ∑ k ∈ range m, (k : ℂ) * z ^ k = (m : ℂ) / (z - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hz)).2
  calc
    (∑ k ∈ range m, (k : ℂ) * z ^ k) * (z - 1) =
        ∑ k ∈ range m, ((↑(k + 1) * z ^ (k + 1) - (k : ℂ) * z ^ k) - z ^ (k + 1)) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_succ, pow_succ]
      ring
    _ = m := by
      rw [sum_sub_distrib, sum_range_sub (fun k : ℕ ↦ (k : ℂ) * z ^ k)]
      simp only [hm, mul_one, Nat.cast_zero, zero_mul, sub_zero, pow_succ, ← sum_mul,
        sum_powers_eq_zero hm hz]

-- Finite Parseval identity from the orthogonality of powers of a primitive root.
private theorem sum_fourier_normSq {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z m)
    (hnorm : ‖z‖ = 1) (f : ℕ → ℂ) :
    ∑ j ∈ range m, Complex.normSq (∑ k ∈ range m, f k * (z ^ k) ^ j) =
      (m : ℝ) * ∑ k ∈ range m, Complex.normSq (f k) := by
  have hz₀ : z ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hconj : conj z = z⁻¹ := by
    have h : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [Complex.inv_def, h, inv_one, Complex.ofReal_one, mul_one]
  have horth {a b : ℕ} (ha : a < m) (hb : b < m) :
      ∑ j ∈ range m, (z ^ a / z ^ b) ^ j = if a = b then (m : ℂ) else 0 := by
    have hb₀ : z ^ b ≠ 0 := pow_ne_zero _ hz₀
    by_cases hab : a = b
    · subst b
      simp [div_self (pow_ne_zero a hz₀)]
    · rw [ite_eq_right hab]
      apply sum_powers_eq_zero
      · rw [div_pow, pow_right_comm z a m, pow_right_comm z b m, hz.pow_eq_one]
        simp
      · exact fun h ↦ hab (hz.pow_inj ha hb ((div_eq_one_iff_eq hb₀).mp h))
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.mul_conj]
  calc
    _ = ∑ a ∈ range m, ∑ b ∈ range m,
        (f a * conj (f b)) * ∑ j ∈ range m, (z ^ a / z ^ b) ^ j := by
      simp_rw [map_sum, sum_mul, mul_sum, map_mul, map_pow]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ ↦ sum_congr rfl fun j _ ↦ ?_
      rw [hconj, inv_pow, div_eq_mul_inv, mul_pow, mul_mul_mul_comm]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha ↦ ?_
      calc
        _ = ∑ b ∈ range m, if a = b then (f a * conj (f b)) * m else 0 := by
          refine sum_congr rfl fun b hb ↦ ?_
          rw [horth (mem_range.mp ha) (mem_range.mp hb), mul_ite, mul_zero]
        _ = _ := by rw [sum_ite_eq_of_mem _ _ _ ha, mul_comm]

private theorem sum_range_first_moment (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_range_second_moment (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem Conjectures.Erdos.CycleSpectralZetaS1 : (∀ m : ℕ, 2 ≤ m → Finset.sum (Finset.Ico 1 m) (fun j => (4 * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ))) ^ 2)⁻¹) = (((m : ℝ) ^ 2 - 1) / 12)) := by
  intro m hm
  have hm₀ : m ≠ 0 := by omega
  have hm₁ : 1 ≤ m := by omega
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm₀
  have hzexp (j : ℕ) : z ^ j =
      Complex.exp (Complex.I * ((2 * (Real.pi * (j : ℝ) / (m : ℝ)) : ℝ) : ℂ)) := by
    simp only [z, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    congr 1
    ring
  have hnorm : ‖z‖ = 1 := by
    rw [← pow_one z, hzexp, Complex.norm_exp_I_mul_ofReal]
  have htrig (j : ℕ) :
      Complex.normSq (z ^ j - 1) = 4 * Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hzexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, sq_abs, show 2 * (Real.pi * (j : ℝ) / (m : ℝ)) / 2 =
        Real.pi * (j : ℝ) / (m : ℝ) by ring]
    ring
  let coefficient (j : ℕ) : ℂ := ∑ k ∈ range m, (k : ℂ) * (z ^ k) ^ j
  have henergy : ∑ j ∈ range m, Complex.normSq (coefficient j) =
      (m : ℝ) * ∑ k ∈ range m, (k : ℝ) ^ 2 := by
    simpa only [coefficient, Complex.normSq_natCast, pow_two] using
      sum_fourier_normSq hz hnorm (fun k ↦ (k : ℂ))
  have hzero : Complex.normSq (coefficient 0) = (∑ k ∈ range m, (k : ℝ)) ^ 2 := by
    simp only [coefficient, pow_zero, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sum,
      Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmode (j : ℕ) (hj : j ∈ Ico 1 m) : Complex.normSq (coefficient j) =
      (m : ℝ) ^ 2 * (4 * Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) ^ 2)⁻¹ := by
    have hroot : (z ^ j) ^ m = 1 := by rw [pow_right_comm, hz.pow_eq_one, one_pow]
    have hne : z ^ j ≠ 1 :=
      hz.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt (mem_Ico.mp hj).1) (mem_Ico.mp hj).2
    have hcoeff : coefficient j = ∑ k ∈ range m, (k : ℂ) * (z ^ j) ^ k :=
      sum_congr rfl fun k _ ↦ congrArg ((k : ℂ) * ·) (pow_right_comm z k j)
    rw [hcoeff, weighted_sum_powers hroot hne, Complex.normSq_div, Complex.normSq_natCast, htrig,
      div_eq_mul_inv, ← pow_two (m : ℝ)]
  rw [← sum_range_add_sum_Ico _ hm₁, range_one, sum_singleton, hzero, sum_congr rfl hmode,
    ← mul_sum, sum_range_first_moment, sum_range_second_moment] at henergy
  apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm₀) : (m : ℝ) ^ 2 ≠ 0)
  linear_combination henergy
