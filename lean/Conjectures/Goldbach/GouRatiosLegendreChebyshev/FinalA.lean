import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalDefs

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

namespace FA

/-- The Chebyshev function as a finite sum of the von Mangoldt function. -/
def psi0 (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℝ)

/-- The first Riesz mean as a sum with truncated weights over any long enough range. -/
theorem psi1_eq_sum_max {x : ℝ} {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    psi1 x = ∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k * max (x - k) 0 := by
  unfold psi1
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl hN
  have h2 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k * max (x - k) 0 =
      ∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k * max (x - k) 0 := by
    apply Finset.sum_subset hsub
    intro k hk hk'
    rw [Finset.mem_Icc] at hk hk'
    have hlt : ⌊x⌋₊ < k := by omega
    have hxk : x < k := Nat.lt_of_floor_lt hlt
    rw [max_eq_right (by linarith), mul_zero]
  rw [← h2]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk0 : k ≠ 0 := by omega
  have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff' hk0).1 hk.2
  rw [max_eq_left (sub_nonneg.2 hkx)]

/-- Upper half of the monotonicity fact for the first Riesz mean. -/
theorem key_upper {y Θ : ℝ} (hΘ : 0 < Θ) :
    psi1 (y + Θ) - psi1 y ≤ Θ * psi0 (y + Θ) := by
  have hN : ⌊y⌋₊ ≤ ⌊y + Θ⌋₊ := Nat.floor_mono (by linarith)
  rw [psi1_eq_sum_max (x := y + Θ) (N := ⌊y + Θ⌋₊) le_rfl, psi1_eq_sum_max hN,
    ← Finset.sum_sub_distrib]
  unfold psi0
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : max (y + Θ - k) 0 - max (y - k) 0 ≤ Θ := by
    rcases le_total (y - k) 0 with h | h
    · rw [max_eq_right h]
      rcases le_total (y + Θ - k) 0 with h' | h'
      · rw [max_eq_right h']
        linarith
      · rw [max_eq_left h']
        linarith
    · rw [max_eq_left h, max_eq_left (by linarith)]
      linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hΛ]

/-- Lower half of the monotonicity fact for the first Riesz mean. -/
theorem key_lower {y Θ : ℝ} (hΘ : 0 < Θ) :
    Θ * psi0 y ≤ psi1 (y + Θ) - psi1 y := by
  have hN : ⌊y⌋₊ ≤ ⌊y + Θ⌋₊ := Nat.floor_mono (by linarith)
  rw [psi1_eq_sum_max (x := y + Θ) (N := ⌊y + Θ⌋₊) le_rfl, psi1_eq_sum_max hN,
    ← Finset.sum_sub_distrib]
  unfold psi0
  rw [Finset.mul_sum]
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y + Θ⌋₊ := Finset.Icc_subset_Icc le_rfl hN
  calc ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, Θ * ArithmeticFunction.vonMangoldt k
      ≤ ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt k * max (y + Θ - k) 0 -
          ArithmeticFunction.vonMangoldt k * max (y - k) 0) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk0 : k ≠ 0 := by omega
        have hky : (k : ℝ) ≤ y := (Nat.le_floor_iff' hk0).1 hk.2
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        apply le_of_eq
        ring
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊y + Θ⌋₊, (ArithmeticFunction.vonMangoldt k * max (y + Θ - k) 0 -
          ArithmeticFunction.vonMangoldt k * max (y - k) 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro k _ _
        have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
        have h1 : max (y - k) 0 ≤ max (y + Θ - k) 0 := max_le_max (by linarith) le_rfl
        nlinarith [mul_le_mul_of_nonneg_left h1 hΛ]

theorem Icc_one_eq_Ioc (M : ℕ) : Finset.Icc 1 M = Finset.Ioc 0 M := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem psi0_sq (n : ℕ) :
    psi0 ((n : ℝ) ^ 2) = ∑ k ∈ Finset.Icc 1 (n ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) := by
  unfold psi0
  have h : ((n : ℝ) ^ 2) = ((n ^ 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h, Nat.floor_natCast]

theorem psi0_sq_succ (n : ℕ) :
    psi0 ((n : ℝ) ^ 2 + (2 * n + 1)) =
      ∑ k ∈ Finset.Icc 1 ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) := by
  unfold psi0
  have h : ((n : ℝ) ^ 2 + (2 * n + 1)) = (((n + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h, Nat.floor_natCast]

/-- The von Mangoldt sum between consecutive squares as a difference of Chebyshev sums. -/
theorem sum_Ioc_eq (n : ℕ) :
    ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) =
      psi0 ((n : ℝ) ^ 2 + (2 * n + 1)) - psi0 ((n : ℝ) ^ 2) := by
  rw [psi0_sq, psi0_sq_succ]
  have hle : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  rw [Icc_one_eq_Ioc, Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]
  ring

end FA

/-- Monotonicity sandwich: the von Mangoldt sum over `(n^2, (n+1)^2]` lies between two
normalized second differences of the first Riesz mean. -/
theorem psi_sandwich {n : ℕ} {Θ : ℝ} (hn : 1 ≤ n) (hΘ : 0 < Θ) (hΘn : Θ ≤ n) :
    D2psi ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + (2 * n + 1) - Θ) Θ / Θ ≤
        ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) ∧
      ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) ≤
        D2psi ((n : ℝ) ^ 2 - Θ) ((n : ℝ) ^ 2 + (2 * n + 1)) Θ / Θ := by
  have _hn := hn
  have _hΘn := hΘn
  have hS := FA.sum_Ioc_eq n
  constructor
  · rw [div_le_iff₀ hΘ, hS]
    unfold D2psi
    have e : (n : ℝ) ^ 2 + (2 * n + 1) - Θ + Θ = (n : ℝ) ^ 2 + (2 * n + 1) := sub_add_cancel _ _
    have h1 := FA.key_upper (y := (n : ℝ) ^ 2 + (2 * n + 1) - Θ) hΘ
    have h2 := FA.key_lower (y := (n : ℝ) ^ 2) hΘ
    rw [e] at h1 ⊢
    nlinarith [h1, h2]
  · rw [le_div_iff₀ hΘ, hS]
    unfold D2psi
    have e : (n : ℝ) ^ 2 - Θ + Θ = (n : ℝ) ^ 2 := sub_add_cancel _ _
    have h1 := FA.key_lower (y := (n : ℝ) ^ 2 + (2 * n + 1)) hΘ
    have h2 := FA.key_upper (y := (n : ℝ) ^ 2 - Θ) hΘ
    rw [e] at h2 ⊢
    nlinarith [h1, h2]

end

end GouLegendre
