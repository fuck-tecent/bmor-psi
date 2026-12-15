import Conjectures.EmberEdisonNumberTheory.OeisA298826LocalSeries.LocalSeries

/-
The Dirichlet series of A298826 at s = 1.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct

open Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution

/-- A nonnegative multiplicative function is summable if its prime-power series sum to
`1 + b p` for a nonnegative summable sequence `b`. -/
theorem summable_of_summable_prime_power_deviations {f b : ℕ → ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_zero : f 0 = 0) (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hb_nonneg : ∀ n, 0 ≤ b n) (hb : Summable b)
    (hlocal : ∀ {p : ℕ}, p.Prime → HasSum (fun e : ℕ ↦ f (p ^ e)) (1 + b p)) :
    Summable f := by
  have hnorm {p : ℕ} (hp : p.Prime) : Summable (fun e : ℕ ↦ ‖f (p ^ e)‖) := by
    refine (hlocal hp).summable.congr fun e ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg (p ^ e))]
  refine summable_of_sum_range_le (c := Real.exp (∑' p : ℕ, b p)) hf_nonneg fun N ↦ ?_
  have hsmooth := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := f) hf_one hf_mul hnorm N).2
  calc
    (∑ n ∈ Finset.range N, f n) =
        ∑ n ∈ (Finset.range N).subtype (· ∈ N.smoothNumbers), f n := by
      rw [Finset.sum_subtype_eq_sum_filter]
      symm
      apply Finset.sum_filter_of_ne
      intro n hn hne
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hne hf_zero
      exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0) (Finset.mem_range.mp hn)
    _ ≤ ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p ^ e) :=
      sum_le_hasSum _ (fun n _ ↦ hf_nonneg n) hsmooth
    _ = ∏ p ∈ N.primesBelow, (1 + b p) :=
      Finset.prod_congr rfl fun p hp ↦ (hlocal (Nat.mem_primesBelow.mp hp).2).tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (b p) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ add_nonneg zero_le_one (hb_nonneg p)) ?_
      intro p _
      simpa only [add_comm] using Real.add_one_le_exp (b p)
    _ = Real.exp (∑ p ∈ N.primesBelow, b p) := (Real.exp_sum N.primesBelow b).symm
    _ ≤ Real.exp (∑' p : ℕ, b p) :=
      Real.exp_monotone (hb.sum_le_tsum _ (fun p _ ↦ hb_nonneg p))

private theorem summable_one_div_sub_one_sq :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) - 1) ^ 2) := by
  refine (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) - 1) ^ 2) 1).mp ?_
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)

private theorem a_div_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    (a (m * n) : ℝ) / ((m * n : ℕ) : ℝ) =
      ((a m : ℝ) / (m : ℝ)) * ((a n : ℝ) / (n : ℝ)) := by
  rw [isMultiplicative_a.map_mul_of_coprime h, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

private theorem norm_a_div_nat (n : ℕ) :
    ‖(a n : ℝ) / (n : ℝ)‖ = |(a n : ℝ)| / (n : ℝ) := by
  have hn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Real.norm_eq_abs, abs_div, hn]

/-- The Dirichlet series of A298826 converges absolutely at `s = 1`. -/
theorem summable_abs_a_div_nat : Summable (fun n : ℕ ↦ |(a n : ℝ)| / (n : ℝ)) := by
  refine summable_of_summable_prime_power_deviations
    (b := fun n : ℕ ↦ 1 / ((n : ℝ) - 1) ^ 2) ?_ ?_ ?_ ?_ ?_ summable_one_div_sub_one_sq ?_
  · exact fun n ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)
  · simp
  · simp only [Nat.cast_one, div_one, a_one_cast, abs_one]
  · intro m n h
    simp only [← norm_a_div_nat, a_div_mul_of_coprime h, norm_mul]
  · exact fun n ↦ div_nonneg zero_le_one (sq_nonneg _)
  · intro p hp
    simpa only [Nat.cast_pow] using hasSum_abs_a_prime_pow hp

/-- The Euler product for the Dirichlet series of A298826 at `s = 1` converges to the series. -/
theorem hasProd_a_prime_factors :
    HasProd (fun p : Nat.Primes ↦ if p.val = 2 then 2 else 1 - 1 / ((p.val : ℝ) - 1) ^ 2)
      (∑' n : ℕ, (a n : ℝ) / (n : ℝ)) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖(a n : ℝ) / (n : ℝ)‖) := by
    simpa only [norm_a_div_nat] using summable_abs_a_div_nat
  have hprod := EulerProduct.eulerProduct_hasProd (f := fun n : ℕ ↦ (a n : ℝ) / (n : ℝ))
    (by simp only [Nat.cast_one, div_one, a_one_cast]) a_div_mul_of_coprime hnorm (by simp)
  have hlocal (p : Nat.Primes) :
      (∑' e : ℕ, (a (p.val ^ e) : ℝ) / ((p.val ^ e : ℕ) : ℝ)) =
        if p.val = 2 then 2 else 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
    simpa only [Nat.cast_pow] using tsum_a_prime_pow p.prop
  simpa only [hlocal] using hprod

/-- The value of the Dirichlet series of A298826 at `s = 1`. -/
theorem tsum_a_div_nat_eq_eulerProduct :
    (∑' n : ℕ, (a n : ℝ) / (n : ℝ)) =
      ∏' p : Nat.Primes, if p.val = 2 then 2 else 1 - 1 / ((p.val : ℝ) - 1) ^ 2 :=
  hasProd_a_prime_factors.tprod_eq.symm

end Conjectures.EmberEdisonNumberTheory.OeisA298826EulerProduct
