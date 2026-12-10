import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrA

/-!
# Sums over the divisors of `Π_a`

With `S = Σ_(p ≤ z) 1/(p - 1)`:
`Σ_(e ∣ Π_a, ω(e) = R + 1) 1/e ≤ S^(R+1)/(R+1)!`, `Σ_(e ∣ Π_a) 1/φ(e) ≤ exp S`, and
`|Σ_(e ∣ Π_a, ω(e) ≤ R) μ(e)/φ(e) - V_a| ≤ 2 exp(-(R+1))` when `e^2 S ≤ R + 1`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- `S = Σ_(p ≤ z) 1/(p - 1)`. -/
noncomputable def Sz (z : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)

theorem inv_pred_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : 0 < (p : ℝ) - 1 := by linarith
  positivity

theorem sum_Pia_le_Sz (z : ℝ) (N : ℤ) (a : ℕ) (g : ℕ → ℝ) (hg0 : ∀ p, p.Prime → 0 ≤ g p)
    (hg : ∀ p, p.Prime → g p ≤ (1 : ℝ) / ((p : ℝ) - 1)) :
    ∑ p ∈ (Pia z N a).primeFactors, g p ≤ Sz z := by
  unfold Sz
  calc ∑ p ∈ (Pia z N a).primeFactors, g p
      ≤ ∑ p ∈ (Icc 1 (Nat.floor z)).filter Nat.Prime, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_Pia_sub z N a)
          (fun p hp _ => hg0 p (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Finset.sum_le_sum (fun p hp => hg p (Finset.mem_filter.mp hp).2)

theorem Sz_nonneg (z : ℝ) : 0 ≤ Sz z :=
  Finset.sum_nonneg (fun p hp => inv_pred_nonneg (Finset.mem_filter.mp hp).2)

theorem inv_le_inv_pred {p : ℕ} (hp : p.Prime) : (1 : ℝ) / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply one_div_le_one_div_of_le (by linarith)
  linarith

theorem totient_prime_real {p : ℕ} (hp : p.Prime) : ((p.totient : ℕ) : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

/-- `Σ_(e ∣ Π_a, ω(e) = R + 1) 1/e ≤ S^(R+1)/(R+1)!`. -/
theorem sum_Deq_inv_le (z : ℝ) (N : ℤ) (a R : ℕ) :
    ∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ) ≤ (Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ) := by
  unfold Deq
  refine le_trans (sum_divisors_omega_le (squarefree_Pia z N a) (fun e => (1 : ℝ) / (e : ℝ))
    (fun s _ => inv_prod s) (fun p _ => by positivity) (R + 1)) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity)
  exact sum_Pia_le_Sz z N a _ (fun p _ => by positivity) (fun p hp => inv_le_inv_pred hp)

/-- `Σ_(e ∣ Π_a, ω(e) ≤ R) 1/φ(e) ≤ exp S`. -/
theorem sum_Dle_inv_totient_le (z : ℝ) (N : ℤ) (a R : ℕ) :
    ∑ e ∈ Dle z N a R, (1 : ℝ) / ((e.totient : ℕ) : ℝ) ≤ Real.exp (Sz z) := by
  have hsq := squarefree_Pia z N a
  have hmult : ∀ s ⊆ (Pia z N a).primeFactors, (fun e : ℕ => (1 : ℝ) / ((e.totient : ℕ) : ℝ))
      (∏ p ∈ s, p) = ∏ p ∈ s, (fun e : ℕ => (1 : ℝ) / ((e.totient : ℕ) : ℝ)) p := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
    simp only
    rw [totient_prod_primes s hpr]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    apply congrArg
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.totient_prime (hpr p hp)]
  calc ∑ e ∈ Dle z N a R, (1 : ℝ) / ((e.totient : ℕ) : ℝ)
      ≤ ∑ e ∈ (Pia z N a).divisors, (1 : ℝ) / ((e.totient : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = ∏ p ∈ (Pia z N a).primeFactors, (1 + (1 : ℝ) / ((p.totient : ℕ) : ℝ)) :=
        sum_divisors_eq_prod hsq _ hmult
    _ ≤ ∏ p ∈ (Pia z N a).primeFactors, Real.exp ((1 : ℝ) / ((p.totient : ℕ) : ℝ)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p _
        have := Real.add_one_le_exp ((1 : ℝ) / ((p.totient : ℕ) : ℝ))
        linarith
    _ = Real.exp (∑ p ∈ (Pia z N a).primeFactors, (1 : ℝ) / ((p.totient : ℕ) : ℝ)) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Sz z) := by
        apply Real.exp_le_exp.mpr
        apply sum_Pia_le_Sz z N a _ (fun p _ => by positivity)
        intro p hp
        rw [totient_prime_real hp]

/-- `V_a` is the full divisor sum of `μ/φ` over `Π_a`. -/
theorem VaZ_eq_prod (z : ℝ) (N : ℤ) (a : ℕ) :
    VaZ z N a = ∏ p ∈ (Pia z N a).primeFactors,
      (1 + (ArithmeticFunction.moebius p : ℝ) / ((p.totient : ℕ) : ℝ)) := by
  unfold VaZ
  rw [primeFactors_Pia]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := (Finset.mem_filter.mp hp).2.1
  rw [ArithmeticFunction.moebius_apply_prime hpr, totient_prime_real hpr]
  push_cast
  ring

/-- The truncation of `V_a`. -/
theorem trunc_Va (z : ℝ) (N : ℤ) (a R : ℕ) (hSR : Real.exp 2 * Sz z ≤ (R : ℝ) + 1) :
    |∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℕ) : ℝ) -
      VaZ z N a| ≤ 2 * Real.exp (-((R : ℝ) + 1)) := by
  have hsq := squarefree_Pia z N a
  have hG : ∀ s ⊆ (Pia z N a).primeFactors,
      (fun e : ℕ => (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℕ) : ℝ)) (∏ p ∈ s, p) =
        ∏ p ∈ s, (fun e : ℕ => (ArithmeticFunction.moebius e : ℝ) /
          ((e.totient : ℕ) : ℝ)) p := fun s hs => moebius_div_totient_prod hs
  have h1 := truncation_error_le hsq
    (fun e : ℕ => (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℕ) : ℝ)) hG R
  rw [← VaZ_eq_prod] at h1
  unfold Dle
  refine h1.trans ?_
  set S' := ∑ p ∈ (Pia z N a).primeFactors,
    |(ArithmeticFunction.moebius p : ℝ) / ((p.totient : ℕ) : ℝ)|
  have hS' : S' ≤ Sz z := by
    apply sum_Pia_le_Sz z N a _ (fun p _ => abs_nonneg _)
    intro p hp
    rw [ArithmeticFunction.moebius_apply_prime hp, totient_prime_real hp, abs_div]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    norm_num
  have hS'0 : 0 ≤ S' := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact tail_exp_le hS'0 R _ (le_trans (mul_le_mul_of_nonneg_left hS' (Real.exp_pos 2).le) hSR)

end KcShiftP71.TypeI
