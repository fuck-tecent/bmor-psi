import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/-! Region W: a convergent Euler product for the square part of the cofactor. -/

open Finset OAI.Problem337

namespace KcSieve
noncomputable section

/-- the multiplicative weight z^Omega(d) / d^2 on integers all of whose primes exceed Q -/
def ew (Q : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  if (∀ p ∈ d.primeFactors, Q < p) then z^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2 else 0

theorem ew_nonneg (Q : ℕ) (z : ℝ) (hz : 0 ≤ z) (d : ℕ) : 0 ≤ ew Q z d := by
  unfold ew
  split_ifs
  · positivity
  · exact le_rfl

theorem ew_one (Q : ℕ) (z : ℝ) : ew Q z 1 = 1 := by
  unfold ew
  simp

theorem ew_zero (Q : ℕ) (z : ℝ) : ew Q z 0 = 0 := by
  unfold ew
  simp

theorem ew_mul (Q : ℕ) (z : ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    ew Q z (m * n) = ew Q z m * ew Q z n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [zero_mul, ew_zero, zero_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [mul_zero, ew_zero, mul_zero]
  have hmr : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold ew
  rw [Nat.primeFactors_mul hm.ne' hn.ne', ArithmeticFunction.cardFactors_mul hm.ne' hn.ne']
  by_cases h1 : ∀ p ∈ m.primeFactors, Q < p
  · by_cases h2 : ∀ p ∈ n.primeFactors, Q < p
    · have h12 : ∀ p ∈ m.primeFactors ∪ n.primeFactors, Q < p := by
        intro p hp
        rcases Finset.mem_union.mp hp with h3 | h3
        · exact h1 p h3
        · exact h2 p h3
      rw [if_pos h12, if_pos h1, if_pos h2]
      push_cast
      rw [pow_add]
      field_simp
    · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, Q < p :=
        fun h3 => h2 (fun p hp => h3 p (Finset.mem_union_right _ hp))
      rw [if_neg h12, if_neg h2, mul_zero]
  · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, Q < p :=
      fun h3 => h1 (fun p hp => h3 p (Finset.mem_union_left _ hp))
    rw [if_neg h12, if_neg h1, zero_mul]

theorem ew_prime_pow (Q : ℕ) (z : ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ew Q z (p^j) = if Q < p then (z / (p:ℝ)^2)^j else (if j = 0 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [pow_zero, ew_one]
    simp
  · unfold ew
    rw [Nat.primeFactors_prime_pow hj.ne' hp, ArithmeticFunction.cardFactors_apply_prime_pow hp]
    by_cases hQ : Q < p
    · have h1 : ∀ q ∈ ({p} : Finset ℕ), Q < q := by
        intro q hq
        rw [Finset.mem_singleton.mp hq]
        exact hQ
      rw [if_pos h1, if_pos hQ, div_pow]
      congr 1
      push_cast
      ring
    · have h1 : ¬ ∀ q ∈ ({p} : Finset ℕ), Q < q :=
        fun h => hQ (h p (Finset.mem_singleton_self p))
      rw [if_neg h1, if_neg hQ, if_neg hj.ne']

theorem geom_le (q q0 : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ q0) (h2 : q0 < 1) :
    (1 - q)⁻¹ ≤ 1 + q / (1 - q0) := by
  have hd : 0 < 1 - q := by linarith
  have hd0 : 0 < 1 - q0 := by linarith
  have ht0 : 0 ≤ q / (1 - q0) := div_nonneg h0 hd0.le
  have ht : q / (1 - q0) * (1 - q0) = q := div_mul_cancel₀ q hd0.ne'
  rw [← one_div, div_le_iff₀ hd]
  nlinarith [mul_nonneg ht0 (by linarith : (0:ℝ) ≤ q0 - q)]

theorem ew_local (Q : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz : z < ((Q:ℝ)+1)^2) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => ‖ew Q z (p^j)‖) ∧
    ∑' j : ℕ, ew Q z (p^j) ≤ Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹) := by
  have hQ1 : (0:ℝ) < ((Q:ℝ)+1)^2 := by positivity
  have hq1 : z / ((Q:ℝ)+1)^2 < 1 := by
    rw [div_lt_one hQ1]
    exact hz
  have hd0 : 0 < 1 - z / ((Q:ℝ)+1)^2 := by linarith
  have hpp : (0:ℝ) < (p:ℝ)^2 := by
    have : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp.pos
    positivity
  have hκ0 : 0 ≤ z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹ := by positivity
  by_cases hQ : Q < p
  · have hq0 : 0 ≤ z / (p:ℝ)^2 := by positivity
    have hpQ : ((Q:ℝ)+1)^2 ≤ (p:ℝ)^2 := by
      have h3 : (Q:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hQ
      exact pow_le_pow_left₀ (by positivity) h3 2
    have hq0' : z / (p:ℝ)^2 ≤ z / ((Q:ℝ)+1)^2 := div_le_div_of_nonneg_left hz0 hQ1 hpQ
    have hq : z / (p:ℝ)^2 < 1 := lt_of_le_of_lt hq0' hq1
    have hfun : (fun j : ℕ => ew Q z (p^j)) = fun j => (z / (p:ℝ)^2)^j := by
      funext j
      rw [ew_prime_pow Q z hp j, if_pos hQ]
    constructor
    · have hs0 : Summable (fun j : ℕ => ew Q z (p^j)) := by
        rw [hfun]
        exact summable_geometric_of_lt_one hq0 hq
      exact hs0.norm
    · rw [hfun, tsum_geometric_of_lt_one hq0 hq]
      have h3 := geom_le (z / (p:ℝ)^2) (z / ((Q:ℝ)+1)^2) hq0 hq0' hq1
      have e : z / (p:ℝ)^2 / (1 - z / ((Q:ℝ)+1)^2) =
          z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹ := by
        field_simp
      rw [e] at h3
      have h4 := Real.add_one_le_exp (z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹)
      linarith
  · have hfun : (fun j : ℕ => ew Q z (p^j)) = fun j => if j = 0 then (1:ℝ) else 0 := by
      funext j
      rw [ew_prime_pow Q z hp j, if_neg hQ]
    constructor
    · have hs0 : Summable (fun j : ℕ => ew Q z (p^j)) := by
        rw [hfun]
        apply summable_of_ne_finset_zero (s := {0})
        intro j hj
        rw [Finset.mem_singleton] at hj
        simp [hj]
      exact hs0.norm
    · rw [hfun, tsum_ite_eq]
      exact Real.one_le_exp hκ0

/-- Region W: the weighted sum over integers with all primes above Q is bounded. -/
theorem euler_bound (Q : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz : z < ((Q:ℝ)+1)^2) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, Q < p),
        z^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2 ≤ M := by
  have hQ1 : (0:ℝ) < ((Q:ℝ)+1)^2 := by positivity
  have hq1 : z / ((Q:ℝ)+1)^2 < 1 := by
    rw [div_lt_one hQ1]
    exact hz
  have hd0 : 0 < 1 - z / ((Q:ℝ)+1)^2 := by linarith
  have hκ0 : 0 ≤ z / (1 - z / ((Q:ℝ)+1)^2) := div_nonneg hz0 hd0.le
  refine ⟨Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * 2), Real.exp_pos _, ?_⟩
  intro N
  have hsm : ∀ d ∈ Finset.Icc 1 N, d ∈ (N+1).smoothNumbers := by
    intro d hd
    have h3 := Finset.mem_Icc.mp hd
    exact Nat.mem_smoothNumbers_of_lt h3.1 (by omega)
  have H := smooth_sum_le_euler_product (ew Q z) (ew_nonneg Q z hz0) (ew_one Q z)
    (fun h => ew_mul Q z h) (fun hp => (ew_local Q z hz0 hz hp).1) (N+1) (Finset.Icc 1 N) hsm
  have hS : ∑ p ∈ (N+1).primesBelow, (((p:ℝ)^2)⁻¹) ≤ 2 := by
    have h3 := sum_Ioo_inv_sq_le (α := ℝ) 0 (N+1)
    have h4 : ∑ p ∈ (N+1).primesBelow, (((p:ℝ)^2)⁻¹) ≤
        ∑ i ∈ Finset.Ioo 0 (N+1), (((i:ℝ)^2)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h5 := Nat.mem_primesBelow.mp hp
        rw [Finset.mem_Ioo]
        exact ⟨h5.2.pos, h5.1⟩
      · intro i _ _
        positivity
    norm_num at h3
    linarith
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, Q < p),
        z^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2
      = ∑ d ∈ Finset.Icc 1 N, ew Q z d := by
        rw [Finset.sum_filter]
        rfl
    _ ≤ ∏ p ∈ (N+1).primesBelow, ∑' j : ℕ, ew Q z (p ^ j) := H
    _ ≤ ∏ p ∈ (N+1).primesBelow,
          Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹) := by
        apply Finset.prod_le_prod₀
        · intro p _
          exact tsum_nonneg (fun j => ew_nonneg Q z hz0 _)
        · intro p hp
          exact (ew_local Q z hz0 hz (Nat.mem_primesBelow.mp hp).2).2
    _ = Real.exp (∑ p ∈ (N+1).primesBelow,
          z / (1 - z / ((Q:ℝ)+1)^2) * ((p:ℝ)^2)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (z / (1 - z / ((Q:ℝ)+1)^2) * 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hS hκ0

end
end KcSieve
