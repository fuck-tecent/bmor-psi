import Mathlib

namespace TpT

open Finset

/-- Each nonempty gcd class is bounded by the same convergent p-series.
    The argument also works at index zero by the real division convention. -/
theorem major (s : ℝ) (hs : 1 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ,
      (∑ n ∈ S, (n.gcd N : ℝ) / (n:ℝ)^s) ≤ D * (N.divisors.card : ℝ) := by
  let f : ℕ → ℝ := fun k => 1 / (k:ℝ)^s
  have hsum : Summable f := Real.summable_one_div_nat_rpow.mpr hs
  have hf (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  let D := (∑' k, f k) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (tsum_nonneg hf) zero_lt_one
  refine ⟨D, hD, ?_⟩
  intro N hN S
  have hmap : ∀ n ∈ S, n.gcd N ∈ N.divisors :=
    fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n N, hN.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => n.gcd N) hmap]
  calc
    _ ≤ ∑ _d ∈ N.divisors, D := by
      refine Finset.sum_le_sum fun d hd => ?_
      let T := S.filter fun n => n.gcd N = d
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hN
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
      have hmul (n : ℕ) (hn : n ∈ T) : d * (n / d) = n := by
        apply Nat.mul_div_cancel'
        rw [← (Finset.mem_filter.mp hn).2]
        exact Nat.gcd_dvd_left _ _
      have hinj : Set.InjOn (fun n : ℕ => n / d) (↑T : Set ℕ) := by
        intro x hx y hy he
        exact (hmul x hx).symm.trans ((congrArg (d * ·) he).trans (hmul y hy))
      calc
        _ ≤ ∑ n ∈ T, f (n / d) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' : (n:ℝ) = (d:ℝ) * ((n / d : ℕ) : ℝ) := by
            exact_mod_cast (hmul n hn).symm
          have hds : (0 : ℝ) < (d : ℝ)^s := Real.rpow_pos_of_pos (by linarith) _
          rw [(Finset.mem_filter.mp hn).2]
          calc
            _ ≤ (d:ℝ)^s / (n:ℝ)^s :=
              div_le_div_of_nonneg_right (Real.self_le_rpow_of_one_le hd1 hs.le) (by positivity)
            _ = f (n / d) := by
              rw [hn', Real.mul_rpow (by positivity) (by positivity), div_mul_eq_div_div,
                div_self hds.ne']
        _ = ∑ k ∈ T.image (fun n => n / d), f k := (Finset.sum_image hinj).symm
        _ ≤ ∑' k, f k := hsum.sum_le_tsum _ (fun k _ => hf k)
        _ ≤ D := le_add_of_nonneg_right zero_le_one
    _ = D * (N.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end TpT
