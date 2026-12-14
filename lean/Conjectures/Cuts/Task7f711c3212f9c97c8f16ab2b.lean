import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c
import Conjectures.Cuts.Task54e0e9bc2a484cc8f544f48c

namespace GlueT

/-- `Λ n - [n prime] log n` is nonnegative. -/
theorem g_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log ↑n else 0) := by
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h]; simp
  · simp

/-- theta-to-psi transfer in an arithmetic progression. -/
theorem transfer (q a x : ℕ) (c B E : ℝ)
    (hE : |∑ n ∈ Finset.range (x + (1 : ℕ)), ArithmeticFunction.vonMangoldt n
            - ∑ n ∈ Finset.range (x + (1 : ℕ)) with Nat.Prime n, Real.log ↑n| ≤ E)
    (hθ : |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q ∧ Nat.Prime n, Real.log ↑n - c| ≤ B - E) :
    |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q, ArithmeticFunction.vonMangoldt n - c| ≤ B := by
  have h1 : ∑ n ∈ Finset.range (x + (1 : ℕ)) with Nat.Prime n, Real.log ↑n
      = ∑ n ∈ Finset.range (x + (1 : ℕ)), (if Nat.Prime n then Real.log ↑n else 0) :=
    Finset.sum_filter _ _
  have h2 : ∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q ∧ Nat.Prime n, Real.log ↑n
      = ∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q,
          (if Nat.Prime n then Real.log ↑n else 0) := by
    rw [← Finset.filter_filter, Finset.sum_filter]
  have h3 : 0 ≤ ∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q,
      (ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log ↑n else 0)) :=
    Finset.sum_nonneg (fun n _ => g_nonneg n)
  have h4 : ∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q,
      (ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log ↑n else 0))
      ≤ ∑ n ∈ Finset.range (x + (1 : ℕ)),
      (ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log ↑n else 0)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => g_nonneg n)
  rw [Finset.sum_sub_distrib] at h3 h4
  rw [Finset.sum_sub_distrib] at h4
  rw [h1] at hE
  rw [h2] at hθ
  rw [abs_le] at hE hθ ⊢
  constructor <;> linarith [hE.1, hE.2, hθ.1, hθ.2]

end GlueT

namespace GlueG7f71

theorem four : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h4 hlt hc hx
  by_cases hp : ∃ (x7 : ℕ), x1 = (2 : ℕ) ^ x7
  · exact GlueT.transfer x1 x2 x3 _ _ _ (Conjectures.Cuts.Task54e0e9bc2a484cc8f544f48c x3 (le_trans (by norm_num) hx))
      (Conjectures.Cuts.Task526c9b49614d44d25300ea64 x1 x2 x3 h3 h105 h4 hp hlt hc hx)
  · exact GlueT.transfer x1 x2 x3 _ _ _ (Conjectures.Cuts.Task54e0e9bc2a484cc8f544f48c x3 (le_trans (by norm_num) hx))
      (Conjectures.Cuts.Taskdb224990207d55f40b279c8c x1 x2 x3 h3 h105 h4 hp hlt hc hx)

end GlueG7f71

theorem Conjectures.Cuts.Task7f711c3212f9c97c8f16ab2b : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  exact GlueG7f71.four
