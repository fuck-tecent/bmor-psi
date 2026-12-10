import Mathlib

open Polynomial Finset
open scoped BigOperators

namespace F2tSift

noncomputable def degreeWeight (j : ℕ) : ℝ := (2*(j:ℝ)+1)*(1/2:ℝ)^(2*j)
noncomputable def degreeUpper (j : ℕ) : ℝ := (2*(j:ℝ)+1)*(1/2:ℝ)^j

private theorem two_pow_mul_weight (j : ℕ) :
    (2:ℝ)^j * degreeWeight j = degreeUpper j := by
  unfold degreeWeight degreeUpper
  rw [two_mul j, pow_add, one_div_pow]
  field_simp

private theorem summable_upper : Summable degreeUpper := by
  have h : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h₁ : Summable (fun n : ℕ => (n:ℝ)*(1/2:ℝ)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h₀ := summable_geometric_of_norm_lt_one h
  apply ((h₁.mul_left 2).add h₀).congr
  intro n
  unfold degreeUpper
  ring

theorem sieve_product_bound (k : ℕ) (primes : ℕ → Finset (Polynomial (ZMod 2)))
    (hdeg : ∀ j, ∀ P ∈ primes j, P.natDegree = j)
    (hcard : ∀ j, 1 ≤ j → (primes j).card ≤ 2^j) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, ∀ bad : Polynomial (ZMod 2) → Finset (Polynomial (ZMod 2)),
      (∀ P, (bad P).card ≤ k) →
      (∏ P ∈ (Icc 1 R).biUnion primes, (1 + ((bad P).card:ℝ) * degreeWeight P.natDegree)) ≤ B := by
  classical
  refine ⟨Real.exp ((k:ℝ) * ∑' j : ℕ, degreeUpper j), Real.exp_pos _, ?_⟩
  intro R bad hbad
  have hw (j : ℕ) : 0 ≤ degreeWeight j := by unfold degreeWeight; positivity
  have hu (j : ℕ) : 0 ≤ degreeUpper j := by unfold degreeUpper; positivity
  have dis : Set.PairwiseDisjoint (↑(Icc 1 R)) primes := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun P hPi hPj => h ((hdeg i P hPi).symm.trans (hdeg j P hPj))
  have hsum : (∑ P ∈ (Icc 1 R).biUnion primes, degreeWeight P.natDegree) ≤
      ∑' j : ℕ, degreeUpper j := by
    rw [sum_biUnion dis]
    refine (sum_le_sum fun j hj => ?_).trans (summable_upper.sum_le_tsum (Icc 1 R) (fun j _ => hu j))
    rw [sum_congr rfl (fun P hP => congrArg degreeWeight (hdeg j P hP)), sum_const, nsmul_eq_mul]
    rw [← two_pow_mul_weight j]
    apply mul_le_mul_of_nonneg_right _ (hw _)
    exact_mod_cast hcard j (mem_Icc.mp hj).1
  apply (Real.prod_one_add_le_exp_sum _ (fun P => mul_nonneg (Nat.cast_nonneg _) (hw _))).trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ P ∈ (Icc 1 R).biUnion primes, (k:ℝ) * degreeWeight P.natDegree :=
      sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hbad P) (hw _)
    _ = (k:ℝ) * ∑ P ∈ (Icc 1 R).biUnion primes, degreeWeight P.natDegree := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

end F2tSift
