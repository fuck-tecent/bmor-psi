import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan

open Finset KcShiftP71

namespace KcShiftTuple

noncomputable def primeLog (v : ℕ) : ℝ := if v.Prime then Real.log v else 0

/-- Replacing the weighted prime indicator by the rough von Mangoldt function
in Lemma 15.1. For a fixed coefficient the cofactor map is injective. -/
theorem prime_power_error : ∃ C : ℝ, 0 < C ∧
    ∀ {x z M : ℝ}, 1 ≤ x → 0 ≤ M → ∀ (N : ℤ) (D Q : Finset ℕ)
    (u c : ℕ → ℂ), (∀ a ∈ D, 0 < a ∧ ‖u a‖ ≤ 1) → (∀ q ∈ Q, ‖c q‖ ≤ M) →
    (D.card : ℝ) ≤ x^(1/6 : ℝ) →
    (∀ a ∈ D, ∀ q ∈ Q, let v := (a : ℤ)*q+N
      0 < v ∧ z < (v.toNat : ℝ) ∧ (v.toNat : ℝ) ≤ x) →
    ‖∑ q ∈ Q, ∑ a ∈ D, let v := ((a : ℤ)*q+N).toNat
         u a * c q * ((primeLog v - ArithmeticFunction.vonMangoldt v * Rz z v : ℝ) : ℂ)‖ ≤
      C * x^(2/3 : ℝ) * M := by
  classical
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|B|+1,by positivity,?_⟩
  intro x z M hx hM N D Q u c hu hc hD hv
  let v := fun (a q : ℕ) => ((a : ℤ)*q+N).toNat
  let e := fun n : ℕ => if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have he0 (n : ℕ) : 0 ≤ e n := by dsimp [e]; split <;> positivity
  have he (n : ℕ) (hn : z < (n : ℝ)) :
      |primeLog n - ArithmeticFunction.vonMangoldt n * Rz z n| ≤ e n := by
    by_cases hp : n.Prime
    · simp [primeLog, e, hp, Rz, hn, ArithmeticFunction.vonMangoldt_apply_prime]
    · have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      simp only [primeLog, hp, ↓reduceIte, zero_sub, abs_neg, e]
      unfold Rz
      split <;> simp [abs_of_nonneg hnn, hnn]
  have hs (a : ℕ) (ha : a ∈ D) : ∑ q ∈ Q, e (v a q) ≤ (|B|+1) * Real.sqrt x := by
    have hinj : Set.InjOn (v a) (Q : Set ℕ) := by
      intro q hq q' hq' heq
      have h := congrArg (fun n : ℕ => (n : ℤ)) heq
      simp only [v, Int.toNat_of_nonneg (hv _ ha q hq).1.le,
        Int.toNat_of_nonneg (hv _ ha q' hq').1.le, add_left_inj] at h
      exact_mod_cast mul_left_cancel₀ (by exact_mod_cast (hu _ ha).1.ne' : (a : ℤ) ≠ 0) h
    have hsub : Q.image (v a) ⊆ Ioc 0 ⌊x⌋₊ := by
      intro n hn
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      exact mem_Ioc.mpr ⟨by dsimp [v]; have := (hv _ ha _ hq).1; omega,Nat.le_floor (hv _ ha _ hq).2.2⟩
    rw [← sum_image hinj]
    calc _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, e n := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => he0 n)
         _ = Chebyshev.psi x - Chebyshev.theta x := by
           rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
           apply sum_congr rfl; intro n _; by_cases hp : n.Prime <;> simp [e,hp]
         _ ≤ B * Real.sqrt x := hB x
         _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (Real.sqrt_nonneg _)
  let term := fun a q => u a * c q *
    ((primeLog (v a q) - ArithmeticFunction.vonMangoldt (v a q) * Rz z (v a q) : ℝ) : ℂ)
  have hpt (a : ℕ) (ha : a ∈ D) (q : ℕ) (hq : q ∈ Q) : ‖term a q‖ ≤ M * e (v a q) := by
    simp only [term, norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul _ (he _ (hv a ha q hq).2.1) (abs_nonneg _) hM
    simpa using mul_le_mul (hu a ha).2 (hc q hq) (norm_nonneg _) zero_le_one
  change ‖∑ q ∈ Q, ∑ a ∈ D, term a q‖ ≤ _
  rw [sum_comm]
  calc _ ≤ ∑ a ∈ D, ∑ q ∈ Q, ‖term a q‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
       _ ≤ ∑ _a ∈ D, M * ((|B|+1)*Real.sqrt x) := by
            apply sum_le_sum
            intro a ha
            refine (sum_le_sum (hpt a ha)).trans ?_
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hs a ha) hM
       _ ≤ x^(1/6 : ℝ) * (M * ((|B|+1)*Real.sqrt x)) := by
            rw [sum_const, nsmul_eq_mul]; gcongr
       _ = _ := by
            rw [Real.sqrt_eq_rpow, show (2/3 : ℝ) = 1/6+1/2 by norm_num,
              Real.rpow_add (zero_lt_one.trans_le hx)]
            ring

end KcShiftTuple
