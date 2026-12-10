import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrA
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Tail
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SieveClasses

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

/-- The Euler product and the exponential truncation bound for the main term in
Lemma 15.2, for any squarefree sieving product and any number of forms. -/
theorem truncated_root_density {r P : ℕ} (N : ℤ) (a : Fin r → ℕ) (hP : Squarefree P)
    (R : ℕ) (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N a p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1) :
    |(∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ R),
        ((ArithmeticFunction.moebius d : ℝ) / d.totient) * (roots N a d).card) -
      ∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1))| ≤
      2 * Real.exp (-((R : ℝ) + 1)) := by
  classical
  let G := fun d : ℕ => ((ArithmeticFunction.moebius d : ℝ) / d.totient) * (roots N a d).card
  have hmult (s : Finset ℕ) (hs : s ⊆ P.primeFactors) : G (∏ p ∈ s, p) = ∏ p ∈ s, G p := by
    have hpr : ∀ p ∈ s, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (hs h)
    have hdiv : (∏ p ∈ s, p) ∣ P := by
      rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact Finset.prod_dvd_prod_of_subset s P.primeFactors id hs
    have hc := card_roots_squarefree N a (hP.squarefree_of_dvd hdiv)
    rw [Nat.primeFactors_prod hpr] at hc
    unfold G
    rw [moebius_div_totient_prod hs, hc, Nat.cast_prod, prod_mul_distrib]
  have hGp {p : ℕ} (hp : p.Prime) : G p = -(((roots N a p).card : ℝ) / ((p : ℝ) - 1)) := by
    dsimp [G]
    rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    push_cast
    ring
  have hS : (∑ p ∈ P.primeFactors, |G p|) =
      ∑ p ∈ P.primeFactors, ((roots N a p).card : ℝ) / ((p : ℝ) - 1) := by
    apply sum_congr rfl
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    rw [hGp hprime, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith))]
  have hprod : ∏ p ∈ P.primeFactors, (1 + G p) =
      ∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_congr rfl
    intro p hp
    simp only [hGp (Nat.prime_of_mem_primeFactors hp), sub_eq_add_neg]
  have ht := truncation_error_le hP G hmult R
  rw [hprod] at ht
  exact ht.trans (tail_exp_le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) R _
    (by rwa [hS]))

end KcShiftTuple
