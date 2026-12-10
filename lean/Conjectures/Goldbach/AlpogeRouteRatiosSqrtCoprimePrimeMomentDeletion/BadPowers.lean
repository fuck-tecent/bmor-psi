import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget

namespace CoprimeDeletion
open Finset Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux

-- 沿用 MellinInductionArithmetic 的有限素数幂计数，将衰减率改为几何级数界所需的 1。
noncomputable def badWeight (N m : ℕ) : ℝ :=
  if Nat.Coprime m N then 0 else ArithmeticFunction.vonMangoldt m * ee 1 N m

lemma badWeight_nonneg (N m : ℕ) : 0 ≤ badWeight N m := by
  unfold badWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (ee_pos _ _ _).le

lemma badWeight_sum (N K : ℕ) (hN2 : 2 ≤ N) :
    ∑ m ∈ range K, badWeight N m ≤
      ∑ p ∈ N.primeFactors, Real.log p * (2*(1+Real.log N)) := by
  have hN : 0 < N := by omega
  have hlog : ∀ p ∈ N.primeFactors, (0:ℝ) ≤ Real.log p := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hnn : ∀ m : ℕ, ∀ p ∈ N.primeFactors, ∀ j ∈ range K,
      (0:ℝ) ≤ (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) := by
    intro m p hp j _
    split_ifs
    · exact mul_nonneg (hlog p hp) (ee_pos _ _ _).le
    · exact le_rfl
  have hpt : ∀ m ∈ range K, badWeight N m ≤ ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) := by
    intro m hm
    have hRHS : (0:ℝ) ≤ ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
        (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) :=
      Finset.sum_nonneg (fun p hp => Finset.sum_nonneg (hnn m p hp))
    unfold badWeight
    split_ifs with hbad
    · exact hRHS
    · by_cases hΛ : ArithmeticFunction.vonMangoldt m = 0
      · rw [hΛ, zero_mul]
        exact hRHS
      · obtain ⟨p, hp, j, hmj, hlg⟩ := bad_structure N m hbad hΛ hN.ne'
        have hjK : j ∈ range K := by
          rw [mem_range] at hm ⊢
          have h1 : j + 1 < p ^ (j + 1) :=
            Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hp).one_lt
          omega
        have hterm : ArithmeticFunction.vonMangoldt m * ee 1 N m =
            (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) := by
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmj), hlg, ← hmj]
        rw [hterm]
        exact le_trans (Finset.single_le_sum (hnn m p hp) hjK)
          (Finset.single_le_sum
            (f := fun p => ∑ j ∈ range K,
              (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0))
            (fun p hp => Finset.sum_nonneg (hnn m p hp)) hp)
  have hswap : ∑ m ∈ range K, ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) =
      ∑ p ∈ N.primeFactors, ∑ j ∈ range K, ∑ m ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
  have hin : ∀ p ∈ N.primeFactors, ∀ j ∈ range K, ∑ m ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) ≤
      Real.log p * ee 1 N (p ^ (j + 1)) := by
    intro p hp j _
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hlog p hp) (ee_pos _ _ _).le
  calc ∑ m ∈ range K, badWeight N m ≤ ∑ m ∈ range K, ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
        (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ N.primeFactors, ∑ j ∈ range K, ∑ m ∈ range K,
        (if m = p ^ (j + 1) then Real.log p * ee 1 N (p ^ (j + 1)) else 0) := hswap
    _ ≤ ∑ p ∈ N.primeFactors, ∑ j ∈ range K, Real.log p * ee 1 N (p ^ (j + 1)) :=
        Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hin p hp))
    _ = ∑ p ∈ N.primeFactors, Real.log p * ∑ j ∈ range K, ee 1 N (p ^ (j + 1)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p * (2*(1+Real.log N)) := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (hlog p hp)
        have hb := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget N hN2).1 p (Nat.prime_of_mem_primeFactors hp).two_le
        have ht := hb.1.sum_le_tsum (range K) (fun j _ => (Real.exp_pos _).le)
        simpa [ee, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ht.trans hb.2

lemma partial_bound (N K : ℕ) (hN2 : 2 ≤ N) :
    ∑ m ∈ range K, badWeight N m ≤ Real.log N * (2*(1+Real.log N)) := by
  have hN : 0 < N := by omega
  have hsumlog : ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
    rw [← Real.log_prod]
    · apply Real.log_le_log
      · exact Finset.prod_pos (fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
      · have h1 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
        have h2 : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_prod] at h2
        exact h2
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact (badWeight_sum N K hN2).trans (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsumlog (by positivity))

end CoprimeDeletion
