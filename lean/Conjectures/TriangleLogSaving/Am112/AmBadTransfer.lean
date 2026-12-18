import Conjectures.TriangleLogSaving.Am112.AmBad
import Conjectures.TriangleLogSaving.Am112.AmLocal
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace PairBudget
open Finset
noncomputable section

theorem transfer_point (y z N h n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (hh : h ≤ N)
    (hr : 0 < retained y.primesLE z) :
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h) ≤
      (Real.log (2*(N:ℝ)))^2/(retained y.primesLE z)^2 * (sieve y.primesLE z h n)^2 +
      Real.log (2*(N:ℝ))*(bad y.primesLE n + bad y.primesLE (n+h)) := by
  classical
  let P := y.primesLE
  let L := Real.log (2*(N:ℝ))
  let R := retained P z
  have hN : 1 ≤ N := hn.trans hnN
  have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLn : ArithmeticFunction.vonMangoldt n ≤ L := by
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 2*N by omega))
  have hLnh : ArithmeticFunction.vonMangoldt (n+h) ≤ L := by
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show n+h ≤ 2*N by omega))
  have hLambda : 0 ≤ L^2/R^2*(sieve P z h n)^2 := by
    exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  change ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h) ≤
     L^2/R^2*(sieve P z h n)^2 + L*(bad P n + bad P (n+h))
  by_cases hg : ∀ p ∈ P, ¬ p ∣ n ∧ ¬ p ∣ n+h
  · have hs : sieve P z h n = R := sieve_value z hg
    rw [hs,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    exact (show ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h) ≤
        L^2 by simpa only [pow_two] using
          mul_le_mul hLn hLnh ArithmeticFunction.vonMangoldt_nonneg hL).trans
      (le_add_of_nonneg_right (mul_nonneg hL (add_nonneg (bad_nonneg _ _) (bad_nonneg _ _))))
  · push Not at hg
    obtain ⟨p,hp,hhp⟩ := hg
    by_cases hd : p ∣ n
    · have hb : ArithmeticFunction.vonMangoldt n ≤ bad P n := bad_ge hp hd
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n * L :=
          mul_le_mul_of_nonneg_left hLnh ArithmeticFunction.vonMangoldt_nonneg
        _ = L*ArithmeticFunction.vonMangoldt n := mul_comm _ _
        _ ≤ L*(bad P n + bad P (n+h)) :=
          mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_right (bad_nonneg _ _))) hL
        _ ≤ _ := le_add_of_nonneg_left hLambda
    · have hb : ArithmeticFunction.vonMangoldt (n+h) ≤ bad P (n+h) := bad_ge hp (hhp hd)
      calc
        _ ≤ L*ArithmeticFunction.vonMangoldt (n+h) :=
          mul_le_mul_of_nonneg_right hLn ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ L*(bad P n + bad P (n+h)) :=
          mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_left (bad_nonneg _ _))) hL
        _ ≤ _ := le_add_of_nonneg_left hLambda

theorem transfer_shift (y z N h : ℕ) (hN : 1 ≤ N) (hh : h ≤ N)
    (hr : 0 < retained y.primesLE z) :
    (∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h)) ≤
      (Real.log (2*(N:ℝ)))^2/(retained y.primesLE z)^2 *
        (∑ n ∈ range (N+1), (sieve y.primesLE z h n)^2) + 2*(y:ℝ)*(Real.log (2*(N:ℝ)))^2 := by
  let P := y.primesLE
  let L := Real.log (2*(N:ℝ))
  let A := L^2/(retained P z)^2
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsub : Icc 1 N ⊆ range (N+1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  have hs : (∑ n ∈ Icc 1 N, (sieve P z h n)^2) ≤
      ∑ n ∈ range (N+1), (sieve P z h n)^2 :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hb : (∑ n ∈ Icc 1 N, (bad P n + bad P (n+h))) ≤ 2*(y:ℝ)*L :=
    bad_sum y N h hh
  change _ ≤ A * (∑ n ∈ range (N+1), (sieve P z h n)^2) + 2*(y:ℝ)*L^2
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (A*(sieve P z h n)^2 + L*(bad P n + bad P (n+h))) := by
      apply sum_le_sum
      intro n hn
      exact transfer_point y z N h n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hh hr
    _ = A*(∑ n ∈ Icc 1 N, (sieve P z h n)^2) + L*(∑ n ∈ Icc 1 N, (bad P n + bad P (n+h))) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ A*(∑ n ∈ range (N+1), (sieve P z h n)^2) + L*(2*(y:ℝ)*L) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hs hA) (mul_le_mul_of_nonneg_left hb hL)
    _ = _ := by ring

theorem transfer (y z N H : ℕ) (hN : 1 ≤ N) (hh : H ≤ N)
    (hr : 0 < retained y.primesLE z) :
    (∑ h ∈ Icc 1 H, ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h)) ≤
      (Real.log (2*(N:ℝ)))^2/(retained y.primesLE z)^2 *
        (∑ h ∈ Icc 1 H, ∑ n ∈ range (N+1), (sieve y.primesLE z h n)^2) +
          2*(H:ℝ)*y*(Real.log (2*(N:ℝ)))^2 := by
  let L := Real.log (2*(N:ℝ))
  let A := L^2/(retained y.primesLE z)^2
  change _ ≤ A*(∑ h ∈ Icc 1 H, ∑ n ∈ range (N+1), (sieve y.primesLE z h n)^2) +
    2*(H:ℝ)*y*L^2
  calc
    _ ≤ ∑ h ∈ Icc 1 H, (A*(∑ n ∈ range (N+1), (sieve y.primesLE z h n)^2) + 2*(y:ℝ)*L^2) := by
      apply sum_le_sum
      intro h hp
      exact transfer_shift y z N h hN ((mem_Icc.mp hp).2.trans hh) hr
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      ring

end
end PairBudget
