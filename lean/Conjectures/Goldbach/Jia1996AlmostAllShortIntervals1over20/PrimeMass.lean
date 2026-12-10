import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open Finset Filter
open scoped Topology
namespace JiaShort

noncomputable def proper (m : ℕ) : ℝ :=
  if m.Prime then 0 else ArithmeticFunction.vonMangoldt m

theorem proper_nn (m : ℕ) : 0 ≤ proper m := by
  unfold proper
  split <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg

noncomputable def excess (n H : ℕ) := ∑ m ∈ Ioc n (n+H), proper m

theorem cover (X H : ℕ) (hH : H ≤ X) :
    ∑ n ∈ Icc X (2*X), excess n H ≤
      H * (Chebyshev.psi (3*X) - Chebyshev.theta (3*X)) := by
  classical
  let U := Ioc 0 (3*X)
  let A := Icc X (2*X)
  have row (n : ℕ) (hn : n ∈ A) : excess n H =
      ∑ m ∈ U, if m ∈ Ioc n (n+H) then proper m else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (by intros; rfl)
    ext m
    simp only [U, mem_filter, mem_Ioc]
    have hn' := (mem_Icc.mp hn).2
    omega
  have col (m : ℕ) : (A.filter (fun n => m ∈ Ioc n (n+H))).card ≤ H := by
    apply (Finset.card_le_card (t := Ico (m-H) m) ?_).trans
    · rw [Nat.card_Ico]; omega
    · intro n hn
      have h := mem_Ioc.mp (mem_filter.mp hn).2
      exact mem_Ico.mpr ⟨by omega,h.1⟩
  have total : (∑ m ∈ U, proper m) = Chebyshev.psi (3*X) - Chebyshev.theta (3*X) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, Nat.floor_natCast,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : m.Prime <;> simp [proper,h]
  rw [← total, Finset.mul_sum]
  calc
    _ = ∑ n ∈ A, ∑ m ∈ U, if m ∈ Ioc n (n+H) then proper m else 0 := sum_congr rfl row
    _ = _ := Finset.sum_comm
    _ ≤ ∑ m ∈ U, (H:ℝ)*proper m := by
      apply sum_le_sum
      intro m _
      rw [← Finset.sum_filter]
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (col m) : (_:ℝ) ≤ H) (proper_nn _)

theorem high_excess (X H : ℕ) (hH : H ≤ X) (hH0 : 0 < H) :
    (((Icc X (2*X)).filter (fun n => (H:ℝ)/4 < excess n H)).card : ℝ) ≤
      4*(Chebyshev.psi (3*X)-Chebyshev.theta (3*X)) := by
  classical
  let P := (Icc X (2*X)).filter (fun n => (H:ℝ)/4 < excess n H)
  have hf : (P.card:ℝ)*((H:ℝ)/4) ≤ (H:ℝ)*(Chebyshev.psi (3*X)-Chebyshev.theta (3*X)) := calc
    _ = ∑ _n ∈ P, (H:ℝ)/4 := by simp
    _ ≤ ∑ n ∈ P, excess n H := sum_le_sum fun n hn => (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ Icc X (2*X), excess n H := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro n _ _; exact sum_nonneg fun m _ => proper_nn m)
    _ ≤ _ := cover X H hH
  change (P.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right (a := (H:ℝ)) _ (by exact_mod_cast hH0)
  linarith only [hf]

end JiaShort
