import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Main

namespace TwinPowerfulModuli

open Finset
open scoped Classical

def residueClass (N q a : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => Nat.mod n q = Nat.mod a q

private theorem class_sum (N q a : ℕ) :
    (∑ n ∈ residueClass N q a, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ (range (N+1)).filter (fun n => Nat.mod n q = Nat.mod a q), ArithmeticFunction.vonMangoldt n := by
  have hr : Icc 1 N = (range (N+1)).erase 0 := by ext i; simp; omega
  rw [residueClass,sum_filter,sum_filter,hr,sum_erase _ (f := fun n : ℕ =>
    if Nat.mod n q = Nat.mod a q then ArithmeticFunction.vonMangoldt n else 0) (by simp)]

/-- The desk's progression theorem gives a uniform estimate for every
reduced class with modulus at most N. -/
theorem progression_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N q a : ℕ, 3 ≤ N → 0 < q → q ≤ N → a.Coprime q →
      |(∑ n ∈ residueClass N q a, ArithmeticFunction.vonMangoldt n) - (N:ℝ)/q.totient| ≤
        C * Real.sqrt N * Real.log (2*(N:ℝ))^2 := by
  obtain ⟨K,hK,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨4*K, by positivity, ?_⟩
  intro N q a hN hq hqN ha
  have hn : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hqN' : (q:ℝ) ≤ N := by exact_mod_cast hqN
  have hlo : 0 ≤ Real.log (2*(q:ℝ)*N) := Real.log_nonneg (by nlinarith)
  have hhi : Real.log (2*(q:ℝ)*N) ≤ 2 * Real.log (2*(N:ℝ)) := by
    change _ ≤ ((2:ℕ):ℝ) * Real.log (2*(N:ℝ))
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hqN' (Nat.cast_nonneg N),sq_nonneg (N:ℝ)]
  rw [class_sum]
  refine (h q a N hq ha (by omega)).trans ?_
  calc
    _ ≤ K * Real.sqrt N * (2*Real.log (2*(N:ℝ)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hhi _) (by positivity)
    _ = _ := by ring

/-- All higher prime powers in one class contribute at most the global
Chebyshev difference ψ(N) − θ(N). -/
theorem higher_powers_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ N q a : ℕ,
      (∑ n ∈ (residueClass N q a).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) ≤
        E * Real.sqrt N := by
  obtain ⟨K,h⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|K|+1, by positivity, ?_⟩
  intro N q a
  calc
    _ ≤ Chebyshev.psi N - Chebyshev.theta N := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hr,hp⟩ := mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hr).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hp⟩
    _ ≤ K * Real.sqrt N := h N
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self K]) (Real.sqrt_nonneg _)

end TwinPowerfulModuli
