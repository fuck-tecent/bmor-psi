import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset

private theorem divisor_moment (W H : ℕ) (hH : 0 < H) :
    (∑ n ∈ Icc 1 W, (Nat.gcd H n : ℝ)^2) ≤
      (W : ℝ)*(∑ d ∈ H.divisors, (d : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 W, ∑ d ∈ H.divisors,
        if d ∣ n then (d : ℝ)^2 else 0 := by
      refine sum_le_sum fun n _ => ?_
      have hd := Nat.gcd_dvd_right H n
      have hm := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left H n, hH.ne'⟩
      rw [← sum_filter]
      exact single_le_sum (f := fun d : ℕ => (d : ℝ)^2)
        (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hm, hd⟩)
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun d _ => ?_
      have eq : (Icc 1 W).filter (fun n => d ∣ n) =
          (range W.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
        ext n
        simp only [mem_filter, mem_Icc, mem_range]
        grind
      rw [← sum_filter, eq]
      rw [sum_const, nsmul_eq_mul, Nat.card_multiples', sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self W d)
        (by positivity)

theorem Conjectures.Goldbach.FixedEvenEisensteinMatchingPrimeDivisorMoment : (by
  classical
  exact ∀ (D H A W : ℕ) (C : ℝ) (f : ℕ → ℂ),
    0 < D → 0 < H → H ∣ D → Nat.Coprime A H → 0 ≤ C →
    (∀ n ∈ Finset.Icc 1 W,
      ‖f n‖ ≤ C*(Nat.gcd H (A*n) : ℝ)/Real.sqrt ((D : ℝ)*(H : ℝ))) →
    (∑ n ∈ Finset.Icc 1 W, (Nat.gcd H (A*n) : ℝ)^2) ≤
      (W : ℝ)*(∑ d ∈ H.divisors, (d : ℝ)) ∧
    (∑ n ∈ Finset.Icc 1 W, ‖f n‖^2) ≤
      C^2*(W : ℝ)*(H.divisors.card : ℝ)/(D : ℝ)) := by
  intro D H A W C f hD hH _ ha _ hf
  have hu (n : ℕ) : Nat.gcd H (A*n) = Nat.gcd H n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel n ha, Nat.gcd_comm]
  have hsum := divisor_moment W H hH
  simp_rw [hu] at hf ⊢
  refine ⟨hsum, ?_⟩
  have hupp : ∑ d ∈ H.divisors, (d : ℝ) ≤ (H.divisors.card : ℝ)*H := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro d hd
    exact_mod_cast Nat.le_of_dvd hH (Nat.mem_divisors.mp hd).1
  have hh : 0 < (H : ℝ) := by exact_mod_cast hH
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ n ∈ Icc 1 W, C^2 * (Nat.gcd H n : ℝ)^2 / ((D : ℝ)*H) := by
      apply sum_le_sum
      intro n hn
      have t := pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
      rwa [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hd.le hh.le)] at t
    _ = C^2 * (∑ n ∈ Icc 1 W, (Nat.gcd H n : ℝ)^2) / ((D : ℝ)*H) := by
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    _ ≤ C^2 * ((W : ℝ)*((H.divisors.card : ℝ)*H)) / ((D : ℝ)*H) := by
      gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_left hupp (by positivity))
    _ = _ := by field_simp
