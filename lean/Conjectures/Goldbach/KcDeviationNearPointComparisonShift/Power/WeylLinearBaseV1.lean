import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

theorem eK_mul_nat (x : ℝ) (n : ℕ) :
    KcNpc.eK (x * (n : ℝ)) = KcNpc.eK x ^ n := by
  induction n with
  | zero => simpa using KcNpc.parseval_eK_int (0 : ℤ)
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      KcNpc.parseval_eK_add, ih, pow_succ]

theorem geometric_Icc_product (z : ℂ) (ℓ : ℕ) :
    (∑ n ∈ Icc 1 ℓ, z ^ n) * (z - 1) = z ^ (ℓ + 1) - z := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ + 1), add_mul, ih]
    rw [pow_succ z (ℓ + 1)]
    ring

theorem geometric_Icc_norm_product (α : ℝ) (ℓ : ℕ) :
    ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK α ^ n‖ * ‖KcNpc.eK α - 1‖ ≤ 2 := by
  calc
    _ = ‖(∑ n ∈ Icc 1 ℓ, KcNpc.eK α ^ n) * (KcNpc.eK α - 1)‖ :=
      (norm_mul _ _).symm
    _ = ‖KcNpc.eK α ^ (ℓ + 1) - KcNpc.eK α‖ := by
      rw [geometric_Icc_product]
    _ ≤ ‖KcNpc.eK α ^ (ℓ + 1)‖ + ‖KcNpc.eK α‖ := norm_sub_le _ _
    _ = 2 := by simp only [norm_pow, KcNpc.parseval_norm_eK, one_pow]; norm_num

theorem inverse_linear (α β T : ℝ) (ℓ N : ℕ)
    (hN : 1 ≤ N) (hT : 0 < T)
    (hlarge : (N : ℝ) / T ≤
      ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK (α * (n : ℝ) + β)‖) :
    ∃ a : ℤ, |α - (a : ℝ)| ≤ T / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have heq : (∑ n ∈ Icc 1 ℓ, KcNpc.eK (α * (n : ℝ) + β)) =
      (∑ n ∈ Icc 1 ℓ, KcNpc.eK α ^ n) * KcNpc.eK β := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [KcNpc.parseval_eK_add, eK_mul_nat]
  have hnorm : ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK (α * (n : ℝ) + β)‖ =
      ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK α ^ n‖ := by
    rw [heq, norm_mul, KcNpc.parseval_norm_eK, mul_one]
  rw [hnorm] at hlarge
  let a : ℤ := round α
  let δ : ℝ := |α - (a : ℝ)|
  refine ⟨a, ?_⟩
  change δ ≤ T / (N : ℝ)
  by_cases hδ : δ = 0
  · rw [hδ]
    positivity
  have hδpos : 0 < δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hδ)
  have hchord : 2 * δ ≤ ‖KcNpc.eK α - 1‖ := by
    apply KcNpc.model_eK_sub_one_ge α δ hδpos
    intro k
    exact round_le α k
  have hm : (N : ℝ) / T * (2 * δ) ≤ 2 := by
    calc
      _ ≤ ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK α ^ n‖ * ‖KcNpc.eK α - 1‖ :=
        mul_le_mul hlarge hchord (by positivity) (norm_nonneg _)
      _ ≤ 2 := geometric_Icc_norm_product α ℓ
  have hm' : (2 * (N : ℝ) * δ) / T ≤ 2 := by
    convert hm using 1 <;> ring
  have hm'' := (div_le_iff₀ hT).mp hm'
  apply (le_div_iff₀ hNr).mpr
  nlinarith

theorem inverse_linear_polynomial (P : Polynomial ℝ) (ℓ N : ℕ) (T : ℝ)
    (hP : P.natDegree ≤ 1) (hN : 1 ≤ N) (hT : 0 < T)
    (hlarge : (N : ℝ) / T ≤ ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK (P.eval (n : ℝ))‖) :
    ∃ a : ℤ, |P.coeff 1 - (a : ℝ)| ≤ T / (N : ℝ) := by
  have heq (n : ℕ) : P.eval (n : ℝ) = P.coeff 1 * (n : ℝ) + P.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  apply inverse_linear (P.coeff 1) (P.coeff 0) T ℓ N hN hT
  simpa only [heq] using hlarge

end KcNpcShift
