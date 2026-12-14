import Mathlib

namespace GBDiag

open Finset
noncomputable section

/-- The empty prime support at zero assigns weight one to the exceptional value. -/
def ell (w : ℕ) (K : ℝ) (n : ℤ) : ℝ :=
  ∏ p ∈ n.natAbs.primeFactors.filter (w < ·), (1 + K / p)

theorem ell_ge_one (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (n : ℤ) :
    1 ≤ ell w K n :=
  one_le_prod₀ (fun p _ => le_add_of_nonneg_right (div_nonneg hK (Nat.cast_nonneg p)))

@[simp] theorem ell_zero (w : ℕ) (K : ℝ) : ell w K 0 = 1 := by
  simp [ell]

@[simp] theorem ell_one (w : ℕ) (K : ℝ) : ell w K 1 = 1 := by
  simp [ell]

theorem ell_mul_le (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (m n : ℤ) :
    ell w K (m * n) ≤ ell w K m * ell w K n := by
  by_cases hm : m = 0
  · simpa [hm] using ell_ge_one w hK n
  by_cases hn : n = 0
  · simpa [hn] using ell_ge_one w hK m
  unfold ell
  rw [Int.natAbs_mul, Nat.primeFactors_mul (by simpa) (by simpa), filter_union,
    ← prod_union_inter]
  exact le_mul_of_one_le_right
    (prod_nonneg (fun _ _ => by positivity))
    (one_le_prod₀ (fun p _ => le_add_of_nonneg_right (div_nonneg hK (Nat.cast_nonneg p))))

end
end GBDiag
