import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APDefs

/-! Möbius coefficients of the common-modulus compatibility term. -/
namespace TDAP.Mean
open Finset
noncomputable section

def localTerm (n₁ n₂ d : ℕ) : ℝ :=
  if (d:ℤ) ∣ (n₁:ℤ) - n₂ then (d.totient:ℝ) else 0

def coeff (n₁ n₂ d : ℕ) : ℝ :=
  ∑ h ∈ d.divisors, (ArithmeticFunction.moebius (d/h):ℝ) * localTerm n₁ n₂ h

theorem invert {f g : ℕ → ℝ} :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n/d):ℝ) * g d = f n := by
  rw [ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    (Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a:ℝ) * g b)).congr_left

theorem sum_coeff (n₁ n₂ : ℕ) :
    ∀ d > 0, ∑ h ∈ d.divisors, coeff n₁ n₂ h = localTerm n₁ n₂ d :=
  invert.mpr fun _ _ => rfl

theorem abs_coeff_le (n₁ n₂ d : ℕ) :
    |coeff n₁ n₂ d| ≤
      ∑ h ∈ d.divisors, if (h:ℤ) ∣ (n₁:ℤ) - n₂ then (h:ℝ) else 0 := by
  unfold coeff
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun h _ => ?_)
  have hm : |(ArithmeticFunction.moebius (d/h):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/h))
  rw [abs_mul, localTerm]
  split
  · rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h.totient)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hm).trans (by exact_mod_cast (Nat.totient_le h))
  · simp

end
end TDAP.Mean
