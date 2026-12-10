import Mathlib
import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm

-- Square shifts are a special case of the verified arbitrary-shift k-point bound
-- Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm, which is adapted from work by
-- nap and CappuChira (https://github.com/CappuChira/fq-char2-full-chowla-collapse).
-- Frobenius is injective on F_2[T], so distinct g give distinct shifts g^2, and the
-- k-dependent factor k * 2^(8k) is absorbed into the constant.

namespace GoldbachF2tSquareShiftBridge

theorem sq_injective {k : ℕ} (g : Fin k → Polynomial (ZMod 2)) (hg : Function.Injective g) :
    Function.Injective (fun i => (g i) ^ 2) := by
  intro i j hij
  apply hg
  have h := frobenius_inj (Polynomial (ZMod 2)) 2
  exact h (by simpa [frobenius_def] using hij)

end GoldbachF2tSquareShiftBridge

open GoldbachF2tSquareShiftBridge in
theorem Conjectures.Goldbach.F2tSquareShiftKpointChowla : (∀ (k : ℕ) (g : Fin k → Polynomial (ZMod 2)) (H : ℕ), 1 ≤ k → Function.Injective g → (∀ i, ((g i) ^ 2).natDegree ≤ H) → ∃ (C : ℝ) (d₀ : ℕ), 0 < C ∧ 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → (1 / (2 : ℝ) ^ d) * |((∑ c : Fin d → ZMod 2, ∏ i : Fin k, ((@UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _ (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + (g i) ^ 2)) : ℤ)) : ℝ)| ≤ C * ((k : ℝ) ^ 2 * Real.log (d : ℝ) + (k : ℝ) ^ 2 * (H : ℝ)) / (d : ℝ)) := by
  intro k g H hk hg hH
  obtain ⟨C, d₀, hC, hd₀, hbound⟩ :=
    Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm k (fun i => (g i) ^ 2) H hk
      (sq_injective g hg) hH
  refine ⟨C * ((k : ℝ) * (2 : ℝ) ^ (8 * k)), d₀, by positivity, hd₀, ?_⟩
  intro d hd
  refine (hbound d hd).trans ?_
  have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * k) := one_le_pow₀ (by norm_num)
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := by positivity
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have hnum : C * ((k : ℝ) ^ 3 * (2 : ℝ) ^ (8 * k) * Real.log (d : ℝ) + (k : ℝ) ^ 3 * (H : ℝ)) ≤
      C * ((k : ℝ) * (2 : ℝ) ^ (8 * k)) * ((k : ℝ) ^ 2 * Real.log (d : ℝ) + (k : ℝ) ^ 2 * (H : ℝ)) := by
    have h1 : (k : ℝ) ^ 3 * (H : ℝ) ≤ (k : ℝ) ^ 3 * (H : ℝ) * (2 : ℝ) ^ (8 * k) :=
      le_mul_of_one_le_right (by positivity) hA
    have h2 : C * ((k : ℝ) ^ 3 * (H : ℝ)) ≤ C * ((k : ℝ) ^ 3 * (H : ℝ) * (2 : ℝ) ^ (8 * k)) :=
      mul_le_mul_of_nonneg_left h1 hC.le
    nlinarith
  exact div_le_div_of_nonneg_right hnum (by positivity)
