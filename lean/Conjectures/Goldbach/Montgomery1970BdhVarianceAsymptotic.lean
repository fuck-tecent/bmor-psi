import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic

theorem Conjectures.Goldbach.Montgomery1970BdhVarianceAsymptotic : (letI := Classical.propDecidable;
∀ (A : ℝ), 0 < A →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X Q : ℕ), 3 ≤ X → 1 ≤ Q → Q ≤ X →
      |(∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
            ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
                ArithmeticFunction.vonMangoldt n) -
              (X : ℝ) / (Nat.totient q : ℝ)) ^ 2) -
        (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ)| ≤
        C * ((Q : ℝ) * (X : ℝ) * Real.log (2 * (X : ℝ) / (Q : ℝ)) +
             ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)))) := by
  letI := Classical.propDecidable
  intro A hA
  obtain ⟨C_m, hC_m, hbd⟩ := Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic A hA
  refine ⟨C_m, hC_m, ?_⟩
  intro X Q hX3 hQ1 hQX
  have hx3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
  have hQx : (Q : ℝ) ≤ (X : ℝ) := by exact_mod_cast hQX
  have h := hbd (X : ℝ) Q hx3 hQ1 hQx
  rw [Nat.floor_natCast] at h
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hpow : ((X : ℝ) ^ 2) / ((Real.log (X : ℝ)) ^ A) =
      ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
    rw [Real.rpow_neg hlog_nn, div_eq_mul_inv]
  rw [hpow] at h
  exact h
