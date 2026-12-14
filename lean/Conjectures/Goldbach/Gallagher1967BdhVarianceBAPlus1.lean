import Mathlib
import Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance

open Finset
open scoped BigOperators

theorem Conjectures.Goldbach.Gallagher1967BdhVarianceBAPlus1 : (letI := Classical.propDecidable;
∀ (A : ℝ), 0 < A →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X Q : ℕ), 3 ≤ X → 1 ≤ Q →
      (Q : ℝ) ≤ (X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 1))) →
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
          ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
              ArithmeticFunction.vonMangoldt n) -
            (X : ℝ) / (Nat.totient q : ℝ)) ^ 2) ≤
        C * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  intro A hA
  obtain ⟨C_bdh, hC_bdh, hbdh⟩ :=
    Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance A hA
  refine ⟨2 * C_bdh, by positivity, fun X Q hX hQ hQ_le => ?_⟩
  have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog_gt1 : (1 : ℝ) < Real.log (X : ℝ) := by
    have hexp : Real.exp 1 < (X : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hX3
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h1
  have hlog_pos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hrpow_le1 : (Real.log (X : ℝ)) ^ (-(A + 1)) ≤ 1 := by
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_gt1.le (by linarith))
  have hQX : (Q : ℝ) ≤ (X : ℝ) :=
    hQ_le.trans (by nlinarith)
  have hmain := hbdh (X : ℝ) Q hX3 hQ hQX
  rw [Nat.floor_natCast] at hmain
  have hQ_term : (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤
      ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
    calc (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ)
        ≤ ((X : ℝ) * ((Real.log (X : ℝ)) ^ (-(A + 1)))) * (X : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_le hX_pos.le) hlog_pos.le
      _ = ((X : ℝ) ^ 2) * (((Real.log (X : ℝ)) ^ (-(A + 1))) * (Real.log (X : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
          rw [← Real.rpow_add hlog_pos]; congr 2; ring
  have hdiv_eq : ((X : ℝ) ^ 2) / ((Real.log (X : ℝ)) ^ A) =
      ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
    rw [Real.rpow_neg hlog_pos.le, div_eq_mul_inv]
  have hrhs : C_bdh * ((Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) + ((X : ℝ) ^ 2) / ((Real.log (X : ℝ)) ^ A)) ≤
      (2 * C_bdh) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
    rw [hdiv_eq]
    nlinarith [hC_bdh, hQ_term]
  exact hmain.trans hrhs
