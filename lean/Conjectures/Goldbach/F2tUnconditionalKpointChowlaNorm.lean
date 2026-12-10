import Mathlib
import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.Part27b2DCompleteChowlaFq

-- The correlation theorem and its supporting modules are adapted from work by nap and CappuChira.
-- Source at the reviewed revision
-- https://github.com/CappuChira/fq-char2-full-chowla-collapse/tree/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla
-- The adaptation specializes the finite field, identifies the two polynomial sums,
-- and expresses the resulting inverse-degree estimate in the prescribed form.
-- The original source notices are retained. The root LICENSE contains the Apache 2.0
-- terms, and the upstream MIT notice accompanies Part27b2DCompleteChowlaFq.

namespace GoldbachF2tChowlaBridge

open Char2Chowla.Part27a1 Char2Chowla.Part27b2D

private theorem muK_eq_moebius (F : Polynomial (ZMod 2)) :
    muK F = UniqueFactorizationMonoid.moebius F := by
  classical
  simp only [muK, UniqueFactorizationMonoid.moebius, UniqueFactorizationMonoid.normalizedFactors,
    Multiset.card_map]

private theorem coefficient_sum_correlation (k d : ℕ) (h : Fin k → Polynomial (ZMod 2)) :
    (1 / (2:ℝ)^d) *
      |((∑ c : Fin d → ZMod 2, ∏ i : Fin k, UniqueFactorizationMonoid.moebius
        (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j:ℕ) + h i)) : ℝ)| =
      |fullSpaceCorrK (ZMod 2) h d| := by
  classical
  let _ := fintypeMonicDegK (ZMod 2) d
  let e := (degreeLTEquivFun (ZMod 2) d).symm.trans (degreeLTEquivMonicDegK (ZMod 2) d)
  have hs : (∑ c : Fin d → ZMod 2, ∏ i : Fin k, UniqueFactorizationMonoid.moebius
      (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j:ℕ) + h i)) =
      ∑ F : MonicDegK (ZMod 2) d, ∏ i : Fin k, muK (F.1 + h i) := by
    apply Fintype.sum_equiv e
    intro c
    exact Finset.prod_congr rfl (fun i _ => (muK_eq_moebius _).symm)
  have hq : (qK (ZMod 2) : ℝ) = 2 := by norm_num [qK, ZMod.card]
  rw [fullSpaceCorrK, abs_mul, hq, abs_of_nonneg (by positivity : 0 ≤ 1 / (2:ℝ)^d), ← hs]
  push_cast
  rfl

end GoldbachF2tChowlaBridge

open GoldbachF2tChowlaBridge Char2Chowla.Part27b2D in
theorem Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm : (∀ (k : ℕ) (h : Fin k → Polynomial (ZMod 2)) (H : ℕ), 1 ≤ k → Function.Injective h → (∀ i, (h i).natDegree ≤ H) → ∃ (C : ℝ) (d₀ : ℕ), 0 < C ∧ 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → (1 / (2 : ℝ) ^ d) * |((∑ c : Fin d → ZMod 2, ∏ i : Fin k, ((@UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _ (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + h i)) : ℤ)) : ℝ)| ≤ C * ((k : ℝ) ^ 3 * (2 : ℝ) ^ (8 * k) * Real.log (d : ℝ) + (k : ℝ) ^ 3 * (H : ℝ)) / (d : ℝ)) := by
  classical
  intro k h H hk hinj _
  obtain ⟨C, hC, hcorr⟩ := thm_complete_char2_chowla_corr_Fq (ZMod 2) k hk h hinj
  refine ⟨C, 4, hC, by decide, ?_⟩
  intro d hd
  rw [coefficient_sum_correlation]
  refine (hcorr d (by omega)).trans ?_
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 ≤ Real.log (d:ℝ) := (Real.le_log_iff_exp_le (by positivity)).2
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hk3 : (1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ hkR
  have hk2 : (1:ℝ) ≤ (2:ℝ)^(8*k) := one_le_pow₀ (by norm_num)
  have hweight : (1:ℝ) ≤ (k:ℝ)^3 * 2^(8*k) * Real.log (d:ℝ) + (k:ℝ)^3 * H :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk3 hk2) hlog).trans
      (le_add_of_nonneg_right (by positivity))
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC.le hweight) (by positivity)
