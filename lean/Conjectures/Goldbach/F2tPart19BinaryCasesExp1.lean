import Mathlib
import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.Part27b2DCompleteChowlaFq

-- The binary bound is the two-point case, shifts 0 and h, of the verified complete
-- char-2 Chowla theorem thm_complete_char2_chowla_corr_Fq (Part27b2D), adapted from work by
-- nap and CappuChira: https://github.com/CappuChira/fq-char2-full-chowla-collapse
-- (lean/Char2Chowla), available as verified modules under
-- Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.

namespace GoldbachF2tPart19Bridge

open Char2Chowla.Part27a1 Char2Chowla.Part27b2D

theorem corr_eq {L : ℕ} (h : Fin L → Polynomial (ZMod 2)) (n : ℕ) :
    (1 / (2 : ℝ) ^ n) * |((∑ c : Fin n → ZMod 2, ∏ i : Fin L,
      muK (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + h i) : ℤ) : ℝ)| =
      |fullSpaceCorrK (ZMod 2) h n| := by
  classical
  letI := fintypeMonicDegK (ZMod 2) n
  have hs : (∑ c : Fin n → ZMod 2, ∏ i : Fin L,
      muK (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + h i)) =
      ∑ F : MonicDegK (ZMod 2) n, ∏ i : Fin L, muK (F.1 + h i) :=
    Fintype.sum_equiv ((degreeLTEquivFun (ZMod 2) n).symm.trans
      (degreeLTEquivMonicDegK (ZMod 2) n)) _ _ (fun c => rfl)
  have hq : (qK (ZMod 2) : ℝ) = 2 := by norm_num [qK, ZMod.card]
  rw [fullSpaceCorrK, abs_mul, hq, abs_of_nonneg (by positivity : 0 ≤ 1 / (2:ℝ)^n), hs]

end GoldbachF2tPart19Bridge

open GoldbachF2tPart19Bridge Char2Chowla.Part27a1 Char2Chowla.Part27b2D in
theorem Conjectures.Goldbach.F2tPart19BinaryCasesExp1 : (∀ (h : Polynomial (ZMod 2)), h ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → let muZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (1 / (2 : ℝ) ^ n) * |((∑ c : Fin n → ZMod 2, muZ2 (monicZ2 n c) * muZ2 (monicZ2 n c + h) : ℤ) : ℝ)| ≤ C / (n : ℝ)) := by
  intro h hh
  have hinj : Function.Injective (![0, h] : Fin 2 → Polynomial (ZMod 2)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨C, hC, hcorr⟩ := thm_complete_char2_chowla_corr_Fq (ZMod 2) 2 (by norm_num) _ hinj
  refine ⟨C, hC, fun n hn => ?_⟩
  intro muZ2 monicZ2
  have hmu : ∀ F, muZ2 F = muK F := fun F => by
    simp only [muZ2, muK, UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map]
  have hsum : (∑ c : Fin n → ZMod 2, muZ2 (monicZ2 n c) * muZ2 (monicZ2 n c + h)) =
      ∑ c : Fin n → ZMod 2, ∏ i : Fin 2,
        muK (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) +
          (![0, h] : Fin 2 → Polynomial (ZMod 2)) i) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fin.prod_univ_two, hmu, hmu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    rfl
  rw [hsum, corr_eq]
  exact hcorr n hn
