import Mathlib
import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.Part27b2DCompleteChowlaFq

-- The bound is the headline theorem pair thm_complete_char2_chowla_full_Fq and
-- thm_complete_char2_chowla_corr_Fq of Part27b2D, adapted from work by nap and CappuChira.
-- Source: https://github.com/CappuChira/fq-char2-full-chowla-collapse (lean/Char2Chowla),
-- available here as the verified modules under Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.
-- This file only identifies the coefficient-vector sums with the subtype sums used upstream.

namespace GoldbachF2tPart27Bridge

open Char2Chowla.Part27a1 Char2Chowla.Part27b2D

end GoldbachF2tPart27Bridge

open GoldbachF2tPart27Bridge Char2Chowla.Part27a1 Char2Chowla.Part27b2D in
theorem Conjectures.Goldbach.F2tPart27FqCompleteExp1Chowla : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let evenFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin m → K, ∏ i : Fin L, muK ((monicPoly m c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let oddFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin (m + 1) → K, ∏ i : Fin L, muK ((degLTPoly (m + 1) c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let evenL1 : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|evenFibreSumK m (degLTPoly m c)| : ℝ) / (q : ℝ) ^ m; let oddL1 : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|oddFibreSumK m (monicPoly m c)| : ℝ) / (q : ℝ) ^ (m + 1); let fullSpaceFibreL1K : ℕ → ℝ := fun n => @ite ℝ (Even n) (Classical.propDecidable _) (evenL1 (n / 2)) (oddL1 (n / 2)); let fullSpaceCorrK : ℕ → ℝ := fun n => (1 / (q : ℝ) ^ n) * ((∑ c : Fin n → K, ∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ); (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → fullSpaceFibreL1K n ≤ C / (n : ℝ)) ∧ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |fullSpaceCorrK n| ≤ C / (n : ℝ))) 
 := by
  intro K _ _ _ L hL h hinj q muK' lamK monicPoly degLTPoly evenFS oddFS evenL1 oddL1 fullL1 corr
  have hq : (q : ℝ) = (qK K : ℝ) := rfl
  have hEin : ∀ m F₁, evenFS m F₁ = evenFibreSumK h m F₁ := by
    intro m F₁
    letI := fintypeMonicDegK K m
    rw [evenFibreSumK]
    exact Fintype.sum_equiv ((degreeLTEquivFun K m).symm.trans (degreeLTEquivMonicDegK K m)) _ _
      (fun c => rfl)
  have hOin : ∀ m F₁, oddFS m F₁ = oddFibreSumK h m F₁ := by
    intro m F₁
    letI := fintypeDegreeLTK K (m + 1)
    rw [oddFibreSumK]
    exact Fintype.sum_equiv (degreeLTEquivFun K (m + 1)).symm _ _ (fun c => rfl)
  have hE : ∀ m, evenL1 m = evenFullSpaceFibreL1K h m := by
    intro m
    letI := fintypeDegreeLTK K m
    rw [evenFullSpaceFibreL1K]
    simp only [evenL1, hEin, hq]
    congr 1
    exact Fintype.sum_equiv (degreeLTEquivFun K m).symm _ _ (fun c => rfl)
  have hO : ∀ m, oddL1 m = oddFullSpaceFibreL1K h m := by
    intro m
    letI := fintypeMonicDegK K m
    rw [oddFullSpaceFibreL1K]
    simp only [oddL1, hOin, hq]
    congr 1
    exact Fintype.sum_equiv ((degreeLTEquivFun K m).symm.trans (degreeLTEquivMonicDegK K m)) _ _
      (fun c => rfl)
  have hF : ∀ n, fullL1 n = fullSpaceFibreL1K K h n := by
    intro n
    rw [fullSpaceFibreL1K]
    simp only [fullL1]
    by_cases hn : Even n
    · rw [if_pos hn, if_pos hn, hE]
    · rw [if_neg hn, if_neg hn, hO]
  have hC : ∀ n, corr n = fullSpaceCorrK K h n := by
    intro n
    letI := fintypeMonicDegK K n
    rw [fullSpaceCorrK]
    have hs : (∑ c : Fin n → K, ∏ i : Fin L, muK' (monicPoly n c + h i)) =
        ∑ F : MonicDegK K n, ∏ i : Fin L, muK (F.1 + h i) :=
      Fintype.sum_equiv ((degreeLTEquivFun K n).symm.trans (degreeLTEquivMonicDegK K n)) _ _
        (fun c => rfl)
    simp only [corr, hs, hq]
  obtain ⟨C1, hC1, hfull⟩ := thm_complete_char2_chowla_full_Fq K L hL h hinj
  obtain ⟨C2, hC2, hcorr⟩ := thm_complete_char2_chowla_corr_Fq K L hL h hinj
  exact ⟨⟨C1, hC1, fun n hn => (hF n).symm ▸ hfull n hn⟩,
    ⟨C2, hC2, fun n hn => (hC n).symm ▸ hcorr n hn⟩⟩
