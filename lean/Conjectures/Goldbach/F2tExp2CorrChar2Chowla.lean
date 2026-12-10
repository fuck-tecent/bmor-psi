import Mathlib
import Conjectures.Goldbach.F2tExp2CorrChar2Chowla.Part29dQuadrantExp2AssemblyFq

-- Based on the characteristic-two Chowla formalization by HY Wang, nap, and the
-- Part 29 extension contributed by xiaodu121, revision b4f8c270fa163ae518dabe01a7c7b3b7aed1f0e8.
-- The foundational modules use the Goldbach project adaptation by danbaofan666.
-- The MIT permission and copyright notice accompanies Part27b2DCompleteChowlaFq.
-- Source: https://github.com/CappuChira/fq-char2-full-chowla-collapse/pull/1
-- The coefficient-vector comparison below works over every finite field of characteristic two.

namespace GoldbachF2tExp2Corr

open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2D

private theorem correlation_eq {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → Polynomial K) (n : ℕ) :
    (1 / (Fintype.card K : ℝ) ^ n) *
      ((∑ c : Fin n → K, ∏ i : Fin L, muK
        (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + h i) : ℤ) : ℝ) =
      fullSpaceCorrK K h n := by
  classical
  let _ := fintypeMonicDegK K n
  let e := (degreeLTEquivFun K n).symm.trans (degreeLTEquivMonicDegK K n)
  have hs : (∑ c : Fin n → K, ∏ i : Fin L, muK
      (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) + h i)) =
      ∑ F : MonicDegK K n, ∏ i : Fin L, muK (F.1 + h i) := by
    apply Fintype.sum_equiv e
    intro c
    rfl
  unfold fullSpaceCorrK
  rw [hs]
  rfl

end GoldbachF2tExp2Corr

theorem Conjectures.Goldbach.F2tExp2CorrChar2Chowla : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let q : ℕ := Fintype.card K; let evenFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin m → K, ∏ i : Fin L, muK ((monicPoly m c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let oddFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin (m + 1) → K, ∏ i : Fin L, muK ((degLTPoly (m + 1) c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let evenFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|evenFibreSumK m (degLTPoly m c)| : ℝ) / (q : ℝ) ^ m; let oddFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|oddFibreSumK m (monicPoly m c)| : ℝ) / (q : ℝ) ^ (m + 1); let fullSpaceFibreL1K : ℕ → ℝ := fun n => @ite ℝ (Even n) (Classical.propDecidable _) (evenFullSpaceFibreL1K (n / 2)) (oddFullSpaceFibreL1K (n / 2)); let fullSpaceCorrK : ℕ → ℝ := fun n => (1 / (q : ℝ) ^ n) * ((∑ c : Fin n → K, ∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ); let monicIrredFinsetK : ℕ → Finset (Polynomial K) := fun m => @Finset.filter (Polynomial K) Irreducible (Classical.decPred _) (@Finset.image (Fin m → K) (Polynomial K) (Classical.decEq _) (monicPoly m) Finset.univ); let Iq : ℕ → ℕ := fun m => (monicIrredFinsetK m).card; ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → |fullSpaceCorrK n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  classical
  intro K _ _ _ L hL h hh
  obtain ⟨C, hC, hbound⟩ := GoldbachF2tExp2CorrAux.Part29d.thm_exp2_corr_char2_chowla_Fq (K := K) hL h hh
  refine ⟨C, hC, fun n hn => ?_⟩
  simpa only [← GoldbachF2tExp2Corr.correlation_eq, GoldbachF2tExp2CorrAux.Part27a1.muK] using hbound n hn
