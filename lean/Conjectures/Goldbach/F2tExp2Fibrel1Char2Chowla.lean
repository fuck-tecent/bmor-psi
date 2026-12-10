import Conjectures.Goldbach.F2tExp2CorrChar2Chowla.Part29dQuadrantExp2AssemblyFq
import Mathlib

/-
复用 HY Wang、nap 与 xiaodu121 的特征二 Chowla 证明。
来源：https://github.com/CappuChira/fq-char2-full-chowla-collapse/pull/1
使用已验收的指数二纤维平均界，补充系数向量与多项式求和的等价转换。
-/

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2D
open scoped Classical

private theorem coefficient_even_sum {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → Polynomial K) (m : ℕ) (F₁ : Polynomial K) :
    evenFibreSumK h m F₁ =
      ∑ c : Fin m → K, ∏ i : Fin L, muK
        ((X ^ m + ∑ j : Fin m, C (c j) * X ^ (j : ℕ)) ^ 2 + X * F₁ ^ 2 + h i) := by
  classical
  let _ := fintypeMonicDegK K m
  unfold evenFibreSumK
  symm
  apply Fintype.sum_equiv ((degreeLTEquivFun K m).symm.trans (degreeLTEquivMonicDegK K m))
  intro c
  rfl

private theorem coefficient_odd_sum {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → Polynomial K) (m : ℕ) (F₁ : Polynomial K) :
    oddFibreSumK h m F₁ =
      ∑ c : Fin (m + 1) → K, ∏ i : Fin L, muK
        ((∑ j : Fin (m + 1), C (c j) * X ^ (j : ℕ)) ^ 2 + X * F₁ ^ 2 + h i) := by
  classical
  let _ := fintypeDegreeLTK K (m + 1)
  unfold oddFibreSumK
  symm
  apply Fintype.sum_equiv (degreeLTEquivFun K (m + 1)).symm
  intro c
  rfl

private theorem coefficient_even_avg {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → Polynomial K) (m : ℕ) :
    evenFullSpaceFibreL1K h m =
      (1 / (Fintype.card K : ℝ) ^ m) * ∑ c : Fin m → K,
        (|(∑ a : Fin m → K, ∏ i : Fin L, muK
          ((X ^ m + ∑ j : Fin m, C (a j) * X ^ (j : ℕ)) ^ 2 +
            X * (∑ j : Fin m, C (c j) * X ^ (j : ℕ)) ^ 2 + h i) : ℤ)| : ℝ) /
          (Fintype.card K : ℝ) ^ m := by
  classical
  let _ := fintypeDegreeLTK K m
  unfold evenFullSpaceFibreL1K qK
  congr 1
  symm
  apply Fintype.sum_equiv (degreeLTEquivFun K m).symm
  intro c
  rw [coefficient_even_sum]
  rfl

private theorem coefficient_odd_avg {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → Polynomial K) (m : ℕ) :
    oddFullSpaceFibreL1K h m =
      (1 / (Fintype.card K : ℝ) ^ m) * ∑ c : Fin m → K,
        (|(∑ a : Fin (m + 1) → K, ∏ i : Fin L, muK
          ((∑ j : Fin (m + 1), C (a j) * X ^ (j : ℕ)) ^ 2 +
            X * (X ^ m + ∑ j : Fin m, C (c j) * X ^ (j : ℕ)) ^ 2 + h i) : ℤ)| : ℝ) /
          (Fintype.card K : ℝ) ^ (m + 1) := by
  classical
  let _ := fintypeMonicDegK K m
  unfold oddFullSpaceFibreL1K qK
  congr 1
  symm
  apply Fintype.sum_equiv ((degreeLTEquivFun K m).symm.trans (degreeLTEquivMonicDegK K m))
  intro c
  rw [coefficient_odd_sum]
  rfl

theorem Conjectures.Goldbach.F2tExp2Fibrel1Char2Chowla : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let q : ℕ := Fintype.card K; let evenFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin m → K, ∏ i : Fin L, muK ((monicPoly m c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let oddFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin (m + 1) → K, ∏ i : Fin L, muK ((degLTPoly (m + 1) c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let evenFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|evenFibreSumK m (degLTPoly m c)| : ℝ) / (q : ℝ) ^ m; let oddFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|oddFibreSumK m (monicPoly m c)| : ℝ) / (q : ℝ) ^ (m + 1); let fullSpaceFibreL1K : ℕ → ℝ := fun n => @ite ℝ (Even n) (Classical.propDecidable _) (evenFullSpaceFibreL1K (n / 2)) (oddFullSpaceFibreL1K (n / 2)); let fullSpaceCorrK : ℕ → ℝ := fun n => (1 / (q : ℝ) ^ n) * ((∑ c : Fin n → K, ∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ); let monicIrredFinsetK : ℕ → Finset (Polynomial K) := fun m => @Finset.filter (Polynomial K) Irreducible (Classical.decPred _) (@Finset.image (Fin m → K) (Polynomial K) (Classical.decEq _) (monicPoly m) Finset.univ); let Iq : ℕ → ℕ := fun m => (monicIrredFinsetK m).card; ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → fullSpaceFibreL1K n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  classical
  intro K _ _ _ L hL h hh
  obtain ⟨A, hA, hbound⟩ := GoldbachF2tExp2CorrAux.Part29d.thm_exp2_fibreL1_char2_chowla_Fq
    (K := K) hL h hh
  refine ⟨A, hA, fun n hn => ?_⟩
  have bound := hbound n hn
  rw [fullSpaceFibreL1K, coefficient_even_avg, coefficient_odd_avg] at bound
  simpa only [GoldbachF2tExp2CorrAux.Part27a1.muK] using bound
