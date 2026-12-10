import Mathlib
import Conjectures.Goldbach.F2tPart28CompleteLiouvilleChowla.Part28cCompleteLiouvilleChowla

-- Complete general-L Liouville Chowla conjecture over F_2[T] (Theorem 1.6(i), Parts 28a1-28c)
-- and its supporting modules are adapted from work by nap and CappuChira:
-- https://github.com/CappuChira/fq-char2-full-chowla-collapse/tree/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla
-- Copyright (c) 2026 CappuChira. MIT License.
-- The bridge below identifies the coefficient-vector Liouville correlation sum with
-- Part28c.liouvilleFullSpaceCorr and applies Part28c.thm_complete_char2_liouville_chowla_corr.

namespace GoldbachF2tPart28Bridge

open Polynomial Finset Char2Chowla

private lemma degLT_equiv_symm_val (d : ℕ) (f : Fin d → ZMod 2) :
    ((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).1 =
      ∑ j : Fin d, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ) := by
  ext n
  rw [Part11.coeff_finset_sum]
  by_cases hn : n < d
  · have hcoef : (((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).1).coeff n = f ⟨n, hn⟩ := by
      have h := congr_fun ((Polynomial.degreeLTEquiv (ZMod 2) d).apply_symm_apply f) ⟨n, hn⟩
      simpa [Polynomial.degreeLTEquiv] using h
    rw [hcoef]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul_X_pow, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hdeg : (((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).1).coeff n = 0 := by
      have hmem := ((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).2
      rw [Polynomial.mem_degreeLT] at hmem
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hmem (Nat.cast_le.mpr (le_of_not_gt hn)))
    rw [hdeg]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : n ≠ (j : ℕ) := by omega
    simp [Polynomial.coeff_C_mul_X_pow, hne]

private lemma monic_equiv_symm_val (n : ℕ) (c : Fin n → ZMod 2) :
    ((@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n).symm
      ((Polynomial.degreeLTEquiv (ZMod 2) n).symm c)).1 =
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
  change Polynomial.X ^ n + ((Polynomial.degreeLTEquiv (ZMod 2) n).symm c).1 = _
  rw [degLT_equiv_symm_val]

end GoldbachF2tPart28Bridge

open GoldbachF2tPart28Bridge Char2Chowla in
theorem Conjectures.Goldbach.F2tPart28CompleteLiouvilleChowla : (∀ (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → let lamZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card); let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let liouvCorr : ℕ → ℝ := fun n => (1 / (2 : ℝ) ^ n) * ((∑ c : Fin n → ZMod 2, ∏ i : Fin L, lamZ2 (monicZ2 n c + h i) : ℤ) : ℝ); ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |liouvCorr n| ≤ C / (n : ℝ)) := by
  classical
  intro L hL h hinj lamZ2 monicZ2 _degLTZ2 liouvCorr
  obtain ⟨C, hC, hmain⟩ := Part28c.thm_complete_char2_liouville_chowla_corr L hL h hinj
  refine ⟨C, hC, fun n hn => ?_⟩
  have hlam : ∀ F : Polynomial (ZMod 2), lamZ2 F = Part28a1.lambdaZMod2 F := fun F => by
    by_cases hF : F = 0
    · simp only [lamZ2, Part28a1.lambdaZMod2, hF, ↓reduceIte]
    · simp only [lamZ2, Part28a1.lambdaZMod2, hF, ↓reduceIte]
  let e : (Fin n → ZMod 2) ≃ Part16.MonicDeg n :=
    (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm.trans
      (@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n).symm
  have hcorr : liouvCorr n = Part28c.liouvilleFullSpaceCorr h n := by
    simp only [liouvCorr, Part28c.liouvilleFullSpaceCorr]
    congr 1
    rw [Int.cast_sum]
    refine Fintype.sum_equiv e _ _ (fun c => ?_)
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hlam]
    have hc : (e c).1 = monicZ2 n c := monic_equiv_symm_val n c
    rw [hc]
  rw [hcorr]
  exact hmain n hn
