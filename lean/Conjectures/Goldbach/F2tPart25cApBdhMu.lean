import Conjectures.Goldbach.F2tPart25cApBdhMu.Part25c3UniformShiftAndBDH
import Mathlib

open Polynomial Finset
open Char2Chowla.Part16 Char2Chowla.Part25c3
open scoped Classical

private noncomputable def monicPoly (d : ℕ) (c : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  X ^ d + ∑ j : Fin d, C (c j) * X ^ (j : ℕ)

private noncomputable def lowPoly (d : ℕ) (c : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j : Fin d, C (c j) * X ^ (j : ℕ)

private noncomputable def coeffMonicEquiv (d : ℕ) : (Fin d → ZMod 2) ≃ MonicDeg d :=
  (Polynomial.degreeLTEquiv (ZMod 2) d).toEquiv.symm.trans
    (Polynomial.monicEquivDegreeLT d).symm

private theorem coeffMonicEquiv_val (d : ℕ) (c : Fin d → ZMod 2) :
    (coeffMonicEquiv d c).1 = monicPoly d c := by
  simp [coeffMonicEquiv, Polynomial.degreeLTEquiv, Polynomial.monicEquivDegreeLT,
    monicPoly, Polynomial.C_mul_X_pow_eq_monomial]

private theorem variance_eq (L n D : ℕ) (h : Fin L → Polynomial (ZMod 2)) :
    (1 / (2 : ℝ) ^ (2 * n)) * ∑ qC : Fin D → ZMod 2, ∑ aC : Fin D → ZMod 2,
      ((∑ fC ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter
          (fun fC => monicPoly D qC ∣ monicPoly n fC - lowPoly D aC),
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (monicPoly n fC + h i) : ℤ) : ℝ) ^ 2 =
      bdhVariance h n D := by
  unfold bdhVariance
  congr 1
  apply Fintype.sum_equiv (coeffMonicEquiv D)
  intro qC
  apply Fintype.sum_equiv (Polynomial.degreeLTEquiv (ZMod 2) D).toEquiv.symm
  intro aC
  congr 1
  simp only [Finset.sum_filter, Int.cast_sum, Int.cast_ite, Int.cast_zero]
  apply Fintype.sum_equiv (coeffMonicEquiv n)
  intro fC
  simp [coeffMonicEquiv_val, Polynomial.degreeLTEquiv, Polynomial.C_mul_X_pow_eq_monomial,
    lowPoly, prodMu]

theorem Conjectures.Goldbach.F2tPart25cApBdhMu : (∀ (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∃ C : ℝ, 0 < C ∧ ∀ (n D : ℕ), 1 ≤ D → D < n → let muZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (1 / (2 : ℝ) ^ (2 * n)) * ∑ qC : Fin D → ZMod 2, ∑ aC : Fin D → ZMod 2, ((∑ fC ∈ @Finset.filter (Fin n → ZMod 2) (fun fC => monicZ2 D qC ∣ (monicZ2 n fC - degLTZ2 D aC)) (Classical.decPred _) Finset.univ, ∏ i : Fin L, muZ2 (monicZ2 n fC + h i) : ℤ) : ℝ) ^ 2 ≤ C * ((2 : ℝ) ^ ((D : ℤ) - (n : ℤ)) + 1 / (n : ℝ))) := by
  classical
  intro L hL h hinj
  obtain ⟨C, hC, hb⟩ := thm_bdh_level_one L hL h hinj
  refine ⟨C, hC, ?_⟩
  intro n D hD hDn
  have hs := hb n D hD hDn
  rw [← variance_eq] at hs
  convert hs using 1 <;> simp only [monicPoly, lowPoly, Char2Chowla.Part5.muZMod2,
    UniqueFactorizationMonoid.moebius, UniqueFactorizationMonoid.normalizedFactors,
    Multiset.card_map] <;> congr 1
