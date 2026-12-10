import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part25a2IsotropicShortInterval
import Mathlib

open Polynomial Finset
open Char2Chowla.Part24a1 Char2Chowla.Part25a1 Char2Chowla.Part25a2
open scoped Classical

private theorem coeff_sum_eq (L H : ℕ) (h : Fin L → Polynomial (ZMod 2))
    (Fstar : Polynomial (ZMod 2)) :
    (∑ c : Fin H → ZMod 2, ∏ i : Fin L, Char2Chowla.Part5.muZMod2
      (Fstar + ∑ j : Fin H, C (c j) * X ^ (j : ℕ) + h i)) =
    ∑ F ∈ shortInterval Fstar H, ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F + h i) := by
  rw [shortInterval, Finset.sum_image]
  · exact Fintype.sum_equiv (Polynomial.degreeLTEquiv (ZMod 2) H).toEquiv.symm _ _
      (fun c => by simp [Polynomial.degreeLTEquiv, Polynomial.C_mul_X_pow_eq_monomial])
  · intro a _ b _ he
    exact Subtype.ext (add_left_cancel he)

private theorem normalized_sum_le (L H : ℕ) (h : Fin L → Polynomial (ZMod 2))
    (Fstar : Polynomial (ZMod 2)) :
    (1 / (2 : ℝ) ^ H) *
      |((∑ c : Fin H → ZMod 2, ∏ i : Fin L, Char2Chowla.Part5.muZMod2
        (Fstar + ∑ j : Fin H, C (c j) * X ^ (j : ℕ) + h i) : ℤ) : ℝ)| ≤
    anisoFibreL1 h (Char2Chowla.Part5.split0 Fstar) (Char2Chowla.Part5.split1 Fstar)
      ((H + 1) / 2) (H / 2) := by
  let A := Char2Chowla.Part5.split0 Fstar
  let B := Char2Chowla.Part5.split1 Fstar
  let H0 := (H + 1) / 2
  let H1 := H / 2
  have hH : H0 + H1 = H := by dsimp [H0, H1]; omega
  have hs : (∑ F ∈ shortInterval Fstar H, ∏ i : Fin L,
      Char2Chowla.Part5.muZMod2 (F + h i)) =
    ∑ F₁ ∈ shortInterval B H1, ∑ F₀ ∈ shortInterval A H0,
      ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + X * F₁ ^ 2 + h i) := by
    have hi : (∑ p ∈ (shortInterval Fstar H).image splitPair,
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap p + h i)) =
      ∑ F ∈ shortInterval Fstar H, ∏ i : Fin L,
        Char2Chowla.Part5.muZMod2 (F + h i) := by
      rw [Finset.sum_image]
      · simp only [frobNormMap_splitPair]
      · intro a _ b _ he; exact splitPair_injective he
    rw [← hi, shortInterval_image_splitPair, anisoBox, Finset.sum_product, Finset.sum_comm]
    rfl
  rw [coeff_sum_eq, hs]
  have htri := Finset.abs_sum_le_sum_abs
    (fun F₁ => ∑ F₀ ∈ shortInterval A H0,
      ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + X * F₁ ^ 2 + h i))
    (shortInterval B H1)
  have htriR : |((∑ F₁ ∈ shortInterval B H1, ∑ F₀ ∈ shortInterval A H0,
      ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + X * F₁ ^ 2 + h i) : ℤ) : ℝ)| ≤
    ∑ F₁ ∈ shortInterval B H1,
      (|∑ F₀ ∈ shortInterval A H0, ∏ i : Fin L,
        Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + X * F₁ ^ 2 + h i)| : ℝ) := by
    exact_mod_cast htri
  refine (mul_le_mul_of_nonneg_left htriR (by positivity)).trans_eq ?_
  change _ = (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ shortInterval B H1,
    (|∑ F₀ ∈ shortInterval A H0, ∏ i : Fin L,
      Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + X * F₁ ^ 2 + h i)| : ℝ) / (2 : ℝ) ^ H0
  rw [← Finset.sum_div, ← hH, pow_add]
  ring

theorem Conjectures.Goldbach.F2tPart25aShortIntervalMu : (∀ (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∃ C : ℝ, 0 < C ∧ ∀ (m Δ : ℕ), 6 * Δ ≤ 2 * m + 1 → ∀ (Fstar : Polynomial (ZMod 2)), Fstar.Monic → Fstar.natDegree = 2 * m + 1 → let muZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let degLTZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (1 / (2 : ℝ) ^ (2 * m + 1 - Δ)) * |((∑ c : Fin (2 * m + 1 - Δ) → ZMod 2, ∏ i : Fin L, muZ2 (Fstar + degLTZ2 (2 * m + 1 - Δ) c + h i) : ℤ) : ℝ)| ≤ C * ((Δ + 1 : ℝ) / (2 * m + 1 : ℝ))) := by
  intro L hL h hinj
  obtain ⟨C, hC, hb⟩ := thm_isotropic_short_interval_chowla L hL h hinj
  refine ⟨C, hC, ?_⟩
  intro m Δ hΔ Fstar hFm hFd
  have hs := normalized_sum_le L (2 * m + 1 - Δ) h Fstar
  simpa only [Char2Chowla.Part5.muZMod2, UniqueFactorizationMonoid.moebius,
    UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map] using
    hs.trans (hb m Δ hΔ Fstar hFm hFd)
