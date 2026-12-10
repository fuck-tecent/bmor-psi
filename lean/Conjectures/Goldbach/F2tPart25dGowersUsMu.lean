import Conjectures.Goldbach.F2tPart25dGowersUsMu.Part25d2UniformGowersUs
import Mathlib

open Polynomial Finset
open Char2Chowla.Part25d1 Char2Chowla.Part25d2
open scoped Classical

private theorem gowers_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (e : G ≃+ H) (s : ℕ) (f : H → ℝ) :
    gowersNormPow s (fun x => f (e x)) = gowersNormPow s f := by
  unfold gowersNormPow
  rw [Fintype.card_congr e.toEquiv]
  congr 1
  apply Fintype.sum_equiv e.toEquiv
  intro x
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin s => e.toEquiv))
  intro hs
  apply Finset.prod_congr rfl
  intro ε hε
  simp [map_sum, apply_ite]

private theorem coefficient_gowers_eq (s L n : ℕ) (h : Fin L → Polynomial (ZMod 2)) :
    gowersNormPow s (fun c : Fin n → ZMod 2 =>
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
        (X ^ n + ∑ j : Fin n, C (c j) * X ^ (j : ℕ) + h i) : ℤ) : ℝ)) =
    gowersNormPow s (prodMuOnVn h n) := by
  let e := (Polynomial.degreeLTEquiv (ZMod 2) n).symm
  have hfun : (fun c : Fin n → ZMod 2 =>
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
        (X ^ n + ∑ j : Fin n, C (c j) * X ^ (j : ℕ) + h i) : ℤ) : ℝ)) =
      fun c => prodMuOnVn h n (e c) := by
    funext c
    simp [prodMuOnVn, e, Polynomial.degreeLTEquiv, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hfun]
  exact gowers_equiv e.toAddEquiv s _

theorem Conjectures.Goldbach.F2tPart25dGowersUsMu : (∀ (s L : ℕ), 2 ≤ s → 1 ≤ L → ∀ (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → let muZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let f : (Fin n → ZMod 2) → ℝ := fun c => ∏ i : Fin L, (muZ2 (monicZ2 n c + h i) : ℝ); (1 / (2 : ℝ) ^ ((s + 1) * n)) * ∑ x : Fin n → ZMod 2, ∑ hs : Fin s → (Fin n → ZMod 2), ∏ ε : Fin s → Bool, f (x + ∑ j : Fin s, if ε j then hs j else 0) ≤ C / (n : ℝ) ^ 2) := by
  classical
  intro s L hs hL h hinj
  obtain ⟨A, hA, hb⟩ := thm_shifted_prod_gowers_us_pow s L hs hL h hinj
  refine ⟨A, hA, ?_⟩
  intro n hn
  have bound := hb n hn
  rw [← coefficient_gowers_eq] at bound
  unfold gowersNormPow at bound
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp
  rw [hcard, ← pow_mul, Nat.mul_comm n (s + 1)] at bound
  convert bound using 1 <;> simp only [Char2Chowla.Part5.muZMod2,
    UniqueFactorizationMonoid.moebius, UniqueFactorizationMonoid.normalizedFactors,
    Multiset.card_map, Int.cast_prod] <;> congr 1
