import Mathlib
import Conjectures.Goldbach.BlueCubicQuadraticGoldbachSlices

open scoped BigOperators

theorem Conjectures.Goldbach.BlueFfCubicTotalCharacteristicThree : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ F : Type, ∀ [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) = 0 →
      let count := (Finset.univ.filter (fun ab : F × F =>
        let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2
        Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3+1-g))).card
      let q : ℝ := Fintype.card F
      |(count : ℝ)-q*(q-1)/6| ≤ C * q * Real.sqrt q) := by
  classical
  obtain ⟨C, hC, hslice⟩ := Conjectures.Goldbach.BlueCubicQuadraticGoldbachSlices
  refine ⟨C, hC, ?_⟩
  intro F _ _ h₂ h₃
  let good (a b : F) : Prop :=
    let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C a * Polynomial.X + Polynomial.C b
    Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3 + 1 - g)
  let slice (a : F) : ℕ := (Finset.univ.filter (good a)).card
  let slopes := (Finset.univ : Finset F).erase (-1)
  let q : ℝ := Fintype.card F
  have hzero : slice (-1) = 0 := (hslice F h₂ (-1)).2 h₃ rfl
  have hcount : (Finset.univ.filter (fun ab : F × F => good ab.1 ab.2)).card =
      ∑ a : F, slice a := by
    simp only [slice, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have hsum : (∑ a ∈ slopes, (slice a : ℝ)) = ∑ a : F, (slice a : ℝ) := by
    exact Finset.sum_erase Finset.univ (f := fun a : F => (slice a : ℝ)) (a := (-1 : F))
      (by simp only [hzero, Nat.cast_zero])
  have hcard : (slopes.card : ℝ) = q - 1 := by
    have hn : slopes.card + 1 = Fintype.card F :=
      Finset.card_erase_add_one (Finset.mem_univ (-1 : F))
    have hr : (slopes.card : ℝ) + 1 = q := by
      change (slopes.card : ℝ) + 1 = (Fintype.card F : ℝ)
      exact_mod_cast hn
    linarith
  have hmain : (∑ _a ∈ slopes, q / 6) = q * (q - 1) / 6 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  change |((Finset.univ.filter (fun ab : F × F => good ab.1 ab.2)).card : ℝ) -
    q * (q - 1) / 6| ≤ C * q * Real.sqrt q
  rw [hcount, Nat.cast_sum, ← hsum, ← hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ slopes, |(slice a : ℝ) - q / 6| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ slopes, C * Real.sqrt q := by
      apply Finset.sum_le_sum
      intro a ha
      exact (hslice F h₂ a).1 (Or.inr ⟨h₃, (Finset.mem_erase.mp ha).1⟩)
    _ = (slopes.card : ℝ) * (C * Real.sqrt q) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * (C * Real.sqrt q) :=
      mul_le_mul_of_nonneg_right (by linarith [hcard]) (mul_nonneg hC.le (Real.sqrt_nonneg q))
    _ = C * q * Real.sqrt q := by ring
