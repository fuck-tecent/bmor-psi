import Mathlib
import Conjectures.Goldbach.BlueCubicQuadraticGoldbachSlices

theorem Conjectures.Goldbach.BlueFfCubicTotalRepresentationAsymptotic : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ F : Type, ∀ [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      let count := (Finset.univ.filter (fun ab : F × F =>
        let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2
        Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3+1-g))).card
      let q : ℝ := Fintype.card F
      |(count : ℝ)-q^2/6| ≤ C * q * Real.sqrt q) := by
  classical
  obtain ⟨C, hCpos, hSlices⟩ := Conjectures.Goldbach.BlueCubicQuadraticGoldbachSlices
  refine ⟨C + 1, by linarith, ?_⟩
  intro F _ _ h2 h3
  dsimp only
  set q : ℝ := (Fintype.card F : ℝ)
  set slice : F → ℕ := fun a =>
    (Finset.univ.filter (fun b : F =>
      let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C a * Polynomial.X + Polynomial.C b
      Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3 + 1 - g))).card
  have hcount_nat : (Finset.univ.filter (fun ab : F × F =>
      let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2
      Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3+1-g))).card =
      ∑ a : F, slice a := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [slice]
    rw [Finset.card_filter]
  have hcount : ((Finset.univ.filter (fun ab : F × F =>
      let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2
      Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3+1-g))).card : ℝ) =
      ∑ a : F, (slice a : ℝ) := by
    rw [hcount_nat, Nat.cast_sum]
  rw [hcount]
  have hmain : q ^ 2 / 6 = ∑ _a : F, (q / 6) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsub : (∑ a : F, (slice a : ℝ)) - q ^ 2 / 6 = ∑ a : F, ((slice a : ℝ) - q / 6) := by
    rw [hmain, Finset.sum_sub_distrib]
  rw [hsub]
  have hq_ge1 : (1 : ℝ) ≤ q := by
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    dsimp only [q]
    exact_mod_cast hpos
  have hq_nonneg : 0 ≤ q := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq_ge1
  have hsqrt_nonneg : 0 ≤ Real.sqrt q := by linarith
  set a0 : F := -((3 : F)⁻¹)
  have hterm : ∀ a : F, |(slice a : ℝ) - q / 6| ≤
      C * Real.sqrt q + if a = a0 then q * Real.sqrt q else 0 := by
    intro a
    by_cases ha : a = a0
    · subst ha
      simp only [↓reduceIte]
      have hle_nat : slice a0 ≤ Fintype.card F := by
        simpa only [Finset.card_univ] using Finset.card_filter_le (s := (Finset.univ : Finset F)) _
      have hle : (slice a0 : ℝ) ≤ q := by
        dsimp only [q]
        exact_mod_cast hle_nat
      have h0 : (0 : ℝ) ≤ (slice a0 : ℝ) := Nat.cast_nonneg _
      have habs_q : |(slice a0 : ℝ) - q / 6| ≤ q :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hq_le : q ≤ q * Real.sqrt q := le_mul_of_one_le_right hq_nonneg hsqrt_ge1
      have hCsqrt : 0 ≤ C * Real.sqrt q := mul_nonneg hCpos.le hsqrt_nonneg
      linarith
    · simp only [ha, ↓reduceIte, add_zero]
      have h3a : (3 : F) * a + 1 ≠ 0 := by
        intro hzero
        apply ha
        have hmul : (3 : F) * a = -1 := eq_neg_of_add_eq_zero_left hzero
        have hcalc : a = (3 : F)⁻¹ * ((3 : F) * a) := by
          rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]
        rw [hcalc, hmul]
        simp only [mul_neg, mul_one, a0]
      have hbound := (hSlices F h2 a).1 (Or.inl ⟨h3, h3a⟩)
      exact hbound
  calc |∑ a : F, ((slice a : ℝ) - q / 6)|
      ≤ ∑ a : F, |(slice a : ℝ) - q / 6| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : F, (C * Real.sqrt q + if a = a0 then q * Real.sqrt q else 0) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = (∑ _a : F, C * Real.sqrt q) + (∑ a : F, if a = a0 then q * Real.sqrt q else 0) :=
        Finset.sum_add_distrib
    _ = q * (C * Real.sqrt q) + q * Real.sqrt q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
    _ = (C + 1) * q * Real.sqrt q := by ring
