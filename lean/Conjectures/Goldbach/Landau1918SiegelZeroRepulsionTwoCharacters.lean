import Mathlib
import Conjectures.Goldbach.FrontierNoSiegelZero

/-- A Dirichlet character taking only the values `0, 1, -1` is quadratic. -/
private lemma chi_sq_eq_one_of_values {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hval : ∀ n : ZMod q, χ n = 0 ∨ χ n = 1 ∨ χ n = -1) :
    χ ^ 2 = 1 := by
  have hreal : ∀ n : ℕ, (χ (n : ZMod q)).im = 0 := by
    intro n
    rcases hval (n : ZMod q) with h | h | h <;> simp [h]
  rw [← MulChar.isQuadratic_iff_sq_eq_one]
  intro a
  by_cases ha : IsUnit a
  · right
    set u : (ZMod q)ˣ := ha.unit with hu
    have hua : (u : ZMod q) = a := by simpa [hu] using ha.unit_spec
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      have h := congrArg (fun ψ : DirichletCharacter ℂ q => ψ u) (MulChar.pow_card_eq_one χ)
      simpa [MulChar.pow_apply_coe] using h
    have him : (χ (u : ZMod q)).im = 0 := by
      have h := hreal ((u : ZMod q).val)
      simpa [ZMod.natCast_zmod_val] using h
    have hcard : Fintype.card (ZMod q)ˣ ≠ 0 :=
      (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have hzreal : χ (u : ZMod q) = ((χ (u : ZMod q)).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hpowr : (χ (u : ZMod q)).re ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [hzreal] at hpow
      have h := congrArg Complex.re hpow
      norm_cast at h
    rcases (pow_eq_one_iff_of_ne_zero hcard).mp hpowr with h1 | ⟨hneg, _⟩
    · left
      rw [← hua, hzreal, h1]
      norm_num
    · right
      rw [← hua, hzreal, hneg]
      norm_num
  · left
    exact MulChar.map_nonunit χ ha

theorem Conjectures.Goldbach.Landau1918SiegelZeroRepulsionTwoCharacters :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, c > 0 ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂], q₁ ≥ 3 → q₂ ≥ 3 →
      ∀ (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
        χ₁.IsPrimitive → χ₂.IsPrimitive →
        (∀ n : ZMod q₁, χ₁ n = 0 ∨ χ₁ n = 1 ∨ χ₁ n = -1) →
        (∀ n : ZMod q₂, χ₂ n = 0 ∨ χ₂ n = 1 ∨ χ₂ n = -1) →
        ¬(∃ h : q₁ = q₂, h ▸ χ₁ = χ₂) →
        ∀ β₁ β₂ : ℝ, 0 < β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 →
          DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
          DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0 →
          min β₁ β₂ ≤ 1 - c / Real.log ((q₁ * q₂ : ℕ) : ℝ)) := by
  obtain ⟨cF, hcF, hno⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  refine ⟨cF / 4, by positivity, ?_⟩
  intro q₁ q₂ _ _ hq1 hq2 χ₁ χ₂ hprim1 hprim2 hval1 hval2 hne β₁ β₂
    hβ1pos hβ1lt1 hβ2pos hβ2lt1 hz1 hz2
  by_contra h
  push_neg at h
  have hβ1 : 1 - (cF / 4) / Real.log ((q₁ * q₂ : ℕ) : ℝ) < β₁ :=
    lt_of_lt_of_le h (min_le_left β₁ β₂)
  have hsq1 : χ₁ ^ 2 = 1 := chi_sq_eq_one_of_values χ₁ hval1
  have hbound1 : β₁ ≤ 1 - cF / Real.log ((q₁ : ℝ) + 2) := by
    by_contra hlt
    push_neg at hlt
    exact hno q₁ χ₁ β₁ hsq1 hlt hβ1lt1 hz1
  have hq1R : (3 : ℝ) ≤ q₁ := by exact_mod_cast hq1
  have hq2R : (3 : ℝ) ≤ q₂ := by exact_mod_cast hq2
  have hqprod : (1 : ℝ) < ((q₁ * q₂ : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hle : (q₁ : ℝ) + 2 ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hMpos : 0 < Real.log ((q₁ : ℝ) + 2) :=
    Real.log_pos (by linarith)
  have hLpos : 0 < Real.log ((q₁ * q₂ : ℕ) : ℝ) := Real.log_pos hqprod
  have hlog_le : Real.log ((q₁ : ℝ) + 2) ≤ Real.log ((q₁ * q₂ : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hle
  have hconst : (cF / 4) / Real.log ((q₁ * q₂ : ℕ) : ℝ) ≤
      cF / Real.log ((q₁ : ℝ) + 2) := by
    have h4 : Real.log ((q₁ : ℝ) + 2) ≤ 4 * Real.log ((q₁ * q₂ : ℕ) : ℝ) := by
      linarith
    have h1 : (cF / 4) / Real.log ((q₁ * q₂ : ℕ) : ℝ) =
        cF / (4 * Real.log ((q₁ * q₂ : ℕ) : ℝ)) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_left hcF.le hMpos h4
  linarith
