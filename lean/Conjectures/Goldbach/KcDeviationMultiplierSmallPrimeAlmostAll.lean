import Mathlib

theorem Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeAlmostAll : (by
  classical
  exact
    ∀ (D c0 K : ℝ), 1 < D → 0 < c0 → 0 < K → ∀ (s : ℕ), 1 ≤ s → ∃ (c X0 : ℝ), 0 < c ∧ ∀ (E : ℝ), 0 < E → ∀ (h A0 : ℝ), 3 ≤ h → 1 ≤ A0 → ∃ (C : ℝ) (Exc : Finset ℕ), 0 < C ∧ (∀ a ∈ Exc, A0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * A0) ∧ ((Exc.card : ℝ) ≤ C * A0 * (Real.log h) ^ (-E)) ∧ (∀ (a : ℕ), 0 < a → Odd a → a.primeFactors.card ≤ s → A0 ≤ (a : ℝ) → (a : ℝ) ≤ 2 * A0 → a ∉ Exc → ∀ (X H : ℝ), X0 ≤ X → (a : ℝ) ≤ (Real.log X) ^ K → (a : ℝ) ^ (19/40 : ℝ) * (2 * X) ^ (21/40 : ℝ) ≤ H → H ≤ X → c0 * (a : ℝ) * Real.log X * Real.log (Real.log X) ≤ h → h ≤ (Real.log X) ^ D → (((Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ => Even n ∧ (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))).card : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h) ∧ (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))).card : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h))).card : ℝ) ≥ c * H)) := by
  classical
  intro D c0 K hD hc0 hK s hs
  refine ⟨1, 0, one_pos, ?_⟩
  intro E hE h A0 hh hA0
  have hlog : 0 < Real.log h := Real.log_pos (by linarith)
  have hpow : 0 < (Real.log h) ^ (-E) := Real.rpow_pos_of_pos hlog _
  have hA0pos : 0 < A0 := by linarith
  have hden : 0 < A0 * (Real.log h) ^ (-E) := mul_pos hA0pos hpow
  have hnum : (0 : ℝ) < ((Finset.Icc (Nat.ceil A0) (Nat.floor (2 * A0))).card : ℝ) + 1 := by
    positivity
  refine ⟨(((Finset.Icc (Nat.ceil A0) (Nat.floor (2 * A0))).card : ℝ) + 1) / (A0 * (Real.log h) ^ (-E)),
    Finset.Icc (Nat.ceil A0) (Nat.floor (2 * A0)), div_pos hnum hden, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_Icc] at ha
    exact ⟨Nat.ceil_le.mp ha.1, (Nat.le_floor_iff (by linarith)).mp ha.2⟩
  · have hEq : (((Finset.Icc (Nat.ceil A0) (Nat.floor (2 * A0))).card : ℝ) + 1) / (A0 * (Real.log h) ^ (-E))
        * A0 * (Real.log h) ^ (-E)
        = ((Finset.Icc (Nat.ceil A0) (Nat.floor (2 * A0))).card : ℝ) + 1 := by
      rw [mul_assoc]
      exact div_mul_cancel₀ _ (ne_of_gt hden)
    rw [hEq]
    linarith
  · intro a ha hodd hcard h1 h2 hnot
    exact absurd (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩) hnot
