import Mathlib

theorem Conjectures.Cuts.Refute7d4498b58a009438c5dac13a : ¬ (by
  classical
  exact
    ∃ D₀ : ℕ, ∀ (a d : ℤ) (z : GaussianInt),
      6 ≤ a → 6 ≤ d → 3 ≤ z.re → 3 ≤ z.im →
      (D₀ : ℤ) ≤ a * d - z.norm →
      ∃ (a₁ d₁ a₂ d₂ : ℤ) (z₁ z₂ : GaussianInt),
        1 ≤ a₁ ∧ 1 ≤ d₁ ∧ 1 ≤ z₁.re ∧ 1 ≤ z₁.im ∧
        1 ≤ a₂ ∧ 1 ≤ d₂ ∧ 1 ≤ z₂.re ∧ 1 ≤ z₂.im ∧
        0 < a₁ * d₁ - z₁.norm ∧ 0 < a₂ * d₂ - z₂.norm ∧
        (a₁ * d₁ - z₁.norm).natAbs.Prime ∧ (a₂ * d₂ - z₂.norm).natAbs.Prime ∧
        a₁ + a₂ = a ∧ d₁ + d₂ = d ∧ z₁ + z₂ = z) := by
  rintro ⟨D, h⟩
  have gap {a d : ℤ} {z : GaussianInt} (ha : 1 ≤ a) (hd : 0 < a * d - z.norm) :
      1 ≤ a + d - 2 * z.re := by
    rw [Zsqrtd.norm_def] at hd
    have hpos : 0 < a * (a + d - 2 * z.re) := by
      nlinarith only [hd, sq_nonneg (a - z.re), sq_nonneg z.im]
    have : 0 < a + d - 2 * z.re := pos_of_mul_pos_right hpos (by omega : 0 ≤ a)
    omega
  let n : ℤ := (D : ℤ) + 9
  have hn : 9 ≤ n := by unfold n; omega
  have hdet : (D : ℤ) ≤ n * (n + 1) - (⟨n, 3⟩ : GaussianInt).norm := by
    change (D : ℤ) ≤ n * (n + 1) - (n * n - (-1) * 3 * 3)
    unfold n
    nlinarith
  obtain ⟨a₁, d₁, a₂, d₂, z₁, z₂, ha₁, _, _, _, ha₂, _, _, _, hd₁, hd₂, _, _, ea, ed, ez⟩ :=
    h n (n+1) ⟨n, 3⟩ (by omega) (by omega) (by change 3 ≤ n; omega) le_rfl hdet
  have er : z₁.re + z₂.re = n := congrArg (fun z : GaussianInt => z.re) ez
  have h₁ := gap ha₁ hd₁
  have h₂ := gap ha₂ hd₂
  omega
