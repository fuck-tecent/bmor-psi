import Mathlib

theorem Conjectures.Goldbach.SynthBdgMinorArcSavingToTernaryGoldbachClosure : (letI := Classical.propDecidable;
∀ (X σ C₁ C₂ c_maj M E₂ R_maj : ℝ), 4 ≤ X → 0 < σ → 0 < C₁ → 0 < C₂ → 0 < c_maj → 0 ≤ M → 0 ≤ E₂ → M ≤ C₁ * X ^ (1 - σ) → E₂ ≤ C₂ * X * Real.log X → c_maj * X ^ (2 : ℝ) / (Real.log X) ^ (2 : ℝ) ≤ R_maj → 2 * (C₁ * C₂ / c_maj) * (Real.log X) ^ (3 : ℝ) ≤ X ^ σ → M * E₂ ≤ (1 / 2) * c_maj * X ^ (2 : ℝ) / (Real.log X) ^ (2 : ℝ) ∧ (1 / 2) * c_maj * X ^ (2 : ℝ) / (Real.log X) ^ (2 : ℝ) ≤ R_maj - M * E₂) := by
  letI := Classical.propDecidable
  intro X σ C₁ C₂ c M E R hX hσ hC1 hC2 hc hM hE hMb hEb hRb hσb
  have hX0 : (0 : ℝ) < X := by linarith
  set L := Real.log X with hLdef
  have hL0 : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by linarith)
  have hXpos : (0 : ℝ) < X ^ (2 - σ) := Real.rpow_pos_of_pos hX0 _
  have hME1 : M * E ≤ C₁ * C₂ * X ^ (2 - σ) * L := by
    have h1 : M * E ≤ (C₁ * X ^ (1 - σ)) * (C₂ * X * L) :=
      mul_le_mul hMb hEb hE (by positivity)
    have hXsplit : X ^ (1 - σ) * X = X ^ (2 - σ) := by
      calc X ^ (1 - σ) * X = X ^ (1 - σ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ ((1 - σ) + 1) := (Real.rpow_add hX0 _ _).symm
        _ = X ^ (2 - σ) := by congr 1; ring
    calc M * E ≤ (C₁ * X ^ (1 - σ)) * (C₂ * X * L) := h1
      _ = C₁ * C₂ * (X ^ (1 - σ) * X) * L := by ring
      _ = C₁ * C₂ * X ^ (2 - σ) * L := by rw [hXsplit]
  have hσb' : 2 * C₁ * C₂ * L ^ (3 : ℝ) ≤ c * X ^ σ := by
    have hEq : 2 * (C₁ * C₂ / c) * L ^ (3 : ℝ) = (2 * C₁ * C₂ * L ^ (3 : ℝ)) / c := by
      field_simp
    rw [hEq] at hσb
    have hdiv := (div_le_iff₀ hc).mp hσb
    linarith [hdiv]
  have h1 : 2 * C₁ * C₂ * X ^ (2 - σ) * L ^ (3 : ℝ) ≤ c * (X ^ σ * X ^ (2 - σ)) := by
    have hm := mul_le_mul_of_nonneg_right hσb' hXpos.le
    calc 2 * C₁ * C₂ * X ^ (2 - σ) * L ^ (3 : ℝ) = (2 * C₁ * C₂ * L ^ (3 : ℝ)) * X ^ (2 - σ) := by ring
      _ ≤ (c * X ^ σ) * X ^ (2 - σ) := hm
      _ = c * (X ^ σ * X ^ (2 - σ)) := by ring
  have hX2 : X ^ σ * X ^ (2 - σ) = X ^ (2 : ℝ) := by
    rw [← Real.rpow_add hX0]
    congr 1
    ring
  have h1' : 2 * C₁ * C₂ * X ^ (2 - σ) * L ^ (3 : ℝ) ≤ c * X ^ (2 : ℝ) := by
    rw [hX2] at h1
    exact h1
  have hL3 : L * L ^ (2 : ℝ) = L ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have hmain : C₁ * C₂ * X ^ (2 - σ) * L ≤ (1 / 2) * c * X ^ (2 : ℝ) / L ^ (2 : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ (2 : ℝ))]
    have hre : C₁ * C₂ * X ^ (2 - σ) * L * L ^ (2 : ℝ) = C₁ * C₂ * X ^ (2 - σ) * (L * L ^ (2 : ℝ)) := by ring
    rw [hre, hL3]
    linarith [h1']
  constructor
  · exact hME1.trans hmain
  · have hq : (1 / 2) * c * X ^ (2 : ℝ) / L ^ (2 : ℝ) = (1 / 2) * (c * X ^ (2 : ℝ) / L ^ (2 : ℝ)) := by ring_nf
    rw [hq]
    linarith [hME1.trans hmain, hRb]
