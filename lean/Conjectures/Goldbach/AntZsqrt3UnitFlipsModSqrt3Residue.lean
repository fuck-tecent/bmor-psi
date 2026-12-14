import Mathlib


theorem Conjectures.Goldbach.AntZsqrt3UnitFlipsModSqrt3Residue : (by
  classical
  exact ∀ z : Zsqrtd 3,
    0 < z.re → 0 < z.norm →
    0 < ((⟨2, 1⟩ : Zsqrtd 3) * z).re ∧
    0 < ((⟨2, 1⟩ : Zsqrtd 3) * z).norm ∧
    ((⟨2, 1⟩ : Zsqrtd 3) * z).re % 3 = (-z.re) % 3) := by
  intro z hre hn
  have hn' : 0 < z.re * z.re - 3 * z.im * z.im := by
    rw [Zsqrtd.norm_def] at hn
    exact hn
  have hmul : ((⟨2, 1⟩ : Zsqrtd 3) * z).re = 2 * z.re + 3 * z.im := by
    have h : ((⟨2, 1⟩ : Zsqrtd 3) * z).re = 2 * z.re + 3 * 1 * z.im := rfl
    rw [h]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul]
    by_contra hc
    have h1 : 2 * z.re + 3 * z.im ≤ 0 := not_lt.mp hc
    nlinarith [mul_self_nonneg z.im, mul_self_nonneg (2 * z.re + 3 * z.im)]
  · rw [Zsqrtd.norm_mul]
    have h1 : (⟨2, 1⟩ : Zsqrtd 3).norm = 1 := by decide
    rw [h1, one_mul]
    exact hn
  · rw [hmul]
    omega
