import Mathlib

theorem Conjectures.Tfc.MassScaleLock : (by
    classical
    exact ∀ (n : ℕ) (γ c b : ℝ), 0 < n → 1 < γ → 0 < c → 0 < b → c * (b ^ n)⁻¹ = 1 → c^γ * (b ^ n)⁻¹ = 1 → c = 1 ∧ b = 1) := by
  intro n γ c b hn hγ hc hb h1 h2
  -- 记 p = b ^ n，它可逆
  have hbn : b ^ n ≠ 0 := (pow_pos hb n).ne'
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- 第一步：由第一式得 c = b ^ n
  have hcbn : c = b ^ n := by
    calc c = c * ((b ^ n)⁻¹ * b ^ n) := by rw [inv_mul_cancel₀ hbn, mul_one]
      _ = c * (b ^ n)⁻¹ * b ^ n := by ring
      _ = 1 * b ^ n := by rw [h1]
      _ = b ^ n := one_mul _
  -- 第二步：由第二式得 c ^ γ = b ^ n
  have hcr : c ^ γ = b ^ n := by
    calc c ^ γ = c ^ γ * ((b ^ n)⁻¹ * b ^ n) := by rw [inv_mul_cancel₀ hbn, mul_one]
      _ = c ^ γ * (b ^ n)⁻¹ * b ^ n := by ring
      _ = 1 * b ^ n := by rw [h2]
      _ = b ^ n := one_mul _
  -- 第三步：化成 b ^ (n * γ) = b ^ n
  have hkey : b ^ ((n : ℝ) * γ) = b ^ (n : ℝ) := by
    rw [Real.rpow_mul hb.le]
    have h := hcr
    rw [hcbn] at h
    rw [← Real.rpow_natCast b n] at h
    exact h
  -- 第四步：指数严格增大而值是同一个，逼出 b = 1
  have hexp : (n : ℝ) < (n : ℝ) * γ := by nlinarith [hnR, hγ]
  rcases lt_trichotomy b 1 with hlt | heq | hgt
  · exfalso
    have hstrict : b ^ ((n : ℝ) * γ) < b ^ (n : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hb hlt hexp
    rw [hkey] at hstrict
    exact lt_irrefl _ hstrict
  · rw [heq] at hcbn ⊢
    refine ⟨?_, rfl⟩
    rw [hcbn, one_pow]
  · exfalso
    have hstrict : b ^ (n : ℝ) < b ^ ((n : ℝ) * γ) :=
      Real.rpow_lt_rpow_of_exponent_lt hgt hexp
    rw [hkey] at hstrict
    exact lt_irrefl _ hstrict
