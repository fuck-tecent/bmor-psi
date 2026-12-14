import Mathlib

theorem FctBalAux.r4 (Z : ℝ) (hZ : 0 ≤ Z) : (Z ^ ((1:ℝ)/4)) ^ (4:ℕ) = Z := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]
  norm_num

theorem FctBalAux.key (A B Z L r : ℝ) (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B)
    (hZ : A + B = Z) (hr0 : 0 ≤ r) (hr4 : r ^ 4 = Z) (hL : L ≤ A / B)
    (h1 : 1 ≤ L * r) : Z ^ 3 ≤ 16 * A ^ 4 := by
  have h2 : 1 ≤ A / B * r := le_trans h1 (mul_le_mul_of_nonneg_right hL hr0)
  have h3 : B ≤ A * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB] at h2
    linarith
  have hZ0 : 0 < Z := by linarith
  have h4 : Z ≤ 2 * (A * r) := by linarith
  have h5 : Z ^ 4 ≤ (2 * (A * r)) ^ 4 := pow_le_pow_left₀ hZ0.le h4 4
  have h6 : (2 * (A * r)) ^ 4 = 16 * A ^ 4 * Z := by rw [← hr4]; ring
  rw [h6] at h5
  have h7 : Z ^ 3 * Z ≤ 16 * A ^ 4 * Z := by
    have h8 : Z ^ 4 = Z ^ 3 * Z := by ring
    linarith
  exact le_of_mul_le_mul_right h7 hZ0

theorem Conjectures.Goldbach.FctBalance : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    let L := (c : ℝ)*Real.log z - (b : ℝ)*Real.log y
    L ≤ (x : ℝ)^a/(y : ℝ)^b → 1 ≤ L*((z : ℝ)^c)^((1:ℝ)/4) →
    (z^c)^3 ≤ 16*(x^a)^4) := by
  intro x a y b z c hx hy hz ha hb hc habc hcop hle hsum hbig L hL h1
  have hx0 : (0:ℝ) < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hy0 : (0:ℝ) < (y:ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hA : (0:ℝ) < (x:ℝ) ^ a := pow_pos hx0 a
  have hB : (0:ℝ) < (y:ℝ) ^ b := pow_pos hy0 b
  have hAB : (x:ℝ) ^ a ≤ (y:ℝ) ^ b := by exact_mod_cast hle
  have hZ : (x:ℝ) ^ a + (y:ℝ) ^ b = (z:ℝ) ^ c := by exact_mod_cast hsum
  have hZ0 : (0:ℝ) ≤ (z:ℝ) ^ c := by positivity
  have hr0 : 0 ≤ ((z:ℝ) ^ c) ^ ((1:ℝ)/4) := Real.rpow_nonneg hZ0 _
  have hr4 := FctBalAux.r4 ((z:ℝ) ^ c) hZ0
  have key := FctBalAux.key _ _ _ L _ hA hB hAB hZ hr0 hr4 hL h1
  exact_mod_cast key
