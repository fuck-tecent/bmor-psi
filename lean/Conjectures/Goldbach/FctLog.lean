import Mathlib
theorem Conjectures.Goldbach.FctLog : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    let L := (c : ℝ)*Real.log z - (b : ℝ)*Real.log y
    (x : ℝ)^a/(z : ℝ)^c ≤ L ∧ L ≤ (x : ℝ)^a/(y : ℝ)^b) := by
  intro x a y b z c hx hy hz ha hb hc _ _ _ heq _
  dsimp only
  have hx1 : (1:ℝ) < (x:ℝ) := by exact_mod_cast hx
  have hy1 : (1:ℝ) < (y:ℝ) := by exact_mod_cast hy
  have hz1 : (1:ℝ) < (z:ℝ) := by exact_mod_cast hz
  have hx0 : (0:ℝ) < (x:ℝ) := by linarith
  have hy0 : (0:ℝ) < (y:ℝ) := by linarith
  have hz0 : (0:ℝ) < (z:ℝ) := by linarith
  have hX0 : (0:ℝ) ≤ (x:ℝ)^a := by positivity
  have hY0 : (0:ℝ) < (y:ℝ)^b := by positivity
  have hZ0 : (0:ℝ) < (z:ℝ)^c := by positivity
  have hZY : (z:ℝ)^c = (x:ℝ)^a + (y:ℝ)^b := by
    have h : ((x^a + y^b : ℕ) : ℝ) = ((z^c : ℕ) : ℝ) := by rw [heq]
    push_cast at h
    linarith
  have hlogZ : Real.log ((z:ℝ)^c) = (c:ℝ) * Real.log z := Real.log_pow _ _
  have hlogY : Real.log ((y:ℝ)^b) = (b:ℝ) * Real.log y := Real.log_pow _ _
  have hL : Real.log ((z:ℝ)^c / (y:ℝ)^b) = (c:ℝ)*Real.log z - (b:ℝ)*Real.log y := by
    rw [Real.log_div hZ0.ne' hY0.ne', hlogZ, hlogY]
  have hratio : (z:ℝ)^c / (y:ℝ)^b = (x:ℝ)^a/(y:ℝ)^b + 1 := by
    rw [hZY]
    field_simp
  set r : ℝ := (x:ℝ)^a/(y:ℝ)^b with hr
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact div_nonneg hX0 hY0.le
  have hLr : (c:ℝ)*Real.log z - (b:ℝ)*Real.log y = Real.log (r + 1) := by
    rw [← hL, hratio, hr]
  have hXZ : (x:ℝ)^a/(z:ℝ)^c = r/(1+r) := by
    rw [hZY, hr]
    field_simp
    ring
  have hpos : (0:ℝ) < 1 + r := by linarith
  have hlow : r/(1+r) ≤ Real.log (1+r) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have he : 1 - (1+r)⁻¹ = r/(1+r) := by
      field_simp
      ring
    linarith
  have hhigh : Real.log (1+r) ≤ r := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  constructor
  · rw [hXZ, hLr]
    simpa [add_comm] using hlow
  · rw [hLr, hr]
    simpa [add_comm] using hhigh
