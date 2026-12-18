import Mathlib

theorem Conjectures.Goldbach.Gs02TanhOrder : (by
  classical
  exact
    StrictMono Real.tanh) := by
  intro x y h
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hp := Real.sinh_pos_iff.mpr (sub_pos.mpr h)
  rw [Real.sinh_sub, sub_pos, mul_comm (Real.cosh y)] at hp
  exact hp
