import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLatticeAux

theorem abs_sin_nat_mul (k : ℕ) (x : ℝ) :
    |Real.sin ((k : ℝ) * x)| ≤ (k : ℝ) * |Real.sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by
      push_cast
      ring
    rw [e, Real.sin_add]
    have h1 : |Real.sin ((k : ℝ) * x) * Real.cos x| ≤ |Real.sin ((k : ℝ) * x)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
    have h2 : |Real.cos ((k : ℝ) * x) * Real.sin x| ≤ |Real.sin x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have h3 := abs_add_le (Real.sin ((k : ℝ) * x) * Real.cos x)
      (Real.cos ((k : ℝ) * x) * Real.sin x)
    push_cast
    linarith

theorem sinc_sq_le (k : ℕ) (hk : 0 < k) (x : ℝ) :
    Real.sinc ((k : ℝ) * x) ^ 2 ≤ Real.sinc x ^ 2 := by
  by_cases hx : x = 0
  · rw [hx, mul_zero]
  · have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkx : (k : ℝ) * x ≠ 0 := mul_ne_zero hk0.ne' hx
    rw [Real.sinc_of_ne_zero hkx, Real.sinc_of_ne_zero hx]
    apply sq_le_sq.mpr
    rw [abs_div, abs_div, abs_mul, abs_of_pos hk0]
    have hxa : 0 < |x| := abs_pos.mpr hx
    rw [div_le_div_iff₀ (mul_pos hk0 hxa) hxa]
    have h := mul_le_mul_of_nonneg_right (abs_sin_nat_mul k x) hxa.le
    linarith

theorem lattice (k d n s : ℕ) (hk : 0 < k) (hd : 0 < d) (hn : n = k * d) (hds : d ∣ s) : (by
  classical
  exact Real.sinc (Real.pi * (k : ℝ) * ((s : ℝ) / (n : ℝ) - 1)) ^ 2 =
    if s = n then 1 else 0) := by
  classical
  obtain ⟨m, rfl⟩ := hds
  subst hn
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : Real.pi * (k : ℝ) * (((d * m : ℕ) : ℝ) / ((k * d : ℕ) : ℝ) - 1) =
      (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [e]
  by_cases h : d * m = k * d
  · have hmk : m = k := by
      have h' : d * m = d * k := by rw [h, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hd h'
    rw [if_pos h, hmk]
    simp
  · have hmk : (m : ℤ) - (k : ℤ) ≠ 0 := by
      intro h0
      apply h
      have h1 : m = k := by omega
      rw [h1, mul_comm]
    have hne : (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hmk) Real.pi_ne_zero
    rw [if_neg h, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div]
    norm_num

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLatticeAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLattice : (by
  classical
  exact
    let selector := fun (k : ℕ) (r : ℝ) =>
      Real.sinc (Real.pi*(k : ℝ)*(r-1))^2
    ∀ k : ℕ, 0 < k →
      (∀ r : ℝ, selector k r ≤ selector 1 r) ∧
      (∀ d n s : ℕ, 0 < d → n = k*d → d ∣ s →
        selector k ((s : ℝ)/(n : ℝ)) = if s = n then 1 else 0)) := by
  classical
  intro selector k hk
  refine ⟨fun r => ?_, fun d n s hd hn hds => ?_⟩
  · have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLatticeAux.sinc_sq_le k hk (Real.pi * (r - 1))
    have e1 : Real.pi * (k : ℝ) * (r - 1) = (k : ℝ) * (Real.pi * (r - 1)) := by ring
    have e2 : Real.pi * ((1 : ℕ) : ℝ) * (r - 1) = Real.pi * (r - 1) := by
      push_cast
      ring
    show Real.sinc (Real.pi * (k : ℝ) * (r - 1)) ^ 2 ≤
      Real.sinc (Real.pi * ((1 : ℕ) : ℝ) * (r - 1)) ^ 2
    rw [e1, e2]
    exact h
  · exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLatticeAux.lattice k d n s hk hd hn hds
