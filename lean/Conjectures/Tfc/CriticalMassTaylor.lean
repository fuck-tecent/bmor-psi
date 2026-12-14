import Mathlib

private theorem tfc_nonneg_unit {f g : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g u) u)
    (h0 : 0 ≤ f 0) (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f u := by
  have hm : MonotoneOn f (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1)
      (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hf u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => hg u (interior_subset hu))
  intro u hu
  exact h0.trans (hm ⟨le_rfl, zero_le_one⟩ hu hu.1)

private theorem tfc_unit_remainder {ν θ x : ℝ}
    (hν : 0 < ν) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hx : x ≤ θ) :
    |(1 - x) ^ (-ν) - 1 - ν * x| ≤
      ν * (ν + 1) / 2 * (1 - θ) ^ (-ν - 2) * x ^ 2 := by
  let A := ν * (ν + 1) / 2 * (1 - θ) ^ (-ν - 2) * x ^ 2
  let R := fun u : ℝ => (1 - u * x) ^ (-ν) - 1 - ν * x * u
  let S := fun u : ℝ => ν * x * (1 - u * x) ^ (-ν - 1) - ν * x
  let T := fun u : ℝ => ν * (ν + 1) * x ^ 2 * (1 - u * x) ^ (-ν - 2)
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 1 - θ ≤ 1 - u * x :=
    sub_le_sub_left ((mul_le_mul_of_nonneg_left hx hu.1).trans
      (mul_le_of_le_one_left hθ hu.2)) 1
  have hp (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - u * x :=
    lt_of_lt_of_le (sub_pos.mpr hθ1) (hb u hu)
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => 1 - v * x) (-x) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const x).const_sub 1
  have hR (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt R (S u) u := by
    have h := (hd u).rpow_const (p := -ν) (Or.inl (hp u hu).ne')
    refine ((h.sub_const 1).sub ((hasDerivAt_id' u).const_mul (ν * x))).congr_deriv ?_
    dsimp [S]
    ring
  have hS (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt S (T u) u := by
    have h := (hd u).rpow_const (p := -ν - 1) (Or.inl (hp u hu).ne')
    refine ((h.const_mul (ν * x)).sub_const (ν * x)).congr_deriv ?_
    dsimp [T]
    rw [show -ν - 1 - 1 = -ν - 2 by ring]
    ring
  have hT (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ T u ∧ T u ≤ 2 * A := by
    have hc : 0 ≤ ν * (ν + 1) * x ^ 2 := by positivity
    constructor
    · exact mul_nonneg hc (Real.rpow_nonneg (hp u hu).le _)
    · calc
        T u ≤ ν * (ν + 1) * x ^ 2 * (1 - θ) ^ (-ν - 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hθ1) (hb u hu) (by linarith)) hc
        _ = 2 * A := by dsimp [A]; ring
  have hS0 : S 0 = 0 := by simp [S]
  have hR0 : R 0 = 0 := by simp [R]
  have hlow := tfc_nonneg_unit hR hR0.ge
    (tfc_nonneg_unit hS hS0.ge (fun u hu => (hT u hu).1))
  have hlin (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => 2 * A * v - S v) (2 * A - T u) u := by
    refine (((hasDerivAt_id' u).const_mul (2 * A)).sub (hS u hu)).congr_deriv ?_
    rw [mul_one]
  have hquad (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => A * (v * v) - R v) (2 * A * u - S u) u := by
    have h := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    refine ((h.const_mul A).sub (hR u hu)).congr_deriv ?_
    ring
  have hhigh := tfc_nonneg_unit (g := fun u => 2 * A * u - S u) hquad
    (by simp [hR0]) (tfc_nonneg_unit (g := fun u => 2 * A - T u) hlin
      (by simp [hS0]) (fun u hu => sub_nonneg.mpr (hT u hu).2))
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr : |R 1| ≤ A := by
    rw [abs_of_nonneg (hlow 1 h1)]
    simpa only [one_mul, mul_one] using sub_nonneg.mp (hhigh 1 h1)
  simpa only [R, A, one_mul, mul_one] using hr

theorem Conjectures.Tfc.CriticalMassTaylor : (by
    classical
    exact
    ∀ (ν θ d t : ℝ), 0 < ν → 0 ≤ θ → θ < 1 → 0 < d → |t*d| ≤ θ →
    let B := ν * (ν+1) / 2 * (1-θ)^(-ν-2);
    |(1-(1-t*d)^(-ν))/d + ν*t| ≤ B * t^2 * d) := by
  intro ν θ d t hν hθ hθ1 hd ht B
  have h := tfc_unit_remainder hν hθ hθ1 (le_trans (le_abs_self (t * d)) ht)
  have he : (1 - (1 - t * d) ^ (-ν)) / d + ν * t =
      -((1 - t * d) ^ (-ν) - 1 - ν * (t * d)) / d := by
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hd, div_le_iff₀ hd]
  calc
    _ ≤ B * (t * d) ^ 2 := h
    _ = B * t ^ 2 * d * d := by ring
