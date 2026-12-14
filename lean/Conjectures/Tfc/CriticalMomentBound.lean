import Mathlib

theorem Conjectures.Tfc.CriticalMomentBound : (by
    classical
    exact
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (K : X →L[ℝ] X) (b : X →L[ℝ] ℝ) (C : ℝ), 0 < C →
    (∀ x, ‖x‖ ≤ C * (‖x - K x‖ + |b x|)) →
    ∀ (Y : X) (m : X →L[ℝ] ℝ) (κ : ℝ), b Y = 0 → m Y + κ ≠ 0 →
    let D := C + (1+‖Y‖)*(1+‖m‖*C)/|m Y + κ|;
    let R := fun (x : X) (t : ℝ) =>
      ‖x - K x - t • (Y - K Y)‖ + |b x| + |m x + κ*t|;
    0 < D ∧ ∀ x t, ‖x‖ + |t| ≤ D * R x t) := by
  classical
  intro X _ _ K b C hC hbound Y m κ hbY hden D R
  have hden_pos : 0 < |m Y + κ| := abs_pos.mpr hden
  have hD_pos : 0 < D := by
    dsimp only [D]
    have hterm : 0 ≤ (1 + ‖Y‖) * (1 + ‖m‖ * C) / |m Y + κ| := by positivity
    linarith
  refine ⟨hD_pos, fun x t => ?_⟩
  let h : X := x - t • Y
  have hh_op : h - K h = x - K x - t • (Y - K Y) := by
    dsimp only [h]
    rw [map_sub, map_smul, smul_sub]
    abel
  have hh_b : b h = b x := by
    dsimp only [h]
    rw [map_sub, map_smul, smul_eq_mul, hbY, mul_zero, sub_zero]
  have hh_norm : ‖h‖ ≤ C * (‖x - K x - t • (Y - K Y)‖ + |b x|) := by
    have := hbound h
    rwa [hh_op, hh_b] at this
  have hS_le : ‖x - K x - t • (Y - K Y)‖ + |b x| ≤ R x t := by
    dsimp only [R]
    linarith [abs_nonneg (m x + κ * t)]
  have hh_le_R : ‖h‖ ≤ C * R x t :=
    le_trans hh_norm (mul_le_mul_of_nonneg_left hS_le hC.le)
  have hm_eq : t * (m Y + κ) = (m x + κ * t) - m h := by
    dsimp only [h]
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  have hmh_le : |m h| ≤ ‖m‖ * ‖h‖ := by
    simpa [Real.norm_eq_abs] using m.le_opNorm h
  have ht_mul : |t| * |m Y + κ| ≤ (1 + ‖m‖ * C) * R x t := by
    rw [← abs_mul, hm_eq]
    have htri : |(m x + κ * t) - m h| ≤ |m x + κ * t| + |m h| := abs_sub _ _
    have hmh_R : |m h| ≤ ‖m‖ * C * (‖x - K x - t • (Y - K Y)‖ + |b x|) := by
      calc
        |m h| ≤ ‖m‖ * ‖h‖ := hmh_le
        _ ≤ ‖m‖ * (C * (‖x - K x - t • (Y - K Y)‖ + |b x|)) :=
          mul_le_mul_of_nonneg_left hh_norm (norm_nonneg m)
        _ = ‖m‖ * C * (‖x - K x - t • (Y - K Y)‖ + |b x|) := by ring
    have h1 : |m x + κ * t| + |m h| ≤
        |m x + κ * t| + ‖m‖ * C * (‖x - K x - t • (Y - K Y)‖ + |b x|) := by linarith
    have h2 : |m x + κ * t| + ‖m‖ * C * (‖x - K x - t • (Y - K Y)‖ + |b x|) ≤
        (1 + ‖m‖ * C) * R x t := by
      dsimp only [R]
      have hnn1 : 0 ≤ ‖x - K x - t • (Y - K Y)‖ + |b x| := by positivity
      have hnn2 : 0 ≤ ‖m‖ * C * |m x + κ * t| := by positivity
      nlinarith
    linarith
  have ht_le : |t| ≤ (1 + ‖m‖ * C) / |m Y + κ| * R x t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    exact ht_mul
  have hx_le : ‖x‖ ≤ ‖h‖ + |t| * ‖Y‖ := by
    have hx_eq : x = h + t • Y := by dsimp only [h]; abel
    calc
      ‖x‖ = ‖h + t • Y‖ := by rw [hx_eq]
      _ ≤ ‖h‖ + ‖t • Y‖ := norm_add_le _ _
      _ = ‖h‖ + |t| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
  have h1Y : 0 ≤ 1 + ‖Y‖ := by positivity
  have hmul_t : (1 + ‖Y‖) * |t| ≤ (1 + ‖Y‖) * ((1 + ‖m‖ * C) / |m Y + κ| * R x t) :=
    mul_le_mul_of_nonneg_left ht_le h1Y
  dsimp only [D]
  have hcalc : C * R x t + (1 + ‖Y‖) * ((1 + ‖m‖ * C) / |m Y + κ| * R x t) =
      (C + (1 + ‖Y‖) * (1 + ‖m‖ * C) / |m Y + κ|) * R x t := by ring
  linarith
