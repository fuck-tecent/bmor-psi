import Mathlib

theorem Conjectures.Goldbach.AlpogeWangLowFareyWideChartGeometry : (by
  classical
  exact
    ∀ (Q R r X H : ℝ), 0 < Q → 0 < R → 0 ≤ r → 0 ≤ X →
      2*Q/R + Q*R*r < 1 → Q*(1+X*r) < H →
      ∀ (q q' : ℕ) (b b' : ℤ) (α : ℝ),
        0 < q → 0 < q' → (q : ℝ) ≤ Q → (q' : ℝ) ≤ R →
        b.natAbs.Coprime q → b'.natAbs.Coprime q' →
        |α - (b : ℝ)/q| ≤ r → |α - (b' : ℝ)/q'| ≤ 2/((q' : ℝ)*R) →
        q = q' ∧ b = b' ∧ (q' : ℝ)*(1+X*|α-(b' : ℝ)/q'|) < H) := by
  intro Q R r X H hQ hR hr hX hsep hH q q' b b' α hq hq' hqQ hq'R hcop hcop' hα hα'
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'
  have hdiff : |(b : ℝ) / q - (b' : ℝ) / q'| ≤ r + 2 / ((q' : ℝ) * R) := by
    calc |(b : ℝ) / q - (b' : ℝ) / q'|
        ≤ |(b : ℝ) / q - α| + |α - (b' : ℝ) / q'| := abs_sub_le _ α _
      _ = |α - (b : ℝ) / q| + |α - (b' : ℝ) / q'| := by rw [abs_sub_comm]
      _ ≤ r + 2 / ((q' : ℝ) * R) := add_le_add hα hα'
  let d : ℤ := b * (q' : ℤ) - b' * (q : ℤ)
  have hd_cast : (d : ℝ) = ((q : ℝ) * (q' : ℝ)) * ((b : ℝ) / q - (b' : ℝ) / q') := by
    simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [hq_pos.ne', hq'_pos.ne']
  have hd_lt : |(d : ℝ)| < 1 := by
    calc |(d : ℝ)|
        = |((q : ℝ) * (q' : ℝ)) * ((b : ℝ) / q - (b' : ℝ) / q')| := by rw [hd_cast]
      _ = ((q : ℝ) * (q' : ℝ)) * |(b : ℝ) / q - (b' : ℝ) / q'| := by
          rw [abs_mul, abs_of_pos (mul_pos hq_pos hq'_pos)]
      _ ≤ ((q : ℝ) * (q' : ℝ)) * (r + 2 / ((q' : ℝ) * R)) :=
          mul_le_mul_of_nonneg_left hdiff (mul_pos hq_pos hq'_pos).le
      _ = 2 * (q : ℝ) / R + (q : ℝ) * (q' : ℝ) * r := by
          field_simp [hq'_pos.ne', hR.ne']
          ring
      _ ≤ 2 * Q / R + Q * R * r := by gcongr
      _ < 1 := hsep
  have hd_zero : d = 0 := by
    have h1 : (-1 : ℤ) < d := by exact_mod_cast (abs_lt.mp hd_lt).1
    have h2 : d < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hd_lt).2
    omega
  have hmul : b * (q' : ℤ) = b' * (q : ℤ) := sub_eq_zero.mp hd_zero
  have habs : b.natAbs * q' = b'.natAbs * q := by
    have h := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using h
  have hq_dvd : q ∣ q' :=
    hcop.symm.dvd_of_dvd_mul_left (by rw [habs]; exact dvd_mul_left q b'.natAbs)
  have hq'_dvd : q' ∣ q :=
    hcop'.symm.dvd_of_dvd_mul_left (by rw [← habs]; exact dvd_mul_left q' b.natAbs)
  have hqq' : q = q' := Nat.dvd_antisymm hq_dvd hq'_dvd
  have hbb' : b = b' := by
    rw [← hqq'] at hmul
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hq.ne') hmul
  refine ⟨hqq', hbb', ?_⟩
  rw [← hqq', ← hbb']
  calc (q : ℝ) * (1 + X * |α - (b : ℝ) / q|)
      ≤ Q * (1 + X * r) := by gcongr
    _ < H := hH
