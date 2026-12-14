import Mathlib

theorem Conjectures.Goldbach.SynthB52MontgomeryMaynardGpyGapGate :
    letI := Classical.propDecidable;
    ∀ (u I_k J_k : ℝ) (m N : ℕ), 1 ≤ m → 0 < N → ∀ (g : Fin N → ℝ),
      0 < u → u < Real.sqrt 3 / Real.pi →
      0 < I_k → 0 < J_k → 4 * (m : ℝ) < I_k / J_k →
      (∀ i : Fin N, 0 < g i) →
      let t : ℝ := Real.pi * u
      let R2 : ℝ := 1 - (Real.sin t / t) ^ (2 : ℕ)
      (R2 ≤ t ^ (2 : ℕ) / 3 ∧ R2 < 1) ∧
      (0 < (1 / 2 : ℝ) * I_k - 2 * (m : ℝ) * J_k) ∧
      (2 / (I_k / J_k) < 1 / 2) ∧
      ((N : ℝ) ^ (2 : ℕ) ≤ Finset.univ.sum g * Finset.univ.sum (fun i : Fin N => 1 / g i)) := by
  intro u I_k J_k m N hm hN g hu hu' hI hJ hM hg t R2
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht : 0 < t := by
    show 0 < Real.pi * u
    exact mul_pos hpi hu
  have hsqrt3 : Real.sqrt 3 < Real.pi := by
    have h1 : Real.sqrt 3 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact lt_trans h1 Real.pi_gt_three
  have ht3 : t < Real.sqrt 3 := by
    show Real.pi * u < Real.sqrt 3
    calc Real.pi * u < Real.pi * (Real.sqrt 3 / Real.pi) := mul_lt_mul_of_pos_left hu' hpi
      _ = Real.sqrt 3 := mul_div_cancel₀ (Real.sqrt 3) hpi.ne'
  have ht2 : t ^ 2 < 3 := by
    have hsq : t ^ 2 < (Real.sqrt 3) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos ht, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]; exact ht3)
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (lt_trans ht3 hsqrt3)
  have hsin_ge : t - t ^ 3 / 6 ≤ Real.sin t := Real.sin_ge_sub_cube ht.le
  have hdiv : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
    have hq : (t - t ^ 3 / 6) / t ≤ Real.sin t / t :=
      div_le_div_of_nonneg_right hsin_ge ht.le
    have hsimp : (t - t ^ 3 / 6) / t = 1 - t ^ 2 / 6 := by
      field_simp [ht.ne']
    rwa [hsimp] at hq
  have hnn : 0 ≤ 1 - t ^ 2 / 6 := by linarith
  have hnn' : 0 ≤ Real.sin t / t := div_nonneg hsin_pos.le ht.le
  have hsq_le : (1 - t ^ 2 / 6) ^ 2 ≤ (Real.sin t / t) ^ 2 :=
    pow_le_pow_left₀ hnn hdiv 2
  have hgap : 1 - t ^ 2 / 3 ≤ (1 - t ^ 2 / 6) ^ 2 := by
    have hq4 : 0 ≤ (t ^ 2) ^ 2 := sq_nonneg (t ^ 2)
    nlinarith
  have hR2_le : R2 ≤ t ^ 2 / 3 := by
    show 1 - (Real.sin t / t) ^ 2 ≤ t ^ 2 / 3
    linarith
  have hR2_lt : R2 < 1 := by
    show 1 - (Real.sin t / t) ^ 2 < 1
    have hpos : 0 < (Real.sin t / t) ^ 2 := sq_pos_of_pos (div_pos hsin_pos ht)
    linarith
  have hM' : 4 * (m : ℝ) * J_k < I_k := (lt_div_iff₀ hJ).mp hM
  have hpos2 : 0 < (1 / 2 : ℝ) * I_k - 2 * (m : ℝ) * J_k := by linarith
  have hMq : 0 < I_k / J_k := div_pos hI hJ
  have hm4 : (4 : ℝ) ≤ 4 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hgt4 : (4 : ℝ) < I_k / J_k := lt_of_le_of_lt hm4 hM
  have hhalf : 2 / (I_k / J_k) < 1 / 2 := by
    rw [div_lt_div_iff₀ hMq (by norm_num)]
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i => Real.sqrt (g i)) (fun i => Real.sqrt (1 / g i))
  have hterm : ∀ i : Fin N, Real.sqrt (g i) * Real.sqrt (1 / g i) = 1 := by
    intro i
    have hgi : 0 < g i := hg i
    rw [← Real.sqrt_mul hgi.le, mul_one_div_cancel hgi.ne', Real.sqrt_one]
  have hleft : (∑ i : Fin N, Real.sqrt (g i) * Real.sqrt (1 / g i)) = (N : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hr1 : (∑ i : Fin N, Real.sqrt (g i) ^ 2) = ∑ i : Fin N, g i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hg i).le)
  have hr2 : (∑ i : Fin N, Real.sqrt (1 / g i) ^ 2) = ∑ i : Fin N, 1 / g i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (div_pos one_pos (hg i)).le)
  have hcs' : (N : ℝ) ^ 2 ≤ (∑ i : Fin N, g i) * (∑ i : Fin N, 1 / g i) := by
    rw [← hleft, ← hr1, ← hr2]
    exact hcs
  exact ⟨⟨hR2_le, hR2_lt⟩, hpos2, hhalf, hcs'⟩
