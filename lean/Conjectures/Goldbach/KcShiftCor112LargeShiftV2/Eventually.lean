import Mathlib

/-!
Size conditions on `x` used in Corollary 1.12, all true for `x` large.
-/

namespace KcC112

open Filter

theorem eventually_sizes (M γ θ : ℝ) (hM : 0 ≤ M) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hθ0 : 0 < θ)
    (hθ : θ < 1 / 2) :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      Real.exp 4 ≤ x ∧ 1 ≤ Real.log (Real.log x) ∧ Real.log 2 ≤ Real.log (Real.log x) ∧
      (M + 8) * Real.log (Real.log x) / Real.log x ≤ (1 / 4) * (Real.log x) ^ (-(γ / 2)) ∧
      (Real.log x) ^ (-(γ / 2)) ≤ 1 / 4 ∧ 6 / Real.log x ≤ (Real.log x) ^ (-(γ / 2)) ∧
      1 ≤ x / (Real.log x) ^ 3 ∧
      x ^ θ ≤ (x / (Real.log x) ^ 3) / 2 ∧
      (Real.log x) ^ M * (Real.log x) ^ M + x ^ θ < x / (Real.log x) ^ 3 ∧
      (Real.log x) ^ M ≤ x / (Real.log x) ^ 3 := by
  have hev_δlog : ∀ᶠ L : ℝ in atTop,
      (M + 8) * Real.log L / L ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) := by
    have hsub : 0 < 1 - γ / 2 := by linarith
    have h := (isLittleO_log_rpow_atTop hsub).bound
      (show (0 : ℝ) < (1 / 4 : ℝ) / (M + 8) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hM8 : 0 < M + 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hL hM8.le
    have hcan : (M + 8) * ((1 / 4 : ℝ) / (M + 8) * L ^ (1 - γ / 2)) =
        (1 / 4 : ℝ) * L ^ (1 - γ / 2) := by
      field_simp [hM8.ne']
    rw [hcan] at hmul
    rw [div_le_iff₀ hL0]
    have hpow : (1 / 4 : ℝ) * L ^ (-(γ / 2)) * L = (1 / 4 : ℝ) * L ^ (1 - γ / 2) := by
      have h1 : L ^ (-(γ / 2)) * L = L ^ (1 - γ / 2) := by
        rw [show L ^ (-(γ / 2)) * L = L ^ (-(γ / 2)) * L ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hL0]
        congr 1; ring
      linarith [show (1 / 4 : ℝ) * L ^ (-(γ / 2)) * L = (1 / 4 : ℝ) * (L ^ (-(γ / 2)) * L) by ring, h1]
    linarith only [hmul, hpow]
  have hev_Lgam : ∀ᶠ L : ℝ in atTop, L ^ (-(γ / 2)) ≤ 1 / 4 ∧ 6 / L ≤ L ^ (-(γ / 2)) := by
    have h1 : Tendsto (fun L : ℝ => L ^ (-(γ / 2))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h2 : Tendsto (fun L : ℝ => 6 * L ^ (-(1 - γ / 2))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - γ / 2 by linarith)).const_mul 6
    filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hLge1
    have hL0 : 0 < L := by linarith
    refine ⟨hL1.le, ?_⟩
    have hpow : 6 / L = (6 * L ^ (-(1 - γ / 2))) * L ^ (-(γ / 2)) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_add hL0]
      have : -(1 - γ / 2) + -(γ / 2) = -(1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one]
    rw [hpow]
    have hnn := Real.rpow_nonneg hL0.le (-(γ / 2))
    nlinarith only [hL2, hnn]
  have hev_L : ∀ᶠ L : ℝ in atTop, Real.exp 1 ≤ L ∧ 2 ≤ L ∧
      (M + 8) * Real.log L / L ≤ (1 / 4 : ℝ) * L ^ (-(γ / 2)) ∧
      (L ^ (-(γ / 2)) ≤ 1 / 4 ∧ 6 / L ≤ L ^ (-(γ / 2))) :=
    (eventually_ge_atTop (Real.exp 1)).and ((eventually_ge_atTop 2).and (hev_δlog.and hev_Lgam))
  have hev_Lx := Real.tendsto_log_atTop.eventually hev_L
  have hA := (isLittleO_log_rpow_rpow_atTop (M + M + 3) one_pos).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hB := (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 - θ by linarith)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (hev_Lx.and (hA.and (hB.and (eventually_ge_atTop (Real.exp 4)))))
  refine ⟨max X 3, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨⟨hLe1, hL2, hδ, hg1, hg2⟩, hAx, hBx, hxe4⟩ := hX x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hL4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe4
  have hL0 : 0 < Real.log x := by linarith
  have hLL1 : 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hL0).mpr hLe1
  have hLL2 : Real.log 2 ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) hL2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (by positivity),
    Real.rpow_one] at hAx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (by positivity)] at hBx
  have hsplitA : Real.log x ^ (M + M + 3) =
      Real.log x ^ M * Real.log x ^ M * Real.log x ^ 3 := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_ofNat]
  have hsplitB : Real.log x ^ (3 : ℝ) = Real.log x ^ 3 := Real.rpow_ofNat _ _
  rw [hsplitA] at hAx
  rw [hsplitB] at hBx
  have hxθ : x ^ θ * x ^ (1 - θ) = x := by
    rw [← Real.rpow_add hx0, show θ + (1 - θ) = (1 : ℝ) by ring, Real.rpow_one]
  have hxθ0 : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
  have hL3 : 0 < Real.log x ^ 3 := by positivity
  have hP1 : 1 ≤ Real.log x ^ M := Real.one_le_rpow (by linarith) hM
  have hθL : x ^ θ * Real.log x ^ 3 ≤ x / 4 := by
    have := mul_le_mul_of_nonneg_left hBx hxθ0
    have e : x ^ θ * (1 / 4 * x ^ (1 - θ)) = (x ^ θ * x ^ (1 - θ)) / 4 := by ring
    rw [e, hxθ] at this
    exact this
  have hPP : 1 ≤ Real.log x ^ M * Real.log x ^ M := by nlinarith
  have hL3x : Real.log x ^ 3 ≤ Real.log x ^ M * Real.log x ^ M * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_right hPP hL3.le
    linarith
  have hPx : Real.log x ^ M * Real.log x ^ 3 ≤
      Real.log x ^ M * Real.log x ^ M * Real.log x ^ 3 := by
    have h1 : Real.log x ^ M * 1 ≤ Real.log x ^ M * Real.log x ^ M :=
      mul_le_mul_of_nonneg_left hP1 (by linarith)
    have := mul_le_mul_of_nonneg_right h1 hL3.le
    linarith
  refine ⟨hxe4, hLL1, hLL2, hδ, hg1, hg2, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hL3]; linarith
  · rw [div_div, le_div_iff₀ (by positivity)]; linarith
  · rw [lt_div_iff₀ hL3]; nlinarith
  · rw [le_div_iff₀ hL3]; linarith

end KcC112
