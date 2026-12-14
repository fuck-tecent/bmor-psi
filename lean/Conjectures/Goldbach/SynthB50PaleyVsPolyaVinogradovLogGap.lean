import Mathlib

theorem Conjectures.Goldbach.SynthB50PaleyVsPolyaVinogradovLogGap : (letI := Classical.propDecidable;
∀ (q c_P C_PV C_GRH M : ℝ),
  Real.exp (Real.exp 1) ≤ q → 0 < c_P → c_P ≤ C_PV → c_P ≤ C_GRH →
  (c_P * Real.sqrt q * Real.log (Real.log q) < C_PV * Real.sqrt q * Real.log q) ∧
  ((C_PV * Real.sqrt q * Real.log q) / (c_P * Real.sqrt q * Real.log (Real.log q)) =
    (C_PV / c_P) * (Real.log q / Real.log (Real.log q))) ∧
  ((c_P * Real.sqrt q * Real.log (Real.log q) ≤ M ∧ M ≤ C_GRH * Real.sqrt q * Real.log (Real.log q)) →
    M / (c_P * Real.sqrt q * Real.log (Real.log q)) ≤ C_GRH / c_P)) := by
  intro q c_P C_PV C_GRH M hq hc hPV hGRH
  have hq0 : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hL1 : Real.exp 1 ≤ Real.log q := (Real.le_log_iff_exp_le hq0).mpr hq
  have hL0 : 0 < Real.log q := lt_of_lt_of_le (Real.exp_pos _) hL1
  have hLL1 : 1 ≤ Real.log (Real.log q) := (Real.le_log_iff_exp_le hL0).mpr hL1
  have hLL0 : 0 < Real.log (Real.log q) := by linarith
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have hLne : Real.log q ≠ 1 := by intro h; linarith
  have hLLlt : Real.log (Real.log q) < Real.log q := by
    have := Real.log_lt_sub_one_of_pos hL0 hLne
    linarith
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hPV0 : 0 < C_PV := lt_of_lt_of_le hc hPV
  have hD : 0 < c_P * Real.sqrt q * Real.log (Real.log q) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : c_P * Real.log (Real.log q) ≤ C_PV * Real.log (Real.log q) :=
      mul_le_mul_of_nonneg_right hPV hLL0.le
    have h2 : C_PV * Real.log (Real.log q) < C_PV * Real.log q :=
      mul_lt_mul_of_pos_left hLLlt hPV0
    have h3 : c_P * Real.log (Real.log q) * Real.sqrt q < C_PV * Real.log q * Real.sqrt q :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hs
    calc c_P * Real.sqrt q * Real.log (Real.log q)
        = c_P * Real.log (Real.log q) * Real.sqrt q := by ring
      _ < C_PV * Real.log q * Real.sqrt q := h3
      _ = C_PV * Real.sqrt q * Real.log q := by ring
  · rw [div_mul_div_comm, div_eq_div_iff hD.ne' (mul_pos hc hLL0).ne']
    ring
  · rintro ⟨_, h2⟩
    rw [div_le_iff₀ hD]
    calc M ≤ C_GRH * Real.sqrt q * Real.log (Real.log q) := h2
      _ = C_GRH / c_P * (c_P * Real.sqrt q * Real.log (Real.log q)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hc.ne']
        ring
