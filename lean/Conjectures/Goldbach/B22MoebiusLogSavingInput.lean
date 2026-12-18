import Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum

theorem Conjectures.Goldbach.B22MoebiusLogSavingInput : (∀ K : ℕ, ∀ᶠ t : ℕ in Filter.atTop, |∑ r ∈ Finset.Icc 1 t, ((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤ (t : ℝ) / Real.log (t : ℝ) ^ K) := by
  intro K
  obtain ⟨C, hC, h⟩ :=
    Conjectures.Goldbach.Davenport1937UniformMobiusExponentialSum ((K + 1 : ℕ) : ℝ)
      (by positivity)
  have hlim : Filter.Tendsto (fun t : ℕ => Real.log (t : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3, hlim.eventually (Filter.eventually_ge_atTop C)]
    with t ht hlog
  have hpos : 0 < Real.log (t : ℝ) := hC.trans_le hlog
  have hb := h (t : ℝ) 0 (by exact_mod_cast ht)
  rw [Nat.floor_natCast, Real.rpow_natCast] at hb
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hb
  have hsum : (∑ r ∈ Finset.Icc 1 t, ((ArithmeticFunction.moebius r : ℤ) : ℂ)) =
      Complex.ofReal (∑ r ∈ Finset.Icc 1 t, ((ArithmeticFunction.moebius r : ℤ) : ℝ)) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_intCast]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at hb
  apply hb.trans
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ Real.log (t : ℝ) * t * Real.log (t : ℝ) ^ K := by gcongr
    _ = _ := by ring
