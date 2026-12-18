import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Tuning

open Filter Set

namespace Shift18

set_option maxHeartbeats 500000 in
/-- The selected high windows have the required cutoff and phase scales. -/
theorem large_scale (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) : ∀ᶠ K : ℕ in atTop,
    100 ≤ K ∧ 0 < base K ∧ 2*Real.sqrt (base K) = a*K ∧
    (∀ u ∈ Set.Icc (base K) (base K+a*K), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) ∧
    Real.log K ≤ l G K ∧ l G K ≤ 3*Real.log K ∧
    a*V G (base K+a*K/2)/Real.pi ≤ 10*Real.log K := by
  obtain ⟨C,hC,hD⟩ := theta_deriv hG
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hCast.eventually (eventually_ge_atTop (100:ℝ)),
    hCast.eventually (eventually_ge_atTop (C+1)),
    hLog.eventually (eventually_ge_atTop (10:ℝ))] with K hK hK' hlog
  change 10 ≤ Real.log (K:ℝ) at hlog
  have hkp : 0 < (K:ℝ) := by linarith
  have hπ : 0 < 2*Real.pi := by positivity
  have hbase : 0 < base K := by unfold base; positivity
  have hbaseK : (K:ℝ) ≤ base K := by unfold base; nlinarith [Real.pi_gt_three]
  let c := base K+a*K/2
  have hc : base K ≤ c := by dsimp [c]; linarith [mul_pos a_pos hkp]
  have hc' : c ≤ base K+a*K := by dsimp [c]; linarith [mul_pos a_pos hkp]
  have hcK : (K:ℝ) ≤ c := hbaseK.trans hc
  have hc0 : 0 < c := hbase.trans_le hc
  have hDer := hD (c:ℂ) (by simp; linarith) (by norm_num)
  have hDer' := (Complex.abs_re_le_norm _).trans hDer
  simp only [Complex.sub_re, Complex.ofReal_re] at hDer'
  obtain ⟨hD₁,hD₂⟩ := abs_le.mp hDer'
  have hcLo : (K:ℝ)^2 ≤ c/(2*Real.pi) := by
    apply (le_div_iff₀ hπ).2
    simpa [base, mul_comm] using hc
  have hcHi : c/(2*Real.pi) ≤ (K:ℝ)^2+(K:ℝ) := by
    apply (div_le_iff₀ hπ).2
    unfold base at hc'
    have ha : a ≤ 2*Real.pi := by linarith [a_bounds.2, Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right ha hkp.le]
  have hcHi' : c/(2*Real.pi) ≤ ((K:ℝ)+1)^2 := hcHi.trans (by nlinarith)
  have hl := Real.log_le_log (pow_pos hkp 2) hcLo
  have hh := Real.log_le_log (div_pos hc0 hπ) hcHi'
  rw [Real.log_pow] at hl hh
  have he : Real.log ((K:ℝ)+1)-Real.log K ≤ 1/(K:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((K:ℝ)+1)/(K:ℝ) by positivity)
    rw [Real.log_div (by positivity) hkp.ne', div_sub_one hkp.ne'] at h
    simpa using h
  have hd := div_le_div_of_nonneg_left hC.le hkp hcK
  have hsmall : C/c+1/(K:ℝ) ≤ 1 := by
    refine (add_le_add hd (show (1/(K:ℝ)) ≤ 1/(K:ℝ) from le_rfl)).trans ?_
    rw [← add_div,div_le_iff₀ hkp,one_mul]
    exact hK'
  have hb : Real.log K-1 ≤ V G c ∧ V G c ≤ Real.log K+1 := by
    unfold V
    norm_num at hl hh
    constructor <;> linarith
  have hL : l G K = 2*V G c+11/5 := rfl
  refine ⟨by exact_mod_cast hK, hbase, ?_, ?_, ?_, ?_, ?_⟩
  · unfold base a
    rw [Real.sqrt_mul hπ.le, Real.sqrt_sq hkp.le]
    ring
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := hu
    have h₁ : (K:ℝ)^2 ≤ u/(2*Real.pi) := by
      apply (le_div_iff₀ hπ).2
      simpa [base, mul_comm] using hu₁
    have h₂ : u/(2*Real.pi) < ((K:ℝ)+1)^2 := by
      apply (div_lt_iff₀ hπ).2
      unfold base at hu₂
      have ha : a ≤ 2*Real.pi := by linarith [a_bounds.2, Real.pi_gt_three]
      nlinarith [mul_le_mul_of_nonneg_right ha hkp.le, mul_pos hπ hkp]
    let v := Real.sqrt (u/(2*Real.pi))
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hv₁ : (K:ℝ) ≤ v := Real.le_sqrt_of_sq_le h₁
    have hv₂ : v < (K:ℝ)+1 := (Real.sqrt_lt' (by positivity : 0<(K:ℝ)+1)).2 h₂
    have hv₃ : v < ((K+1 : ℕ):ℝ) := by exact_mod_cast hv₂
    have hl : K ≤ ⌊v⌋₊ := (Nat.le_floor_iff hv).2 hv₁
    have hh : ⌊v⌋₊ < K+1 := (Nat.floor_lt hv).2 hv₃
    exact le_antisymm (Nat.le_of_lt_succ hh) hl
  · rw [hL]; linarith [hb.1]
  · rw [hL]; linarith [hb.2]
  · change a*V G c/Real.pi ≤ 10*Real.log K
    have ha : a/Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [a_bounds.2,Real.pi_gt_three])
    have hV : 0 ≤ V G c := by linarith [hb.1]
    rw [mul_div_right_comm]
    have hv := mul_le_mul_of_nonneg_right ha hV
    linarith [hb.2]

end Shift18
