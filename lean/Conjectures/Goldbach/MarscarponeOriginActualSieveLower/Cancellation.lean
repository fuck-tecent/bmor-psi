import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Expenses

namespace OriginSieve
open Finset Filter
noncomputable section

theorem twists : Twists := by
  obtain ⟨C,hC,hsep⟩ := Conjectures.Goldbach.AlpogeWangShortSideProductSeparator
  unfold Twists Uniform
  filter_upwards [prime_wave,expenses C hC,tiny_large.eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop C,eventually_ge_atTop 2] with N hp hx hk hc hN
  intro he T ht hn hT q hq hqr _ χ hχ
  letI : NeZero q := ⟨by omega⟩
  have hqN : q ≤ N := by
    have h1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    have hr : radius T ≤ T := by
      simpa [radius] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (2129/5000:ℝ) ≤ 1)
    have : q ≤ T := by exact_mod_cast hqr.trans hr
    omega
  obtain ⟨A,ha,hs,hm,he'⟩ := hsep N (lo N T) (hi N T) hN
    (by unfold lo; omega) (by unfold lo hi; omega) (by unfold hi; omega)
  have hkt : 1 ≤ tiny N := by linarith
  have hcell (d : Tri) :
      ‖∑ t ∈ selected N T d, χ (prod3 t : ZMod q)‖ ≤
        1 + tiny N * (tiny N^3 * Real.sqrt N) := by
    by_cases h : (selected N T d).Nonempty
    · obtain ⟨t,h⟩ := h
      have hd := (size_le (mem_filter.mp h).1).1.trans (tuple_info ht hn h).2.2.1
      have hcard := cell_size hd
      have hpay : ((cell N d).card : ℝ) * (C / (N:ℝ)^2) ≤ 1 := by
        have hv : ((cell N d).card : ℝ) ≤ N := by exact_mod_cast hcard
        change C ≤ (N:ℝ) at hc
        rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,sq]
        exact mul_le_mul hv hc hC.le (by positivity)
      have hkt' : 0 ≤ tiny N := by linarith
      refine (separate (cell N d) prod3 (fun t => χ (prod3 t : ZMod q))
        (lo N T) (hi N T) A (C/(N:ℝ)^2) (tiny N) (tiny N^3 * Real.sqrt N)
        (by positivity) ha (hm.trans hx.2) ?_ (fun _ _ => DirichletCharacter.norm_le_one _ _) ?_).trans
        (add_le_add hpay le_rfl)
      · intro u hu
        obtain ⟨hl,hr⟩ := size_le hu
        have hz : 0 < 2^d.1 * 2^d.2.1 * (2:ℕ)^d.2.2 := by positivity
        exact he' _ (by omega) (by omega)
      · intro s hsa
        exact cell_wave χ s d (tiny N) hkt (hp q χ hqN hχ s (abs_le.mpr (hs hsa))) hd
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero]
      have : 0 ≤ tiny N := by linarith
      positivity
  unfold twist
  rw [← tuple_sum ht hn (fun p => χ (p : ZMod q))]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun d _ => hcell d).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have : 0 ≤ tiny N := by linarith
  exact (mul_le_mul_of_nonneg_right hx.1 (by positivity)).trans (pay hk hN)
end
end OriginSieve
