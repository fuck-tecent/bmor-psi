import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertStationaryAbel

/-! Uniform endpoint loss in the B transform in the critical range. -/
namespace RivatSargos2001
noncomputable section

theorem rs_transform_constant_nonneg : 0 ≤ rsTransformConstant := by
  norm_num [rsTransformConstant,PSScratch.BProcess.C_sp]

theorem rs_invsqrt_le_quarter {a N : ℝ} (ha : 0 < a) (hN : 0 < N) (hscale : 1 ≤ N*a^2) :
    1/Real.sqrt a ≤ N^((1:ℝ)/4) := by
  let U := N^((1:ℝ)/4)
  have hU : 0 < U := Real.rpow_pos_of_pos hN _
  have hU4 : U^4 = N := by
    dsimp [U]
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hsa : (Real.sqrt a)^4 = a^2 := by
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt ha.le]
  have hh : 1 ≤ (Real.sqrt a*U)^4 := by rw [mul_pow,hsa,hU4]; linarith
  apply (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mpr
  rw [mul_comm]
  by_contra! h
  have ht : (Real.sqrt a*U)^4 < 1^4 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
  linarith

theorem rs_B_uniform_error {N a g : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (ha1 : a ≤ 1)
    (hpert : 48*|g| *N^2 ≤ a) (hscale : 1 ≤ N*a^2) :
    1/Real.sqrt a + Real.log (2+(rsSlope a g (2*N)-rsSlope a g N)) + 1 ≤
      11*N^((1:ℝ)/4) := by
  have hN0 : 0 < N := by linarith
  have hU : 1 ≤ N^((1:ℝ)/4) := Real.one_le_rpow hN (by norm_num)
  have hsmall := mul_le_mul_of_nonneg_right hpert hN0.le
  have hg := abs_le.mp (le_rfl : |g| ≤ |g|)
  have hg1 := mul_le_mul_of_nonneg_right hg.1 (pow_nonneg hN0.le 3)
  have hg2 := mul_le_mul_of_nonneg_right hg.2 (pow_nonneg hN0.le 3)
  have hw : 0 ≤ rsSlope a g (2*N)-rsSlope a g N ∧ rsSlope a g (2*N)-rsSlope a g N ≤ 3*N := by
    unfold rsSlope
    have hh := mul_le_mul_of_nonneg_right ha1 hN0.le
    constructor <;> linarith only [hsmall,hg1,hg2,hh,mul_nonneg ha.le hN0.le]
  have hlog := Real.log_le_log (by linarith only [hw.1] : 0 < 2+(rsSlope a g (2*N)-rsSlope a g N))
    (by linarith only [hN,hw.2] : 2+(rsSlope a g (2*N)-rsSlope a g N) ≤ 5*N)
  rw [Real.log_mul (by norm_num) hN0.ne'] at hlog
  have hlog5 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))
  have hlogN := Real.log_le_rpow_div hN0.le (by norm_num : 0 < (1:ℝ)/4)
  have hv := rs_invsqrt_le_quarter ha hN0 hscale
  linarith only [hU,hv,hlog5,hlogN,hlog]

theorem rs_sum3_sixth {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b+c)^6 ≤ 729*(a^6+b^6+c^6) := by
  let m := max a (max b c)
  have h1 : a ≤ m := le_max_left _ _
  have h2 : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hsum : a+b+c ≤ 3*m := by linarith
  have hpowA := pow_nonneg ha 6
  have hpowB := pow_nonneg hb 6
  have hpowC := pow_nonneg hc 6
  have hm : m^6 ≤ a^6+b^6+c^6 := by
    dsimp [m]
    rcases le_total b c with h|h <;> rcases le_total a (max b c) with h'|h'
    · rw [max_eq_right h',max_eq_right h]; linarith only [hpowA,hpowB]
    · rw [max_eq_left h']; linarith only [hpowB,hpowC]
    · rw [max_eq_right h',max_eq_left h]; linarith only [hpowA,hpowC]
    · rw [max_eq_left h']; linarith only [hpowB,hpowC]
  calc
    _ ≤ (3*m)^6 := pow_le_pow_left₀ (by positivity) hsum 6
    _ = 729*m^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

end
end RivatSargos2001
