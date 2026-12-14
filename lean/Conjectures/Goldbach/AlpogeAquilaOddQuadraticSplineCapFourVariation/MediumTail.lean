import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Delay

noncomputable section

open Set Finset MeasureTheory

namespace AquilaSpline
namespace HardFloor

def mediumTail (a x : ℝ) := cumulative a x-1-a*Real.log x

theorem accum_first_log {x : ℝ} (hx : 1 ≤ x) : accum 0 x = Real.log x := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((layer_bounded 0).interval 0 1) ((layer_bounded 0).interval 1 x)
  change accum 0 1 + (∫ t in (1:ℝ)..x, layer 0 t) = accum 0 x at he
  rw [← he, accum_vanish_le_one _ le_rfl, zero_add]
  calc
    _ = ∫ t in (1:ℝ)..x, t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      simp [layer,ht.1,one_div]
    _ = _ := by rw [integral_inv_of_pos (by norm_num) (zero_lt_one.trans_le hx),div_one]

theorem mediumTail_finite (a : ℝ) (N : ℕ) {x : ℝ} (hx : 1 ≤ x) (hN : x ≤ (N+1 : ℕ)) :
    mediumTail a x = ∑ k ∈ range N, a^(k+2)*accum (k+1) x := by
  rw [mediumTail,cumulative_finite a x (N+1) hN, Finset.sum_range_succ',accum_first_log hx]
  simp only [Nat.zero_add, pow_one]
  ring

theorem mediumTail_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) : 0 ≤ mediumTail a x := by
  obtain ⟨N,hN⟩ := exists_nat_ge x
  rw [mediumTail_finite a N hx (hN.trans (Nat.cast_le.mpr (Nat.le_succ _)))]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg ha _) (accum_nonneg _ _)

theorem mediumTail_initial (a : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 1 2) : mediumTail a x = 0 := by
  have h := mediumTail_finite a 1 hx.1 (by norm_num; exact hx.2)
  have hz : accum 1 x = 0 := by
    rw [accum,intervalIntegral.integral_of_le (zero_le_one.trans hx.1),integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ _ : ℝ in Set.Ioo 0 x, (0:ℝ) := setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ layer_vanish 1 (ht.2.trans_le hx.2))
      _ = 0 := by simp
  simpa [hz] using h

theorem mediumTail_deriv (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (mediumTail a) (a*(cumulative a (x-1)-1)/x) x := by
  have hx' := zero_lt_one.trans hx
  have h := ((cumulative_deriv a hx).sub_const 1).sub ((Real.hasDerivAt_log hx'.ne').const_mul a)
  change HasDerivAt (mediumTail a) (a*cumulative a (x-1)/x-a*x⁻¹) x at h
  convert h using 1
  ring

theorem mediumTail_step {a s t : ℝ} (ha : 0 ≤ a) (hs : 1 < s) (hst : s ≤ t) :
    a*(cumulative a (s-1)-1)*Real.log (t/s) ≤ mediumTail a t-mediumTail a s := by
  let d := a*(cumulative a (s-1)-1)
  let f := fun x ↦ mediumTail a x-d*Real.log x
  have hspos := zero_lt_one.trans hs
  have htpos := hspos.trans_le hst
  have hm : MonotoneOn f (Ici s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact ((mediumTail_deriv a (hs.trans_le hx)).continuousAt.sub
        (continuousAt_const.mul (Real.continuousAt_log (hspos.trans_le hx).ne'))).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact ((mediumTail_deriv a (hs.trans hx)).differentiableAt.sub
        (differentiableAt_const d |>.mul (Real.differentiableAt_log (hspos.trans hx).ne'))).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxp := hspos.trans hx
      have hd := (mediumTail_deriv a (hs.trans hx)).sub ((Real.hasDerivAt_log hxp.ne').const_mul d)
      change HasDerivAt f (a*(cumulative a (x-1)-1)/x-d*x⁻¹) x at hd
      rw [hd.deriv]
      have hsx : s < x := hx
      have hh := cumulative_monotone ha (show s-1 ≤ x-1 by linarith)
      dsimp only [d]
      field_simp
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hh)]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hst) hst
  rw [Real.log_div htpos.ne' hspos.ne']
  dsimp [f,d] at h
  linarith

theorem mediumTail_step_delayed {a s t : ℝ} (ha : 0 ≤ a) (hs : 2 ≤ s) (hst : s ≤ t) :
    a*(mediumTail a (s-1)+a*Real.log (s-1))*Real.log (t/s) ≤
      mediumTail a t-mediumTail a s := by
  have h := mediumTail_step ha (by linarith : 1 < s) hst
  simpa only [mediumTail,sub_add_cancel] using h

end HardFloor
end AquilaSpline
