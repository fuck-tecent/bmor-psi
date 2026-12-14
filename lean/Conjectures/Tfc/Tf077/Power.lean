import Conjectures.Tfc.Tf077.PowerBase

open TfcRoute251 Filter
open scoped Topology NNReal ENNReal

namespace Tf77

noncomputable section

private def weightCoeff (n : ℕ) (t : I) : ℝ :=
  (vI t)^4 * (2*Real.log (vI t))^n / (n.factorial : ℝ)

private theorem weightCoeff_bound (n : ℕ) (t : I) :
    ‖weightCoeff n t‖ ≤ (vI t)^2 := by
  let v := vI t
  have hv := vI_nonneg t
  have hv1 := vI_le_one t
  change 0 ≤ v at hv
  change v ≤ 1 at hv1
  by_cases hz : v = 0
  · unfold weightCoeff
    change ‖v^4 * (2*Real.log v)^n / (n.factorial : ℝ)‖ ≤ v^2
    simp [hz]
  have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
  have hl : Real.log v ≤ 0 := Real.log_nonpos hv hv1
  have hbound := Real.pow_div_factorial_le_exp (-(2*Real.log v))
    (show 0 ≤ -(2*Real.log v) by linarith) n
  change ‖v^4 * (2*Real.log v)^n / (n.factorial : ℝ)‖ ≤ v^2
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hv,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : 0 ≤ (n.factorial : ℝ)),
    abs_of_nonpos (by linarith : 2*Real.log v ≤ 0),
    mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hbound (pow_nonneg hv _)).trans_eq ?_
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hp]
  field_simp

private theorem continuous_weightCoeff (n : ℕ) : Continuous (weightCoeff n) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hv : vI t = 0
  · have hzero : weightCoeff n t = 0 := by simp [weightCoeff,hv]
    change Tendsto (weightCoeff n) (𝓝 t) (𝓝 (weightCoeff n t))
    rw [hzero]
    have hcont : Tendsto (fun s : I => (vI s)^2) (𝓝 t) (𝓝 ((vI t)^2)) :=
      (continuous_vI.pow (2 : ℕ)).continuousAt
    rw [hv, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hcont
    exact squeeze_zero_norm (weightCoeff_bound n) hcont
  · unfold weightCoeff
    have hlog : ContinuousAt (fun s : I => Real.log (vI s)) t :=
      (Real.continuousAt_log hv).comp continuous_vI.continuousAt
    exact (((continuous_vI.continuousAt.pow 4).mul
      ((continuousAt_const.mul hlog).pow n)).div_const _)

private def coeffField (n : ℕ) : Field := ⟨weightCoeff n, continuous_weightCoeff n⟩

private def weightSeries : FormalMultilinearSeries ℝ ℝ Field :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (coeffField n)

private theorem weightSeries_radius : 1 ≤ weightSeries.radius := by
  change ((1 : ℝ≥0) : ℝ≥0∞) ≤ weightSeries.radius
  refine weightSeries.le_radius_of_bound 1 fun n => ?_
  rw [NNReal.coe_one, one_pow, mul_one]
  unfold weightSeries
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
  have ht := mul_nonneg (vI_nonneg t) (sub_nonneg.mpr (vI_le_one t))
  exact (weightCoeff_bound n t).trans (by nlinarith [vI_le_one t])

private theorem weightSeries_eval (n : ℕ) (y : ℝ) (t : I) :
    weightSeries n (fun _ => y) t = y^n * weightCoeff n t := by
  change ((∏ _ : Fin n, y) • coeffField n) t = _
  simp [coeffField]

private theorem weightSeries_hasSum_scalar {y : ℝ} (hy : |y| < 1) (t : I) :
    HasSum (fun n : ℕ => y^n * weightCoeff n t) (pfield (4+y) t) := by
  have hq : 3 ≤ 4+y := by linarith [(abs_lt.mp hy).1]
  rw [pfield_apply hq]
  by_cases hv : vI t = 0
  · have he : 2*(4+y)-4 ≠ 0 := by linarith
    simp [weightCoeff,hv,Real.zero_rpow he]
  have hvp : 0 < vI t := lt_of_le_of_ne (vI_nonneg t) (Ne.symm hv)
  have hs := NormedSpace.expSeries_div_hasSum_exp (2*Real.log (vI t)*y)
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hs' := hs.mul_left ((vI t)^4)
  have he : (vI t)^4 * Real.exp (2*Real.log (vI t)*y) = (vI t)^(2*(4+y)-4) := by
    rw [show 2*(4+y)-4 = 4 + 2*y by ring, Real.rpow_add hvp,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_def_of_pos hvp]
    congr 2
    ring
  rw [he] at hs'
  have hfun : (fun n : ℕ => y^n * weightCoeff n t) =
      fun n : ℕ => (vI t)^4 * ((2 * Real.log (vI t) * y)^n / (n.factorial : ℝ)) := by
    funext n
    rw [weightCoeff, mul_pow]
    ring
  rwa [hfun]

theorem analyticAt_pfield : AnalyticAt ℝ pfield 4 := by
  refine ⟨weightSeries, 1, weightSeries_radius, zero_lt_one, ?_⟩
  intro y hy
  have hy' : |y| < 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] at hy
    exact (ENNReal.ofReal_lt_one).mp hy
  have hrad : y ∈ Metric.eball (0:ℝ) weightSeries.radius :=
    Metric.eball_subset_eball weightSeries_radius hy
  have hs := (weightSeries.summable hrad).hasSum
  have he : (∑' n : ℕ, weightSeries n (fun _ => y)) = pfield (4+y) := by
    ext t
    let L : Field →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
    have h := hs.mapL L
    have hscalar := weightSeries_hasSum_scalar hy' t
    have hfun : (fun n : ℕ => L (weightSeries n (fun _ => y))) =
        fun n : ℕ => y^n * weightCoeff n t := funext fun n => weightSeries_eval n y t
    have h' : HasSum (fun n : ℕ => y^n * weightCoeff n t) (L (∑' n, weightSeries n (fun _ => y))) :=
      hfun ▸ h
    exact h'.unique hscalar
  rwa [← he]

end

end Tf77
