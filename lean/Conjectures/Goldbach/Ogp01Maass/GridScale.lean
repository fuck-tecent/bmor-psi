import Conjectures.Goldbach.Ogp01Maass.Part9Convolution

noncomputable section
namespace MaassReduction.Harcos
open Filter
open scoped Topology

set_option maxRecDepth 8192 in
theorem grid_scale (L : ℕ) : ∀ᶠ U : ℝ in Filter.atTop, ∃ R : ℕ,
    L ≤ R ∧ (R:ℝ)^430 ≤ U ∧ U ≤ 2*(R:ℝ)^430 := by
  let x := fun U : ℝ => U ^ (((430:ℕ):ℝ)⁻¹)
  let R := fun U : ℝ => ⌊x U⌋₊
  have ht : Tendsto R atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by positivity))
  have hs : Tendsto (fun U => (R U:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hi : Tendsto (fun U => (1 + (R U:ℝ)⁻¹)^430) atTop (𝓝 1) := by
    simpa only [add_zero,one_pow,Pi.inv_apply] using (((tendsto_const_nhds (x := (1:ℝ))).add hs.inv_tendsto_atTop).pow 430)
  filter_upwards [ht.eventually_ge_atTop L,hs.eventually_gt_atTop 0,
    eventually_ge_atTop (0:ℝ),hi.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with U hL hr hu h2
  have he : x U ^ 430 = U := Real.rpow_inv_natCast_pow hu (by decide)
  refine ⟨R U,hL,(pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
    (show 0 ≤ x U from Real.rpow_nonneg hu _)) 430).trans_eq he,?_⟩
  calc
    U = x U ^ 430 := he.symm
    _ ≤ ((R U:ℝ) + 1)^430 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hu _) (Nat.lt_floor_add_one _).le _
    _ = (1 + (R U:ℝ)⁻¹)^430 * (R U:ℝ)^430 := by
      rw [← mul_pow,add_mul,one_mul,inv_mul_cancel₀ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right h2.le (by positivity)

theorem grid_price {R p r : ℕ} {M U : ℝ} (hr : 1 ≤ R) (hp : 0 < p) (hr' : 0 < r)
    (hm : 1 ≤ M) (hu : (R:ℝ)^430 ≤ U) :
    (R:ℝ)^394 ≤ price M (r*p) U U := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hR0 := zero_lt_one.trans_le hR
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hmul : (1:ℝ) ≤ r*p := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ r from hr')) (by exact_mod_cast (show 1 ≤ p from hp))
  have hmulLog := Real.log_nonneg hmul
  rw [Real.log_mul (by positivity) (by positivity)] at hmulLog
  have hlog := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hlog
  unfold price
  rw [← Real.log_le_log_iff (by positivity) (by positivity), ← two_mul]
  simp (disch := positivity) only [Real.log_mul,Real.log_rpow,Real.log_pow]
  push_cast at hlog ⊢
  linarith only [hlog,Real.log_nonneg hm,hmulLog,Real.log_nonneg hR,
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end MaassReduction.Harcos
end
