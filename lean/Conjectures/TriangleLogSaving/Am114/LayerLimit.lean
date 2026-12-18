import Conjectures.TriangleLogSaving.Am114.Layer
namespace MEdge
open MeasureTheory Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

theorem layers_limit {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (fun x => layers x u/(x*log x)) atTop (𝓝 (2*u)) := by
  have hu0 := hu.1
  have ht := ((mass_scaled (show 0 < 1/u by positivity)).const_mul
    (3*u^2)).sub (mass_scaled hu0)
  rw [show 3*u^2*(1/u)-u = 2*u by field_simp;ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (1/u)] with x hx hx'
  have ht' : x*(1/u) ≤ x^2 := by rw [sq]; gcongr
  rw [layers_eq hx hu, show x/u=x*(1/u) by ring, min_eq_right ht']
  ring

theorem layers_bound {x u : ℝ} (hx : 1 < x) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    ‖layers x u/(x*log x)‖ ≤ 56 := by
  have hu0 := hu.1
  have hu1 := hu.2
  have hx0 : 0 < x := by linarith
  have hx1 := Real.log_pos hx
  let r := min (x^2) (x/u)
  have hr : 1 ≤ r := le_min (one_le_pow₀ hx.le)
    ((le_div_iff₀ hu0).mpr (by linarith))
  have hl : log r ≤ 2*log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log
      (show 0 < r by linarith) (min_le_left (x^2) (x/u))
  have hm : 3*u^2*mass r ≤ 48*x*log x := by
    have h0 : 0 ≤ log r := Real.log_nonneg hr
    calc
      _ ≤ 3*u^2*(8*r*log r) := mul_le_mul_of_nonneg_left (mass_crude hr) (by positivity)
      _ ≤ 3*u^2*(8*(x/u)*(2*log x)) := by
        have hm : r ≤ x/u := min_le_right _ _
        have hr' : 0 ≤ r := by linarith
        gcongr
      _ = 48*x*log x*u := by field_simp;ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu1
  have hm' : mass (x*u) ≤ 8*x*log x :=
    (mass_mono (mul_le_of_le_one_right hx0.le hu1)).trans (mass_crude hx.le)
  rw [Real.norm_eq_abs,layers_eq hx.le hu,abs_div,abs_of_pos (by positivity : 0 < x*log x)]
  apply (div_le_iff₀ (by positivity : 0 < x*log x)).mpr
  change |3*u^2*mass r-mass (x*u)| ≤ _
  have hz : 0 ≤ 3*u^2*mass r := mul_nonneg (by positivity) (mass_nonneg r)
  rw [abs_le]
  constructor <;> nlinarith [mass_nonneg (x*u),mul_nonneg hx0.le hx1.le]

theorem heavy_limit : Tendsto (fun x => heavy x/log x) atTop (𝓝 1) := by
  have ht : (∫ u in Set.Ioc (0:ℝ) 1, 2*u) = 1 := by
    rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul]
    norm_num [integral_id]
  have hi (x : ℝ) : IntegrableOn (fun u => layers x u/(x*log x)) (Set.Ioc 0 1) :=
    (layers_int x).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Set.Ioc (0:ℝ) 1)) (l:=atTop)
    (F:=fun x u => layers x u/(x*log x)) (f:=fun u => 2*u) (fun _ => 56)
    (Eventually.of_forall fun x => (hi x).aestronglyMeasurable)
    (by
      filter_upwards [eventually_gt_atTop 1] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact layers_bound hx hu)
    (continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact layers_limit hu)
  rw [ht] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact layers_integral hx

end
end MEdge
