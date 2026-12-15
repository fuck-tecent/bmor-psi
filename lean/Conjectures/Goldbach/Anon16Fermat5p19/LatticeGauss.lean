import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Metric
open scoped Topology
namespace Fermat519.Gauss
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [CompleteSpace F]

theorem gauss_summable (L : Submodule ℤ E) [DiscreteTopology L]
    {a : ℝ} (ha : 0 < a) : Summable (fun z : L => Real.exp (-a * ‖(z:E)‖^2)) := by
  let n := Module.finrank ℤ L + 1
  have hn : Module.finrank ℤ L < 2*n := by unfold n; omega
  apply Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_pow_inv L (2*n) hn).mul_left ((n.factorial : ℝ) / a^n))
  filter_upwards [show ∀ᶠ z : L in cofinite, z ≠ 0 from
    (Set.finite_singleton (0:L)).compl_mem_cofinite] with z hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg, inv_pow,
    div_mul_eq_mul_div]
  have hpow := Real.pow_div_factorial_le_exp (a * ‖(z:E)‖^2) (by positivity) n
  rw [mul_pow, ← pow_mul] at hpow
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hpow

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem translate_bound {x z : E} {a R : ℝ} (ha : 0 < a) (hx : ‖x‖ ≤ R) :
    Real.exp (-a * ‖z+x‖^2) ≤ Real.exp (a * R^2) * Real.exp (-(a/2) * ‖z‖^2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : ‖z‖ ≤ ‖z + x‖ + R := by
    exact (le_trans (by rw [add_sub_cancel_right] : ‖z‖ ≤ ‖z+x-x‖)
      (norm_sub_le _ _)).trans (by gcongr)
  have hsq : ‖z‖ ^ 2 ≤ 2* ‖z+x‖^2 + 2*R^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    nlinarith [sq_nonneg (‖z+x‖-R)]
  nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]

theorem gauss_translate (L : Submodule ℤ E) [DiscreteTopology L]
    {a : ℝ} (ha : 0 < a) {f : E → F} (h : ∀ x, ‖f x‖ ≤ Real.exp (-a * ‖x‖^2))
    (x : E) : Summable (fun z : L => f ((z:E) + x)) :=
  Summable.of_norm_bounded ((gauss_summable L (half_pos ha)).mul_left (Real.exp (a*‖x‖^2)))
    (fun _ => (h _).trans (translate_bound ha le_rfl))

theorem gauss_periodic (L : Submodule ℤ E) [DiscreteTopology L]
    {a : ℝ} (ha : 0 < a) {f : E → F} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ Real.exp (-a * ‖x‖^2)) :
    Continuous (fun x => ∑' z : L, f ((z:E)+x)) := by
  rw [continuous_iff_continuousAt]
  intro y
  let R := ‖y‖+1
  have hm : Metric.closedBall 0 R ∈ 𝓝 y := Metric.closedBall_mem_nhds_of_mem
    (by simp [R])
  refine ContinuousOn.continuousAt (s := Metric.closedBall 0 R) ?_ hm
  refine continuousOn_tsum (fun z => (hf.comp (continuous_const.add continuous_id)).continuousOn)
    ((gauss_summable L (half_pos ha)).mul_left (Real.exp (a*R^2))) ?_
  intro z x hx
  exact (h _).trans (translate_bound ha (by simpa [Metric.mem_closedBall] using hx))

end Fermat519.Gauss
