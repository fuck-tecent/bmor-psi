import Conjectures.Tfc.Tf026.N07NewtonKernelSpaces
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual physical Jacobi Cauchy uniqueness away from the origin

F041 / D1 and D5. This is a time-dependent linear IVP for the literal
physical Jacobi equation. Coefficient bounds are derived on compact
positive-radius intervals. It is not boundary-value uniqueness, a shooting
family, or an assumed kernel exclusion.
-/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TfcTf000.NewtonKernelIVP

open TfcTf000.NewtonKernelSpaces

def jacobiState (z : ℝ → ℝ) (r : ℝ) : ℝ × ℝ := (z r, deriv z r)

def jacobiField (n : ℝ) (a : ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, -(n - 1) / r * y.2 - a r * y.1)

/-- State Lipschitz regularity is uniform on the actual compact positive
radius interval and requires no derivative of the time coefficient. -/
theorem jacobiField_lipschitzWith_on_interval {n eps U : ℝ} {a : ℝ → ℝ}
    (hn : 1 ≤ n) (heps : 0 < eps) (ha : ContinuousOn a (Icc eps U)) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc eps U, LipschitzWith K (jacobiField n a r) := by
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let C : ℝ := |C0| + 1
  let B : ℝ := (n - 1) / eps
  have hC : 0 ≤ C := by dsimp only [C]; linarith [abs_nonneg C0]
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hn) heps.le
  let K : ℝ≥0 := ⟨1 + B + C, by linarith⟩
  refine ⟨K, ?_⟩
  intro r hr
  have hr0 : 0 < r := heps.trans_le hr.1
  have hcoef : ‖a r‖ ≤ C := (hC0 r hr).trans (by dsimp only [C]; linarith [le_abs_self C0])
  have hquot : (n - 1) / r ≤ B :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hn) heps hr.1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfst : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have hsnd : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hqnorm : ‖-(n - 1) / r‖ = (n - 1) / r := by
    rw [norm_div, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn),
      Real.norm_eq_abs, abs_of_pos hr0]
  have hsecond : ‖-(n - 1) / r * x.2 - a r * x.1 -
      (-(n - 1) / r * y.2 - a r * y.1)‖ ≤ (B + C) * ‖x - y‖ := by
    calc
      _ = ‖(-(n - 1) / r) * (x.2 - y.2) + (-a r) * (x.1 - y.1)‖ := by congr 1; ring
      _ ≤ ‖(-(n - 1) / r) * (x.2 - y.2)‖ + ‖(-a r) * (x.1 - y.1)‖ := norm_add_le _ _
      _ = ((n - 1) / r) * ‖x.2 - y.2‖ + ‖a r‖ * ‖x.1 - y.1‖ := by
        rw [norm_mul, norm_mul, hqnorm, norm_neg]
      _ ≤ B * ‖x - y‖ + C * ‖x - y‖ := add_le_add
        (mul_le_mul hquot hsnd (norm_nonneg _) hB)
        (mul_le_mul hcoef hfst (norm_nonneg _) hC)
      _ = _ := by ring
  change max ‖x.2 - y.2‖ ‖-(n - 1) / r * x.2 - a r * x.1 -
    (-(n - 1) / r * y.2 - a r * y.1)‖ ≤ (K : ℝ) * ‖x - y‖
  apply max_le
  · change ‖x.2 - y.2‖ ≤ (1 + B + C) * ‖x - y‖
    nlinarith [norm_nonneg (x - y)]
  · apply hsecond.trans
    change (B + C) * ‖x - y‖ ≤ (1 + B + C) * ‖x - y‖
    nlinarith [norm_nonneg (x - y)]

/-- The state derivative is obtained from the actual second-order equation. -/
theorem jacobiState_hasDerivAt {n : ℝ} {a z : ℝ → ℝ}
    (hz : ContDiff ℝ 2 z) (hODE : JacobiEquation n a z)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (jacobiState z) (jacobiField n a r (jacobiState z r)) r := by
  have he : deriv (deriv z) r = -(n - 1) / r * deriv z r - a r * z r := by
    have h := hODE r hr
    linear_combination h
  apply (((hz.differentiable (by norm_num) r).hasDerivAt).prodMk
    (hz.differentiable_deriv_two r).hasDerivAt).congr_deriv
  ext <;> simp only [jacobiState, jacobiField, he]

/-- A zero value and derivative at one positive radius force zero at every
positive radius. The original equation is the only ODE premise. -/
theorem jacobi_eq_zero_of_cauchy_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    {r0 : ℝ} (hr0 : 0 < r0) (hz0 : z r0 = 0) (hd0 : deriv z r0 = 0) :
    ∀ r ≥ 0, z r = 0 := by
  have hpos : ∀ r > 0, z r = 0 := by
    intro r hr
    let eps : ℝ := min r r0 / 2
    let U : ℝ := max r r0 + 1
    have hmin : 0 < min r r0 := lt_min hr hr0
    have heps : 0 < eps := half_pos hmin
    have hrmem : r ∈ Icc eps U := by
      dsimp only [eps, U]
      constructor <;> linarith [min_le_left r r0, le_max_left r r0]
    have hr0mem : r0 ∈ Ioo eps U := by
      dsimp only [eps, U]
      constructor <;> linarith [min_le_right r r0, le_max_right r r0]
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    obtain ⟨K, hK⟩ := jacobiField_lipschitzWith_on_interval hn heps ha.continuousOn
    have hd : ∀ t ∈ Ioo eps U,
        HasDerivAt (jacobiState z) (jacobiField (N : ℝ) a t (jacobiState z t)) t :=
      fun t ht => jacobiState_hasDerivAt hz hODE (heps.trans ht.1)
    have heq : EqOn (jacobiState z) (fun _ => (0 : ℝ × ℝ)) (Icc eps U) := by
      apply ODE_solution_unique_of_mem_Icc (s := fun _ => (univ : Set (ℝ × ℝ)))
        (fun t ht => (hK t ⟨ht.1.le, ht.2.le⟩).lipschitzOnWith) hr0mem
        (hz.continuous.prodMk (hz.continuous_deriv (by norm_num))).continuousOn hd
        (fun _ _ => mem_univ _) continuousOn_const _ (fun _ _ => mem_univ _) _
      · intro t ht
        simpa only [jacobiField, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero,
          Prod.mk_zero_zero] using
          (hasDerivAt_const t (0 : ℝ × ℝ))
      · simp only [jacobiState, hz0, hd0, Prod.mk_zero_zero]
    exact congrArg Prod.fst (heq hrmem)
  have hcenter : z 0 = 0 := by
    have hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hpos r hr).symm
    exact tendsto_nhds_unique (hz.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) hlim
  intro r hr
  rcases eq_or_lt_of_le hr with (hr | hr)
  · simpa only [← hr] using hcenter
  · exact hpos r hr

/-- Every interior zero of a nonzero regular Jacobi variation is transverse. -/
theorem jacobi_deriv_ne_zero_at_zero {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (ha : Continuous a) (hz : ContDiff ℝ 2 z)
    (hODE : JacobiEquation (N : ℝ) a z)
    (hnonzero : ∃ s ≥ 0, z s ≠ 0) {r : ℝ} (hr : 0 < r) (hzr : z r = 0) :
    deriv z r ≠ 0 := by
  intro hd
  obtain ⟨s, hs, hzs⟩ := hnonzero
  exact hzs (jacobi_eq_zero_of_cauchy_zero hN ha hz hODE hr hzr hd s hs)

end TfcTf000.NewtonKernelIVP
