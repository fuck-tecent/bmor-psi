import Conjectures.Tfc.Tf039.AlphaZeroCriticalBallLayer
import Conjectures.Tfc.Tf039.AlphaZeroCriticalCorrelation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Whole far integral convergence for actual critical ground sequences

F040, original shape-proof (5.1) and the far term of (5.3). Actual unit L2
density moments and the paid correlation estimate yield pointwise moving
correlation convergence. On each finite ball the bare far kernel is at
most one, so genuine dominated convergence pays the annulus limit. The
already-proved common far-tail modulus removes the tail with its radius
chosen before alpha and every actual ground. The limiting ball's compact
correlation support pays its zero tail. Only the alleged density-ball L2
limit is a conditional antecedent, exactly as in the source contradiction.
No far-integral limit, compactness, rate or uniform seminorm is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def cappedFarIntegrand {N : ℕ} (alpha R : ℝ) (rho : Profile N) : Profile N :=
  (Metric.ball (0 : Space N) R).indicator
    (fun z => criticalFarKernel N alpha z * correlation rho z)

theorem criticalFarKernel_abs_le_one {N : ℕ} {alpha : ℝ}
    (haN : alpha ≤ (N : ℝ)) (z : Space N) :
    |criticalFarKernel N alpha z| ≤ 1 := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hp := Real.rpow_le_rpow_of_nonpos zero_lt_one hn (sub_nonpos.mpr haN)
    simpa only [criticalFarKernel, indicator_of_mem hz,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), Real.one_rpow] using hp
  · simp only [criticalFarKernel, indicator_of_notMem hz, abs_zero, zero_le_one]

theorem criticalFarKernel_tendsto {N : ℕ} {alpha : ℕ → ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun n => criticalFarKernel N (alpha n) z) atTop (𝓝 (criticalFarKernel N 0 z)) := by
  by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
  · have hn : 1 ≤ ‖z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
      (ha.sub_const (N : ℝ))
    simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using hpow
  · simp only [criticalFarKernel, indicator_of_notMem hz]
    exact tendsto_const_nhds

private theorem correlation_tendsto_of_unit_density_limit {N : ℕ}
    {rho : ℕ → Profile N} {g : Profile N}
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun n => massL2 (rho n - g)) atTop (𝓝 (0 : ℝ))) (z : Space N) :
    Tendsto (fun n => correlation (rho n) z) atTop (𝓝 (correlation g z)) := by
  have huniform := uniform_correlation_of_unit_density_limit (Eventually.of_forall hrho) hg hMg hlimit
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [huniform epsilon hepsilon] with n hn
  simpa only [Real.dist_eq] using hn z

/-- Actual finite-annulus DCT from the literal density error. Its generic
integrability premise is paid by the original-ground consumer below. -/
theorem critical_far_cap_tendsto_of_unit_density_limit {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {rho : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (haN : ∀ n, alpha n ≤ (N : ℝ))
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hfar : ∀ n, Integrable
      (fun z => criticalFarKernel N (alpha n) z * correlation (rho n) z) (lebesgue N))
    (hlimit : Tendsto (fun n => massL2 (rho n - ballTrial N)) atTop (𝓝 (0 : ℝ))) (R : ℝ) :
    Tendsto (fun n => ∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)) := by
  have hF : ∀ n, AEStronglyMeasurable (cappedFarIntegrand (alpha n) R (rho n)) (lebesgue N) :=
    fun n => (hfar n).aestronglyMeasurable.indicator measurableSet_ball
  have hbound : ∀ n, ∀ z : Space N,
      ‖cappedFarIntegrand (alpha n) R (rho n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    intro n z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := criticalFarKernel_abs_le_one (haN n) z
      have hC := correlation_abs_le (hrho n).1 z
      rw [(hrho n).2] at hC
      simp only [cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => cappedFarIntegrand (alpha n) R (rho n) z) atTop
      (𝓝 (cappedFarIntegrand 0 R (ballTrial N) z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := criticalFarKernel_tendsto ha z
      have hC := correlation_tendsto_of_unit_density_limit hrho (ballTrial_memLp N 2)
        (ballTrial_massL2 hN) hlimit z
      simpa only [cappedFarIntegrand, indicator_of_mem hz] using hK.mul hC
    · simp only [cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (TfcTf000.ballIndicator N R) hF
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R))
    (fun n => Eventually.of_forall (hbound n)) hpoint

theorem farCorrelationIntegral_eq_cap_add_tail {N : ℕ} {alpha R : ℝ} {rho : Profile N}
    (hi : Integrable (fun z => criticalFarKernel N alpha z * correlation rho z) (lebesgue N)) :
    farCorrelationIntegral alpha rho =
      (∫ z, cappedFarIntegrand alpha R rho z ∂lebesgue N) +
        (∫ z, criticalTailKernel N alpha R z * correlation rho z ∂lebesgue N) := by
  have hcap : Integrable (cappedFarIntegrand alpha R rho) (lebesgue N) :=
    hi.indicator measurableSet_ball
  have htail : Integrable (fun z => criticalTailKernel N alpha R z * correlation rho z) (lebesgue N) := by
    apply (hi.indicator (show MeasurableSet (Metric.ball (0 : Space N) R)ᶜ from
      measurableSet_ball.compl)).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
      · simp only [criticalTailKernel, indicator_of_mem hz]
      · simp only [criticalTailKernel, indicator_of_notMem hz, zero_mul]
  rw [← integral_add hcap htail]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change criticalFarKernel N alpha z * correlation rho z =
      cappedFarIntegrand alpha R rho z + criticalTailKernel N alpha R z * correlation rho z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hzc : z ∉ (Metric.ball (0 : Space N) R)ᶜ := not_not.mpr hz
      simp only [cappedFarIntegrand, indicator_of_mem hz, criticalTailKernel,
        indicator_of_notMem hzc, zero_mul, add_zero]
    · have hzc : z ∈ (Metric.ball (0 : Space N) R)ᶜ := hz
      simp only [cappedFarIntegrand, indicator_of_notMem hz, criticalTailKernel,
        indicator_of_mem hzc, zero_add]

theorem ballTrial_far_cap_eq_full {N : ℕ} {R : ℝ} (hR : 2 * unitRadius N ≤ R) :
    (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N) =
      farCorrelationIntegral 0 (ballTrial N) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change cappedFarIntegrand 0 R (ballTrial N) z = criticalFarKernel N 0 z * correlation (ballTrial N) z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simp only [cappedFarIntegrand, indicator_of_mem hz]
    · have hn : R ≤ ‖z‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hC := ballTrial_correlation_eq_zero_of_norm_ge (hR.trans hn)
      simp only [cappedFarIntegrand, indicator_of_notMem hz, hC, mul_zero]

/-- Every original critical sequence pays the domain, unit-density and
common-tail inputs. The only conditional limit is the alleged density-ball
L2 convergence used in the source's contradiction argument. -/
theorem original_ground_critical_far_tendsto_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => farCorrelationIntegral (alpha n)
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))))
      atTop (𝓝 (farCorrelationIntegral 0 (ballTrial N))) := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  let a := alphaZeroWindow N p
  have ha0 : 0 < a := alphaZeroWindow_pos hN hp
  have haN : a < (N : ℝ) := alphaZeroWindow_lt_N hN hp
  have hac : a < (N : ℝ) * (p - 1) := alphaZeroWindow_lt_critical hN hp
  have hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1 := by
    intro n
    exact ⟨(ground_normalized_density_data (hu n) (by rfl)).1,
      (ground_critical_density_moments (hu n) rfl).2⟩
  have hfar : ∀ n, Integrable
      (fun z => criticalFarKernel N (alpha n) z * correlation (rho n) z) (lebesgue N) := by
    intro n
    have hraw := (ground_critical_first_order_identity (hu n) rfl).2.1
    exact Eq.mp (by rfl) hraw
  have hwindow : ∀ᶠ n in atTop, alpha n ≤ a :=
    (ha.eventually (gt_mem_nhds ha0)).mono fun n hn => hn.le
  have hcost := criticalTailCost_tendsto hN hp ha0 haN hac
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hsmall : ∀ᶠ R : ℝ in atTop, criticalTailCost N p a R < epsilon / 2 :=
    hcost.eventually (gt_mem_nhds heps2)
  obtain ⟨R, hR, hRC⟩ :=
    ((eventually_ge_atTop (max (1 : ℝ) (2 * unitRadius N))).and hsmall).exists
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRball : 2 * unitRadius N ≤ R := (le_max_right _ _).trans hR
  have hcap := critical_far_cap_tendsto_of_unit_density_limit hN ha
    (fun n => (hu n).isAdmissible.alpha_lt_N.le) hrho hfar hlimit R
  have hcap_small : ∀ᶠ n in atTop,
      |(∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) -
        (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) heps2
  filter_upwards [hwindow, hcap_small] with n hn hcn
  have htail : |∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N| < epsilon / 2 := by
    have hraw := ground_critical_far_tail_bound (hu n) rfl ha0 haN hac hn hR1
    have hbound : |∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N| ≤
        criticalTailCost N p a R := by
      exact Eq.mp (by rfl) hraw
    exact hbound.trans_lt hRC
  change dist (farCorrelationIntegral (alpha n) (rho n)) (farCorrelationIntegral 0 (ballTrial N)) < epsilon
  rw [Real.dist_eq, farCorrelationIntegral_eq_cap_add_tail (R := R) (hfar n),
    ← ballTrial_far_cap_eq_full hRball]
  calc
    _ = |((∫ z, cappedFarIntegrand (alpha n) R (rho n) z ∂lebesgue N) -
        (∫ z, cappedFarIntegrand 0 R (ballTrial N) z ∂lebesgue N)) +
          (∫ z, criticalTailKernel N (alpha n) R z * correlation (rho n) z ∂lebesgue N)| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ < epsilon := by linarith

end TfcTf000.AlphaZero
