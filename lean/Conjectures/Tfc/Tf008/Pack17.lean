import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Conjectures.Tfc.Tf000.ShellAverages
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Integral
import Conjectures.Tfc.Tf008.Pack06
import Conjectures.Tfc.Tf008.Pack12
import Conjectures.Tfc.Tf008.Pack16

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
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
end S01

section S02
/-!
# The original Newton potential has zero derivative at the center

F027 / G1.2. The actual original density bound and weak radial antitonicity
pay a uniform bound at every positive radius. The exact Newton split gives
a quadratic center remainder, hence a genuine zero Frechet derivative.
No value or continuity of the raw radial witness at zero, presumed center
derivative, or center second derivative is an input. The source second
derivative and Hessian extension remain separate consumers of a continuous
canonical density. All original strict admissible p/q regimes are retained.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCenter

open TfcTf000.NewtonRadial TfcTf000.NewtonOriginal TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonTail TfcTf000.ShellAverages

/-- The original essential bound controls the raw radial density at every
positive radius. Its unconstrained value at zero is never used. -/
theorem solution_radial_density_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r > 0, 0 ≤ |w.radial r| ^ params.p ∧
      |w.radial r| ^ params.p ≤ K := by
  obtain ⟨K, hK, hb⟩ := hu.density_ae_bound hp
  refine ⟨K, hK, ?_⟩
  intro r hr
  refine ⟨Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
  have hP : ∀ᵐ x ∂lebesgue params.N,
      ‖absPow params.p u x‖ ≤ K ∧ u x = w.radial ‖x‖ := hb.and w.ae_eq
  obtain ⟨x, hxstrip, hxP⟩ := exists_mem_innerStrip_of_ae hp.1 hr (half_pos hr)
    (by linarith : r / 2 < r) hP
  have hxlow : r - r / 2 < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxpos : 0 < ‖x‖ := by linarith
  have hle : |w.radial r| ^ params.p ≤ |w.radial ‖x‖| ^ params.p := by
    rw [abs_of_nonneg (w.nonnegative r hr), abs_of_nonneg (w.nonnegative ‖x‖ hxpos)]
    exact Real.rpow_le_rpow (w.nonnegative r hr)
      (w.antitone hxpos hr hxhigh.le) hp.p_pos.le
  have hbound : |w.radial ‖x‖| ^ params.p ≤ K := by
    simpa only [absPow, hxP.2, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w.radial ‖x‖)) params.p)] using hxP.1
  exact hle.trans hbound

/-- The exact Newton split yields a quadratic center remainder from an actual
bounded nonnegative density, without assuming any center Taylor formula. -/
theorem radialPotential_center_bounds {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ s > 0, 0 ≤ rho s ∧ rho s ≤ K)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r ∧
      (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r ≤
        K * r ^ 2 / (2 * ((N : ℝ) - 2)) := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hd : 0 < (N : ℝ) - 2 := sub_pos.mpr hNr
  have hmassnn : 0 ≤ radialMass N rho r := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (hb s hs.1).1)
  have htermnn : 0 ≤ r ^ (2 - (N : ℝ)) * radialMass N rho r :=
    mul_nonneg (Real.rpow_nonneg hr.le _) hmassnn
  have htermle : r ^ (2 - (N : ℝ)) * radialMass N rho r ≤
      ∫ s in (0 : ℝ)..r, s * rho s := by
    simp only [radialMass, intervalIntegral.integral_of_le hr.le]
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hmass.mono_set Ioc_subset_Ioi_self).const_mul _)
      (htail.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro s hs
    have hp : r ^ (2 - (N : ℝ)) ≤ s ^ (2 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (sub_nonpos.mpr hNr.le)
    have he : (2 - (N : ℝ)) + ((N : ℝ) - 1) = 1 := by ring
    have hpow : s ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) = s := by
      rw [← Real.rpow_add hs.1, he, Real.rpow_one]
    calc
      _ ≤ s ^ (2 - (N : ℝ)) * (s ^ ((N : ℝ) - 1) * rho s) :=
        mul_le_mul_of_nonneg_right hp
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (hb s hs.1).1)
      _ = _ := by rw [← mul_assoc, hpow]
  have hKi : IntegrableOn (fun s : ℝ => s * K) (Ioc (0 : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1
      ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
  have hlocalle : (∫ s in (0 : ℝ)..r, s * rho s) ≤ K * r ^ 2 / 2 := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..r, s * K := by
        rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (htail.mono_set Ioc_subset_Ioi_self) hKi measurableSet_Ioc
        intro s hs
        exact mul_le_mul_of_nonneg_left (hb s hs.1).2 hs.1.le
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
  have hsplit : (∫ s in Ioi (0 : ℝ), s * rho s) - radialTail rho r =
      ∫ s in (0 : ℝ)..r, s * rho s := by
    simpa only [radialTail] using intervalIntegral.integral_Ioi_sub_Ioi htail hr.le
  have heq : (∫ s in Ioi (0 : ℝ), s * rho s) / ((N : ℝ) - 2) - radialPotential N rho r =
      ((∫ s in (0 : ℝ)..r, s * rho s) - r ^ (2 - (N : ℝ)) * radialMass N rho r) /
        ((N : ℝ) - 2) := by
    calc
      _ = (((∫ s in Ioi (0 : ℝ), s * rho s) - radialTail rho r) -
          r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
        rw [radialPotential]
        ring
      _ = _ := by rw [hsplit]
  rw [heq]
  refine ⟨div_nonneg (sub_nonneg.mpr htermle) hd.le, ?_⟩
  calc
    _ ≤ (K * r ^ 2 / 2) / ((N : ℝ) - 2) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    _ = _ := by rw [div_div]

/-- Original inputs pay the quadratic remainder for the literal Gamma potential
on the whole original space, including the center. -/
theorem solution_potential_center_quadratic {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N,
      ‖potential params u x - potential params u 0‖ ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := solution_radial_density_bounded hu hp w
  let C : ℝ := K / (2 * ((params.N : ℝ) - 2))
  have hNr : (2 : ℝ) < params.N := by exact_mod_cast (by omega : 2 < params.N)
  have hC : 0 ≤ C := div_nonneg hK (mul_nonneg (by norm_num) (sub_pos.mpr hNr).le)
  refine ⟨C, hC, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hbound := radialPotential_center_bounds hN
      (solution_radialMass_integrable hu hp hN w)
      (solution_radialTail_integrable hu hp hN w) hK hb hr
    rw [solution_potential_eq_newton hu hp hN ha w hx,
      solution_potential_origin_eq_newton hu hp hN ha w,
      norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg hbound.1]
    calc
      _ ≤ K * ‖x‖ ^ 2 / (2 * ((params.N : ℝ) - 2)) := hbound.2
      _ = _ := by dsimp only [C]; ring

/-- G1.2: the actual original potential has a genuine zero Frechet derivative
at zero. No origin value or smoothness of the raw radial witness is presumed. -/
theorem solution_potential_hasFDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    HasFDerivAt (potential params u) (0 : Space params.N →L[ℝ] ℝ) 0 := by
  obtain ⟨C, _, hb⟩ := solution_potential_center_quadratic hu hp hN ha w
  have hO : (fun x : Space params.N => potential params u x - potential params u 0)
      =O[𝓝 (0 : Space params.N)] (fun x => ‖x - 0‖ ^ (2 : ℕ)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C, Eventually.of_forall (fun x => ?_)⟩
    simpa only [sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg x) 2)] using hb x
  have hd := hO.hasFDerivAt (𝕜 := ℝ) (by norm_num : 1 < (2 : ℕ))
  simpa only [sub_add_cancel] using hd.add_const (potential params u 0)

/-- The radial derivative at the center is zero along every direction, derived
from the actual Frechet derivative of the unchanged original potential. -/
theorem solution_potential_hasDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (d : Space params.N) :
    HasDerivAt (fun t : ℝ => potential params u (t • d)) 0 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    have hd : HasDerivAt (fun t : ℝ => t • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const d
    simpa only [one_smul] using hd
  have hd := (solution_potential_hasFDerivAt_zero hu hp hN ha w).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp only [zero_smul])
  simpa only [Function.comp_def, ContinuousLinearMap.zero_apply] using hd

/-- The literal derivative, rather than a defined slope, vanishes at the center. -/
theorem solution_potential_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (d : Space params.N) :
    deriv (fun t : ℝ => potential params u (t • d)) 0 = 0 :=
  (solution_potential_hasDerivAt_zero hu hp hN ha w d).deriv

/-- The original own-P ground class consumes the center derivative with no
additional analytic premise. -/
theorem ground_potential_hasFDerivAt_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    HasFDerivAt (potential params u) (0 : Space params.N →L[ℝ] ℝ) 0 :=
  solution_potential_hasFDerivAt_zero hu.isSolution hu.isAdmissible hN ha w

end TfcTf000.NewtonCenter
end S02

section S03
/-!
# Genuine Poisson convolution trace and finite bounded rows

F044 / TF006, CS Section 2.4 and Cabre--Sire Proposition 3.7.
The canonical Haar dilation puts every row on a fixed unit-height kernel.
Bounded continuous original density then gives a true DCT approximate
identity, including every support-boundary point. Value at height zero
is not silently identified with the boundary limit.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def poissonExtension {N : ℕ} (s : ℝ) (f : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, poissonKernel N s z y * f (x - z) ∂lebesgue N

theorem poissonExtension_eq_source_row (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) (y : ℝ) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s (x - z) y * f z ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  unfold poissonExtension
  have h := integral_sub_left_eq_self
    (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) x
  simpa only [sub_sub_cancel] using h.symm

/-- An actual invertible Haar substitution, with its full Jacobian. -/
theorem poissonExtension_scaled (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s z 1 * f (x - y • z) ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let G : Space N → ℝ := fun z => poissonKernel N s z 1 * f (x - y • z)
  have he : (fun z : Space N => poissonKernel N s z y * f (x - z)) =
      fun z => y ^ (-(N : ℝ)) * G (y⁻¹ • z) := by
    funext z
    dsimp [G]
    rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul, poissonKernel_inv_smul N s z hy]
    ring
  unfold poissonExtension
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (lebesgue N) G hy.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero N hy.ne'), one_mul]

theorem poissonExtension_row_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N s z y * f (x - z)) (lebesgue N) := by
  have hk := poissonKernel_integrable N hs hy
  have hm : AEStronglyMeasurable
      (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) :=
    (poissonKernel_continuous N s hy).aestronglyMeasurable.mul
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hk.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
    (mul_comm _ _)

theorem poissonExtension_bound (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) : ‖poissonExtension s f x y‖ ≤ C := by
  have hi := poissonExtension_row_integrable N hs hf hC x hy
  have hk := poissonKernel_integrable N hs hy
  calc
    _ ≤ ∫ z, ‖poissonKernel N s z y * f (x - z)‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * poissonKernel N s z y ∂lebesgue N := by
      apply integral_mono_ae hi.norm (hk.const_mul C)
      apply Eventually.of_forall
      intro z
      change ‖poissonKernel N s z y * f (x - z)‖ ≤ C * poissonKernel N s z y
      rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
      exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
        (mul_comm _ _)
    _ = C := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

/-- No L1 assumption on f: its actual continuous bounded class suffices. -/
theorem poissonExtension_tendsto_trace (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) :
    Tendsto (fun y : ℝ => poissonExtension s f x y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hmeas : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun z : Space N => poissonKernel N s z 1 * f (x - y • z))
        (lebesgue N) := by
    apply Eventually.of_forall
    intro y
    have hshift : Continuous (fun z : Space N => x - y • z) := by fun_prop
    have hfshift : Continuous (fun z : Space N => f (x - y • z)) := hf.comp hshift
    have hk : Continuous (fun z : Space N => poissonKernel N s z 1) :=
      poissonKernel_continuous N s zero_lt_one
    have hprod : Continuous (fun z : Space N => poissonKernel N s z 1 * f (x - y • z)) :=
      hk.mul hfshift
    exact hprod.aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖poissonKernel N s z 1 * f (x - y • z)‖ ≤ C * poissonKernel N s z 1 := by
    apply Eventually.of_forall
    intro y
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z zero_lt_one).le]
    exact (mul_le_mul_of_nonneg_left (hC (x - y • z))
      (poissonKernel_pos N hs z zero_lt_one).le).trans_eq (mul_comm _ _)
  have hpoint : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f x)) := by
    apply Eventually.of_forall
    intro z
    have hshift : Continuous (fun y : ℝ => x - y • z) := by fun_prop
    have hfshift : Continuous (fun y : ℝ => f (x - y • z)) := hf.comp hshift
    have hc : Continuous (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z)) :=
      hfshift.const_mul (poissonKernel N s z 1)
    have ht : Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f (x - (0 : ℝ) • z))) :=
      hc.continuousAt.tendsto
    simpa only [zero_smul, sub_zero] using ht
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N => C * poissonKernel N s z 1) hmeas hbound
    ((poissonKernel_integrable_one N hs).const_mul C) hpoint
  rw [integral_mul_const, poissonKernel_integral_one N hs, one_mul] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poissonExtension_scaled N s f x (mem_Ioi.mp hy)).symm

theorem ground_poissonExtension_tendsto_density {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) {s : ℝ} (hs : 0 < s) (x : Space params.N) :
    Tendsto (fun y : ℝ => poissonExtension s (plasmaDensity (params := params) w) x y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp2
  exact poissonExtension_tendsto_trace params.N hs (plasmaDensity_continuous w hu hp2) hC x

end TfcTf000.P2Fractional
end S03
