import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf000.RadialBoundary
import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf001.GroundBoundary
import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf010.NewtonCenterUniqueness
import Conjectures.Tfc.Tf010.NewtonComparisonLastCritical
import Conjectures.Tfc.Tf010.NewtonSubcriticalUniqueness
import Conjectures.Tfc.Tf010.Pgt2NearNewtonEquationPassage
import Conjectures.Tfc.Tf010.Pgt2NearNewtonOriginalCompactness
import Conjectures.Tfc.Tf010.Pgt2NearNewtonOriginalExtraction
import Conjectures.Tfc.Tf010.Pgt2NearNewtonSharpMoments
import Conjectures.Tfc.Tf010.Pgt2NearNewtonUniformDensityCap
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonRadiusWindow

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

/-! Coarser qualitative constants implement the original support-radius window.
The original ground class and the supplied weak radial representative are unchanged. -/

private theorem square_cap_of_density_cap {p rho x : ℝ}
    (hp : 2 < p) (hrho : 0 ≤ rho) (hcap : ‖|x| ^ p‖ ≤ rho) :
    |x| ^ 2 ≤ rho + 1 := by
  by_cases hx : |x| ≤ 1
  · have hs : |x| ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    linarith
  · have hbase : 1 ≤ |x| := (lt_of_not_ge hx).le
    have hpow : |x| ^ (2 : ℝ) ≤ |x| ^ p :=
      Real.rpow_le_rpow_of_exponent_le hbase hp.le
    have hdensity : |x| ^ p ≤ rho :=
      (le_abs_self (|x| ^ p)).trans (by simpa only [Real.norm_eq_abs] using hcap)
    calc
      |x| ^ 2 = |x| ^ (2 : ℝ) := (Real.rpow_two |x|).symm
      _ ≤ |x| ^ p := hpow
      _ ≤ rho := hdensity
      _ ≤ rho + 1 := by linarith

private theorem squared_mass_integrable {N : ℕ} {u : Profile N}
    (hL2 : MemLp u 2 (lebesgue N)) :
    Integrable (fun x : Space N => |u x| ^ 2) (lebesgue N) := by
  have hint : Integrable (fun x : Space N => ‖u x‖ ^ (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.toReal_ofNat] using
      hL2.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa only [Real.rpow_two, Real.norm_eq_abs] using hint

private theorem finite_ball_volume_coefficient (N : ℕ) (hN : 0 < N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 0 < R →
      lebesgue N (Metric.ball (0 : Space N) R) ≠ ∞ ∧
      (lebesgue N (Metric.ball (0 : Space N) R)).toReal = R ^ N * c := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let c : ℝ := (ENNReal.ofReal
    (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1))).toReal
  refine ⟨c, ENNReal.toReal_nonneg, ?_⟩
  intro R hR
  have hvolume : lebesgue N (Metric.ball (0 : Space N) R) =
      ENNReal.ofReal R ^ N *
        ENNReal.ofReal (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) := by
    simpa only [lebesgue, Fintype.card_fin] using
      EuclideanSpace.volume_ball (Fin N) (0 : Space N) R
  constructor
  · rw [hvolume]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  · rw [hvolume, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le]

private theorem mass_bound_of_cap_and_exterior_zero {N : ℕ} {u : Profile N}
    {R K : ℝ} (hL2 : MemLp u 2 (lebesgue N))
    (hfinite : lebesgue N (Metric.ball (0 : Space N) R) ≠ ∞)
    (hcap : ∀ᵐ x ∂lebesgue N, |u x| ^ 2 ≤ K)
    (hzero : ∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → u x = 0) :
    massL2 u ≤ K * (lebesgue N (Metric.ball (0 : Space N) R)).toReal := by
  let s : Set (Space N) := Metric.ball 0 R
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hg : Integrable (s.indicator (fun _ : Space N => K)) (lebesgue N) :=
    (integrable_indicator_iff hs).2 (integrableOn_const hfinite)
  have hle : (fun x : Space N => |u x| ^ 2) ≤ᵐ[lebesgue N]
      s.indicator (fun _ : Space N => K) := by
    filter_upwards [hcap, hzero] with x hxcap hxzero
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using hxcap
    · have hout : R ≤ ‖x‖ := by
        change x ∉ Metric.ball (0 : Space N) R at hx
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx
      have hz : u x = 0 := hxzero hout
      simp only [Set.indicator_of_notMem hx, hz, abs_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]
  calc
    massL2 u ≤ ∫ x, s.indicator (fun _ : Space N => K) x ∂lebesgue N :=
      integral_mono_ae (squared_mass_integrable hL2) hg hle
    _ = (lebesgue N s).toReal * K := by
      simpa only [smul_eq_mul, measureReal_def] using
        (integral_indicator_const (μ := lebesgue N) K hs)
    _ = K * (lebesgue N (Metric.ball (0 : Space N) R)).toReal := mul_comm _ _

private theorem coarse_radius_lower {N : ℕ} {K c L R : ℝ}
    (hN : 0 < N) (hK : 0 ≤ K) (hc : 0 ≤ c) (hL : 0 < L) (hR : 0 < R)
    (hmass : L ≤ K * c * R ^ N) :
    min 1 (L / (2 * (K * c + 1))) ≤ R := by
  let D : ℝ := K * c + 1
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [mul_nonneg hK hc]
  by_contra h
  have hsmall : R < min 1 (L / (2 * D)) := lt_of_not_ge h
  have hRone : R < 1 := hsmall.trans_le (min_le_left _ _)
  have hquot : R < L / (2 * D) := hsmall.trans_le (min_le_right _ _)
  have htwice : R * (2 * D) < L :=
    (lt_div_iff₀ (by positivity : 0 < 2 * D)).mp hquot
  have hpow : R ^ N ≤ R := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN) with ⟨n, hn⟩
    rw [hn, pow_succ]
    calc
      R ^ n * R ≤ 1 * R :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hR.le hRone.le) hR.le
      _ = R := one_mul R
  have hcoef : K * c ≤ D := by dsimp [D]; linarith
  have hupper : K * c * R ^ N ≤ D * R :=
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hc)).trans
      (mul_le_mul_of_nonneg_right hcoef hR.le)
  have hstrict : D * R < L := by nlinarith [mul_pos hD hR]
  exact (not_lt_of_ge (hmass.trans hupper)) hstrict

theorem original_ground_support_radius_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon Rminus Rplus : ℝ,
      0 < epsilon ∧ 0 < Rminus ∧ 0 < Rplus ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          ∀ w : WeakRadialWitness u,
            Rminus ≤ w.supportRadius ∧ w.supportRadius ≤ Rplus := by
  obtain ⟨epsilonUpper, Rplus, hUpper, hRplus, HUpper⟩ :=
    TfcTf000.Pgt2NearNewtonOriginalExtraction.original_ground_uniform_support_window hN hp hq
  obtain ⟨epsilonCap, CV, rho, hCapWindow, hCV, hrho, HCap⟩ :=
    TfcTf000.Pgt2NearNewtonUniformDensityCap.original_ground_uniform_density_cap_window hN hp hq
  obtain ⟨epsilonMass, lower, upper, hMassWindow, hlower, hupper, HMass⟩ :=
    TfcTf000.Pgt2NearNewtonSharpMoments.ground_moment_bounds_window hN hp hq
  have hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 3) hN
  obtain ⟨c, hc, HVolume⟩ := finite_ball_volume_coefficient N hNpos
  have hK : 0 ≤ rho + 1 := by linarith
  have hD : 0 < (rho + 1) * c + 1 := by nlinarith [mul_nonneg hK hc]
  refine ⟨min epsilonUpper (min epsilonCap epsilonMass),
    min 1 (lower / (2 * ((rho + 1) * c + 1))), Rplus,
    lt_min hUpper (lt_min hCapWindow hMassWindow),
    lt_min (by norm_num) (div_pos hlower (mul_pos (by norm_num) hD)), hRplus, ?_⟩
  intro alpha halpha
  have halphaUpper : |alpha - 2| < epsilonUpper :=
    halpha.trans_le (min_le_left _ _)
  have halphaCap : |alpha - 2| < epsilonCap :=
    halpha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have halphaMass : |alpha - 2| < epsilonMass :=
    halpha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(HMass alpha halphaMass).1, ?_⟩
  intro u hu w
  have hL2 : MemLp u 2 (lebesgue N) := hu.2.1.1.1
  have hRadius : 0 < w.supportRadius :=
    w.supportRadius_pos (params := nearParameters N p q alpha) hu.1 hu.2.1 hp
  have hzero : ∀ᵐ x ∂lebesgue N, w.supportRadius ≤ ‖x‖ → u x = 0 :=
    w.ae_zero_outside_ball (params := nearParameters N p q alpha) hu.1 hu.2.1 hp
  have hdensity : ∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ rho :=
    ((HCap alpha halphaCap).2 u hu).2
  have hsquare : ∀ᵐ x ∂lebesgue N, |u x| ^ 2 ≤ rho + 1 := by
    filter_upwards [hdensity] with x hx
    exact square_cap_of_density_cap hp hrho (by simpa only [absPow] using hx)
  obtain ⟨hfinite, hvolume⟩ := HVolume w.supportRadius hRadius
  have hmassUpper : massL2 u ≤ (rho + 1) * c * w.supportRadius ^ N := by
    calc
      massL2 u ≤ (rho + 1) *
          (lebesgue N (Metric.ball (0 : Space N) w.supportRadius)).toReal :=
        mass_bound_of_cap_and_exterior_zero hL2 hfinite hsquare hzero
      _ = (rho + 1) * c * w.supportRadius ^ N := by rw [hvolume]; ring
  have hmassLower : lower ≤ massL2 u := ((HMass alpha halphaMass).2 u hu).1
  exact ⟨coarse_radius_lower hNpos hK hc hlower hRadius (hmassLower.trans hmassUpper),
    (HUpper alpha halphaUpper u hu w).1⟩

end TfcTf000.Pgt2NearNewtonRadiusWindow
end
end


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonOriginalPotential

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

theorem original_ground_newton_compactness_with_uniform_potentials {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ v : Profile N, ∃ wv : WeakRadialWitness v,
          NonnegativeAE v ∧ AEStronglyMeasurable v (lebesgue N) ∧
          NonzeroAE v ∧ AdmissibleFunction (nearParameters N p q 2) v ∧
          IsSolution (nearParameters N p q 2) v ∧
          IsGroundState (nearParameters N p q 2) v ∧
          (∀ᵐ x ∂lebesgue N,
            Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
          MemLp v 2 (lebesgue N) ∧
          MemLp v (ENNReal.ofReal q) (lebesgue N) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v)
            (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
          (∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R ∧
            (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
              u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0)) ∧
          (∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
            ‖absPow p (u (sigma n)) x‖ ≤ M ∧
              (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
            v x = 0 ∧ absPow p v x = 0) ∧
          Integrable (absPow p v) (lebesgue N) ∧
          Tendsto (fun n => ∫ x,
            ‖absPow p (u (sigma n)) x - absPow p v x‖ ∂lebesgue N)
            atTop (𝓝 (0 : ℝ)) ∧
          (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
              potential (nearParameters N p q 2) v x| < eta) := by
  rcases
      TfcTf000.Pgt2NearNewtonOriginalCompactness.original_ground_newton_compactness
        (N := N) (p := p) (q := q) (alpha := alpha) (u := u)
        hN hp hq halpha hu w with
    ⟨R, M, hR, hM, sigma, hsigma, v, wv, hnonnegative, hmeasurable,
      hnonzero, hadmissible, hsolution, hground, hpoint, hmem2, hmemq,
      hstrong2, hstrongq, hsupport, hcompact, hvoutside⟩
  rcases
      TfcTf000.Pgt2NearNewtonEquationPassage.original_ground_equation_limit_of_compact_density_envelope
        (N := N) (p := p) (q := q) (alpha := alpha) (u := u)
        (sigma := sigma) (v := v) (R := R) (M := M)
        hN hp hq hsigma halpha hu hpoint (le_of_lt hR) hM hcompact with
    ⟨_, hintegrable, hdensityL1, hpotential, _⟩
  exact ⟨R, M, hR, hM, sigma, hsigma, v, wv, hnonnegative, hmeasurable,
    hnonzero, hadmissible, hsolution, hground, hpoint, hmem2, hmemq,
    hstrong2, hstrongq, hsupport, hcompact, hvoutside,
    hintegrable, hdensityL1, hpotential⟩

end TfcTf000.Pgt2NearNewtonOriginalPotential
end
end


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonMovingBoundary

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

private theorem eventually_near_two {alpha : ℕ → ℝ}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ n in atTop, |alpha n - 2| < epsilon := by
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 halpha epsilon hepsilon)

private theorem support_radius_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n))
    {sigma : ℕ → ℕ} (hsigma : StrictMono sigma) {R : ℝ}
    (hbound : ∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R) :
    ∃ tau : ℕ → ℕ, StrictMono tau ∧
      ∃ Rstar : ℝ, 0 < Rstar ∧ Rstar ≤ R ∧
        Tendsto (fun n => (w (sigma (tau n))).supportRadius) atTop (𝓝 Rstar) := by
  obtain ⟨epsilon, Rminus, Rplus, hepsilon, hRminus, hRplus, hwindow⟩ :=
    Pgt2NearNewtonRadiusWindow.original_ground_support_radius_window hN hp hq
  have hnear : ∀ᶠ n in atTop, |alpha (sigma n) - 2| < epsilon :=
    eventually_near_two (halpha.comp hsigma.tendsto_atTop) hepsilon
  have hinterval : ∀ᶠ n in atTop, (w (sigma n)).supportRadius ∈ Icc Rminus Rplus := by
    filter_upwards [hnear] with n hn
    exact (hwindow (alpha (sigma n)) hn).2 (u (sigma n)) (hu (sigma n)) (w (sigma n))
  obtain ⟨Rstar, hRstar, tau, htau, hlimit⟩ :=
    (isCompact_Icc : IsCompact (Icc Rminus Rplus)).tendsto_subseq' hinterval.frequently
  have hlimit' : Tendsto (fun n => (w (sigma (tau n))).supportRadius)
      atTop (𝓝 Rstar) := by
    simpa only [Function.comp_def] using hlimit
  have hupper : Rstar ≤ R :=
    le_of_tendsto hlimit' (htau.tendsto_atTop.eventually hbound)
  exact ⟨tau, htau, Rstar, hRminus.trans_le hRstar.1, hupper, hlimit'⟩

private theorem newton_potential_continuous {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {v : Profile N} (hv : IsGroundState (nearParameters N p q 2) v)
    (hL1 : Integrable (absPow p v) (lebesgue N)) :
    Continuous (potential (nearParameters N p q 2) v) := by
  obtain ⟨epsilon, CV, Crho, hepsilon, hCV, hCrho, hcap⟩ :=
    Pgt2NearNewtonUniformDensityCap.original_ground_uniform_density_cap_window hN hp hq
  have hzero : |(2 : ℝ) - 2| < epsilon := by
    simpa only [sub_self, abs_zero] using hepsilon
  have hdensity : ∀ᵐ y ∂lebesgue N, ‖absPow p v y‖ ≤ Crho :=
    ((hcap 2 hzero).2 v hv).2
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 2 < N by omega)
  apply continuous_iff_continuousAt.2
  intro x0
  have hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖absPow p v y‖ ≤ K := by
    refine ⟨1, zero_lt_one, Crho, hCrho, ?_⟩
    filter_upwards [hdensity] with y hy
    exact fun _ => hy
  change ContinuousAt (SmallSetInteraction.densityPotential N 2 (absPow p v)) x0
  exact PotentialRegularity.densityPotential_continuousAt hN1 (by norm_num) hN2 hL1 hlocal

private theorem original_support_sphere_value {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp : 2 < params.p)
    {e : Space params.N} (he : ‖e‖ = 1) :
    potential params u (w.supportRadius • e) =
      BoundaryScalar.boundaryNonlinearity params.p params.q
        (BoundaryScalar.jumpValue params.p params.q) := by
  have hR : 0 < w.supportRadius := w.supportRadius_pos hu.1 hu.2.1 hp
  have hnorm : ‖w.supportRadius • e‖ = w.supportRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, he, mul_one]
  have hsphere := w.potential_eq_on_support_sphere hu.1 hu.2.1 hp
    (w.supportRadius • e) hnorm
  have htrace : w.innerTrace w.supportRadius =
      BoundaryScalar.jumpValue params.p params.q :=
    (w.jump_law_of_groundState hu hp).2.1
  rw [htrace] at hsphere
  exact hsphere

private theorem moving_point_boundary_of_uniform_tail {N : ℕ}
    {Vn : ℕ → Space N → ℝ} {V : Space N → ℝ}
    {x : ℕ → Space N} {xstar : Space N} {beta : ℝ}
    (hV : Continuous V) (hx : Tendsto x atTop (𝓝 xstar))
    (huniform : ∀ eta > 0, ∀ᶠ n in atTop, ∀ y : Space N,
      |Vn n y - V y| < eta)
    (hboundary : ∀ n, Vn n (x n) = beta) :
    V xstar = beta := by
  have hvalues : Tendsto (fun n => V (x n)) atTop (𝓝 beta) := by
    apply Metric.tendsto_nhds.2
    intro eta heta
    filter_upwards [huniform eta heta] with n hn
    have herror := hn (x n)
    rw [hboundary n] at herror
    simpa only [Real.dist_eq, abs_sub_comm] using herror
  exact tendsto_nhds_unique ((hV.tendsto xstar).comp hx) hvalues

theorem original_ground_newton_compactness_with_moving_boundary {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ v : Profile N, ∃ wv : WeakRadialWitness v,
          NonnegativeAE v ∧ AEStronglyMeasurable v (lebesgue N) ∧
          NonzeroAE v ∧ AdmissibleFunction (nearParameters N p q 2) v ∧
          IsSolution (nearParameters N p q 2) v ∧
          IsGroundState (nearParameters N p q 2) v ∧
          (∀ᵐ x ∂lebesgue N,
            Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
          MemLp v 2 (lebesgue N) ∧
          MemLp v (ENNReal.ofReal q) (lebesgue N) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v)
            (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
          (∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R ∧
            (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
              u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0)) ∧
          (∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
            ‖absPow p (u (sigma n)) x‖ ≤ M ∧
              (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
            v x = 0 ∧ absPow p v x = 0) ∧
          Integrable (absPow p v) (lebesgue N) ∧
          Tendsto (fun n => ∫ x,
            ‖absPow p (u (sigma n)) x - absPow p v x‖ ∂lebesgue N)
            atTop (𝓝 (0 : ℝ)) ∧
          (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
              potential (nearParameters N p q 2) v x| < eta) ∧
          ∃ tau : ℕ → ℕ, StrictMono tau ∧
            ∃ Rstar : ℝ, 0 < Rstar ∧ Rstar ≤ R ∧
              Tendsto (fun n => (w (sigma (tau n))).supportRadius)
                atTop (𝓝 Rstar) ∧
              Continuous (potential (nearParameters N p q 2) v) ∧
              (∀ e : Space N, ‖e‖ = 1 →
                potential (nearParameters N p q 2) v (Rstar • e) =
                  BoundaryScalar.boundaryNonlinearity p q
                    (BoundaryScalar.jumpValue p q)) := by
  obtain ⟨R, M, hR, hM, sigma, hsigma, v, wv, hnonneg, hmeas,
    hnonzero, hadm, hsol, hground, hpoint, hL2, hLq, hstrongL2,
    hstrongLq, hsupport, hcap, houtside, hL1, hdensityL1, huniform⟩ :=
    Pgt2NearNewtonOriginalPotential.original_ground_newton_compactness_with_uniform_potentials
      hN hp hq halpha hu w
  obtain ⟨tau, htau, Rstar, hRstar, hRstarR, hRadius⟩ :=
    support_radius_subsequence hN hp hq halpha hu w hsigma
      (hsupport.mono (fun n hn => hn.1))
  have hcontinuous : Continuous (potential (nearParameters N p q 2) v) :=
    newton_potential_continuous hN hp hq hground hL1
  refine ⟨R, M, hR, hM, sigma, hsigma, v, wv, hnonneg, hmeas,
    hnonzero, hadm, hsol, hground, hpoint, hL2, hLq, hstrongL2,
    hstrongLq, hsupport, hcap, houtside, hL1, hdensityL1, huniform,
    tau, htau, Rstar, hRstar, hRstarR, hRadius, hcontinuous, ?_⟩
  intro e he
  apply moving_point_boundary_of_uniform_tail
    (Vn := fun n => potential (nearParameters N p q (alpha (sigma (tau n))))
      (u (sigma (tau n))))
    (V := potential (nearParameters N p q 2) v)
    (x := fun n => (w (sigma (tau n))).supportRadius • e)
    hcontinuous (hRadius.smul_const e)
  · intro eta heta
    exact htau.tendsto_atTop.eventually (huniform eta heta)
  · intro n
    exact original_support_sphere_value
      (params := nearParameters N p q (alpha (sigma (tau n))))
      (u := u (sigma (tau n))) (e := e)
      (w (sigma (tau n))) (hu (sigma (tau n))) hp he

end TfcTf000.Pgt2NearNewtonMovingBoundary
end
end


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonLimitBranch

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

private theorem strict_branch_of_ground_sequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) {v : Profile N} {Rstar : ℝ}
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hRadius : Tendsto (fun n => (w n).supportRadius) atTop (𝓝 Rstar)) :
    (∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar → BoundaryScalar.jumpValue p q ≤ v x) ∧
      (∀ᵐ x ∂lebesgue N, Rstar < ‖x‖ → v x = 0) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Space N) := inferInstance
  letI : (𝓝[≠] (0 : Space N)).NeBot :=
    Real.punctured_nhds_module_neBot (E := Space N) (0 : Space N)
  letI : NullSingletonClass (lebesgue N) := by
    change NullSingletonClass (volume : Measure (Space N))
    infer_instance
  have hradial : ∀ᵐ x ∂lebesgue N,
      ∀ n, u n x = (w n).radial ‖x‖ :=
    ae_all_iff.2 (fun n => (w n).ae_eq)
  have hzero : ∀ᵐ x ∂lebesgue N,
      ∀ n, (w n).supportRadius ≤ ‖x‖ → u n x = 0 :=
    ae_all_iff.2 (fun n =>
      (w n).ae_zero_outside_ball
        (params := nearParameters N p q (alpha n)) (u := u n)
        (hu n).1 (hu n).2.1 hp)
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) :=
    Measure.ae_ne (lebesgue N) (0 : Space N)
  constructor
  · filter_upwards [hpoint, hradial, hne] with x hx hrad hnx
    intro hinside
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hnx
    have heventual : ∀ᶠ n in atTop, ‖x‖ < (w n).supportRadius :=
      (tendsto_order.1 hRadius).1 ‖x‖ hinside
    have hbound : ∀ᶠ n in atTop, BoundaryScalar.jumpValue p q ≤ u n x := by
      filter_upwards [heventual] with n hn
      have hR : 0 < (w n).supportRadius :=
        (w n).supportRadius_pos
          (params := nearParameters N p q (alpha n)) (u := u n)
          (hu n).1 (hu n).2.1 hp
      have htrace : (w n).innerTrace (w n).supportRadius =
          BoundaryScalar.jumpValue p q :=
        ((w n).jump_law_of_groundState
          (params := nearParameters N p q (alpha n)) (u := u n)
          (hu n) hp).2.1
      calc
        BoundaryScalar.jumpValue p q = (w n).innerTrace (w n).supportRadius :=
          htrace.symm
        _ ≤ (w n).radial ‖x‖ :=
          (w n).innerTrace_le_radial (N := N) (u := u n)
            (R := (w n).supportRadius) (r := ‖x‖) hR hnorm hn
        _ = u n x := (hrad n).symm
    have hconstant : Tendsto (fun _ : ℕ => BoundaryScalar.jumpValue p q)
        atTop (𝓝 (BoundaryScalar.jumpValue p q)) := tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hconstant hx hbound
  · filter_upwards [hpoint, hzero] with x hx hz
    intro houtside
    have heventual : ∀ᶠ n in atTop, (w n).supportRadius < ‖x‖ :=
      (tendsto_order.1 hRadius).2 ‖x‖ houtside
    have htail : (fun n => u n x) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards [heventual] with n hn
      exact hz n (le_of_lt hn)
    have hzero_limit : Tendsto (fun n => u n x) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_congr' htail).2 tendsto_const_nhds
    exact tendsto_nhds_unique hx hzero_limit

private theorem jump_value_pos_of_ground {N : ℕ} {p q : ℝ} {v : Profile N}
    (hp : 2 < p) (hground : IsGroundState (nearParameters N p q 2) v)
    (wv : WeakRadialWitness v) : 0 < BoundaryScalar.jumpValue p q := by
  have htrace_pos : 0 < wv.innerTrace wv.supportRadius :=
    wv.support_innerTrace_pos (params := nearParameters N p q 2) (u := v)
      hground.1 hground.2.1 hp
  have htrace : wv.innerTrace wv.supportRadius = BoundaryScalar.jumpValue p q :=
    (wv.jump_law_of_groundState (params := nearParameters N p q 2) (u := v)
      hground hp).2.1
  exact htrace_pos.trans_eq htrace

private theorem interior_equation_of_lower_bound {N : ℕ} {p q : ℝ}
    {v : Profile N} {Rstar : ℝ} (hL : 0 < BoundaryScalar.jumpValue p q)
    (hinside : ∀ᵐ x ∂lebesgue N,
      ‖x‖ < Rstar → BoundaryScalar.jumpValue p q ≤ v x)
    (hequation : ∀ᵐ x ∂lebesgue N,
      v x + v x ^ (q - 1) =
        potential (nearParameters N p q 2) v x * v x ^ (p - 1)) :
    ∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar →
      potential (nearParameters N p q 2) v x =
        BoundaryScalar.boundaryNonlinearity p q (v x) := by
  filter_upwards [hinside, hequation] with x hl heq
  intro hx
  have hpositive : 0 < v x := hL.trans_le (hl hx)
  exact boundaryNonlinearity_of_equation (p := p) (q := q) (s := v x)
    (V := potential (nearParameters N p q 2) v x) hpositive heq

theorem original_ground_newton_compactness_with_limit_branch {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ v : Profile N, ∃ wv : WeakRadialWitness v,
          NonnegativeAE v ∧ AEStronglyMeasurable v (lebesgue N) ∧
          NonzeroAE v ∧ AdmissibleFunction (nearParameters N p q 2) v ∧
          IsSolution (nearParameters N p q 2) v ∧
          IsGroundState (nearParameters N p q 2) v ∧
          (∀ᵐ x ∂lebesgue N,
            Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
          MemLp v 2 (lebesgue N) ∧
          MemLp v (ENNReal.ofReal q) (lebesgue N) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v)
            (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
          (∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R ∧
            (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
              u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0)) ∧
          (∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
            ‖absPow p (u (sigma n)) x‖ ≤ M ∧
              (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
            v x = 0 ∧ absPow p v x = 0) ∧
          Integrable (absPow p v) (lebesgue N) ∧
          Tendsto (fun n => ∫ x,
            ‖absPow p (u (sigma n)) x - absPow p v x‖ ∂lebesgue N)
            atTop (𝓝 (0 : ℝ)) ∧
          (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
              potential (nearParameters N p q 2) v x| < eta) ∧
          ∃ tau : ℕ → ℕ, StrictMono tau ∧
            ∃ Rstar : ℝ, 0 < Rstar ∧ Rstar ≤ R ∧
              Tendsto (fun n => (w (sigma (tau n))).supportRadius)
                atTop (𝓝 Rstar) ∧
              Continuous (potential (nearParameters N p q 2) v) ∧
              (∀ e : Space N, ‖e‖ = 1 →
                potential (nearParameters N p q 2) v (Rstar • e) =
                  BoundaryScalar.boundaryNonlinearity p q
                    (BoundaryScalar.jumpValue p q)) ∧
              (∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar →
                BoundaryScalar.jumpValue p q ≤ v x) ∧
              (∀ᵐ x ∂lebesgue N, Rstar < ‖x‖ → v x = 0) ∧
              (∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar →
                potential (nearParameters N p q 2) v x =
                  BoundaryScalar.boundaryNonlinearity p q (v x)):= by
  obtain ⟨R, M, hR, hM, sigma, hsigma, v, wv, hnonneg, hmeas,
    hnonzero, hadm, hsol, hground, hpoint, hL2, hLq, hstrongL2, hstrongLq,
    hsupport, hcap, houtside, hL1, hdensityL1, huniform,
    tau, htau, Rstar, hRstar, hRstarR, hRadius, hContinuous, hBoundary⟩ :=
    Pgt2NearNewtonMovingBoundary.original_ground_newton_compactness_with_moving_boundary
      (N := N) (p := p) (q := q) hN hp hq
      (alpha := alpha) halpha (u := u) hu w
  have hpoint_tau : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma (tau n)) x) atTop (𝓝 (v x)) := by
    filter_upwards [hpoint] with x hx
    simpa only [Function.comp_def] using hx.comp htau.tendsto_atTop
  have hbranches :
      (∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar → BoundaryScalar.jumpValue p q ≤ v x) ∧
        (∀ᵐ x ∂lebesgue N, Rstar < ‖x‖ → v x = 0) :=
    strict_branch_of_ground_sequence (N := N) (p := p) (q := q) hN hp
      (alpha := fun n => alpha (sigma (tau n)))
      (u := fun n => u (sigma (tau n)))
      (fun n => hu (sigma (tau n))) (fun n => w (sigma (tau n)))
      (v := v) (Rstar := Rstar) hpoint_tau hRadius
  have hL : 0 < BoundaryScalar.jumpValue p q :=
    jump_value_pos_of_ground (N := N) (p := p) (q := q) (v := v) hp hground wv
  have hequation : ∀ᵐ x ∂lebesgue N,
      v x + v x ^ (q - 1) =
        potential (nearParameters N p q 2) v x * v x ^ (p - 1) :=
    hsol.2.2.2
  have hlimit_equation : ∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar →
      potential (nearParameters N p q 2) v x =
        BoundaryScalar.boundaryNonlinearity p q (v x) :=
    interior_equation_of_lower_bound (N := N) (p := p) (q := q)
      (v := v) (Rstar := Rstar) hL hbranches.1 hequation
  exact ⟨R, M, hR, hM, sigma, hsigma, v, wv, hnonneg, hmeas,
    hnonzero, hadm, hsol, hground, hpoint, hL2, hLq, hstrongL2, hstrongLq,
    hsupport, hcap, houtside, hL1, hdensityL1, huniform,
    tau, htau, Rstar, hRstar, hRstarR, hRadius, hContinuous, hBoundary,
    hbranches.1, hbranches.2, hlimit_equation⟩

end TfcTf000.Pgt2NearNewtonLimitBranch
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original TF-002 uniqueness in both compact Newton regimes

The actual singular-center IVP and last-critical-point comparison return
the original ground functions a.e. This consumer keeps the full original
own-P real competitor domain and exact weak radial hypotheses. It claims
neither existence nor symmetry of arbitrary original grounds.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000.NewtonCompactUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCenterUniqueness TfcTf000.NewtonComparisonLastCritical

/-- Original centered nonnegative nonincreasing radial ground states are
unique a.e. for N>=3, alpha=2 and all original p>=2 strict admissible regimes,
including every original p=2 q>2 endpoint sector. -/
theorem ground_eq_ae_compact {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_trichotomy (potential params u1 0) (potential params u2 0) with hlt | heq | hgt
  · by_contra hne
    exact ground_compact_not_distinct_of_center_lt hu1 hu2 hN ha w1 w2 hp2 theta1 theta2 hlt hne
  · exact ground_eq_ae_of_center_eq hu1 hu2 hN ha w1 w2 theta1 theta2 heq
  · by_contra hne
    have hnes : ¬ u2 =ᵐ[lebesgue params.N] u1 := fun hs => hne hs.symm
    exact ground_compact_not_distinct_of_center_lt hu2 hu1 hN ha w2 w1 hp2 theta2 theta1 hgt hnes

end TfcTf000.NewtonCompactUniqueness
end
end


section

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Fixed-coefficient original Newton ground-state uniqueness

The centered consumer completes source TF-002: all N>=3, alpha=2 and the
unchanged strict admissible p/q regimes in the original own-P domain.
The separate all-ground consumer composes that result with the frozen
original symmetry theorem, returning the actual translation quotient.
No symmetry, origin regularity, prescribed mass or existence is assumed
in the all-ground conclusion. Neither scale nor amplitude is quotiented.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000.NewtonUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompactUniqueness TfcTf000.NewtonSubcriticalUniqueness
open TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry TfcTf000.ReflectionCenter

/-- Literal original centered weak-radial TF-002 uniqueness, with no
auxiliary unit-ray premise in the public interface. -/
theorem ground_eq_ae_weakRadial {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_eq_ae_subcritical hu1 hu2 hN ha w1 w2 hp2 theta theta
  · exact ground_eq_ae_compact hu1 hu2 hN ha w1 w2 hp2 theta theta

/-- The same fixed-coefficient centered result for the frozen typed
all-radii radial predicate. Its bridge does not assume an origin bound. -/
theorem radialGroundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : RadialGroundStateUniqueness params := by
  intro u1 u2 hu1 hu2 hr1 hr2
  obtain ⟨w1⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr1 hu1.isSolution.2.1
  obtain ⟨w2⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr2 hu2.isSolution.2.1
  exact ground_eq_ae_weakRadial hu1 hu2 hN ha w1 w2

/-- Portfolio consequence of literal TF-002 and the separately proved
original-ground symmetry theorem: actual original translation equivalence.
No solution existence, scale or amplitude equivalence is concluded. -/
theorem ground_translationEquivalent {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : TranslationEquivalent u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ := original_ground_has_translated_weakRadialWitness hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ := original_ground_has_translated_weakRadialWitness hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[lebesgue params.N] v2 := ground_eq_ae_weakRadial hv1 hv2 hN ha w1 w2
  have htrans : TranslationEquivalent v1 v2 := by
    refine ⟨(0 : Space params.N), ?_⟩
    rw [translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

/-- The literal fixed-coefficient original U-GLOBAL predicate at alpha=2.
This composes two existing result families and assumes no ground exists. -/
theorem groundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : GroundStateUniqueness params := by
  intro u1 u2 hu1 hu2
  exact ground_translationEquivalent hu1 hu2 hN ha

end TfcTf000.NewtonUniqueness
end
end
end


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonLimitClassifier

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

private theorem positive_annulus_measure {N : ℕ}
    (hN : 3 ≤ N) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    0 < lebesgue N {x : Space N | r < ‖x‖ ∧ ‖x‖ < s} := by
  have hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 3) hN
  letI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  letI : Nontrivial (Space N) := inferInstance
  letI : NontrivialTopology (Space N) := inferInstance
  letI : MeasureTheory.Measure.IsOpenPosMeasure (lebesgue N) := by
    change MeasureTheory.Measure.IsOpenPosMeasure (volume : Measure (Space N))
    infer_instance
  have hlo : IsOpen {x : Space N | r < ‖x‖} :=
    isOpen_lt continuous_const
      (continuous_norm : Continuous (fun x : Space N => ‖x‖))
  have hhi : IsOpen {x : Space N | ‖x‖ < s} :=
    isOpen_lt (continuous_norm : Continuous (fun x : Space N => ‖x‖))
      continuous_const
  have hopen : IsOpen {x : Space N | r < ‖x‖ ∧ ‖x‖ < s} :=
    hlo.inter hhi
  have hne : Set.Nonempty {x : Space N | r < ‖x‖ ∧ ‖x‖ < s} := by
    have hmid : 0 ≤ (r + s) / 2 := by linarith
    obtain ⟨x, hx⟩ := exists_norm_eq (Space N) hmid
    refine ⟨x, ?_⟩
    change r < ‖x‖ ∧ ‖x‖ < s
    rw [hx]
    constructor <;> linarith
  exact hopen.measure_pos (μ := lebesgue N) hne

theorem original_ground_newton_compactness_with_limit_classifier {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n))
    {u2 : Profile N}
    (hu2 : IsGroundState (nearParameters N p q 2) u2)
    (w2 : WeakRadialWitness u2) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ v : Profile N, ∃ wv : WeakRadialWitness v,
          NonnegativeAE v ∧ AEStronglyMeasurable v (lebesgue N) ∧
          NonzeroAE v ∧ AdmissibleFunction (nearParameters N p q 2) v ∧
          IsSolution (nearParameters N p q 2) v ∧
          IsGroundState (nearParameters N p q 2) v ∧
          (∀ᵐ x ∂lebesgue N,
            Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
          MemLp v 2 (lebesgue N) ∧
          MemLp v (ENNReal.ofReal q) (lebesgue N) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) 2 (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v)
            (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
          (∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R ∧
            (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
              u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0)) ∧
          (∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
            ‖absPow p (u (sigma n)) x‖ ≤ M ∧
              (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
            v x = 0 ∧ absPow p v x = 0) ∧
          Integrable (absPow p v) (lebesgue N) ∧
          Tendsto (fun n => ∫ x,
            ‖absPow p (u (sigma n)) x - absPow p v x‖ ∂lebesgue N)
            atTop (𝓝 (0 : ℝ)) ∧
          (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
              potential (nearParameters N p q 2) v x| < eta) ∧
          ∃ tau : ℕ → ℕ, StrictMono tau ∧
            ∃ Rstar : ℝ, 0 < Rstar ∧ Rstar ≤ R ∧
              Tendsto (fun n => (w (sigma (tau n))).supportRadius)
                atTop (𝓝 Rstar) ∧
              Continuous (potential (nearParameters N p q 2) v) ∧
              (∀ e : Space N, ‖e‖ = 1 →
                potential (nearParameters N p q 2) v (Rstar • e) =
                  BoundaryScalar.boundaryNonlinearity p q
                    (BoundaryScalar.jumpValue p q)) ∧
              (∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar →
                BoundaryScalar.jumpValue p q ≤ v x) ∧
              (∀ᵐ x ∂lebesgue N, Rstar < ‖x‖ → v x = 0) ∧
              (∀ᵐ x ∂lebesgue N, ‖x‖ < Rstar →
                potential (nearParameters N p q 2) v x =
                  BoundaryScalar.boundaryNonlinearity p q (v x)) ∧
              (v =ᵐ[lebesgue N] u2) ∧
              Rstar = w2.supportRadius ∧
              (∀ x : Space N,
                potential (nearParameters N p q 2) v x =
                  potential (nearParameters N p q 2) u2 x) := by
  rcases TfcTf000.Pgt2NearNewtonLimitBranch.original_ground_newton_compactness_with_limit_branch
      (N := N) (p := p) (q := q) (alpha := alpha) (u := u)
      hN hp hq halpha hu w with
    ⟨R, M, hR, hM, sigma, hsigma, v, wv, hNonneg, hMeas, hNonzero,
      hAdmissible, hSolution, hGround, hPointwise, hLp2, hLpq, hConv2, hConvq,
      hRows, hCap, hCutoff, hIntegrable, hDensity, hUniform,
      tau, htau, Rstar, hRstar, hRstarR, hRadius, hContinuous, hBoundary,
      hInside, hOutside, hEquation⟩
  have hClass : v =ᵐ[lebesgue N] u2 :=
    TfcTf000.NewtonUniqueness.ground_eq_ae_weakRadial
      (params := nearParameters N p q 2) (u1 := v) (u2 := u2)
      hGround hu2 hN rfl wv w2
  have hPotential : ∀ x : Space N,
      potential (nearParameters N p q 2) v x =
        potential (nearParameters N p q 2) u2 x := by
    intro x
    exact TfcTf000.potential_congr_ae (params := nearParameters N p q 2) hClass x
  have hR2 : 0 < w2.supportRadius :=
    w2.supportRadius_pos (params := nearParameters N p q 2) hu2.1 hu2.2.1 hp
  have hTracePos : 0 < w2.innerTrace w2.supportRadius :=
    w2.support_innerTrace_pos (params := nearParameters N p q 2) hu2.1 hu2.2.1 hp
  have hTrace : w2.innerTrace w2.supportRadius = BoundaryScalar.jumpValue p q :=
    (w2.jump_law_of_groundState (params := nearParameters N p q 2) hu2 hp).2.1
  have hJumpPos : 0 < BoundaryScalar.jumpValue p q := by
    rw [← hTrace]
    exact hTracePos
  have hReferenceFloor : ∀ᵐ x ∂lebesgue N, 0 < ‖x‖ →
      ‖x‖ < w2.supportRadius → BoundaryScalar.jumpValue p q ≤ u2 x := by
    filter_upwards [w2.ae_eq] with x hx
    intro hxpos hxin
    rw [hx, ← hTrace]
    exact w2.innerTrace_le_radial hR2 hxpos hxin
  have hReferenceZero : ∀ᵐ x ∂lebesgue N,
      w2.supportRadius ≤ ‖x‖ → u2 x = 0 :=
    w2.ae_zero_outside_ball (params := nearParameters N p q 2) hu2.1 hu2.2.1 hp
  have hRadiusEq : Rstar = w2.supportRadius := by
    apply le_antisymm
    · by_contra hle
      have hlt : w2.supportRadius < Rstar := lt_of_not_ge hle
      have hzero : lebesgue N
          {x : Space N | w2.supportRadius < ‖x‖ ∧ ‖x‖ < Rstar} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hClass, hInside, hReferenceZero] with x hx hxi hxz
        intro hxa
        have hvzero : v x = 0 := hx.trans (hxz (le_of_lt hxa.1))
        have hfloor := hxi hxa.2
        rw [hvzero] at hfloor
        exact (not_le_of_gt hJumpPos) hfloor
      have hpos := positive_annulus_measure (N := N)
        (r := w2.supportRadius) (s := Rstar) hN hR2 hlt
      exact (ne_of_gt hpos) hzero
    · by_contra hle
      have hlt : Rstar < w2.supportRadius := lt_of_not_ge hle
      have hzero : lebesgue N
          {x : Space N | Rstar < ‖x‖ ∧ ‖x‖ < w2.supportRadius} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hClass, hOutside, hReferenceFloor] with x hx hxz hxi
        intro hxa
        have huzero : u2 x = 0 := hx.symm.trans (hxz hxa.1)
        have hfloor := hxi (lt_trans hRstar hxa.1) hxa.2
        rw [huzero] at hfloor
        exact (not_le_of_gt hJumpPos) hfloor
      have hpos := positive_annulus_measure (N := N)
        (r := Rstar) (s := w2.supportRadius) hN hRstar hlt
      exact (ne_of_gt hpos) hzero
  exact ⟨R, M, hR, hM, sigma, hsigma, v, wv, hNonneg, hMeas, hNonzero,
    hAdmissible, hSolution, hGround, hPointwise, hLp2, hLpq, hConv2, hConvq,
    hRows, hCap, hCutoff, hIntegrable, hDensity, hUniform,
    tau, htau, Rstar, hRstar, hRstarR, hRadius, hContinuous, hBoundary,
    hInside, hOutside, hEquation, hClass, hRadiusEq, hPotential⟩

end TfcTf000.Pgt2NearNewtonLimitClassifier
end
end
