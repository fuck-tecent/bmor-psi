import Conjectures.Tfc.Tf028.CriticalLogGradientLocalized
import Conjectures.Tfc.Tf028.CriticalLogHolderProfile
import Conjectures.Tfc.Tf028.CriticalLogLogSupport
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# True logarithmic potential C1 from actual cancelled gradient convergence

F045 / TF028, original Section 4 (4.5), all N>=1. The true log value
limit, finite cancelled near/far gradient and its uniform width limit
pay the derivative-limit theorem. This includes N=1 without
assigning an integral to a separately divergent force. The source
maximizer caller derives compact support and Holder regularity from
the previously paid original Euler law; no competitor restriction,
density C1 at the support edge or profile classification is inferred.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.CriticalLog

/-- A genuine compact continuous Holder density has the classical
Frechet derivative given by the actual finite cancelled row formula. -/
theorem logPotential_contDiff_one_of_compact_holder {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Continuous rho) (hs : HasCompactSupport rho)
    (hrows : ∀ x : Space N,
      Integrable (fun y : Space N => (-Real.log ‖x - y‖) * rho y) (lebesgue N))
    {gamma C : ℝ} (hg : 0 < gamma) (hg1 : gamma < 1) (hC : 0 ≤ C)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma) :
    ContDiff ℝ 1 (logPotential rho) ∧
      ∀ x : Space N, HasFDerivAt (logPotential rho) (localizedLogGradient N rho x) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have h1 : Integrable rho (lebesgue N) := hrho.integrable_of_hasCompactSupport hs
  have hU : TendstoUniformly (regularizedLogPotentialGradient N rho)
      (localizedLogGradient N rho) (𝓝[>] 0) :=
    (localizedLogGradient_data hN hrho h1 hg hg1 hC hHolder).2.2
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hderivative (x : Space N) :
      HasFDerivAt (logPotential rho) (localizedLogGradient N rho x) x := by
    have hD : ∀ᶠ p : ℝ × Space N in (𝓝[>] 0) ×ˢ 𝓝 x,
        HasFDerivAt (regularizedLogPotential N rho p.1)
          (regularizedLogPotentialGradient N rho p.1 p.2) p.2 := by
      have htrue : ∀ᶠ v : Space N in 𝓝 x, True := Eventually.of_forall fun _ => True.intro
      exact (hpos.prod_mk htrue).mono fun p hp =>
        regularizedLogPotential_hasFDerivAt hrho hs hp.1 p.2
    have htrace : ∀ᶠ v : Space N in 𝓝 x,
        Tendsto (fun a : ℝ => regularizedLogPotential N rho a v)
          (𝓝[>] 0) (𝓝 (logPotential rho v)) :=
      Eventually.of_forall fun v => regularizedLogPotential_tendsto hN h1 hrows v
    exact hasFDerivAt_of_tendstoUniformlyOnFilter
      (hU.tendstoUniformlyOnFilter.mono_right le_top) hD htrace
  have hc : ∀ᶠ a : ℝ in 𝓝[>] 0, Continuous (regularizedLogPotentialGradient N rho a) :=
    hpos.mono fun a ha => regularizedLogPotentialGradient_continuous h1 ha
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr
    ⟨localizedLogGradient N rho, hU.continuous hc.frequently, hderivative⟩, hderivative⟩

/-- The full original centered-maximizer consumer: compact support,
positive Holder modulus and every true finite log row are derived, not
assumed. The literal let-conclusion is part of the frozen statement. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_potential_contDiff_one
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) (hrad : CenteredRadial rho) :
    let eta := logContinuousRepresentative N beta rho
    ContDiff ℝ 1 (logPotential eta) ∧
      ∀ x : Space N, HasFDerivAt (logPotential eta) (localizedLogGradient N eta x) x := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hdata.2.1
  have hcont : Continuous eta := hdata.2.2.1
  obtain ⟨R, _hR, hzero⟩ := hmax.logContinuousRepresentative_bounded_support hN hb hrad
  have hs : HasCompactSupport eta := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
    intro x hx
    have hRx : R < ‖x‖ :=
      lt_of_not_ge (by simpa only [mem_closedBall_zero_iff] using hx)
    exact hzero x hRx.le
  obtain ⟨gamma, hg, hgmin, C, hC, hHolder⟩ := hmax.logContinuousRepresentative_holder hN hb
  have hg1 : gamma < 1 := hgmin.trans_le (min_le_left _ _)
  have hrows : ∀ x : Space N,
      Integrable (fun y : Space N => (-Real.log ‖x - y‖) * eta y) (lebesgue N) :=
    (hmeta.1.logPotential_data hN hb hmeta.2.1).2.1
  exact logPotential_contDiff_one_of_compact_holder hN hcont hs hrows hg hg1 hC hHolder

end TfcTf000.CriticalLog
