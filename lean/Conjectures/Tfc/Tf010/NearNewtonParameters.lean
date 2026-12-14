import Conjectures.Tfc.Tf010.NewtonSubcriticalTailInputs
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# One parameter-only admissible neighborhood and a fixed weaker weight

F043 / TF008, weighted-map Section 1. Strict original N,p,q assumptions
produce the neighborhood; alpha admissibility and the shared sigma are
conclusions. The accepted Newton exponent bounds are reused. No selected
ground state or source asymptotic enters the choices. This file does not
claim the additional strict-loss Young/finite-bootstrap choices are paid.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace TfcTf000.NearNewtonParameters

open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonSubcriticalTailInputs

/-- The original parameter tuple changes only alpha. -/
def nearParameters (N : ℕ) (p q alpha : ℝ) : Parameters :=
  { N := N, alpha := alpha, p := p, q := q }

theorem newton_admissible {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    (nearParameters N p q 2).IsAdmissible := by
  change 1 ≤ N ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) < (N : ℝ) ∧
    ((N : ℝ) + 2) / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have heq : ((N : ℝ) + 2) / (N : ℝ) = 1 + 2 / (N : ℝ) := by
    field_simp [hN0.ne'] <;> ring
  exact ⟨by omega, by norm_num, by change (2 : ℝ) < (N : ℝ); linarith,
    by simpa only [nearParameters, heq] using hpLower,
    by simpa only [nearParameters] using hq⟩

/-- All strict original inequalities hold on an actual two-sided open
neighborhood, without an alpha-admissibility premise. -/
theorem eventually_admissible_near_two {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∀ᶠ alpha : ℝ in 𝓝 2, (nearParameters N p q alpha).IsAdmissible := by
  have hp := newton_admissible hN hpLower hq
  have hden : (N : ℝ) + 2 ≠ 0 := hp.N_add_alpha_pos.ne'
  have hlo : ContinuousAt (fun alpha : ℝ => ((N : ℝ) + alpha) / (N : ℝ)) 2 := by
    fun_prop
  have hhi : ContinuousAt (fun alpha : ℝ =>
      2 * (N : ℝ) * p / ((N : ℝ) + alpha)) 2 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hden
  have hlow : ∀ᶠ alpha : ℝ in 𝓝 2, ((N : ℝ) + alpha) / (N : ℝ) < p :=
    hlo.tendsto.eventually (gt_mem_nhds hp.2.2.2.1)
  have hhigh : ∀ᶠ alpha : ℝ in 𝓝 2,
      2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q :=
    hhi.tendsto.eventually (gt_mem_nhds hq)
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 2 by norm_num),
    gt_mem_nhds (show (2 : ℝ) < (N : ℝ) from hp.2.2.1), hlow, hhigh] with alpha ha0 haN hpalpha hqalpha
  exact ⟨hp.1, ha0, haN, hpalpha, hqalpha⟩

/-- Uniformity is before alpha and before any original ground-state choice. -/
theorem exists_admissible_window {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ alpha : ℝ, |alpha - 2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible := by
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible} ∈ 𝓝 2 :=
    eventually_admissible_near_two hN hpLower hq
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, hepsilon, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

/-- The one fixed sigma needed simultaneously by the weighted Riesz map
and the actual weaker Newton-kernel consumer exists from the original source
sector. The physical exponent m is deliberately not used as the map weight. -/
theorem exists_fixed_weight_window {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon sigma : ℝ, 0 < epsilon ∧ 0 < sigma ∧ sigma < (N : ℝ) - 2 ∧
      (N : ℝ) < sigma + ((N : ℝ) - 2) * (sourceDensityExponent (nearParameters N p q 2) - 1) ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma ∧
        sigma < (N : ℝ) - alpha := by
  have hp := newton_admissible hN hpLower hq
  obtain ⟨hk, hkm⟩ := sourceDensityExponent_subcritical_bounds hp hN rfl hpUpper
  have hk0 : 0 < sourceDensityExponent (nearParameters N p q 2) := zero_lt_one.trans hk
  have hbetween : ((N : ℝ) + 2) / sourceDensityExponent (nearParameters N p q 2) < (N : ℝ) - 2 :=
    (div_lt_iff₀ hk0).mpr hkm
  obtain ⟨sigma, hslo, hshi⟩ := exists_between hbetween
  have hs0 : 0 < sigma :=
    (div_pos hp.N_add_alpha_pos hk0).trans hslo
  have hsk : (N : ℝ) + 2 < sourceDensityExponent (nearParameters N p q 2) * sigma := by
    have h := (div_lt_iff₀ hk0).mp hslo
    nlinarith
  have hgamma : (N : ℝ) < sigma + ((N : ℝ) - 2) *
      (sourceDensityExponent (nearParameters N p q 2) - 1) := by
    have hprod : 0 < ((N : ℝ) - 2 - sigma) *
        (sourceDensityExponent (nearParameters N p q 2) - 1) :=
      mul_pos (sub_pos.mpr hshi) (sub_pos.mpr hk)
    nlinarith
  have hleft : ∀ᶠ alpha : ℝ in 𝓝 2,
      (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma :=
    (continuousAt_const.add continuousAt_id).tendsto.eventually (gt_mem_nhds hsk)
  have hright : ∀ᶠ alpha : ℝ in 𝓝 2, sigma < (N : ℝ) - alpha :=
    (continuousAt_const.sub continuousAt_id).tendsto.eventually (lt_mem_nhds hshi)
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible ∧
      (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma ∧
      sigma < (N : ℝ) - alpha} ∈ 𝓝 2 := by
    filter_upwards [eventually_admissible_near_two hN hpLower hq, hleft, hright] with alpha ha hl hr
    exact ⟨ha, hl, hr⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, sigma, hepsilon, hs0, hshi, hgamma, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

end TfcTf000.NearNewtonParameters
