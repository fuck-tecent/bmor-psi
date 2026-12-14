import Conjectures.Tfc.Tf028.CriticalLogCoreMass
import Conjectures.Tfc.Tf028.CriticalLogRadialCompactness
import Conjectures.Tfc.Tf028.CriticalLogUniformBounds
import Conjectures.Tfc.Tf028.CriticalProfilePowerConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual separated core/tail pairing and ordered original-ground tightness

F045 / TF028, original Section 2, (2.4). The finite prelimit far cost
controls the actual L1 tail by pairing it with the proved positive
fixed-ball core. All product integrability, AE coordinate signs, true
distance inequalities and positive denominators are paid. The final
consumer first chooses one large radius, then takes epsilon to zero,
for EVERY original ground sequence. No prelimit logarithmic moment,
compact support, limiting profile or compactness oracle is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def exteriorTail (N : ℕ) (R : ℝ) : Set (Space N) := {x | R < ‖x‖}

def tailMass (N : ℕ) (R : ℝ) (rho : Profile N) : ℝ :=
  ∫ x in exteriorTail N R, rho x ∂lebesgue N

def radialFarCost (epsilon s : ℝ) : ℝ := (1 - s ^ (-epsilon)) / epsilon

theorem exteriorTail_measurable (N : ℕ) (R : ℝ) :
    MeasurableSet (exteriorTail N R) :=
  measurableSet_lt measurable_const measurable_norm

theorem radialFarCost_pos {epsilon s : ℝ} (he : 0 < epsilon) (hs : 1 < s) :
    0 < radialFarCost epsilon s := by
  exact div_pos (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hs (neg_neg_of_pos he))) he

/-- The literal quotient has its genuine one-sided logarithmic limit. -/
theorem radialFarCost_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun epsilon : ℝ => radialFarCost epsilon s)
      (𝓝[>] 0) (𝓝 (Real.log s)) := by
  have h := (rpow_difference_quotient_tendsto hs).neg
  simp only [neg_neg] at h
  exact h.congr' (Eventually.of_forall fun epsilon => by
    change -((s ^ (-epsilon) - 1) / epsilon) = (1 - s ^ (-epsilon)) / epsilon
    ring)

/-- Actual distance monotonicity gives the source positive far denominator. -/
theorem farDifferenceKernel_ge_radialFarCost {N : ℕ} {epsilon s : ℝ}
    (he : 0 < epsilon) (hs : 1 < s) {z : Space N} (hsz : s ≤ ‖z‖) :
    radialFarCost epsilon s ≤ farDifferenceKernel N epsilon z := by
  have hsz1 : 1 < ‖z‖ := hs.trans_le hsz
  have hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
    change ¬ z ∈ Metric.ball (0 : Space N) 1
    intro hball
    have hlt : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hball
    exact (not_lt_of_ge hsz1.le) hlt
  have hp : ‖z‖ ^ (-epsilon) ≤ s ^ (-epsilon) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hs) hsz (neg_nonpos.mpr he.le)
  rw [farDifferenceKernel, indicator_of_mem hz]
  change (1 - s ^ (-epsilon)) / epsilon ≤ (1 - ‖z‖ ^ (-epsilon)) / epsilon
  exact div_le_div_of_nonneg_right (sub_le_sub_left hp 1) he.le

theorem DensityClass.tailMass_nonneg {N : ℕ} {beta R : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : 0 ≤ tailMass N R rho := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae hrho.nonnegative] with x hx
  exact hx

/-- Genuine separated product integration yields the true core/tail cost.
No positive core mass or radiality premise is needed for this first step. -/
theorem DensityClass.core_tail_product_bound {N : ℕ} {beta epsilon R : ℝ}
    (he : 0 < epsilon) (hR : 2 < R) (hcore : 2 * coreRadius N < R)
    {rho : Profile N} (hrho : DensityClass N beta rho) :
    radialFarCost epsilon (R / 2) * tailMass N R rho *
      (∫ x in Metric.ball (0 : Space N) (coreRadius N), rho x ∂lebesgue N) ≤
        farDifferenceEnergy epsilon rho := by
  classical
  letI : SFinite (lebesgue N) := by
    unfold lebesgue
    infer_instance
  let A : Set (Space N) := exteriorTail N R
  let B : Set (Space N) := Metric.ball (0 : Space N) (coreRadius N)
  have hA : MeasurableSet A := exteriorTail_measurable N R
  have hB : MeasurableSet B := measurableSet_ball
  have hI : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have hIa : Integrable (A.indicator rho) (lebesgue N) := hI.indicator hA
  have hIb : Integrable (B.indicator rho) (lebesgue N) := hI.indicator hB
  have hprod : Integrable (fun z : Space N × Space N =>
      A.indicator rho z.1 * B.indicator rho z.2) ((lebesgue N).prod (lebesgue N)) :=
    hIa.mul_prod hIb
  have hscaled : Integrable (fun z : Space N × Space N =>
      radialFarCost epsilon (R / 2) * (A.indicator rho z.1 * B.indicator rho z.2))
      ((lebesgue N).prod (lebesgue N)) := hprod.const_mul _
  have hf := hrho.farDifference_pair_integrable he
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hrho.nonnegative
  have hpoint : (fun z : Space N × Space N =>
      radialFarCost epsilon (R / 2) * (A.indicator rho z.1 * B.indicator rho z.2)) ≤ᵐ[
      (lebesgue N).prod (lebesgue N)]
      AlphaZero.pairIntegrand (farDifferenceKernel N epsilon) rho rho := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    have hx0 : 0 ≤ rho z.1 := hz1
    have hy0 : 0 ≤ rho z.2 := hz2
    change radialFarCost epsilon (R / 2) * (A.indicator rho z.1 * B.indicator rho z.2) ≤
      rho z.1 * farDifferenceKernel N epsilon (z.1 - z.2) * rho z.2
    by_cases hxA : z.1 ∈ A
    · by_cases hyB : z.2 ∈ B
      · rw [indicator_of_mem hxA, indicator_of_mem hyB]
        have hxR : R < ‖z.1‖ := hxA
        have hyR : ‖z.2‖ < coreRadius N := by
          simpa only [B, Metric.mem_ball, dist_zero_right] using hyB
        have hdist : ‖z.1‖ ≤ ‖z.1 - z.2‖ + ‖z.2‖ := by
          simpa only [sub_add_cancel] using norm_add_le (z.1 - z.2) z.2
        have hK : radialFarCost epsilon (R / 2) ≤
            farDifferenceKernel N epsilon (z.1 - z.2) :=
          farDifferenceKernel_ge_radialFarCost he (by linarith only [hR])
            (by nlinarith only [hxR, hyR, hdist, hcore])
        calc
          radialFarCost epsilon (R / 2) * (rho z.1 * rho z.2) =
              (rho z.1 * radialFarCost epsilon (R / 2)) * rho z.2 := by ring
          _ ≤ (rho z.1 * farDifferenceKernel N epsilon (z.1 - z.2)) * rho z.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hx0) hy0
      · rw [indicator_of_notMem hyB, mul_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hx0 (farDifferenceKernel_nonneg N he _)) hy0
    · rw [indicator_of_notMem hxA, zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg hx0 (farDifferenceKernel_nonneg N he _)) hy0
  have hint := integral_mono_ae hscaled hf hpoint
  have hprodint :
      (∫ z : Space N × Space N,
        radialFarCost epsilon (R / 2) * (A.indicator rho z.1 * B.indicator rho z.2)
        ∂((lebesgue N).prod (lebesgue N))) =
      radialFarCost epsilon (R / 2) * tailMass N R rho *
        (∫ x in B, rho x ∂lebesgue N) := by
    rw [integral_const_mul, integral_prod_mul, integral_indicator hA, integral_indicator hB]
    change radialFarCost epsilon (R / 2) *
        ((∫ x in A, rho x ∂lebesgue N) * (∫ x in B, rho x ∂lebesgue N)) =
      radialFarCost epsilon (R / 2) * (∫ x in A, rho x ∂lebesgue N) *
        (∫ x in B, rho x ∂lebesgue N)
    ring
  change (∫ z : Space N × Space N,
      radialFarCost epsilon (R / 2) * (A.indicator rho z.1 * B.indicator rho z.2)
      ∂((lebesgue N).prod (lebesgue N))) ≤ farDifferenceEnergy epsilon rho at hint
  rw [hprodint] at hint
  exact hint

/-- The actual positive core mass pays the denominator in source (2.4). -/
theorem DensityClass.tailMass_le {N : ℕ} {beta M epsilon R : ℝ}
    (hN : 1 ≤ N) (hb : 1 < beta) (hM : 1 ≤ M) (he : 0 < epsilon)
    (hR : 2 < R) (hcore : 2 * coreRadius N < R) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hrad : CenteredRadial rho)
    (hheight : ∀ᵐ x ∂lebesgue N, rho x ≤ M) :
    tailMass N R rho ≤ farDifferenceEnergy epsilon rho /
      (coreMassConstant beta M * radialFarCost epsilon (R / 2)) := by
  have hdelta : 0 < coreMassConstant beta M := coreMassConstant_pos hb hM
  have hk : 0 < radialFarCost epsilon (R / 2) := radialFarCost_pos he (by linarith only [hR])
  have ht : 0 ≤ tailMass N R rho := hrho.tailMass_nonneg
  have hc := hrho.core_mass_lower_bound hN hb hM hrad hheight
  have hp := hrho.core_tail_product_bound he hR hcore
  have hmul := mul_le_mul_of_nonneg_left hc (mul_nonneg hk.le ht)
  apply (le_div_iff₀ (mul_pos hdelta hk)).mpr
  calc
    tailMass N R rho * (coreMassConstant beta M * radialFarCost epsilon (R / 2)) =
        (radialFarCost epsilon (R / 2) * tailMass N R rho) * coreMassConstant beta M := by ring
    _ ≤ (radialFarCost epsilon (R / 2) * tailMass N R rho) *
        (∫ x in Metric.ball (0 : Space N) (coreRadius N), rho x ∂lebesgue N) := hmul
    _ ≤ farDifferenceEnergy epsilon rho := hp

/-- Every original full-real-own-P ground supplies the actual uniform source
tail estimate; no radiality or core-capture premise is imposed on it. -/
theorem eventual_every_original_tail_bound {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) :
    ∃ delta M CF : ℝ, 0 < delta ∧ 1 ≤ M ∧ 0 ≤ CF ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < delta → ∀ u : Profile N,
        IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u →
        ∀ R : ℝ, 2 < R → 2 * coreRadius N < R →
          tailMass N R (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon) u) ≤
            CF / (coreMassConstant beta M * radialFarCost epsilon (R / 2)) := by
  obtain ⟨delta, M, CF, hd, hM, hCF, hdata⟩ := eventual_every_original_uniform_bounds hN hb
  refine ⟨delta, M, CF, hd, hM, hCF, ?_⟩
  intro epsilon he hed u hu R hR hcore
  let rho : Profile N := normalizedDensity N (2 * beta) ((N : ℝ) - epsilon) u
  have hbeq : (2 * beta) / 2 = beta := by ring
  have hc : DensityClass N beta rho := by
    simpa only [hbeq] using every_original_normalized_density_class hu
  have hrad : CenteredRadial rho := every_original_normalized_density_radial hu
  have hactual : 1 / 2 ≤ rawDensityEnergy epsilon rho ∧ farDifferenceEnergy epsilon rho ≤ CF ∧
      (∀ᵐ x ∂lebesgue N, 0 ≤ rho x ∧ rho x ≤ M) := hdata epsilon he hed u hu
  have hheight : ∀ᵐ x ∂lebesgue N, rho x ≤ M := hactual.2.2.mono fun _x hx => hx.2
  have hdelta : 0 < coreMassConstant beta M := coreMassConstant_pos hb hM
  have hk : 0 < radialFarCost epsilon (R / 2) := radialFarCost_pos he (by linarith only [hR])
  exact (hc.tailMass_le hN hb hM he hR hcore hrad hheight).trans
    (div_le_div_of_nonneg_right hactual.2.1 (mul_pos hdelta hk).le)

/-- Ordered R-then-epsilon tightness for EVERY original ground sequence.
This is actual tail control, not an assumed compactness hypothesis. -/
theorem every_original_sequence_density_tight {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {epsilon : ℕ → ℝ} {u : ℕ → Profile N}
    (he : ∀ n : ℕ, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    (hu : ∀ n : ℕ,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon n)) (u n)) :
    ∀ eta : ℝ, 0 < eta → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in atTop,
        tailMass N R (normalizedDensity N (2 * beta) ((N : ℝ) - epsilon n) (u n)) < eta := by
  obtain ⟨delta, M, CF, hd, hM, hCF, htail⟩ := eventual_every_original_tail_bound hN hb
  have hDelta : 0 < coreMassConstant beta M := coreMassConstant_pos hb hM
  have hwithin : Tendsto epsilon atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hlim, Eventually.of_forall fun n => he n⟩
  intro eta heta
  have hden : 0 < coreMassConstant beta M * eta := mul_pos hDelta heta
  let L : ℝ := CF / (coreMassConstant beta M * eta) + 1
  let R : ℝ := 2 * (coreRadius N + 2 + Real.exp (L + 1))
  have hR0 : 0 < coreRadius N := coreRadius_pos N
  have hexp : 0 < Real.exp (L + 1) := Real.exp_pos _
  have hR : 2 < R := by dsimp only [R]; linarith only [hR0, hexp]
  have hcore : 2 * coreRadius N < R := by dsimp only [R]; linarith only [hexp]
  have hhalf : 0 < R / 2 := by linarith only [hR]
  have hlog : L < Real.log (R / 2) := by
    have hcomp : Real.exp (L + 1) < R / 2 := by
      dsimp only [R]
      linarith only [hR0]
    have h := Real.log_lt_log hexp hcomp
    rw [Real.log_exp] at h
    linarith only [h]
  have hquot : Tendsto (fun n : ℕ => radialFarCost (epsilon n) (R / 2))
      atTop (𝓝 (Real.log (R / 2))) := by
    simpa only [Function.comp_def] using (radialFarCost_tendsto hhalf).comp hwithin
  have hlarge : ∀ᶠ n in atTop, L < radialFarCost (epsilon n) (R / 2) :=
    hquot.eventually_const_lt hlog
  have hsmall : ∀ᶠ n in atTop, epsilon n < delta := hlim.eventually_lt_const hd
  refine ⟨R, zero_lt_two.trans hR, ?_⟩
  filter_upwards [hlarge, hsmall] with n hnlarge hnsmall
  have hk : 0 < radialFarCost (epsilon n) (R / 2) :=
    radialFarCost_pos (he n) (by linarith only [hR])
  have hbound := htail (epsilon n) (he n) hnsmall (u n) (hu n) R hR hcore
  apply lt_of_le_of_lt hbound
  apply (div_lt_iff₀ (mul_pos hDelta hk)).mpr
  have hthreshold : CF / (coreMassConstant beta M * eta) < radialFarCost (epsilon n) (R / 2) := by
    dsimp only [L] at hnlarge
    linarith only [hnlarge]
  calc
    CF < radialFarCost (epsilon n) (R / 2) * (coreMassConstant beta M * eta) :=
      (div_lt_iff₀ hden).mp hthreshold
    _ = eta * (coreMassConstant beta M * radialFarCost (epsilon n) (R / 2)) := by ring

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual original-ground endpoint strong compactness on the same subsequence

F045 / TF028, original Section 2 after (2.4). The existing actual radial
extraction gives only two Fatou inequalities. Finite closed-ball dominated
convergence and the ordered actual tail estimate recover the true L1 mass.
The true height bound then pays the beta error and recovers its unit moment.
Existing generic unit-power convergence and root reconstruction pay both
root norms without repeating their proofs. The final original consumer
derives every bound internally for every fixed beta>1, including beta<2.

The output is one subsequence, not the later whole-sequence theorem. No
log-energy recovery, limiting maximality, regularity or uniqueness is claimed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

private theorem nonnegative_localLq_one {N : ℕ} {rho : Profile N}
    (hnn : NonnegativeAE rho) :
    localLq 1 rho = ∫ x, rho x ∂lebesgue N := by
  apply integral_congr_ae
  filter_upwards [hnn] with x hx
  simp only [absPow, Real.rpow_one, abs_of_nonneg hx]

theorem closedBall_compl_eq_exteriorTail (N : ℕ) (R : ℝ) :
    (Metric.closedBall (0 : Space N) R)ᶜ = exteriorTail N R := by
  ext x
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
    exteriorTail, mem_setOf_eq, not_le]

/-- Actual local DCT plus ordered true tails recovers mass. The supporting
statement exposes its inputs; the original consumer below pays them all. -/
theorem bounded_tight_density_mass {N : ℕ} {M : ℝ}
    {f : ℕ → Profile N} {rho : Profile N}
    (hfn : ∀ n, NonnegativeAE (f n))
    (hf : ∀ n, MemLp (f n) 1 (lebesgue N))
    (hMf : ∀ n, (∫ x, f n x ∂lebesgue N) = 1)
    (hrhon : NonnegativeAE rho) (hrho : MemLp rho 1 (lebesgue N))
    (hMrho : (∫ x, rho x ∂lebesgue N) ≤ 1)
    (hheight : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, f n x ≤ M)
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f n x) atTop (𝓝 (rho x)))
    (htight : ∀ eta : ℝ, 0 < eta → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in atTop, tailMass N R (f n) < eta) :
    (∀ᵐ x ∂lebesgue N, rho x ≤ M) ∧ (∫ x, rho x ∂lebesgue N) = 1 := by
  classical
  obtain ⟨k, hk⟩ := eventually_atTop.mp hheight
  have hboundall : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ, k ≤ n → f n x ≤ M := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : k ≤ n
    · filter_upwards [hk n hn] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ hkn => (hn hkn).elim
  have hrhoheight : ∀ᵐ x ∂lebesgue N, rho x ≤ M := by
    filter_upwards [hpoint, hboundall] with x hx hxb
    exact le_of_tendsto hx (eventually_atTop.mpr ⟨k, fun n hn => hxb n hn⟩)
  have hrhoi : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho
  have hlower (eta : ℝ) (heta : 0 < eta) :
      1 - eta ≤ ∫ x, rho x ∂lebesgue N := by
    obtain ⟨R, hR, htail⟩ := htight eta heta
    let S : Set (Space N) := Metric.closedBall 0 R
    have hS : MeasurableSet S := measurableSet_closedBall
    letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
      unfold lebesgue
      infer_instance
    letI : IsFiniteMeasure ((lebesgue N).restrict S) :=
      isFiniteMeasure_restrict.mpr (measure_closedBall_lt_top.ne)
    have hmeas : ∀ᶠ n in atTop,
        AEStronglyMeasurable (f n) ((lebesgue N).restrict S) :=
      Eventually.of_forall fun n => (hf n).aestronglyMeasurable.restrict
    have hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ᵐ x ∂(lebesgue N).restrict S, ‖f n x‖ ≤ C := by
      refine ⟨M, ?_⟩
      filter_upwards [hheight] with n hn
      filter_upwards [ae_restrict_of_ae (hfn n), ae_restrict_of_ae hn] with x hxnn hxM
      simpa only [Real.norm_eq_abs, abs_of_nonneg hxnn] using hxM
    have hlocal : Tendsto (fun n => ∫ x in S, f n x ∂lebesgue N) atTop
        (𝓝 (∫ x in S, rho x ∂lebesgue N)) :=
      tendsto_integral_filter_of_norm_le_const hmeas hbound (ae_restrict_of_ae hpoint)
    have hevent : ∀ᶠ n in atTop, 1 - eta ≤ ∫ x in S, f n x ∂lebesgue N := by
      filter_upwards [htail] with n hn
      have hsplit := integral_add_compl hS (memLp_one_iff_integrable.mp (hf n))
      have hcomp : Sᶜ = exteriorTail N R := closedBall_compl_eq_exteriorTail N R
      rw [hcomp, hMf n] at hsplit
      change (∫ x in S, f n x ∂lebesgue N) + tailMass N R (f n) = 1 at hsplit
      linarith only [hsplit, hn]
    exact (ge_of_tendsto hlocal hevent).trans (setIntegral_le_integral hrhoi hrhon)
  refine ⟨hrhoheight, le_antisymm hMrho ?_⟩
  by_contra h
  have hlt : (∫ x, rho x ∂lebesgue N) < 1 := lt_of_not_ge h
  have heta : 0 < (1 - (∫ x, rho x ∂lebesgue N)) / 2 := by linarith only [hlt]
  have hlow := hlower _ heta
  linarith only [hlt, hlow]

/-- The source bounded-density power estimate remains valid for every beta>1. -/
theorem bounded_density_power_error_le {beta M a b : ℝ} (hb : 1 < beta)
    (ha : 0 ≤ a) (hb0 : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a - b| ^ beta ≤ M ^ (beta - 1) * |a - b| := by
  have hbeta : 0 < beta := zero_lt_one.trans hb
  have hdiff : |a - b| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : (beta - 1) + 1 = beta := by ring
  calc
    |a - b| ^ beta = |a - b| ^ (beta - 1) * |a - b| ^ (1 : ℝ) :=
      Real.rpow_of_add_eq (abs_nonneg _) hbeta.ne' he
    _ = |a - b| ^ (beta - 1) * |a - b| := by rw [Real.rpow_one]
    _ ≤ M ^ (beta - 1) * |a - b| :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hdiff (sub_nonneg.mpr hb.le)) (abs_nonneg _)

/-- The original bounds pay both endpoint equalities on the same extracted
subsequence. Generic radial extraction and Scheffe proofs are only consumed. -/
theorem bounded_unit_density_subsequence {N : ℕ} (hN : 1 ≤ N)
    {beta M : ℝ} (hb : 1 < beta) (hM : 1 ≤ M) {f : ℕ → Profile N}
    (hclass : ∀ n, DensityClass N beta (f n))
    (hrad : ∀ n, CenteredRadial (f n))
    (hheight : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, f n x ≤ M)
    (htight : ∀ eta : ℝ, 0 < eta → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in atTop, tailMass N R (f n) < eta) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      DensityClass N beta rho ∧ CenteredRadial rho ∧
      (∀ᵐ x ∂lebesgue N, rho x ≤ M) ∧
      (∀ᵐ x ∂lebesgue N,
        Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      Tendsto (fun n => localLq 1 (f (sigma n) - rho)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => localLq beta (f (sigma n) - rho)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => eLpNorm (f (sigma n) - rho) 1 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (f (sigma n) - rho) (ENNReal.ofReal beta) (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
  classical
  have hb0 : 0 < beta := zero_lt_one.trans hb
  obtain ⟨sigma, hsigma, rho, hradrho, hrhon, hrhomeas, hrho1, hA,
    hrhob, hB, hpoint, hbetween⟩ := centered_unit_density_subsequence hN hb hclass hrad
  have hheightS : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, f (sigma n) x ≤ M :=
    hsigma.tendsto_atTop.eventually hheight
  have htightS : ∀ eta : ℝ, 0 < eta → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in atTop, tailMass N R (f (sigma n)) < eta := by
    intro eta heta
    obtain ⟨R, hR, ht⟩ := htight eta heta
    exact ⟨R, hR, hsigma.tendsto_atTop.eventually ht⟩
  have hArho : (∫ x, rho x ∂lebesgue N) ≤ 1 := by
    rw [← nonnegative_localLq_one hrhon]
    exact hA
  obtain ⟨hrhoheight, hmass⟩ := bounded_tight_density_mass
    (fun n => (hclass (sigma n)).nonnegative) (fun n => (hclass (sigma n)).memLp_one)
    (fun n => (hclass (sigma n)).mass) hrhon hrho1 hArho hheightS hpoint htightS
  have hf1 (n : ℕ) : MemLp (f (sigma n)) (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using (hclass (sigma n)).memLp_one
  have hrho1r : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho1
  have hL1 : Tendsto (fun n => localLq 1 (f (sigma n) - rho)) atTop (𝓝 (0 : ℝ)) :=
    CriticalProfile.unit_power_error_tendsto (by norm_num : (0 : ℝ) < 1)
      (fun n => (hclass (sigma n)).nonnegative) hrhon hf1 hrho1r
      (fun n => (hclass (sigma n)).localLq_one_eq_one)
      ((nonnegative_localLq_one hrhon).trans hmass) hpoint
  have hupper : ∀ᶠ n in atTop,
      localLq beta (f (sigma n) - rho) ≤ M ^ (beta - 1) * localLq 1 (f (sigma n) - rho) := by
    filter_upwards [hheightS] with n hn
    have hi1 := CriticalProfile.finite_power_integrable (by norm_num : (0 : ℝ) < 1)
      ((hf1 n).sub hrho1r)
    have hib := CriticalProfile.finite_power_integrable hb0
      ((hclass (sigma n)).memLp_beta.sub hrhob)
    have hscaled : Integrable (fun x : Space N => M ^ (beta - 1) *
        absPow 1 (f (sigma n) - rho) x) (lebesgue N) := hi1.const_mul _
    have hp : absPow beta (f (sigma n) - rho) ≤ᵐ[lebesgue N]
        (fun x => M ^ (beta - 1) * absPow 1 (f (sigma n) - rho) x) := by
      filter_upwards [(hclass (sigma n)).nonnegative, hrhon, hn, hrhoheight] with x hnx hrx hnM hrM
      have ht := bounded_density_power_error_le hb hnx hrx hnM hrM
      simpa only [absPow, Pi.sub_apply, Real.rpow_one] using ht
    have hint := integral_mono_ae hib hscaled hp
    rw [integral_const_mul] at hint
    exact hint
  have hupperlim : Tendsto (fun n => M ^ (beta - 1) * localLq 1 (f (sigma n) - rho))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hL1.const_mul (M ^ (beta - 1))
  have hLb : Tendsto (fun n => localLq beta (f (sigma n) - rho)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Eventually.of_forall fun n => localLq_nonneg beta (f (sigma n) - rho))
      hupper hupperlim
  have hE1r := CriticalProfile.eLpNorm_tendsto_zero_of_power_error
    (by norm_num : (0 : ℝ) < 1)
    (Eventually.of_forall fun n => (hf1 n).sub hrho1r) hL1
  have hE1 : Tendsto (fun n => eLpNorm (f (sigma n) - rho) 1 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_one] using hE1r
  have hEb := CriticalProfile.eLpNorm_tendsto_zero_of_power_error hb0
    (Eventually.of_forall fun n => (hclass (sigma n)).memLp_beta.sub hrhob) hLb
  have hBlim := NearNewtonDensityConvergence.power_moment_tendsto_of_eLpNorm hb.le
    (fun n => (hclass (sigma n)).memLp_beta) hrhob hEb
  have hBconst : Tendsto (fun n => localLq beta (f (sigma n))) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n => localLq beta (f (sigma n))) = (fun _ : ℕ => (1 : ℝ)) :=
      funext fun n => (hclass (sigma n)).beta_moment
    rw [heq]
    exact tendsto_const_nhds
  have hBfull : localLq beta rho = 1 := tendsto_nhds_unique hBlim hBconst
  exact ⟨sigma, hsigma, rho, ⟨hrhon, hrho1, hrhob, hmass, hBfull⟩,
    hradrho, hrhoheight, hpoint, hL1, hLb, hE1, hEb⟩

/-- Actual unit density moments and AE convergence pay both root norms by
the frozen generic unit-power consumer, on precisely the same sequence. -/
theorem unit_density_root_norm_limits {N : ℕ} {beta : ℝ} (hb : 1 < beta)
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, DensityClass N beta (f n)) (hrho : DensityClass N beta rho)
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    Tendsto (fun n => eLpNorm (densityRoot (f n) - densityRoot rho) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) ∧
    Tendsto (fun n => eLpNorm (densityRoot (f n) - densityRoot rho)
      (ENNReal.ofReal (2 * beta)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hq0 : 0 < 2 * beta := mul_pos (by norm_num) (zero_lt_one.trans hb)
  have hhalf : (2 * beta) / 2 = beta := by ring
  have hfq (n : ℕ) : DensityClass N ((2 * beta) / 2) (f n) := by
    rw [hhalf]
    exact hf n
  have hrhoq : DensityClass N ((2 * beta) / 2) rho := by
    rw [hhalf]
    exact hrho
  have hf2 (n : ℕ) : MemLp (densityRoot (f n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using (hf n).root_memLp_two
  have hrho2 : MemLp (densityRoot rho) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho.root_memLp_two
  have hMf2 (n : ℕ) : localLq 2 (densityRoot (f n)) = 1 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using (hf n).root_massL2
  have hMrho2 : localLq 2 (densityRoot rho) = 1 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.root_massL2
  have hpointRoot : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => densityRoot (f n) x) atTop (𝓝 (densityRoot rho x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hfnRoot (n : ℕ) : NonnegativeAE (densityRoot (f n)) :=
    Eventually.of_forall fun x => densityRoot_nonnegative (f n) x
  have hrhonRoot : NonnegativeAE (densityRoot rho) :=
    Eventually.of_forall fun x => densityRoot_nonnegative rho x
  have hI2 := CriticalProfile.unit_power_error_tendsto (by norm_num : (0 : ℝ) < 2)
    hfnRoot hrhonRoot hf2 hrho2 hMf2 hMrho2 hpointRoot
  have hIq := CriticalProfile.unit_power_error_tendsto hq0 hfnRoot hrhonRoot
    (fun n => (hfq n).root_memLp_q) hrhoq.root_memLp_q
    (fun n => (hfq n).root_localLq) hrhoq.root_localLq hpointRoot
  have hE2 := CriticalProfile.eLpNorm_tendsto_zero_of_power_error
    (by norm_num : (0 : ℝ) < 2)
    (Eventually.of_forall fun n => (hf2 n).sub hrho2) hI2
  have hEq := CriticalProfile.eLpNorm_tendsto_zero_of_power_error hq0
    (Eventually.of_forall fun n => (hfq n).root_memLp_q.sub hrhoq.root_memLp_q) hIq
  exact ⟨by simpa only [ENNReal.ofReal_ofNat] using hE2, hEq⟩

/-- EVERY original family has one SAME subsequence for the four original
density/root norms. All height, tightness and endpoint recovery inputs are
paid here; log maximality and whole-sequence convergence are later targets. -/
theorem every_original_sequence_strong_subsequence {N : ℕ} (hN : 1 ≤ N)
    {beta : ℝ} (hb : 1 < beta) {epsilon : ℕ → ℝ} {u : ℕ → Profile N}
    (he : ∀ n : ℕ, 0 < epsilon n) (hlim : Tendsto epsilon atTop (𝓝 0))
    (hu : ∀ n : ℕ,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      DensityClass N beta rho ∧ CenteredRadial rho ∧
      (∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ x ∂lebesgue N, rho x ≤ M) ∧
      (∀ᵐ x ∂lebesgue N,
        Tendsto (fun n => normalizedDensity N (2 * beta)
          ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) x) atTop (𝓝 (rho x))) ∧
      Tendsto (fun n => localLq 1 (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => localLq beta (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho)) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => eLpNorm (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho) 1 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedDensity N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - rho)
        (ENNReal.ofReal beta) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedRoot N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho) 2 (lebesgue N))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => eLpNorm (normalizedRoot N (2 * beta)
        ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho)
        (ENNReal.ofReal (2 * beta)) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  classical
  let f : ℕ → Profile N := fun n => normalizedDensity N (2 * beta)
    ((N : ℝ) - epsilon n) (u n)
  have hhalf : (2 * beta) / 2 = beta := by ring
  have hclass (n : ℕ) : DensityClass N beta (f n) := by
    simpa only [hhalf, f] using every_original_normalized_density_class (hu n)
  have hrad (n : ℕ) : CenteredRadial (f n) :=
    every_original_normalized_density_radial (hu n)
  obtain ⟨delta, M, CF, hd, hM, hCF, hall⟩ := eventual_every_original_uniform_bounds hN hb
  have hheight : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, f n x ≤ M := by
    filter_upwards [hlim.eventually_lt_const hd] with n hn
    have hdata := hall (epsilon n) (he n) hn (u n) (hu n)
    change 1 / 2 ≤ rawDensityEnergy (epsilon n) (f n) ∧
      farDifferenceEnergy (epsilon n) (f n) ≤ CF ∧
      (∀ᵐ x ∂lebesgue N, 0 ≤ f n x ∧ f n x ≤ M) at hdata
    exact hdata.2.2.mono fun x hx => hx.2
  have htight : ∀ eta : ℝ, 0 < eta → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n in atTop, tailMass N R (f n) < eta :=
    every_original_sequence_density_tight hN hb he hlim hu
  obtain ⟨sigma, hsigma, rho, hrho, hradrho, hrhoheight, hpoint, hL1, hLb, hE1, hEb⟩ :=
    bounded_unit_density_subsequence hN hb hM hclass hrad hheight htight
  have hroots := unit_density_root_norm_limits hb (fun n => hclass (sigma n)) hrho hpoint
  have hrootAE (n : ℕ) : densityRoot (f (sigma n)) - densityRoot rho =ᵐ[lebesgue N]
      normalizedRoot N (2 * beta) ((N : ℝ) - epsilon (sigma n)) (u (sigma n)) - densityRoot rho :=
    (every_original_densityRoot_eq_normalizedRoot (hu (sigma n))).sub EventuallyEq.rfl
  exact ⟨sigma, hsigma, rho, hrho, hradrho, ⟨M, hM, hrhoheight⟩,
    hpoint, hL1, hLb, hE1, hEb,
    hroots.1.congr (fun n => eLpNorm_congr_ae (hrootAE n)),
    hroots.2.congr (fun n => eLpNorm_congr_ae (hrootAE n))⟩

end TfcTf000.CriticalLog
end
end
