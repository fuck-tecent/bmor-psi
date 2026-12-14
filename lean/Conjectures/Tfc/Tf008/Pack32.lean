import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Conjectures.Tfc.Tf000.ConstraintConsequences
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Lipschitz
import Conjectures.Tfc.Tf008.Pack01
import Conjectures.Tfc.Tf008.Pack10
import Conjectures.Tfc.Tf008.Pack29

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual strong L2 convergence outside every positive core radius

F042 / TF029, (3.3). The exterior square envelope is proved integrable
from the literal Haar radial change of variables and the exponent m < 2.
The original two-moment sequence and Fatou-limit moment bound pay every
domination input. Dominated convergence proves the actual exterior L2
error tends to zero; no global strong limit or no-concentration premise
is supplied. The spatial AE premise is precisely the separately proved
Helly extraction conclusion, consumed by RadialCompactness.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def exteriorSet (N : ℕ) (delta : ℝ) : Set (Space N) := {x | delta < ‖x‖}

def exteriorPower (N : ℕ) (delta e : ℝ) : Profile N :=
  (exteriorSet N delta).indicator (fun x => ‖x‖ ^ e)

def exteriorSquareEnvelope (N : ℕ) (m delta : ℝ) : Profile N :=
  (exteriorSet N delta).indicator (fun x => radialEnvelope N m ‖x‖ ^ 2)

def exteriorL2Error {N : ℕ} (delta : ℝ) (f rho : Profile N) : ℝ :=
  massL2 ((exteriorSet N delta).indicator (fun x => f x - rho x))

theorem exteriorSet_measurable (N : ℕ) (delta : ℝ) : MeasurableSet (exteriorSet N delta) :=
  measurableSet_lt measurable_const measurable_norm

/-- Whole exterior radial powers have actual finite Lebesgue integral. -/
theorem exteriorPower_integrable {N : ℕ} (hN : 1 ≤ N) {delta e : ℝ}
    (hdelta : 0 < delta) (he : e < -(N : ℝ)) :
    Integrable (exteriorPower N delta e) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : ℝ → ℝ := (Ioi delta).indicator (fun y => y ^ e)
  have htail : IntegrableOn (fun y : ℝ => y ^ ((N : ℝ) - 1 + e)) (Ioi delta) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hdelta
  have hscalar : Integrable ((Ioi delta).indicator
      (fun y : ℝ => y ^ ((N : ℝ) - 1 + e))) volume :=
    htail.integrable_indicator measurableSet_Ioi
  have hweighted : IntegrableOn (fun y : ℝ => y ^ (N - 1) * f y) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    by_cases hyin : y ∈ Ioi delta
    · simp only [f, indicator_of_mem hyin]
      rw [← Real.rpow_natCast y (N - 1), Nat.cast_sub hN, Nat.cast_one,
        Real.rpow_add (mem_Ioi.mp hy)]
    · simp only [f, indicator_of_notMem hyin, mul_zero]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hweighted)
  apply hradial.congr
  filter_upwards with x
  by_cases hx : delta < ‖x‖ <;> simp [f, exteriorPower, exteriorSet, hx]

/-- Exact square of the source envelope; the exponent at infinity is -2N/m. -/
theorem radialEnvelope_sq {N : ℕ} {m R : ℝ} (hR : 0 < R) :
    radialEnvelope N m R ^ 2 =
      AlphaZero.unitVolume N ^ (-(2 / m)) * R ^ (-(N : ℝ) * (2 / m)) := by
  have hb : 0 < R ^ N * AlphaZero.unitVolume N :=
    mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)
  calc
    _ = (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (2 / m) := by
      unfold radialEnvelope
      rw [← Real.rpow_two, ← Real.rpow_mul (one_div_pos.mpr hb).le]
      congr 1
      ring
    _ = (R ^ N * AlphaZero.unitVolume N) ^ (-(2 / m)) := by
      rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    _ = (R ^ N) ^ (-(2 / m)) * AlphaZero.unitVolume N ^ (-(2 / m)) :=
      Real.mul_rpow (pow_nonneg hR.le _) (AlphaZero.unitVolume_pos N).le
    _ = _ := by
      rw [← Real.rpow_natCast R N, ← Real.rpow_mul hR.le]
      have hExp : (N : ℝ) * (-(2 / m)) = -(N : ℝ) * (2 / m) := by ring
      rw [hExp]
      exact mul_comm _ _

/-- The square envelope is integrable outside EVERY delta > 0, not only
outside a fixed unit ball. The complete strict range 0 < m < 2 is used. -/
theorem exteriorSquareEnvelope_integrable {N : ℕ} (hN : 1 ≤ N) {m delta : ℝ}
    (hm : 0 < m) (hm2 : m < 2) (hdelta : 0 < delta) :
    Integrable (exteriorSquareEnvelope N m delta) (lebesgue N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hfrac : (1 : ℝ) < 2 / m := (lt_div_iff₀ hm).2 (by simpa only [one_mul] using hm2)
  have hexp : -(N : ℝ) * (2 / m) < -(N : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_left hfrac hNr]
  have hi := (exteriorPower_integrable hN hdelta hexp).const_mul
    (AlphaZero.unitVolume N ^ (-(2 / m)))
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ exteriorSet N delta
  · have hnorm : 0 < ‖x‖ := hdelta.trans hx
    simpa only [exteriorPower, exteriorSquareEnvelope, indicator_of_mem hx] using (radialEnvelope_sq hnorm).symm
  · simp only [exteriorPower, exteriorSquareEnvelope, indicator_of_notMem hx, mul_zero]

/-- Actual AE spatial envelope from any centered radial representative and
its finite power integral at most one. No origin bound is imposed. -/
theorem centered_radial_ae_envelope {N : ℕ} {m : ℝ} {rho : Profile N}
    (hN : 1 ≤ N) (hm : 0 < m)
    (hmem : MemLp rho (ENNReal.ofReal m) (lebesgue N)) (hmoment : localLq m rho ≤ 1)
    (hradial : CenteredRadial rho) :
    ∀ᵐ x ∂lebesgue N, x ≠ 0 → ‖rho x‖ ≤ radialEnvelope N m ‖x‖ := by
  obtain ⟨U, hanti, hnonneg, hrepr⟩ := hradial
  filter_upwards [hrepr] with x hx hxne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  rw [hx, OriginalRearrangement.radialRepresentative, if_neg hxne,
    Real.norm_eq_abs, abs_of_nonneg (hnonneg _ hxpos)]
  exact radial_le_envelope hN hm hxpos hmem hmoment hanti hnonneg hrepr

/-- The literal exterior density-error integral tends to zero. All radial
and finite-integral inputs are actual extraction data, not desired limits. -/
theorem radial_exterior_l2_tendsto {N : ℕ} {m : ℝ} (hN : 1 ≤ N) (hm : 0 < m) (hm2 : m < 2)
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N m (f n)) (hradial : ∀ n, CenteredRadial (f n))
    (hrho_m : MemLp rho (ENNReal.ofReal m) (lebesgue N)) (hAm : localLq m rho ≤ 1)
    (hrho_two : MemLp rho 2 (lebesgue N)) (hrho_radial : CenteredRadial rho)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x)))
    {delta : ℝ} (hdelta : 0 < delta) :
    Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0) := by
  classical
  let S := exteriorSet N delta
  let F : ℕ → Profile N := fun n => S.indicator (fun x => |f n x - rho x| ^ 2)
  let bound : Profile N := fun x => 4 * exteriorSquareEnvelope N m delta x
  have hS : MeasurableSet S := exteriorSet_measurable N delta
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (lebesgue N) := by
    have hpow : AEStronglyMeasurable (fun x => |f n x - rho x| ^ 2) (lebesgue N) := by
      apply (((hclass n).memLp_two.sub hrho_two).aestronglyMeasurable.norm.pow 2).congr
      filter_upwards with x
      change ‖f n x - rho x‖ ^ (2 : ℕ) = |f n x - rho x| ^ (2 : ℕ)
      rw [Real.norm_eq_abs]
    exact hpow.indicator hS
  have hI : Integrable bound (lebesgue N) :=
    (exteriorSquareEnvelope_integrable hN hm hm2 hdelta).const_mul 4
  have hseqbound (n : ℕ) := centered_radial_ae_envelope hN hm (hclass n).memLp_m
    (hclass n).moment_m.le (hradial n)
  have hlimbound := centered_radial_ae_envelope hN hm hrho_m hAm hrho_radial
  have hbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖F n x‖ ≤ bound x := by
    filter_upwards [hseqbound n, hlimbound] with x hfn hgn
    by_cases hx : x ∈ S
    · have hxpos : 0 < ‖x‖ := hdelta.trans hx
      have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
      have hd : |f n x - rho x| ≤ 2 * radialEnvelope N m ‖x‖ := by
        calc
          _ = ‖f n x - rho x‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖f n x‖ + ‖rho x‖ := norm_sub_le _ _
          _ ≤ 2 * radialEnvelope N m ‖x‖ := by linarith [hfn hxne, hgn hxne]
      change ‖S.indicator (fun x => |f n x - rho x| ^ 2) x‖ ≤
        4 * (exteriorSet N delta).indicator (fun x => radialEnvelope N m ‖x‖ ^ 2) x
      rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (2 * radialEnvelope N m ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
        _ = _ := by ring
    · simp only [F, bound, exteriorSquareEnvelope, S, indicator_of_notMem hx,
        norm_zero, mul_zero, le_refl]
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hxpoint
    by_cases hx : x ∈ S
    · simpa only [F, indicator_of_mem hx, sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using ((hxpoint.sub_const (rho x)).abs.pow 2)
    · simp only [F, indicator_of_notMem hx]
      exact tendsto_const_nhds
  have hi := tendsto_integral_of_dominated_convergence bound hF hI hbound hlim
  have heq (n : ℕ) : exteriorL2Error delta (f n) rho = ∫ x, F n x ∂lebesgue N := by
    unfold exteriorL2Error massL2
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp only [F, S, indicator_of_mem hx]
    · simp only [F, S, indicator_of_notMem hx, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simpa only [← heq, integral_zero] using hi

end TfcTf000.CriticalProfile
end S01

section S02
/-!
# Actual common spatial AE extraction and the two Fatou bounds

F042 / TF029, Sections 1 and 3. The source radial monotonicity and literal
two-moment envelopes are paid before applying positive-radius Helly.
Countable exceptional radii and the origin have zero original Lebesgue
measure for all N >= 1. The SAME subsequence converges spatially AE.
Measurability and finite Lm/L2 integrals of the limit follow from that
actual convergence and extended-valued Fatou, including m < 1. This
proves only integrals AT MOST one: recovery, strong convergence and
maximizing-limit status are later obligations and are not premises.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Finite-power Fatou requires no normed-space interpretation at r < 1. -/
theorem power_moment_fatou {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : ℕ → Profile N} {rho : Profile N}
    (hmem : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hmoment : ∀ n, localLq r (f n) = 1)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (rho x))) :
    MemLp rho (ENNReal.ofReal r) (lebesgue N) ∧ localLq r rho ≤ 1 := by
  let B : ℕ → Space N → ℝ≥0∞ := fun n x => ENNReal.ofReal (absPow r (f n) x)
  have hI (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) := by
    change Integrable (fun x => |f n x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      (hmem n).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hB : ∀ n, AEMeasurable (B n) (lebesgue N) := fun n =>
    (hI n).aemeasurable.ennreal_ofReal
  have hBunit (n : ℕ) : (∫⁻ x, B n x ∂lebesgue N) = 1 := by
    calc
      _ = ENNReal.ofReal (localLq r (f n)) :=
        (ofReal_integral_eq_lintegral_ofReal (hI n)
          (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)).symm
      _ = 1 := by rw [hmoment n]; exact ENNReal.ofReal_one
  have hpowcont : Continuous (fun v : ℝ => |v| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hBpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => B n x) atTop
      (𝓝 (ENNReal.ofReal (absPow r rho x))) := by
    filter_upwards [hpoint] with x hx
    simpa only [B, absPow, Function.comp_def] using
      ENNReal.tendsto_ofReal ((hpowcont.tendsto (rho x)).comp hx)
  have heq : (∫⁻ x, ENNReal.ofReal (absPow r rho x) ∂lebesgue N) =
      ∫⁻ x, liminf (fun n => B n x) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hBpoint] with x hx
    exact hx.liminf_eq.symm
  have hbound : (∫⁻ x, ENNReal.ofReal (absPow r rho x) ∂lebesgue N) ≤ 1 := by
    rw [heq]
    simpa only [hBunit, liminf_const] using lintegral_liminf_le' (u := atTop) hB
  have hmeas : AEStronglyMeasurable rho (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hmem n).aestronglyMeasurable) hpoint
  have hpmeas : AEStronglyMeasurable (absPow r rho) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs] using (hmeas.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖absPow r rho x‖ ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r rho x) ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards with x
    change ENNReal.ofReal (abs (abs (rho x) ^ r)) =
      ENNReal.ofReal (abs (rho x) ^ r)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hint : Integrable (absPow r rho) (lebesgue N) := by
    refine ⟨hpmeas, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    rw [hnorm]
    exact hbound.trans_lt (by norm_num)
  constructor
  · apply (integrable_norm_rpow_iff hmeas (by positivity : ENNReal.ofReal r ≠ 0)
      ENNReal.ofReal_ne_top).mp
    change Integrable (fun x => |rho x| ^ r) (lebesgue N) at hint
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using hint
  · change (∫ x, absPow r rho x ∂lebesgue N) ≤ 1
    rw [integral_eq_lintegral_of_nonneg_ae (f := absPow r rho)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hpmeas]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hbound

/-- Genuine spatial extraction for EVERY centered radial density sequence.
The local radial bound and countable exceptional-set nullity are derived. -/
theorem centered_density_sequence_ae_subsequence {N : ℕ} {m : ℝ} (hN : 1 ≤ N) (hm : 0 < m)
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N m (f n))
    (hradial : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal m) (lebesgue N) ∧ localLq m rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  choose U hanti hnonneg hrepr using hradial
  have hbound (r : ℝ) (hr : 0 < r) : ∃ C : ℝ, ∀ n, U n r ≤ C :=
    ⟨radialEnvelope N m r, fun n =>
      ((hclass n).radial_envelopes hN hm (hanti n) (hnonneg n) (hrepr n) r hr).1⟩
  obtain ⟨sigma, hsigma, F, hFanti, hFnonneg, hcountable, hlim⟩ :=
    positive_radius_helly_subsequence hanti hnonneg hbound
  let rho : Profile N := OriginalRearrangement.radialRepresentative (N := N) F
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have heq : ∀ᵐ x ∂lebesgue N, ∀ n, f n x =
      OriginalRearrangement.radialRepresentative (N := N) (U n) x := ae_all_iff.2 hrepr
  have hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x)) := by
    filter_upwards [hne, heq, ae_norm_not_mem_countable hN hcountable] with x hxne hxeq hxgood
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
      by_contra hn
      exact hxgood ⟨hxpos, hn⟩
    have hlocal := hlim ‖x‖ hxpos hc
    have hvalue (n : ℕ) : U (sigma n) ‖x‖ = f (sigma n) x := by
      simpa only [OriginalRearrangement.radialRepresentative, if_neg hxne] using (hxeq (sigma n)).symm
    have htarget : rho x = F ‖x‖ := by
      simp only [rho, OriginalRearrangement.radialRepresentative, if_neg hxne]
    rw [htarget]
    exact hlocal.congr hvalue
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hclass (sigma n)).memLp_two.aestronglyMeasurable) hpoint
  have hfatou_m := power_moment_fatou hm
    (fun n => (hclass (sigma n)).memLp_m) (fun n => (hclass (sigma n)).moment_m) hpoint
  have hmem2 (n : ℕ) : MemLp (f (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using (hclass (sigma n)).memLp_two
  have hmom2 (n : ℕ) : localLq 2 (f (sigma n)) = 1 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using (hclass (sigma n)).moment_two
  have hfatou_two := power_moment_fatou (by norm_num : (0 : ℝ) < 2) hmem2 hmom2 hpoint
  refine ⟨sigma, hsigma, rho, ⟨F, hFanti, hFnonneg, EventuallyEq.rfl⟩,
    Eventually.of_forall (OriginalRearrangement.radialRepresentative_nonnegative hFnonneg),
    hmeas, hpoint, hfatou_m.1, hfatou_m.2, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using hfatou_two.1
  · simpa only [localLq, absPow, Real.rpow_two, massL2] using hfatou_two.2

set_option maxHeartbeats 3000000 in
/-- All original ground choices are consumed, not one normalized branch.
No alpha convergence is needed for this initial extraction alone. -/
theorem every_original_ground_ae_subsequence {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N) ∧ localLq (2 / p) rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 :=
  centered_density_sequence_ae_subsequence (m := 2 / p)
    (f := fun n => centeredNormalizedDensity N p (alpha n) (u n))
    hN (div_pos two_pos (lt_trans zero_lt_one hp))
    (fun n => every_original_centered_density_class (hu n))
    (fun n => every_original_centered_density_radial (hu n))

end TfcTf000.CriticalProfile
end S02

section S03
/-!
# The actual common moments of every original nearby ground

F043 / TF008, all-ground-state-compactness Section 3, (3.2) and (3.3).
The original Nehari identity and Pohozaev cost balance are reused. The
previously constructed full-real sharp constant supplies the actual common
values without an existence or chosen-ground premise. Their continuity at
two gives a window before every alpha and every original own-P ground.
Fixed-parameter equality between two grounds is already paid and is not
re-proved. No radiality, fixed mass, branch entry or compactness is assumed.
-/

open Filter
open scoped Topology

namespace TfcTf000.NearNewtonGroundMoments

open TfcTf000.AlphaZero TfcTf000.NearNewtonParameters TfcTf000.NearNewtonSharpConstant

def kappa (N : ℕ) (p q alpha : ℝ) : ℝ :=
  q * ((N : ℝ) * p - (N : ℝ) - alpha) /
    (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p)

def commonMass (N : ℕ) (p q alpha : ℝ) : ℝ :=
  ((1 + kappa N p q alpha) /
    (sharpConstant N p q alpha *
      kappa N p q alpha ^ localExponent (nearParameters N p q alpha))) ^
        ((N : ℝ) / alpha)

def commonLocal (N : ℕ) (p q alpha : ℝ) : ℝ :=
  kappa N p q alpha * commonMass N p q alpha

def commonInteraction (N : ℕ) (p q alpha : ℝ) : ℝ :=
  commonMass N p q alpha + commonLocal N p q alpha

theorem kappa_pos {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    0 < kappa N p q alpha := by
  have hNp : (N : ℝ) + alpha < p * (N : ℝ) :=
    (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  have hqNp : 2 * (N : ℝ) * p < q * ((N : ℝ) + alpha) :=
    (div_lt_iff₀ hp.N_add_alpha_pos).mp hp.2.2.2.2
  unfold kappa
  apply div_pos (mul_pos hp.q_pos (by nlinarith only [hNp]))
  exact sub_pos.mpr hqNp

/-- The actual equation and original constraint pay the generic-p ratio. -/
theorem ground_localLq_eq_kappa {N : ℕ} {p q alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (nearParameters N p q alpha) u) :
    localLq q u = kappa N p q alpha * massL2 u := by
  have hp := hu.isAdmissible
  have hp0 : 0 < p := hp.p_pos
  have hq0 : 0 < q := hp.q_pos
  have hden : 0 < q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p :=
    sub_pos.mpr ((div_lt_iff₀ hp.N_add_alpha_pos).mp hp.2.2.2.2)
  have hcost : (N : ℝ) * (massL2 u / 2 + localLq q u / q) =
      ((N : ℝ) + alpha) * interaction (nearParameters N p q alpha) u / (2 * p) :=
    hu.isPohozaevCompetitor.cost_balance
  have hneh : interaction (nearParameters N p q alpha) u = massL2 u + localLq q u :=
    hu.isSolution.nehari hp
  have hclear : (N : ℝ) * p * q * massL2 u +
      2 * (N : ℝ) * p * localLq q u =
        q * ((N : ℝ) + alpha) * interaction (nearParameters N p q alpha) u := by
    field_simp [hp0.ne', hq0.ne'] at hcost
    nlinarith only [hcost]
  rw [hneh] at hclear
  have hbalance : (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) * localLq q u =
      q * ((N : ℝ) * p - (N : ℝ) - alpha) * massL2 u := by
    nlinarith only [hclear]
  unfold kappa
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hden.ne').mpr
  nlinarith only [hbalance]

theorem common_moments_pos {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    0 < commonMass N p q alpha ∧ 0 < commonLocal N p q alpha ∧
      0 < commonInteraction N p q alpha := by
  have hk : 0 < kappa N p q alpha := kappa_pos hp
  have hC : 0 < sharpConstant N p q alpha := sharpConstant_pos hp
  have hbase : 0 < (1 + kappa N p q alpha) /
      (sharpConstant N p q alpha *
        kappa N p q alpha ^ localExponent (nearParameters N p q alpha)) :=
    div_pos (by linarith) (mul_pos hC (Real.rpow_pos_of_pos hk _))
  have hA : 0 < commonMass N p q alpha := Real.rpow_pos_of_pos hbase _
  have hB : 0 < commonLocal N p q alpha := mul_pos hk hA
  exact ⟨hA, hB, add_pos hA hB⟩

/-- These are the literal source values, for every full-real original ground. -/
theorem ground_moments_eq_common {N : ℕ} {p q alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (nearParameters N p q alpha) u) :
    massL2 u = commonMass N p q alpha ∧
      localLq q u = commonLocal N p q alpha ∧
      interaction (nearParameters N p q alpha) u = commonInteraction N p q alpha := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  let A : ℝ := massL2 u
  let k : ℝ := kappa N p q alpha
  let a : ℝ := massExponent (nearParameters N p q alpha)
  let b : ℝ := localExponent (nearParameters N p q alpha)
  let C : ℝ := sharpConstant N p q alpha
  have hA : 0 < A := had.massL2_pos hnz
  have hk : 0 < k := kappa_pos hp
  have hC : 0 < C := sharpConstant_pos hp
  have hN0 : 0 < (N : ℝ) := hp.N_pos_real
  have halpha : 0 < alpha := hp.alpha_pos
  have hB : localLq q u = k * A := ground_localLq_eq_kappa hu
  have hneh : interaction (nearParameters N p q alpha) u = A + localLq q u :=
    hu.isSolution.nehari hp
  have hD : interaction (nearParameters N p q alpha) u = (1 + k) * A := by
    rw [hB] at hneh
    nlinarith only [hneh]
  have hprod : C * (A ^ a * (k * A) ^ b) = (1 + k) * A := by
    have hQ := ground_quotient_eq_sharpConstant hu
    change interaction (nearParameters N p q alpha) u /
      momentProduct (nearParameters N p q alpha) u = C at hQ
    have hclear := (div_eq_iff (momentProduct_pos had hp.q_pos hnz).ne').mp hQ
    change interaction (nearParameters N p q alpha) u =
      C * (A ^ a * localLq q u ^ b) at hclear
    rw [hB, hD] at hclear
    exact hclear.symm
  have hsum : a + b = 1 + alpha / (N : ℝ) := by
    have he := exponents_dilation hp
    change (N : ℝ) * (a + b) = (N : ℝ) + alpha at he
    field_simp [hN0.ne']
    nlinarith only [he]
  have hpowers : A ^ a * (k * A) ^ b = k ^ b * A ^ (1 + alpha / (N : ℝ)) := by
    rw [Real.mul_rpow hk.le hA.le]
    calc
      A ^ a * (k ^ b * A ^ b) = k ^ b * (A ^ a * A ^ b) := by ring
      _ = k ^ b * A ^ (a + b) := by rw [Real.rpow_add hA]
      _ = _ := by rw [hsum]
  rw [hpowers, Real.rpow_add hA 1 (alpha / (N : ℝ)), Real.rpow_one] at hprod
  have hcancel : C * k ^ b * A ^ (alpha / (N : ℝ)) = 1 + k := by
    apply mul_right_cancel₀ hA.ne'
    calc
      (C * k ^ b * A ^ (alpha / (N : ℝ))) * A =
          C * (k ^ b * (A * A ^ (alpha / (N : ℝ)))) := by ring
      _ = (1 + k) * A := hprod
  have hden : 0 < C * k ^ b := mul_pos hC (Real.rpow_pos_of_pos hk _)
  have hpower : A ^ (alpha / (N : ℝ)) = (1 + k) / (C * k ^ b) := by
    apply (eq_div_iff hden.ne').mpr
    exact (mul_comm _ _).trans hcancel
  have hexp : alpha / (N : ℝ) * ((N : ℝ) / alpha) = 1 := by
    field_simp [hN0.ne', halpha.ne'] <;> ring
  have hMass : massL2 u = commonMass N p q alpha := by
    change A = ((1 + k) / (C * k ^ b)) ^ ((N : ℝ) / alpha)
    calc
      A = A ^ (alpha / (N : ℝ) * ((N : ℝ) / alpha)) := by rw [hexp, Real.rpow_one]
      _ = (A ^ (alpha / (N : ℝ))) ^ ((N : ℝ) / alpha) :=
        Real.rpow_mul hA.le _ _
      _ = _ := by rw [hpower]
  have hLocal : localLq q u = commonLocal N p q alpha := by
    change localLq q u = k * commonMass N p q alpha
    rw [← hMass]
    exact hB
  have hNehari : interaction (nearParameters N p q alpha) u = massL2 u + localLq q u :=
    hu.isSolution.nehari hp
  exact ⟨hMass, hLocal, by simpa only [commonInteraction, hMass, hLocal] using hNehari⟩

theorem common_moments_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ContinuousAt (fun alpha : ℝ => commonMass N p q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonLocal N p q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonInteraction N p q alpha) 2 := by
  have hp2 := newton_admissible hN hpLower hq
  have hk2 : 0 < kappa N p q 2 := kappa_pos hp2
  have hC2 : 0 < sharpConstant N p q 2 := sharpConstant_pos hp2
  have hden : q * ((N : ℝ) + 2) - 2 * (N : ℝ) * p ≠ 0 := by
    have h : 2 * (N : ℝ) * p < q * ((N : ℝ) + 2) :=
      (div_lt_iff₀ hp2.N_add_alpha_pos).mp hq
    exact (sub_pos.mpr h).ne'
  have hk : ContinuousAt (fun alpha : ℝ => kappa N p q alpha) 2 := by
    change ContinuousAt (fun alpha : ℝ => q * ((N : ℝ) * p - (N : ℝ) - alpha) /
      (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p)) 2
    exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sub continuousAt_const) hden
  have hb : ContinuousAt (fun alpha : ℝ => localExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2 * ((N : ℝ) * (p - 1) - alpha) / ((N : ℝ) * (q - 2))) 2
    fun_prop
  have hC := sharpConstant_continuousAt_two hN hpLower hpUpper hq
  have hkb : ContinuousAt (fun alpha : ℝ =>
      kappa N p q alpha ^ localExponent (nearParameters N p q alpha)) 2 :=
    hk.rpow hb (Or.inl hk2.ne')
  have hprod : 0 < sharpConstant N p q 2 *
      kappa N p q 2 ^ localExponent (nearParameters N p q 2) :=
    mul_pos hC2 (Real.rpow_pos_of_pos hk2 _)
  have hbase : ContinuousAt (fun alpha : ℝ =>
      (1 + kappa N p q alpha) /
        (sharpConstant N p q alpha *
          kappa N p q alpha ^ localExponent (nearParameters N p q alpha))) 2 :=
    (continuousAt_const.add hk).div (hC.mul hkb) hprod.ne'
  have hbasePos : 0 < (1 + kappa N p q 2) /
      (sharpConstant N p q 2 * kappa N p q 2 ^ localExponent (nearParameters N p q 2)) :=
    div_pos (by linarith) hprod
  have hExponent : ContinuousAt (fun alpha : ℝ => (N : ℝ) / alpha) 2 :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have hMass : ContinuousAt (fun alpha : ℝ => commonMass N p q alpha) 2 :=
    hbase.rpow hExponent (Or.inl hbasePos.ne')
  have hLocal : ContinuousAt (fun alpha : ℝ => commonLocal N p q alpha) 2 := hk.mul hMass
  exact ⟨hMass, hLocal, hMass.add hLocal⟩

/-- One original parameter window precedes every ground-state choice. -/
theorem exists_ground_moment_bounds_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          lower ≤ massL2 u ∧ massL2 u ≤ upper ∧
          lower ≤ localLq q u ∧ localLq q u ≤ upper ∧
          lower ≤ interaction (nearParameters N p q alpha) u ∧
          interaction (nearParameters N p q alpha) u ≤ upper := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hA2, hB2, hD2⟩ := common_moments_pos hp2
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  let lower : ℝ := min (commonMass N p q 2 / 2)
    (min (commonLocal N p q 2 / 2) (commonInteraction N p q 2 / 2))
  let upper : ℝ := 2 * (commonMass N p q 2 + commonLocal N p q 2 + commonInteraction N p q 2)
  have hlower : 0 < lower := lt_min (half_pos hA2) (lt_min (half_pos hB2) (half_pos hD2))
  have hupper : 0 < upper := by dsimp only [upper]; linarith
  have hlA : lower < commonMass N p q 2 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hlB : lower < commonLocal N p q 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hlD : lower < commonInteraction N p q 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have huA : commonMass N p q 2 < upper := by dsimp only [upper]; linarith
  have huB : commonLocal N p q 2 < upper := by dsimp only [upper]; linarith
  have huD : commonInteraction N p q 2 < upper := by dsimp only [upper]; linarith
  have hAn : ∀ᶠ alpha : ℝ in 𝓝 2,
      lower < commonMass N p q alpha ∧ commonMass N p q alpha < upper :=
    hAc.tendsto.eventually (Ioo_mem_nhds hlA huA)
  have hBn : ∀ᶠ alpha : ℝ in 𝓝 2,
      lower < commonLocal N p q alpha ∧ commonLocal N p q alpha < upper :=
    hBc.tendsto.eventually (Ioo_mem_nhds hlB huB)
  have hDn : ∀ᶠ alpha : ℝ in 𝓝 2,
      lower < commonInteraction N p q alpha ∧ commonInteraction N p q alpha < upper :=
    hDc.tendsto.eventually (Ioo_mem_nhds hlD huD)
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible ∧
      lower < commonMass N p q alpha ∧ commonMass N p q alpha < upper ∧
      lower < commonLocal N p q alpha ∧ commonLocal N p q alpha < upper ∧
      lower < commonInteraction N p q alpha ∧ commonInteraction N p q alpha < upper} ∈ 𝓝 2 := by
    filter_upwards [eventually_admissible_near_two hN hpLower hq, hAn, hBn, hDn]
      with alpha ha hA hB hD
    exact ⟨ha, hA.1, hA.2, hB.1, hB.2, hD.1, hD.2⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, lower, upper, hepsilon, hlower, hupper, ?_⟩
  intro alpha halpha
  have ha := hball (Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha))
  refine ⟨ha.1, ?_⟩
  intro u hu
  obtain ⟨hA, hB, hD⟩ := ground_moments_eq_common hu
  rw [hA, hB, hD]
  exact ⟨ha.2.1.le, ha.2.2.1.le, ha.2.2.2.1.le, ha.2.2.2.2.1.le,
    ha.2.2.2.2.2.1.le, ha.2.2.2.2.2.2.le⟩

end TfcTf000.NearNewtonGroundMoments
end S03

section S04
/-!
# The actual signed nonlinear Gamma map and its joint derivative

F043 / TF008, weighted-map Section 3. This composes the passed signed C1
Nemytskii map with the passed literal Gamma convolution. The physical
formula and its bounded real derivative are conclusions. Only kernel alpha
varies in the parameter family; params fixes the original p and q. Joint
continuity uses the proved operator-norm parameter bound. No alpha
derivative, positive open cone or all-ground capture is assumed.
-/


open Set Filter
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonNonlinearMap

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NearNewtonNemytskii
open TfcTf000.NearNewtonRieszMap TfcTf000.NearNewtonRieszParameter
open TfcTf000.NewtonSourceAsymptotics TfcTf000.SmallSetInteraction

variable {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2)
variable (sigma : ℝ) (hs : 0 ≤ sigma)

section FixedAlpha

variable {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (params.N : ℝ))
variable (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
variable (hσ : sigma + alpha ≤ (params.N : ℝ))

/-- Original signed T_alpha(V)=I_alpha*F(V) in the unchanged weighted space. -/
def nonlinearMap (V : WeightedRadial params.N sigma) : WeightedRadial params.N sigma :=
  rieszMap (sigma := sigma) hp.1 ha haN hd hσ (nemytskii params hp hp2 sigma hs V)

/-- The actual real bounded derivative candidate; no differentiability premise. -/
def nonlinearDerivative (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
  (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).comp
    (derivativeMap params hp hp2 sigma hs V)

theorem physical_nonlinearMap (V : WeightedRadial params.N sigma) :
    physical sigma (nonlinearMap hp hp2 sigma hs ha haN hd hσ V) =
      densityPotential params.N alpha (fun x => signedReaction params (physical sigma V x)) := by
  unfold nonlinearMap
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_nemytskii hp hp2 sigma hs V x

theorem physical_nonlinearDerivative (V Z : WeightedRadial params.N sigma) :
    physical sigma (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ V Z) =
      densityPotential params.N alpha
        (fun x => signedReactionDerivative params (physical sigma V x) * physical sigma Z x) := by
  change physical sigma (rieszMap (sigma := sigma) hp.1 ha haN hd hσ
    (derivativeMap params hp hp2 sigma hs V Z)) = _
  rw [physical_rieszMap]
  congr 1
  funext x
  exact physical_derivativeMap hp hp2 sigma hs V Z x

theorem nonlinearMap_hasFDerivAt (V : WeightedRadial params.N sigma) :
    HasFDerivAt (nonlinearMap hp hp2 sigma hs ha haN hd hσ)
      (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (nemytskii_hasFDerivAt hp hp2 sigma hs V).isLittleOTVS
  have hmap := (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).isBigOTVS_comp
    (f := fun W : WeightedRadial params.N sigma =>
      nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, nonlinearMap, nonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

/-- C1 holds on all real inputs, including zero and negative physical levels. -/
theorem nonlinearMap_contDiff_one :
    ContDiff ℝ 1 (nonlinearMap hp hp2 sigma hs ha haN hd hσ) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨nonlinearDerivative hp hp2 sigma hs ha haN hd hσ, ?_,
    nonlinearMap_hasFDerivAt hp hp2 sigma hs ha haN hd hσ⟩
  change Continuous (fun V : WeightedRadial params.N sigma =>
    (rieszMap (sigma := sigma) hp.1 ha haN hd hσ).comp
      (derivativeMap params hp hp2 sigma hs V))
  exact continuous_const.clm_comp (derivativeMap_continuous hp hp2 sigma hs)

end FixedAlpha

/-- One parameter family of the literal operators on a fixed middle interval. -/
def parameterRieszMap {N : ℕ} (hN : 1 ≤ N) {a c e b d sigma : ℝ}
    (ha : 0 < a) (hac : a < c) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < d) (hσ : sigma + b ≤ (N : ℝ))
    (alpha : Icc c e) : WeightedRadial N d →L[ℝ] WeightedRadial N sigma :=
  intervalRieszMap (sigma := sigma) hN ha hbN hd hσ alpha
    ⟨hac.le.trans alpha.property.1, alpha.property.2.trans heb.le⟩

/-- The already proved real operator-norm Lipschitz estimate pays continuity. -/
theorem parameterRieszMap_continuous {N : ℕ} (hN : 1 ≤ N) {a c e b d sigma : ℝ}
    (ha : 0 < a) (hac : a < c) (hce : c ≤ e) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < d) (hσ : sigma + b ≤ (N : ℝ)) :
    Continuous (parameterRieszMap hN ha hac heb hbN hd hσ) := by
  obtain ⟨C, hC, hbound⟩ := rieszMap_parameter_lipschitz hN ha hac hce heb hbN hd hσ
  let lipConstant : NNReal := NNReal.mk C hC
  have hLip : LipschitzWith lipConstant (parameterRieszMap hN ha hac heb hbN hd hσ) := by
    apply LipschitzWith.of_dist_le_mul
    intro alpha beta
    simpa only [lipConstant, parameterRieszMap, dist_eq_norm, Subtype.dist_eq,
      Real.dist_eq, Real.norm_eq_abs, NNReal.coe_mk] using
      hbound alpha alpha.property beta beta.property
  exact hLip.continuous

section ParameterWindow

variable {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (heb : e < b)
variable (hbN : b < (params.N : ℝ))
variable (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
variable (hσ : sigma + b ≤ (params.N : ℝ))

/-- Only alpha changes; the original reaction and the shared weight are fixed. -/
def parameterNonlinearMap (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma :=
  parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ alpha
    (nemytskii params hp hp2 sigma hs V)

def parameterNonlinearDerivative (alpha : Icc c e) (V : WeightedRadial params.N sigma) :
    WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
  (parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ alpha).comp
    (derivativeMap params hp hp2 sigma hs V)

/-- Actual joint continuity of the nonlinear map, in the original weighted norm. -/
theorem parameterNonlinearMap_joint_continuous (hce : c ≤ e) :
    Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ z.1 z.2) := by
  change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
    parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ z.1
      (nemytskii params hp hp2 sigma hs z.2))
  exact ((parameterRieszMap_continuous hp.1 ha hac hce heb hbN hd hσ).comp continuous_fst).clm_apply
    ((nemytskii_contDiff_one hp hp2 sigma hs).continuous.comp continuous_snd)

/-- Joint continuity is in bounded derivative norm, not merely pointwise. -/
theorem parameterNonlinearDerivative_joint_continuous (hce : c ≤ e) :
    Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
      parameterNonlinearDerivative hp hp2 sigma hs ha hac heb hbN hd hσ z.1 z.2) := by
  change Continuous (fun z : Icc c e × WeightedRadial params.N sigma =>
    (parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ z.1).comp
      (derivativeMap params hp hp2 sigma hs z.2))
  exact ((parameterRieszMap_continuous hp.1 ha hac hce heb hbN hd hσ).comp continuous_fst).clm_comp
    ((derivativeMap_continuous hp hp2 sigma hs).comp continuous_snd)

/-- The full real unknown derivative of the exact parameter family. -/
theorem parameterNonlinearMap_hasFDerivAt (alpha : Icc c e)
    (V : WeightedRadial params.N sigma) :
    HasFDerivAt (parameterNonlinearMap hp hp2 sigma hs ha hac heb hbN hd hσ alpha)
      (parameterNonlinearDerivative hp hp2 sigma hs ha hac heb hbN hd hσ alpha V) V := by
  apply HasFDerivAt.of_isLittleOTVS
  have hrem := (nemytskii_hasFDerivAt hp hp2 sigma hs V).isLittleOTVS
  have hmap := (parameterRieszMap (sigma := sigma) hp.1 ha hac heb hbN hd hσ alpha).isBigOTVS_comp
    (f := fun W : WeightedRadial params.N sigma =>
      nemytskii params hp hp2 sigma hs W - nemytskii params hp hp2 sigma hs V -
        derivativeMap params hp hp2 sigma hs V (W - V)) (l := 𝓝 V)
  exact (hmap.trans_isLittleOTVS hrem).congr_left (fun W => by
    simp only [Function.comp_def, parameterNonlinearMap, parameterNonlinearDerivative,
      ContinuousLinearMap.comp_apply, map_sub])

end ParameterWindow

end TfcTf000.NearNewtonNonlinearMap
end S04
