import Conjectures.Tfc.Tf010.CriticalProfileHelly
import Conjectures.Tfc.Tf010.CriticalProfileRadialEnvelope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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

noncomputable section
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
      apply (((hclass n).memLp_two.aestronglyMeasurable.sub hrho_two.aestronglyMeasurable).norm.pow 2).congr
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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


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

noncomputable section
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
  centered_density_sequence_ae_subsequence (f := fun i => centeredNormalizedDensity N p (alpha i) (u i)) hN (div_pos two_pos (lt_trans zero_lt_one hp))
    (fun n => every_original_centered_density_class (hu n))
    (fun n => every_original_centered_density_radial (hu n))

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual original radial compactness consumer away from the origin

F042 / TF029, Section 3 through (3.3). The spatial AE and Fatou extraction
and the integrable radial exterior envelope are composed on the SAME
subsequence. Every hypothesis of the exterior DCT is paid by these actual
outputs and the sequence's original unit moments. Possible loss at zero
is retained; no unit limit moment or global strong convergence is asserted.
Original existence and the fixed-translation concentration contradiction
remain separate original obligations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

/-- Actual common-subsequence compactness outside EVERY positive core. -/
theorem centered_density_sequence_exterior_subsequence {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hm2 : m < 2)
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N m (f n))
    (hradial : ∀ n, CenteredRadial (f n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun n => f (sigma n) x) atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal m) (lebesgue N) ∧ localLq m rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ delta : ℝ, 0 < delta →
        Tendsto (fun n => exteriorL2Error delta (f (sigma n)) rho) atTop (𝓝 0) := by
  obtain ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo⟩ :=
    centered_density_sequence_ae_subsequence hN hm hclass hradial
  refine ⟨sigma, hsigma, rho, hrho_radial, hrho_nonnegative, hrho_measurable,
    hpoint, hrho_m, hAm, hrho_two, hAtwo, ?_⟩
  intro delta hdelta
  exact radial_exterior_l2_tendsto hN hm hm2
    (fun n => hclass (sigma n)) (fun n => hradial (sigma n))
    hrho_m hAm hrho_two hrho_radial hpoint hdelta

/-- The literal centered/gauged density of EVERY supplied original ground
choice has this common subsequence. No selected branch or limit is supplied. -/
theorem every_original_ground_exterior_subsequence {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ rho : Profile N,
      CenteredRadial rho ∧ NonnegativeAE rho ∧ AEStronglyMeasurable rho (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto
        (fun n => centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n)) x)
        atTop (𝓝 (rho x))) ∧
      MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N) ∧ localLq (2 / p) rho ≤ 1 ∧
      MemLp rho 2 (lebesgue N) ∧ massL2 rho ≤ 1 ∧
      ∀ delta : ℝ, 0 < delta → Tendsto
        (fun n => exteriorL2Error delta
          (centeredNormalizedDensity N p (alpha (sigma n)) (u (sigma n))) rho)
        atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hm2 : 2 / p < (2 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  exact centered_density_sequence_exterior_subsequence (f := fun i => centeredNormalizedDensity N p (alpha i) (u i)) hN (div_pos two_pos hp0) hm2
    (fun n => every_original_centered_density_class (hu n))
    (fun n => every_original_centered_density_radial (hu n))

end TfcTf000.CriticalProfile
end
end
