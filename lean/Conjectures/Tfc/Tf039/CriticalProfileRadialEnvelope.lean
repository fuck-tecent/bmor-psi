import Conjectures.Tfc.Tf039.CriticalProfileGroundNormalization
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual two-moment radial envelopes and null exceptional radii

F042 / TF029, original (1.3) and Section 3. The pointwise positive-radius
bounds are obtained from the literal ball volume and the actual power
integrals. No pointwise bound at the origin is imposed. A countable set
of radii pulls back to a null set of Euclidean spheres for EVERY N >= 1.
These are the missing inputs to the already staged real-radius Helly
selection; extraction and strong convergence are separate consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- The actual Euclidean ball volume, with the original unit-ball constant. -/
theorem ball_real_eq {N : ℕ} {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) =
      R ^ N * AlphaZero.unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), AlphaZero.unitVolume]
    using congrArg ENNReal.toReal h

/-- Formula (1.3), written using the literal positive finite ball volume. -/
def radialEnvelope (N : ℕ) (r R : ℝ) : ℝ :=
  (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

theorem ball_real_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  rw [ball_real_eq hR]
  exact mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)

/-- Monotonicity pays a lower bound on the ACTUAL power integral on B_R.
Null representatives and the exceptional origin are handled explicitly. -/
theorem radial_power_integral_bound {N : ℕ} {r R : ℝ} {rho : Profile N}
    {U : ℝ → ℝ} (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) ≤ localLq r rho := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hp : Integrable (absPow r rho) (lebesgue N) := by
    change Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : Space N => U R ^ r)
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    integrableOn_const measure_ball_lt_top.ne
  have hi := hc.integrable_indicator measurableSet_ball
  have hpoint : (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) ≤ᵐ[lebesgue N]
      absPow r rho := by
    filter_upwards [hne, hrepr] with x hxne hxrep
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · rw [indicator_of_mem hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [absPow, hxrep, OriginalRearrangement.radialRepresentative, if_neg hxne,
        abs_of_nonneg (hnonneg _ hxpos)]
      exact Real.rpow_le_rpow (hnonneg _ hR) (hanti hxpos hR hxR.le) hr.le
    · rw [indicator_of_notMem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
  calc
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) =
        ∫ x, (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) x ∂lebesgue N := by
      rw [integral_indicator_const (U R ^ r) measurableSet_ball, smul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∫ x, absPow r rho x ∂lebesgue N := integral_mono_ae hi hp hpoint
    _ = localLq r rho := rfl

/-- Finite power integral at most one gives the literal original envelope. -/
theorem radial_le_envelope {N : ℕ} {r R : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N)) (hmoment : localLq r rho ≤ 1)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ≤ radialEnvelope N r R := by
  have hvol := ball_real_pos (N := N) hR
  have hpower : U R ^ r ≤ 1 / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).2 ((radial_power_integral_bound hN hr hR hmem hanti hnonneg hrepr).trans hmoment)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnonneg R hR) r) hpower
    (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (hnonneg R hR) hr.ne',
    ball_real_eq hR, radialEnvelope] using hroot

/-- BOTH bounds in (1.3), retaining the whole 0 < m < 2 range. -/
theorem DensityClass.radial_envelopes {N : ℕ} {m : ℝ} {rho : Profile N} {U : ℝ → ℝ}
    (hrho : DensityClass N m rho) (hN : 1 ≤ N) (hm : 0 < m)
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N m R ∧ U R ≤ radialEnvelope N 2 R := by
  intro R hR
  constructor
  · exact radial_le_envelope hN hm hR hrho.memLp_m hrho.moment_m.le hanti hnonneg hrepr
  · apply radial_le_envelope hN (by norm_num) hR
      (show MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) by simpa using hrho.memLp_two)
      _ hanti hnonneg hrepr
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.moment_two.le

/-- Every original state supplies the same source envelope, without selecting
one favorable state or assuming finite-alpha existence. -/
theorem every_original_ground_radial_envelopes {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hp : 1 < p) (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ R : ℝ, 0 < R → 0 ≤ U R) ∧
      centeredNormalizedDensity N p alpha u =ᵐ[lebesgue N]
        OriginalRearrangement.radialRepresentative (N := N) U ∧
      ∀ R : ℝ, 0 < R → U R ≤ radialEnvelope N (2 / p) R ∧ U R ≤ radialEnvelope N 2 R := by
  obtain ⟨U, hanti, hnonneg, hrepr⟩ := every_original_centered_density_radial hu
  have hclass := every_original_centered_density_class hu
  refine ⟨U, hanti, hnonneg, hrepr, ?_⟩
  exact hclass.radial_envelopes hu.isAdmissible.1 (div_pos two_pos (lt_trans zero_lt_one hp))
    hanti hnonneg hrepr

/-- A countable exceptional set of radial discontinuities is genuinely null
in the original spatial Lebesgue measure, including N = 1. -/
theorem countable_radii_null {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    lebesgue N ((fun x : Space N => ‖x‖) ⁻¹' E) = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hset : ((fun x : Space N => ‖x‖) ⁻¹' E) =
      ⋃ r ∈ E, Metric.sphere (0 : Space N) r := by
    ext x
    simp only [mem_preimage, mem_iUnion, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      exact ⟨‖x‖, hx, rfl⟩
    · rintro ⟨r, hr, hx⟩
      rw [hx]
      exact hr
  rw [hset]
  exact (measure_biUnion_null_iff hE).2 (fun r _ => Measure.addHaar_sphere (lebesgue N) 0 r)

theorem ae_norm_not_mem_countable {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    ∀ᵐ x ∂lebesgue N, ‖x‖ ∉ E :=
  measure_eq_zero_iff_ae_notMem.mp (countable_radii_null hN hE)

end TfcTf000.CriticalProfile
