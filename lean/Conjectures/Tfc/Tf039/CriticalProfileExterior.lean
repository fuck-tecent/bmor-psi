import Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
