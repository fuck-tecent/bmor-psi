import Conjectures.Tfc.Tf000.RieszSplitLp
import Conjectures.Tfc.Tf010.AlphaZeroQuotient
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Whole-space normalized moments and the actual scalar deficit

F040, source Sections 2 and 4. These estimates apply on the actual infinite
Euclidean measure, with integrability from the original L2/Lq domain. The
root-approved near/far adaptation uses the fixed interior exponent 2p.
The genuine normalization consumer supplies both unit moments from every
original ground; they are not additional state assumptions.

At q=2p the density |w|^p has unit m=2/p and L2 moments. For p>=2 its
L1 estimate uses interpolation of the original ROOT moments, not a
quasi-Banach Young inequality or an assumed compact support.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.AlphaZero

def interpolationWeight (q s : ℝ) : ℝ := (q - s) / (q - 2)

def scalarDeficit (q s v : ℝ) : ℝ :=
  interpolationWeight q s * v ^ 2 + (1 - interpolationWeight q s) * v ^ q - v ^ s

theorem interpolationWeight_nonneg {q s : ℝ} (hq : 2 < q) (hsq : s ≤ q) :
    0 ≤ interpolationWeight q s :=
  div_nonneg (sub_nonneg.mpr hsq) (sub_pos.mpr hq).le

theorem interpolationWeight_le_one {q s : ℝ} (hq : 2 < q) (hs : 2 ≤ s) :
    interpolationWeight q s ≤ 1 := by
  unfold interpolationWeight
  rw [div_le_one (sub_pos.mpr hq)]
  linarith

theorem interpolationWeight_balance {q s : ℝ} (hq : 2 < q) :
    2 * interpolationWeight q s + q * (1 - interpolationWeight q s) = s := by
  unfold interpolationWeight
  field_simp [(sub_pos.mpr hq).ne'] <;> ring

theorem power_interpolation_bound {q s v : ℝ} (hq : 2 < q) (hs : 2 ≤ s)
    (hsq : s ≤ q) (hv : 0 ≤ v) :
    v ^ s ≤ interpolationWeight q s * v ^ 2 +
      (1 - interpolationWeight q s) * v ^ q := by
  have ht := interpolationWeight_nonneg hq hsq
  have htc : 0 ≤ 1 - interpolationWeight q s :=
    sub_nonneg.mpr (interpolationWeight_le_one hq hs)
  have hgm := Real.geom_mean_le_arith_mean2_weighted ht htc
    (sq_nonneg v) (Real.rpow_nonneg hv q) (by ring :
      interpolationWeight q s + (1 - interpolationWeight q s) = 1)
  have hfactor : (v ^ 2) ^ interpolationWeight q s *
      (v ^ q) ^ (1 - interpolationWeight q s) = v ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv, ← Real.rpow_mul hv]
    rw [← Real.rpow_add_of_nonneg hv (mul_nonneg (by norm_num) ht)
      (mul_nonneg (le_trans (by norm_num) hq.le) htc)]
    norm_num only [Nat.cast_ofNat]
    rw [interpolationWeight_balance hq]
  rw [hfactor] at hgm
  exact hgm

theorem scalarDeficit_nonneg {q s v : ℝ} (hq : 2 < q) (hs : 2 ≤ s)
    (hsq : s ≤ q) (hv : 0 ≤ v) : 0 ≤ scalarDeficit q s v :=
  sub_nonneg.mpr (power_interpolation_bound hq hs hsq hv)

theorem power_moment_interpolation {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    localLq s u ≤ interpolationWeight params.q s * massL2 u +
      (1 - interpolationWeight params.q s) * localLq params.q u := by
  have hi := hu.absPow_integrable_between hp hs hsq
  have hqint : Integrable (fun x => |u x| ^ params.q) (lebesgue params.N) :=
    (hu.localLq_integrable hp.q_pos).congr (Filter.Eventually.of_forall fun x => rfl)
  have hmajorant : Integrable (fun x => interpolationWeight params.q s * |u x| ^ 2 +
      (1 - interpolationWeight params.q s) * |u x| ^ params.q) (lebesgue params.N) :=
    ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
      (hqint.const_mul (1 - interpolationWeight params.q s))).congr
        (Filter.Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hi hmajorant (Filter.Eventually.of_forall fun x =>
    power_interpolation_bound hp.q_gt_two hs hsq (abs_nonneg (u x)))
  rw [integral_add (hu.massL2_integrable.const_mul (interpolationWeight params.q s))
    (hqint.const_mul (1 - interpolationWeight params.q s)),
    integral_const_mul, integral_const_mul] at hle
  simpa only [localLq, massL2, absPow] using hle

theorem normalized_power_moment_le_one {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    localLq s u ≤ 1 := by
  have h := power_moment_interpolation hp hu hs hsq
  rw [hA, hB] at h
  linarith

theorem scalarDeficit_integrable {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) :
    Integrable (fun x => scalarDeficit params.q s |u x|) (lebesgue params.N) :=
  ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
    ((hu.localLq_integrable hp.q_pos).const_mul (1 - interpolationWeight params.q s))).sub
      (hu.absPow_integrable_between hp hs hsq)

/-- The source deficit is an actual integral, not an assumed error budget. -/
theorem scalarDeficit_integral {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    (∫ x, scalarDeficit params.q s |u x| ∂lebesgue params.N) = 1 - localLq s u := by
  have hqint : Integrable (fun x => |u x| ^ params.q) (lebesgue params.N) :=
    (hu.localLq_integrable hp.q_pos).congr (Filter.Eventually.of_forall fun x => rfl)
  have hsint : Integrable (fun x => |u x| ^ s) (lebesgue params.N) :=
    (hu.absPow_integrable_between hp hs hsq).congr
      (Filter.Eventually.of_forall fun x => rfl)
  have hmajorant : Integrable (fun x => interpolationWeight params.q s * |u x| ^ 2 +
      (1 - interpolationWeight params.q s) * |u x| ^ params.q) (lebesgue params.N) :=
    ((hu.massL2_integrable.const_mul (interpolationWeight params.q s)).add
      (hqint.const_mul (1 - interpolationWeight params.q s))).congr
        (Filter.Eventually.of_forall fun x => rfl)
  unfold scalarDeficit
  rw [integral_sub hmajorant hsint,
    integral_add (hu.massL2_integrable.const_mul (interpolationWeight params.q s))
      (hqint.const_mul (1 - interpolationWeight params.q s)),
    integral_const_mul, integral_const_mul]
  change interpolationWeight params.q s * massL2 u +
    (1 - interpolationWeight params.q s) * localLq params.q u - localLq s u = _
  rw [hA, hB]
  ring

theorem density_massL2 {N : ℕ} (p : ℝ) (u : Profile N) :
    massL2 (absPow p u) = localLq (2 * p) u := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [massL2, localLq, absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (u x))]
    congr 1
    ring

/-- Valid even when m=2/p<1; no norm-space structure at m is required. -/
theorem density_m_moment {N : ℕ} {p : ℝ} (hp : 0 < p) (u : Profile N) :
    localLq (2 / p) (absPow p u) = massL2 u := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [localLq, absPow, massL2,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)]
    rw [← Real.rpow_mul (abs_nonneg (u x))]
    have hprod : p * (2 / p) = 2 := by field_simp [hp.ne']
    rw [hprod, Real.rpow_two]

theorem density_memLp_two {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hq : 2 * params.p ≤ params.q) :
    MemLp (absPow params.p u) 2 (lebesgue params.N) := by
  have hlo : 2 ≤ params.p * 2 := by linarith [hp.p_gt_one]
  have hhi : params.p * 2 ≤ params.q := by linarith
  simpa using hu.density_memLp hp (by norm_num : (0 : ℝ) < 2) hlo hhi

theorem normalized_density_massL2_le_one {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hq : 2 * params.p ≤ params.q)
    (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    massL2 (absPow params.p u) ≤ 1 := by
  rw [density_massL2]
  exact normalized_power_moment_le_one hp hu (by linarith [hp.p_gt_one]) hq hA hB

/-- The source's critical m<=1 far-tail input follows from the actual root
moments. It does not use Young below exponent one. -/
theorem normalized_density_L1_of_two_le_p {params : Parameters} (hp : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hplo : 2 ≤ params.p)
    (hq : 2 * params.p ≤ params.q) (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    Integrable (absPow params.p u) (lebesgue params.N) ∧
      (∫ x, |absPow params.p u x| ∂lebesgue params.N) ≤ 2 := by
  have hpq : params.p ≤ params.q := by linarith [hp.p_pos]
  have hi := hu.absPow_integrable_between hp hplo hpq
  have hlim := normalized_power_moment_le_one hp hu hplo hpq hA hB
  refine ⟨hi, ?_⟩
  have heq : (∫ x, |absPow params.p u x| ∂lebesgue params.N) = localLq params.p u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) params.p)
  rw [heq]
  linarith

/-- A paid all-original-ground consumer of both strict and critical inputs. -/
theorem ground_normalized_density_data {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : 2 * params.p ≤ params.q) :
    MemLp (absPow params.p (normalizedProfile params u)) 2 (lebesgue params.N) ∧
      localLq (2 / params.p) (absPow params.p (normalizedProfile params u)) = 1 ∧
      massL2 (absPow params.p (normalizedProfile params u)) ≤ 1 := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hw := normalizedProfile_admissible hp had hnz
  have hA := normalizedProfile_massL2 hp had hnz
  have hB := normalizedProfile_localLq hp had hnz
  refine ⟨density_memLp_two hp hw hq, ?_, normalized_density_massL2_le_one hp hw hq hA hB⟩
  rw [density_m_moment hp.p_pos, hA]

/-- The critical density has two UNIT moments, for every original state and
every p>1 permitted by the original parameters, including p>2 (m<1). -/
theorem ground_critical_density_moments {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hq : params.q = 2 * params.p) :
    localLq (2 / params.p) (absPow params.p (normalizedProfile params u)) = 1 ∧
      massL2 (absPow params.p (normalizedProfile params u)) = 1 := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  constructor
  · rw [density_m_moment hp.p_pos, normalizedProfile_massL2 hp had hnz]
  · rw [density_massL2, ← hq, normalizedProfile_localLq hp had hnz]

end TfcTf000.AlphaZero
