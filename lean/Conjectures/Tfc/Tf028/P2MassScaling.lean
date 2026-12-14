import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.FixedCostInteraction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Original quadratic ground moments

Steps 1 and the parameter identities for Steps 2--3 of the existing
U-P2-MASS consumer.  The original Gamma kernel, real L2/Lq class and
full own-P minimum are the imported TfcTf000 definitions.  No mass is prescribed.
This file does not prove uniqueness or a height-interpolation theorem.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

/-- The probability entropy exponent, with the original real q. -/
def entropyExponent (params : Parameters) : ℝ := params.q / 2

/-- The local-moment exponent of the sharp quadratic quotient. -/
def beta (params : Parameters) : ℝ :=
  2 * ((params.N : ℝ) - params.alpha) / ((params.N : ℝ) * (params.q - 2))

/-- The mass exponent of the sharp quadratic quotient. -/
def massExponent (params : Parameters) : ℝ :=
  1 + params.alpha / (params.N : ℝ) - beta params

/-- Both excluded source endpoints are retained: q=4 and N=1 are allowed. -/
theorem parameters_admissible {params : Parameters} (hN : 1 ≤ params.N)
    (ha : 0 < params.alpha) (haN : params.alpha < (params.N : ℝ))
    (hp : params.p = 2) (hq : 4 ≤ params.q) : params.IsAdmissible := by
  have hNr : (0 : ℝ) < params.N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNa : 0 < (params.N : ℝ) + params.alpha := by positivity
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [hp, div_lt_iff₀ hNr]
    linarith
  · rw [hp]
    apply lt_of_lt_of_le _ hq
    rw [div_lt_iff₀ hNa]
    nlinarith

theorem entropyExponent_ge_two {params : Parameters} (hq : 4 ≤ params.q) :
    2 ≤ entropyExponent params := by
  unfold entropyExponent
  linarith

theorem beta_pos {params : Parameters} (hparams : params.IsAdmissible) :
    0 < beta params := by
  unfold beta
  exact div_pos (mul_pos two_pos (sub_pos.mpr hparams.alpha_lt_N))
    (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))

theorem beta_lt_one {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : beta params < 1 := by
  unfold beta
  rw [div_lt_one (mul_pos hparams.N_pos_real (sub_pos.mpr hparams.q_gt_two))]
  have hN := hparams.N_pos_real
  have ha := hparams.alpha_pos
  nlinarith

theorem massExponent_pos {params : Parameters} (hparams : params.IsAdmissible)
    (hq : 4 ≤ params.q) : 0 < massExponent params := by
  have hb := beta_lt_one hparams hq
  have ha := div_pos hparams.alpha_pos hparams.N_pos_real
  unfold massExponent
  linarith

theorem exponents_dilation {params : Parameters} (hparams : params.IsAdmissible) :
    (params.N : ℝ) * (massExponent params + beta params) =
      (params.N : ℝ) + params.alpha := by
  unfold massExponent
  field_simp [hparams.N_pos_real.ne']
  ring

theorem exponents_amplitude {params : Parameters} (hparams : params.IsAdmissible) :
    2 * massExponent params + params.q * beta params = 4 := by
  unfold massExponent beta
  field_simp [hparams.N_pos_real.ne', (sub_pos.mpr hparams.q_gt_two).ne']
  ring

theorem ground_localLq_eq_beta_interaction {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp : params.p = 2) :
    localLq params.q u = params.q * beta params / 4 * interaction params u := by
  have hqne := hu.isAdmissible.q_pos.ne'
  have hNne := hu.isAdmissible.N_pos_real.ne'
  have hq2ne := (sub_pos.mpr hu.isAdmissible.q_gt_two).ne'
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  unfold localEnergy at hcost
  have hclear : 2 * (params.N : ℝ) * params.q * massL2 u +
      4 * (params.N : ℝ) * localLq params.q u =
      params.q * ((params.N : ℝ) + params.alpha) * interaction params u := by
    field_simp [hqne] at hcost
    nlinarith [hcost]
  have hneh := hu.isSolution.nehari hu.isAdmissible
  have hB : 2 * (params.N : ℝ) * (params.q - 2) * localLq params.q u =
      params.q * ((params.N : ℝ) - params.alpha) * interaction params u := by
    linear_combination -hclear - 2 * (params.N : ℝ) * params.q * hneh
  unfold beta
  field_simp [hNne, hq2ne]
  nlinarith [hB]

theorem ground_massL2_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    massL2 u = (1 - params.q * beta params / 4) * interaction params u := by
  have hB := ground_localLq_eq_beta_interaction hu hp
  have hneh := hu.isSolution.nehari hu.isAdmissible
  nlinarith

theorem ground_energy_eq_interaction {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) :
    energy params u = params.alpha * interaction params u / (4 * (params.N : ℝ)) := by
  have hcost := hu.isPohozaevCompetitor.cost_balance
  rw [hp] at hcost
  rw [energy_eq_localEnergy, hp]
  field_simp [hu.isAdmissible.N_pos_real.ne']
  nlinarith [hcost]

/-- This is a consumer of the existing common-moment proofs, not a new
definition of a ground or a premise of prescribed common mass. -/
theorem original_common_moments {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    energy params u = energy params v ∧
      interaction params u = interaction params v ∧
      massL2 u = massL2 v ∧ localLq params.q u = localLq params.q v :=
  ⟨hu.common_energy hv, hu.common_interaction hv,
    hu.common_massL2 hv, hu.common_localLq hv⟩

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual amplitude/dilation matching for the quadratic quotient

Step 2 of the existing U-P2-MASS proof.  The matching profile is an actual
real original-domain function.  Its interaction comparison uses the imported
full own-P minimum through FixedCostInteraction, not a supplied quotient law.
-/

noncomputable section
open MeasureTheory

namespace TfcTf000.P2Mass

def amplitude {N : ℕ} (c : ℝ) (u : Profile N) : Profile N := fun x => c * u x

theorem amplitude_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (c : ℝ) :
    AdmissibleFunction params (amplitude c u) :=
  ⟨hu.1.const_mul c, hu.2.const_mul c⟩

theorem amplitude_nonzero {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    {c : ℝ} (hc : c ≠ 0) : NonzeroAE (amplitude c u) := by
  intro hzero
  apply hu
  filter_upwards [hzero] with x hx
  change c * u x = 0 at hx
  change u x = 0
  exact (mul_eq_zero.mp hx).resolve_left hc

theorem absPow_amplitude {N : ℕ} (r : ℝ) (u : Profile N) {c : ℝ}
    (hc : 0 ≤ c) (x : Space N) :
    absPow r (amplitude c u) x = c ^ r * absPow r u x := by
  unfold absPow amplitude
  rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg (u x))]

theorem massL2_amplitude {N : ℕ} (c : ℝ) (u : Profile N) :
    massL2 (amplitude c u) = c ^ 2 * massL2 u := by
  unfold massL2 amplitude
  simp_rw [abs_mul, mul_pow, sq_abs]
  exact integral_const_mul _ _

theorem localLq_amplitude {N : ℕ} (q : ℝ) (u : Profile N) {c : ℝ}
    (hc : 0 ≤ c) : localLq q (amplitude c u) = c ^ q * localLq q u := by
  unfold localLq
  simp_rw [absPow_amplitude q u hc]
  exact integral_const_mul _ _

theorem potential_amplitude (params : Parameters) (u : Profile params.N)
    {c : ℝ} (hc : 0 ≤ c) (x : Space params.N) :
    potential params (amplitude c u) x = c ^ params.p * potential params u x := by
  unfold potential
  calc
    (∫ y, rieszKernel params.N params.alpha (x - y) *
        absPow params.p (amplitude c u) y ∂lebesgue params.N) =
      ∫ y, c ^ params.p * (rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) ∂lebesgue params.N := by
          congr 1
          funext y
          rw [absPow_amplitude params.p u hc]
          ring
    _ = _ := integral_const_mul _ _

theorem interaction_amplitude_quadratic {params : Parameters}
    (hp : params.p = 2) (u : Profile params.N) {c : ℝ} (hc : 0 ≤ c) :
    interaction params (amplitude c u) = c ^ 4 * interaction params u := by
  unfold interaction
  calc
    (∫ x, potential params (amplitude c u) x *
        absPow params.p (amplitude c u) x ∂lebesgue params.N) =
      ∫ x, c ^ 4 * (potential params u x * absPow params.p u x)
        ∂lebesgue params.N := by
          congr 1
          funext x
          rw [potential_amplitude params u hc, absPow_amplitude params.p u hc,
            hp, Real.rpow_two]
          ring
    _ = _ := integral_const_mul _ _

theorem localLq_eq_zero_iff {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) :
    localLq params.q u = 0 ↔ u =ᵐ[lebesgue params.N] 0 := by
  have hnn : (0 : Profile params.N) ≤ᵐ[lebesgue params.N] absPow params.q u :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg (u x)) _)
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hu.localLq_integrable hq)).1 hzero
    filter_upwards [hae] with x hx
    change |u x| ^ params.q = 0 at hx
    change u x = 0
    exact abs_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (u x))).mp hx).1
  · intro hzero
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    change u x = 0 at hx
    simp [absPow, hx, Real.zero_rpow hq.ne']

theorem localLq_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) (hnz : NonzeroAE u) :
    0 < localLq params.q u := by
  have hne : localLq params.q u ≠ 0 := fun h => hnz ((localLq_eq_zero_iff hu hq).mp h)
  exact lt_of_le_of_ne (localLq_nonneg params.q u) hne.symm

def momentProduct (params : Parameters) (u : Profile params.N) : ℝ :=
  massL2 u ^ massExponent params * localLq params.q u ^ beta params

def sharpConstant (params : Parameters) (u : Profile params.N) : ℝ :=
  interaction params u / momentProduct params u

theorem momentProduct_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q) (hnz : NonzeroAE u) :
    0 < momentProduct params u :=
  mul_pos (Real.rpow_pos_of_pos (hu.massL2_pos hnz) _)
    (Real.rpow_pos_of_pos (localLq_pos hu hq hnz) _)

/-- An actual matched original-domain competitor; no fixed mass is imposed
on the original v. -/
theorem exists_matched_profile {params : Parameters} {u v : Profile params.N}
    (hparams : params.IsAdmissible)
    (hu : AdmissibleFunction params u) (hunz : NonzeroAE u)
    (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) :
    ∃ c t : ℝ, 0 < c ∧ 0 < t ∧
      massL2 (amplitude c (dilate t v)) = massL2 u ∧
      localLq params.q (amplitude c (dilate t v)) = localLq params.q u := by
  have hAu := hu.massL2_pos hunz
  have hAv := hv.massL2_pos hvnz
  have hBu := localLq_pos hu hparams.q_pos hunz
  have hBv := localLq_pos hv hparams.q_pos hvnz
  let ratio := localLq params.q u * massL2 v / (massL2 u * localLq params.q v)
  have hratio : 0 < ratio := div_pos (mul_pos hBu hAv) (mul_pos hAu hBv)
  let c : ℝ := ratio ^ (params.q - 2)⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos hratio _
  have hcroot : c ^ (params.q - 2) = ratio :=
    Real.rpow_inv_rpow hratio.le (sub_pos.mpr hparams.q_gt_two).ne'
  have hcq : c ^ params.q = ratio * c ^ 2 := by
    calc
      c ^ params.q = c ^ ((params.q - 2) + 2) := by congr 1; ring
      _ = c ^ (params.q - 2) * c ^ (2 : ℝ) := Real.rpow_add hc _ _
      _ = ratio * c ^ 2 := by rw [hcroot, Real.rpow_two]
  let radiusPower := massL2 u / (c ^ 2 * massL2 v)
  have hradiusPower : 0 < radiusPower := div_pos hAu (mul_pos (sq_pos_of_pos hc) hAv)
  let t : ℝ := radiusPower ^ ((params.N : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hradiusPower _
  have htroot : t ^ params.N = radiusPower := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hradiusPower.le hparams.N_pos_real.ne'
  refine ⟨c, t, hc, ht, ?_, ?_⟩
  · rw [massL2_amplitude, massL2_dilate v ht, htroot]
    dsimp [radiusPower]
    field_simp [hc.ne', hAv.ne']
  · rw [localLq_amplitude params.q (dilate t v) hc.le, localLq_dilate params.q v ht,
      hcq, htroot]
    dsimp [radiusPower, ratio]
    field_simp [hc.ne', hAu.ne', hAv.ne', hBv.ne']
    <;> ring

theorem momentProduct_amplitude_dilate {params : Parameters}
    (hparams : params.IsAdmissible) (v : Profile params.N) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    momentProduct params (amplitude c (dilate t v)) =
      c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * momentProduct params v := by
  have htp : 0 ≤ t ^ params.N := (pow_pos ht _).le
  have hA := massL2_nonneg v
  have hB := localLq_nonneg params.q v
  unfold momentProduct
  rw [massL2_amplitude, massL2_dilate v ht,
    localLq_amplitude params.q (dilate t v) hc.le, localLq_dilate params.q v ht,
    Real.mul_rpow (sq_nonneg c) (mul_nonneg htp hA), Real.mul_rpow htp hA,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (mul_nonneg htp hB), Real.mul_rpow htp hB]
  have hcA : (c ^ 2) ^ massExponent params = c ^ (2 * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  have hcB : (c ^ params.q) ^ beta params = c ^ (params.q * beta params) :=
    (Real.rpow_mul hc.le _ _).symm
  have htA : (t ^ params.N) ^ massExponent params =
      t ^ ((params.N : ℝ) * massExponent params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have htB : (t ^ params.N) ^ beta params = t ^ ((params.N : ℝ) * beta params) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [hcA, hcB, htA, htB]
  calc
    _ = (c ^ (2 * massExponent params) * c ^ (params.q * beta params)) *
        (t ^ ((params.N : ℝ) * massExponent params) * t ^ ((params.N : ℝ) * beta params)) *
        (massL2 v ^ massExponent params * localLq params.q v ^ beta params) := by ring
    _ = _ := by
      rw [← Real.rpow_add hc, ← Real.rpow_add ht,
        exponents_amplitude hparams]
      have hd : (params.N : ℝ) * massExponent params + (params.N : ℝ) * beta params =
          (params.N : ℝ) + params.alpha := by
        simpa only [mul_add] using exponents_dilation hparams
      rw [hd]
      simp only [Real.rpow_ofNat]

/-- The sharp quotient bound is derived for every nonzero real original
L2/Lq competitor, using the actual matched own-P restoration comparison. -/
theorem ground_sharp_bound_nonzero {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2)
    (hv : AdmissibleFunction params v) (hvnz : NonzeroAE v) :
    interaction params v ≤ sharpConstant params u * momentProduct params v := by
  have hparams := hu.isAdmissible
  have hAu := hu.isPohozaevCompetitor.1
  have hunz := hu.isPohozaevCompetitor.2.1
  obtain ⟨c, t, hc, ht, hA, hB⟩ := exists_matched_profile hparams hAu hunz hv hvnz
  let w := amplitude c (dilate t v)
  have hw : AdmissibleFunction params w := amplitude_admissible (hv.dilate ht) c
  have hwnz : NonzeroAE w := amplitude_nonzero (hvnz.dilate ht) hc.ne'
  have hC : localEnergy params w = localEnergy params u := by
    unfold localEnergy
    change massL2 (amplitude c (dilate t v)) / 2 +
      localLq params.q (amplitude c (dilate t v)) / params.q = _
    rw [hA, hB]
  have hD := hu.interaction_le_of_localEnergy_eq hw hwnz hC
  have hPw : momentProduct params w = momentProduct params u := by
    unfold momentProduct
    change massL2 (amplitude c (dilate t v)) ^ massExponent params *
      localLq params.q (amplitude c (dilate t v)) ^ beta params = _
    rw [hA, hB]
  have hfactor : 0 < c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) :=
    mul_pos (pow_pos hc _) (Real.rpow_pos_of_pos ht _)
  have hPv := momentProduct_pos hv hparams.q_pos hvnz
  have hPu : momentProduct params u =
      c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * momentProduct params v :=
    hPw.symm.trans (momentProduct_amplitude_dilate hparams v hc ht)
  have hDv : c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * interaction params v ≤
      interaction params u := by
    change interaction params (amplitude c (dilate t v)) ≤ _ at hD
    rw [interaction_amplitude_quadratic hp (dilate t v) hc.le, interaction_dilate params v ht] at hD
    simpa only [mul_assoc] using hD
  unfold sharpConstant
  rw [hPu]
  have hsimp : interaction params u /
      (c ^ 4 * t ^ ((params.N : ℝ) + params.alpha) * momentProduct params v) *
      momentProduct params v =
      interaction params u / (c ^ 4 * t ^ ((params.N : ℝ) + params.alpha)) := by
    field_simp [hfactor.ne', hPv.ne']
  rw [hsimp]
  exact (le_div_iff₀ hfactor).2 (by simpa only [mul_comm] using hDv)

theorem interaction_eq_zero_of_ae_zero {params : Parameters} {u : Profile params.N}
    (hp : 0 < params.p) (hu : u =ᵐ[lebesgue params.N] 0) : interaction params u = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with x hx
  change u x = 0 at hx
  simp [absPow, hx, Real.zero_rpow hp.ne']

/-- The zero a.e. competitor is included in the universal real-domain bound. -/
theorem ground_sharp_bound {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hp : params.p = 2) (hq : 4 ≤ params.q)
    (hv : AdmissibleFunction params v) :
    interaction params v ≤ sharpConstant params u * momentProduct params v := by
  by_cases hvnz : NonzeroAE v
  · exact ground_sharp_bound_nonzero hu hp hv hvnz
  · have hz : v =ᵐ[lebesgue params.N] 0 := not_not.mp hvnz
    have hAz := hv.massL2_eq_zero_iff.mpr hz
    rw [interaction_eq_zero_of_ae_zero hu.isAdmissible.p_pos hz]
    unfold momentProduct
    rw [hAz, Real.zero_rpow (massExponent_pos hu.isAdmissible hq).ne']
    simp

end TfcTf000.P2Mass
end
end
