import Conjectures.Tfc.Tf006.P2FractionalEnergySpatialTail
import Conjectures.Tfc.Tf006.P2FractionalEnergyFarKernel
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine finite weighted gradient energy of every original plasma ground

F044 / TF006. The density-weighted square inequality is proved from finite
integrals. Actual translated kernel product integrability precedes Fubini.
The original compact density and original parameter slice discharge all
inputs of the true near-height and large-height energy consumers.
Only gradient energy is asserted; no constant-tail function is placed in
a homogeneous Sobolev space and no Hamiltonian comparison is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem density_weighted_square_integral_le {X : Type*} [MeasurableSpace X]
    (mu : Measure X) {rho k : X → ℝ} (hrho : Integrable rho mu)
    (h0 : ∀ z, 0 ≤ rho z) (hM : 0 < ∫ z, rho z ∂mu)
    (hk : Integrable (fun z => rho z * k z) mu)
    (hk2 : Integrable (fun z => rho z * k z ^ 2) mu) :
    (∫ z, rho z * k z ∂mu) ^ 2 ≤
      (∫ z, rho z ∂mu) * (∫ z, rho z * k z ^ 2 ∂mu) := by
  let M : ℝ := ∫ z, rho z ∂mu
  let J : ℝ := ∫ z, rho z * k z ∂mu
  let Q : ℝ := ∫ z, rho z * k z ^ 2 ∂mu
  let a : ℝ := J / M
  have hMp : 0 < M := hM
  have hMa : a * M = J := div_mul_cancel₀ J hMp.ne'
  have hfin : Integrable (fun z => rho z * (k z - a) ^ 2) mu := by
    apply ((hk2.sub (hk.const_mul (2 * a))).add (hrho.const_mul (a ^ 2))).congr
    exact Eventually.of_forall fun z => by
      change rho z * k z ^ 2 - 2 * a * (rho z * k z) + a ^ 2 * rho z =
        rho z * (k z - a) ^ 2
      ring
  have heval : (∫ z, rho z * (k z - a) ^ 2 ∂mu) = Q - 2 * a * J + a ^ 2 * M := by
    calc
      _ = ∫ z, rho z * k z ^ 2 - 2 * a * (rho z * k z) + a ^ 2 * rho z ∂mu := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by ring
      _ = (∫ z, rho z * k z ^ 2 - 2 * a * (rho z * k z) ∂mu) +
          (∫ z, a ^ 2 * rho z ∂mu) := by
        simpa only [Pi.sub_apply, Pi.add_apply] using
          integral_add (hk2.sub (hk.const_mul (2 * a))) (hrho.const_mul (a ^ 2))
      _ = _ := by
        rw [integral_sub hk2 (hk.const_mul (2 * a)), integral_const_mul, integral_const_mul]
  have hnonneg : 0 ≤ Q - 2 * a * J + a ^ 2 * M := by
    rw [← heval]
    exact integral_nonneg fun z => mul_nonneg (h0 z) (sq_nonneg _)
  have hprod := mul_nonneg hMp.le hnonneg
  have hsquare : a ^ 2 * M ^ 2 = J ^ 2 := by
    calc
      _ = (a * M) ^ 2 := by ring
      _ = _ := by rw [hMa]
  have hmix : a * J * M = J ^ 2 := by
    calc
      _ = (a * M) * J := by ring
      _ = _ := by rw [hMa]; ring
  change J ^ 2 ≤ M * Q
  nlinarith

private theorem density_envelope_rows_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => rho z * rieszGradientEnvelope N alpha (x - z) y) (lebesgue N) ∧
    Integrable (fun z => rho z * (rieszGradientEnvelope N alpha (x - z) y) ^ 2) (lebesgue N) := by
  let K : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha) * y ^ (alpha - (N : ℝ) - 1)
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hK : 0 ≤ K := mul_nonneg hc (Real.rpow_nonneg hy.le _)
  have hB : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hkC : Continuous (fun z : Space N => rieszGradientEnvelope N alpha (x - z) y) :=
    (hB.rpow_const (p := (alpha - (N : ℝ) - 1) / 2) (fun z => Or.inl (by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))).const_mul _
  have hk0 (z : Space N) : 0 ≤ rieszGradientEnvelope N alpha (x - z) y :=
    mul_nonneg hc (Real.rpow_nonneg (by positivity : 0 ≤ ‖x - z‖ ^ 2 + y ^ 2) _)
  have hbound (z : Space N) : ‖rieszGradientEnvelope N alpha (x - z) y‖ ≤ K := by
    have hb : y ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg ‖x - z‖)
    have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) hb
      (by linarith : (alpha - (N : ℝ) - 1) / 2 ≤ 0)
    have heq : (y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) = y ^ (alpha - (N : ℝ) - 1) := by
      rw [← Real.rpow_two y, ← Real.rpow_mul hy.le]
      congr 1
      ring
    rw [Real.norm_of_nonneg (hk0 z)]
    exact mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc
  refine ⟨hrho.mul_bdd hkC.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall hbound), ?_⟩
  apply hrho.mul_bdd (c := K ^ 2) (hkC.pow 2).stronglyMeasurable.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖rieszGradientEnvelope N alpha (x - z) y ^ 2‖ ≤ K ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hb := hbound z
  rw [Real.norm_of_nonneg (hk0 z)] at hb
  exact pow_le_pow_left₀ (hk0 z) hb 2

/-- True finite density rows and the genuine square inequality dominate both actual derivatives. -/
theorem weightedGradientEnergyDensity_le_density_envelope {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (h0 : ∀ z, 0 ≤ rho z)
    (hM : 0 < ∫ z, rho z ∂lebesgue N) (x : Space N) {y : ℝ} (hy : 0 < y) :
    weightedGradientEnergyDensity alpha rho (x, y) ≤
      (2 * (∫ z, rho z ∂lebesgue N)) *
        (y ^ (1 - alpha) * (∫ z, rho z * (rieszGradientEnvelope N alpha (x - z) y) ^ 2 ∂lebesgue N)) := by
  obtain ⟨hkI, hk2I⟩ := density_envelope_rows_integrable ha haN hrho x hy
  let J : ℝ := ∫ z, rho z * rieszGradientEnvelope N alpha (x - z) y ∂lebesgue N
  have hJ0 : 0 ≤ J := integral_nonneg fun z => mul_nonneg (h0 z)
    (mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (Real.rpow_nonneg (by positivity : 0 ≤ ‖x - z‖ ^ 2 + y ^ 2) _))
  have hcs := density_weighted_square_integral_le (lebesgue N) hrho h0 hM hkI hk2I
  have hG : ‖fderiv ℝ (fun z : Space N => rieszExtension alpha rho z y) x‖ ≤ J := by
    have hrow := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
    rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ J := by
        apply integral_mono_ae hrow.norm hkI
        apply Eventually.of_forall
        intro z
        change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤
          rho z * rieszGradientEnvelope N alpha (x - z) y
        rw [norm_smul, Real.norm_of_nonneg (h0 z)]
        exact mul_le_mul_of_nonneg_left
          (extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy) (h0 z)
  have hD : ‖deriv (fun t : ℝ => rieszExtension alpha rho x t) y‖ ≤ J := by
    have hrow := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
    rw [rieszExtension_deriv_height ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ J := by
        apply integral_mono_ae hrow.norm hkI
        apply Eventually.of_forall
        intro z
        change ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ≤
          rho z * rieszGradientEnvelope N alpha (x - z) y
        rw [norm_mul, Real.norm_of_nonneg (h0 z), mul_comm]
        exact mul_le_mul_of_nonneg_left
          (extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy) (h0 z)
  have hG2 := (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans hcs
  have hD2 := (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans hcs
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hG2 hD2)
    (Real.rpow_nonneg hy.le (1 - alpha))
  exact hsum.trans_eq (by ring)

/-- Actual translated-source Fubini integrability; even the density may be signed here. -/
theorem weighted_density_envelope_far_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) (ha2 : alpha < 2) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho) :
    Integrable (fun p : Space N × ℝ => p.2 ^ (1 - alpha) *
      (∫ z, rho z * (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2 ∂lebesgue N))
      ((lebesgue N).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  let eta : Measure (Space N × ℝ) := (lebesgue N).prod (volume.restrict (Ioi (1 : ℝ)))
  let S : Space N × (Space N × ℝ) → ℝ := fun p =>
    rho p.1 * weightedEnvelopeEnergyDensity alpha (p.2.1 - p.1, p.2.2)
  have hF := weightedEnvelopeEnergy_far_integrable haN ha2
  have hshift (z : Space N) :
      MeasurePreserving ((MeasurableEquiv.subRight z).prodCongr (MeasurableEquiv.refl ℝ)) eta eta :=
    (measurePreserving_sub_right (lebesgue N) z).prod
      (MeasurePreserving.id (volume.restrict (Ioi (1 : ℝ))))
  have hB : Measurable (fun p : Space N × (Space N × ℝ) => ‖p.2.1 - p.1‖ ^ 2 + p.2.2 ^ 2) :=
    ((measurable_snd.fst.sub measurable_fst).norm.pow_const (2 : ℕ)).add
      (measurable_snd.snd.pow_const (2 : ℕ))
  have hEnv : Measurable (fun p : Space N × (Space N × ℝ) =>
      rieszGradientEnvelope N alpha (p.2.1 - p.1) p.2.2) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ) - 1) / 2))
  have hSm : StronglyMeasurable S := by
    convert ((hrhoC.measurable.comp measurable_fst).mul
      ((measurable_snd.snd.pow_const (1 - alpha)).mul
        (hEnv.pow_const (2 : ℕ)))).stronglyMeasurable using 1 <;> rfl
  have hS : Integrable S ((lebesgue N).prod eta) := by
    apply (integrable_prod_iff hSm.aestronglyMeasurable).2
    constructor
    · apply Eventually.of_forall
      intro z
      convert ((hshift z).integrable_comp_of_integrable hF).const_mul (rho z) using 1 <;> rfl
    · apply (hrho.norm.mul_const (∫ p, ‖weightedEnvelopeEnergyDensity (N := N) alpha p‖ ∂eta)).congr
      apply Eventually.of_forall
      intro z
      change ‖rho z‖ * (∫ p, ‖weightedEnvelopeEnergyDensity (N := N) alpha p‖ ∂eta) =
        ∫ p, ‖rho z * weightedEnvelopeEnergyDensity alpha (p.1 - z, p.2)‖ ∂eta
      symm
      simp_rw [norm_mul]
      rw [integral_const_mul]
      congr 1
      exact (hshift z).integral_comp
        ((MeasurableEquiv.subRight z).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
        (fun p : Space N × ℝ => ‖weightedEnvelopeEnergyDensity (N := N) alpha p‖)
  apply hS.integral_prod_right.congr
  apply Eventually.of_forall
  intro p
  change (∫ z, rho z * (p.2 ^ (1 - alpha) *
      (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2) ∂lebesgue N) =
    p.2 ^ (1 - alpha) * (∫ z, rho z * (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2 ∂lebesgue N)
  calc
    _ = ∫ z, p.2 ^ (1 - alpha) *
        (rho z * (rieszGradientEnvelope N alpha (p.1 - z) p.2) ^ 2) ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring
    _ = _ := integral_const_mul _ _

theorem ground_weightedGradientEnergy_far_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hrho := plasmaDensity_integrable w hu hp.p_eq_two
  have hI := weighted_density_envelope_far_integrable hp.isAdmissible.alpha_lt_N hp.2.2.1
    hrho (plasmaDensity_continuous w hu hp.p_eq_two)
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu (lebesgue params.N)
    (T := Ioi (1 : ℝ)) measurableSet_Ioi (fun y hy => zero_lt_one.trans (mem_Ioi.mp hy))
  apply (hI.const_mul (2 * (∫ z, plasmaDensity (params := params) w z ∂lebesgue params.N))).mono' hM
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂(lebesgue params.N).prod (volume.restrict (Ioi (1 : ℝ))),
      1 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hAE] with p hpY
  have hy : 0 < p.2 := zero_lt_one.trans hpY
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha (plasmaDensity (params := params) w) p.1 hy)]
  exact weightedGradientEnergyDensity_le_density_envelope hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N hrho (plasmaDensity_nonnegative w)
    (plasmaDensity_integral_pos w hu hp.p_eq_two) p.1 hy

/-- Actual finite weighted gradient energy for every original plasma ground.
This conclusion is an integral theorem, not homogeneous-space membership. -/
theorem ground_weightedGradientEnergy_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hnear := ground_weightedGradientEnergy_near_integrable hp w hu
  have hfar := ground_weightedGradientEnergy_far_integrable hp w hu
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
    apply disjoint_left.mpr
    intro y hy0 hy1
    exact (not_lt.mpr (mem_Ioc.mp hy0).2) (mem_Ioi.mp hy1)
  have hU : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hy | hy)
      · exact hy.1
      · exact zero_lt_one.trans hy
    · intro hy
      by_cases hy1 : y ≤ 1
      · exact Or.inl ⟨hy, hy1⟩
      · exact Or.inr (lt_of_not_ge hy1)
  have hmeasure : volume.restrict (Ioc (0 : ℝ) 1) + volume.restrict (Ioi (1 : ℝ)) =
      volume.restrict (Ioi (0 : ℝ)) := by
    rw [← Measure.restrict_union hd measurableSet_Ioi, hU]
  have hsum := hnear.add_measure hfar
  rw [← Measure.prod_add, hmeasure] at hsum
  exact hsum

end TfcTf000.P2Fractional
