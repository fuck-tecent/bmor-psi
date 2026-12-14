import Conjectures.Tfc.Tf028.CriticalLogTruncations
import Conjectures.Tfc.Tf028.NearNewtonFixedInteraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Genuine fixed-alpha raw interaction continuity before moment recovery

F045 / TF028, original Section 1. The frozen generic strict near/far
exponent selector and actual fixed-kernel Young continuity are reused at
physical p=2, q=2beta, alpha=N-epsilon. Both selected powers lie strictly
between 1 and beta. Actual L1/Lbeta interpolation pays memberships of the
unit sequence and deficient limit. The true two integral splitting and
positive Gamma cancellation pay the original raw interaction limit.

Every beta>1, including beta<2, remains. No density L2, limiting unit
moment, support, height, original ground or optimizer premise is added.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

theorem exists_fixed_alpha_pair_data {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < beta ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        MemLp (rieszNearKernel N ((N : ℝ) - epsilon))
          (ENNReal.ofReal tn) (lebesgue N)) ∧
      (1 < rf ∧ rf < beta ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        MemLp (rieszFarKernel N ((N : ℝ) - epsilon))
          (ENNReal.ofReal tf) (lebesgue N)) := by
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hparams := p2_parameters_admissible hN hb he heN hedual
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ :=
    NearNewtonFixedInteraction.exists_strict_split_exponents hparams
  change (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
    2 < 2 * rn ∧ 2 * rn < 2 * beta ∧
    ((N : ℝ) - ((N : ℝ) - epsilon)) * tn < (N : ℝ)) at hn
  change (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
    2 < 2 * rf ∧ 2 * rf < 2 * beta ∧
    (N : ℝ) < ((N : ℝ) - ((N : ℝ) - epsilon)) * tf) at hf
  rcases hn with ⟨hn1, _hn2, htn, hbn, _hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, _hf2, htf, hbf, _hflo, hfhi, hfker⟩
  have hnBeta : rn < beta := by linarith
  have hfBeta : rf < beta := by linarith
  exact ⟨rn, rf, tn, tf,
    ⟨hn1, hnBeta, htn, hbn,
      rieszNearKernel_memLp hN (sub_pos.mpr heN) (sub_lt_self _ he)
        (zero_lt_one.trans htn) hnker⟩,
    ⟨hf1, hfBeta, htf, hbf,
      rieszFarKernel_memLp hN (sub_pos.mpr heN) (sub_lt_self _ he)
        (zero_lt_one.trans htf) hfker⟩⟩

private theorem memLp_strict_density_power {N : ℕ} {beta r : ℝ}
    {rho : Profile N} (hr : 1 < r) (hrb : r < beta)
    (h1 : MemLp rho 1 (lebesgue N))
    (hb : MemLp rho (ENNReal.ofReal beta) (lebesgue N)) :
    MemLp rho (ENNReal.ofReal r) (lebesgue N) := by
  have h1r : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using h1
  exact CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 1)
    hr.le hrb.le h1r hb

private theorem pairEnergy_riesz_eq_near_add_far {N : ℕ} {alpha : ℝ}
    (rho : Profile N)
    (hnear : Integrable (AlphaZero.pairIntegrand (rieszNearKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)))
    (hfar : Integrable (AlphaZero.pairIntegrand (rieszFarKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N))) :
    AlphaZero.pairEnergy (rieszKernel N alpha) rho rho =
      AlphaZero.pairEnergy (rieszNearKernel N alpha) rho rho +
        AlphaZero.pairEnergy (rieszFarKernel N alpha) rho rho := by
  change (∫ z, AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho z
    ∂((lebesgue N).prod (lebesgue N))) =
      (∫ z, AlphaZero.pairIntegrand (rieszNearKernel N alpha) rho rho z
        ∂((lebesgue N).prod (lebesgue N))) +
      (∫ z, AlphaZero.pairIntegrand (rieszFarKernel N alpha) rho rho z
        ∂((lebesgue N).prod (lebesgue N)))
  calc
    _ = ∫ z, AlphaZero.pairIntegrand (rieszNearKernel N alpha) rho rho z +
        AlphaZero.pairIntegrand (rieszFarKernel N alpha) rho rho z
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [AlphaZero.pairIntegrand]
        rw [congrFun (rieszKernel_eq_near_add_far N alpha) (z.1 - z.2)]
        ring
    _ = _ := integral_add hnear hfar


theorem partial_raw_pair_integrable {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N)) :
    Integrable (AlphaZero.pairIntegrand (rawRieszKernel N epsilon) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := exists_fixed_alpha_pair_data hN hb he hedual
  rcases hn with ⟨hn1, hnb, htn, hbn, hnear⟩
  rcases hf with ⟨hf1, hfb, htf, hbf, hfar⟩
  have hmemN := memLp_strict_density_power hn1 hnb h1 hbeta
  have hmemF := memLp_strict_density_power hf1 hfb h1 hbeta
  have hiN := YoungEnergy.trilinear_integrable_of_one_lt_t
    (zero_lt_one.trans hn1) htn hbn hmemN hmemN hnear
  have hiF := YoungEnergy.trilinear_integrable_of_one_lt_t
    (zero_lt_one.trans hf1) htf hbf hmemF hmemF hfar
  have hiR : Integrable (AlphaZero.pairIntegrand (rieszKernel N ((N : ℝ) - epsilon)) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
    apply (hiN.add hiF).congr
    exact Eventually.of_forall fun z => by
      simp only [Pi.add_apply, AlphaZero.pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far N ((N : ℝ) - epsilon)) (z.1 - z.2)]
      ring
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  apply (hiR.const_mul (rieszConstant N ((N : ℝ) - epsilon))⁻¹).congr
  exact Eventually.of_forall fun z => by
    simp only [AlphaZero.pairIntegrand]
    rw [rieszKernel_eq_gamma_raw]
    field_simp [hGamma.ne'] <;> ring

/-- Both genuine near/far Young limits pay the literal whole raw interaction
limit. The deficient limit has only actual finite endpoint memberships. -/
theorem full_class_fixed_alpha_rawEnergy_tendsto {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N beta (f n))
    (h1 : MemLp rho 1 (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hmiddle : ∀ r : ℝ, 1 < r → r < beta →
      Tendsto (fun n => localLq r (f n - rho)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => rawDensityEnergy epsilon (f n)) atTop
      (𝓝 (rawDensityEnergy epsilon rho)) := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := exists_fixed_alpha_pair_data hN hb he hedual
  rcases hn with ⟨hn1, hnb, htn, hbn, hnear⟩
  rcases hf with ⟨hf1, hfb, htf, hbf, hfar⟩
  have hmemN (n : ℕ) : MemLp (f n) (ENNReal.ofReal rn) (lebesgue N) :=
    memLp_strict_density_power hn1 hnb (hclass n).memLp_one (hclass n).memLp_beta
  have hmemF (n : ℕ) : MemLp (f n) (ENNReal.ofReal rf) (lebesgue N) :=
    memLp_strict_density_power hf1 hfb (hclass n).memLp_one (hclass n).memLp_beta
  have hvN := memLp_strict_density_power hn1 hnb h1 hbeta
  have hvF := memLp_strict_density_power hf1 hfb h1 hbeta
  have hNearLim := NearNewtonFixedInteraction.pairEnergy_tendsto_of_power_error
    hn1.le htn hbn hmemN hvN hnear (hmiddle rn hn1 hnb)
  have hFarLim := NearNewtonFixedInteraction.pairEnergy_tendsto_of_power_error
    hf1.le htf hbf hmemF hvF hfar (hmiddle rf hf1 hfb)
  have hsplit (a : Profile N)
      (haN : MemLp a (ENNReal.ofReal rn) (lebesgue N))
      (haF : MemLp a (ENNReal.ofReal rf) (lebesgue N)) :
      CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) a =
        AlphaZero.pairEnergy (rieszNearKernel N ((N : ℝ) - epsilon)) a a +
          AlphaZero.pairEnergy (rieszFarKernel N ((N : ℝ) - epsilon)) a a := by
    exact pairEnergy_riesz_eq_near_add_far a
      (YoungEnergy.trilinear_integrable_of_one_lt_t
        (zero_lt_one.trans hn1) htn hbn haN haN hnear)
      (YoungEnergy.trilinear_integrable_of_one_lt_t
        (zero_lt_one.trans hf1) htf hbf haF haF hfar)
  have hfull : Tendsto (fun n => CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (f n))
      atTop (𝓝 (CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho)) := by
    have heq : (fun n => CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (f n)) =
        (fun n => AlphaZero.pairEnergy (rieszNearKernel N ((N : ℝ) - epsilon)) (f n) (f n) +
          AlphaZero.pairEnergy (rieszFarKernel N ((N : ℝ) - epsilon)) (f n) (f n)) :=
      funext fun n => hsplit (f n) (hmemN n) (hmemF n)
    rw [heq, hsplit rho hvN hvF]
    exact hNearLim.add hFarLim
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  have hcancel (a : Profile N) :
      (rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) a = rawDensityEnergy epsilon a := by
    rw [rieszDensityEnergy_eq_gamma_raw]
    field_simp [hGamma.ne']
  have hscaled := hfull.const_mul (rieszConstant N ((N : ℝ) - epsilon))⁻¹
  change Tendsto (fun n => (rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
    CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (f n)) atTop
      (𝓝 ((rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho)) at hscaled
  have heq : (fun n => (rieszConstant N ((N : ℝ) - epsilon))⁻¹ *
      CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) (f n)) =
      (fun n => rawDensityEnergy epsilon (f n)) := funext fun n => hcancel (f n)
  rw [heq, hcancel rho] at hscaled
  exact hscaled

end TfcTf000.CriticalLog
