import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf028.AlphaZeroBall
import Conjectures.Tfc.Tf028.CriticalProfileHelly
import Conjectures.Tfc.Tf028.CriticalProfileIntermediateCompactness
import Conjectures.Tfc.Tf028.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf028.CriticalProfileRadialEnvelope
import Conjectures.Tfc.Tf028.NearNewtonInteraction
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The literal sharp original quotient constant and every-ground attainment

F043 / TF008, all-ground-state compactness Sections 2 and 3.
The supremum is over the full signed original L2/Lq class with two unit
moments. Its boundedness and positivity precede every ground-state choice.
The actual arbitrary-p normalization identifies it with the source quotient
supremum. Original full-own-P minimization supplies every-ground attainment.
No original ground, maximizing profile, existence, compactness or continuity
of the sharp constant is assumed in its construction.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.NearNewtonSharpConstant

open TfcTf000.AlphaZero TfcTf000.NearNewtonParameters TfcTf000.NearNewtonInteraction

def normalizedClass (N : ℕ) (q : ℝ) : Set (Profile N) :=
  {u | MemLp u 2 (lebesgue N) ∧
    MemLp u (ENNReal.ofReal q) (lebesgue N) ∧
    massL2 u = 1 ∧ localLq q u = 1}

def normalizedInteractionValues (N : ℕ) (p q alpha : ℝ) : Set ℝ :=
  (fun u : Profile N => interaction (nearParameters N p q alpha) u) '' normalizedClass N q

def sharpConstant (N : ℕ) (p q alpha : ℝ) : ℝ :=
  sSup (normalizedInteractionValues N p q alpha)

/-- The already constructed legal volume-one ball has both unit moments. -/
theorem normalizedClass_nonempty {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    (normalizedClass N q).Nonempty :=
  ⟨ballTrial N, ballTrial_memLp N 2, ballTrial_memLp N (ENNReal.ofReal q),
    ballTrial_massL2 hN, ballTrial_localLq hN hq⟩

/-- Fixed-parameter boundedness on the entire real normalized class is paid
by genuine near/far mixed Young estimates, before any supremum is used. -/
theorem normalized_interactions_bounded {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ normalizedClass N q,
      |interaction (nearParameters N p q alpha) u| ≤ B := by
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := hp.exists_split_exponents
  rcases hn with ⟨hrn1, hrn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hrf1, hrf2, htf, hbf, hflo, hfhi, hfker⟩
  have hnear := rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N
    (zero_lt_one.trans htn) hnker
  have hfar := rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N
    (zero_lt_one.trans htf) hfker
  let Cn : ℝ := momentNorm tn (rieszNearKernel N alpha)
  let Cf : ℝ := momentNorm tf (rieszFarKernel N alpha)
  have hCn : 0 ≤ Cn := momentNorm_nonneg _ _
  have hCf : 0 ≤ Cf := momentNorm_nonneg _ _
  refine ⟨Cn + Cf, add_nonneg hCn hCf, ?_⟩
  intro u hU
  have hu : AdmissibleFunction (nearParameters N p q alpha) u := ⟨hU.1, hU.2.1⟩
  have hrhon : MemLp (absPow p u) (ENNReal.ofReal rn) (lebesgue N) :=
    hu.density_memLp hp (zero_lt_one.trans hrn1) hnlo hnhi
  have hrhof : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
    hu.density_memLp hp (zero_lt_one.trans hrf1) hflo hfhi
  have hmn : momentNorm rn (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hp hu (zero_lt_one.trans hrn1)
      hnlo hnhi hU.2.2.1 hU.2.2.2
  have hmf : momentNorm rf (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hp hu (zero_lt_one.trans hrf1)
      hflo hfhi hU.2.2.1 hU.2.2.2
  have hmn2 : momentNorm rn (absPow p u) * momentNorm rn (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmn hmn (momentNorm_nonneg _ _) zero_le_one
  have hmf2 : momentNorm rf (absPow p u) * momentNorm rf (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmf hmf (momentNorm_nonneg _ _) zero_le_one
  have hBoundN : |pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u)| ≤ Cn := by
    have hY := NearNewtonYoung.mixed_pairEnergy_abs_bound
      (zero_lt_one.trans hrn1) htn hbn hrhon hrhon hnear
    change |pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u)| ≤
      momentNorm rn (absPow p u) * momentNorm rn (absPow p u) *
        momentNorm tn (rieszNearKernel N alpha) at hY
    exact hY.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmn2 hCn)
  have hBoundF : |pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u)| ≤ Cf := by
    have hY := NearNewtonYoung.mixed_pairEnergy_abs_bound
      (zero_lt_one.trans hrf1) htf hbf hrhof hrhof hfar
    change |pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u)| ≤
      momentNorm rf (absPow p u) * momentNorm rf (absPow p u) *
        momentNorm tf (rieszFarKernel N alpha) at hY
    exact hY.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmf2 hCf)
  have hiN := YoungEnergy.trilinear_integrable_of_one_lt_t
    (zero_lt_one.trans hrn1) htn hbn hrhon hrhon hnear
  have hiF := YoungEnergy.trilinear_integrable_of_one_lt_t
    (zero_lt_one.trans hrf1) htf hbf hrhof hrhof hfar
  have hsplit : interaction (nearParameters N p q alpha) u =
      pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u) +
        pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u) := by
    rw [interaction_eq_pairEnergy hp hu]
    change pairEnergy (rieszKernel N alpha) (absPow p u) (absPow p u) =
      pairEnergy (rieszNearKernel N alpha) (absPow p u) (absPow p u) +
        pairEnergy (rieszFarKernel N alpha) (absPow p u) (absPow p u)
    change Integrable (pairIntegrand (rieszNearKernel N alpha) (absPow p u) (absPow p u))
      ((lebesgue N).prod (lebesgue N)) at hiN
    change Integrable (pairIntegrand (rieszFarKernel N alpha) (absPow p u) (absPow p u))
      ((lebesgue N).prod (lebesgue N)) at hiF
    unfold pairEnergy
    rw [← integral_add hiN hiF]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far N alpha) (z.1 - z.2)]
      ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hBoundN hBoundF)

/-- The legal original ball has strictly positive interaction, so the actual
bounded supremum is positive without an existence/maximizer premise. -/
theorem sharpConstant_pos {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    0 < sharpConstant N p q alpha := by
  obtain ⟨B, hB, hbound⟩ := normalized_interactions_bounded hp
  have hb : BddAbove (normalizedInteractionValues N p q alpha) := by
    refine ⟨B, ?_⟩
    rintro d ⟨u, hU, rfl⟩
    exact (le_abs_self _).trans (hbound u hU)
  have htrial : ballTrial N ∈ normalizedClass N q :=
    ⟨ballTrial_memLp N 2, ballTrial_memLp N (ENNReal.ofReal q),
      ballTrial_massL2 hp.1, ballTrial_localLq hp.1 hp.q_pos⟩
  have hpos : 0 < interaction (nearParameters N p q alpha) (ballTrial N) :=
    (ballTrial_admissible (nearParameters N p q alpha)).interaction_pos hp (ballTrial_nonzero hp.1)
  exact hpos.trans_le (le_csSup hb ⟨ballTrial N, htrial, rfl⟩)

/-- Existing arbitrary-p two-moment normalization identifies the literal
normalized supremum with the source's full nonzero quotient supremum. -/
theorem sharpConstant_eq_quotient_sup {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) :
    sharpConstant N p q alpha = sSup {d : ℝ | ∃ u : Profile N,
      AdmissibleFunction (nearParameters N p q alpha) u ∧ NonzeroAE u ∧
        d = quotient (nearParameters N p q alpha) u} := by
  unfold sharpConstant
  apply congrArg (fun s : Set ℝ => sSup s)
  ext d
  constructor
  · rintro ⟨u, hU, rfl⟩
    have hu : AdmissibleFunction (nearParameters N p q alpha) u := ⟨hU.1, hU.2.1⟩
    have hnz : NonzeroAE u := by
      intro hz
      have hm : massL2 u = 0 := hu.massL2_eq_zero_iff.mpr hz
      exact one_ne_zero (hU.2.2.1.symm.trans hm)
    refine ⟨u, hu, hnz, ?_⟩
    change interaction (nearParameters N p q alpha) u =
      interaction (nearParameters N p q alpha) u /
        (massL2 u ^ massExponent (nearParameters N p q alpha) *
          localLq q u ^ localExponent (nearParameters N p q alpha))
    rw [hU.2.2.1, hU.2.2.2]
    simp only [Real.one_rpow, one_mul, div_one]
  · rintro ⟨u, hu, hnz, hd⟩
    have hnorm := normalizedProfile_admissible hp hu hnz
    have hclass : normalizedProfile (nearParameters N p q alpha) u ∈ normalizedClass N q :=
      ⟨hnorm.1, hnorm.2, normalizedProfile_massL2 hp hu hnz,
        normalizedProfile_localLq hp hu hnz⟩
    exact ⟨normalizedProfile (nearParameters N p q alpha) u, hclass,
      (normalizedProfile_interaction_eq_quotient hp hu hnz).trans hd.symm⟩

/-- The sharp inequality holds for every original real admissible competitor,
including the zero AE class, before a ground state is known to exist. -/
theorem admissible_interaction_le_sharpConstant {N : ℕ} {p q alpha : ℝ}
    (hp : (nearParameters N p q alpha).IsAdmissible) {u : Profile N}
    (hu : AdmissibleFunction (nearParameters N p q alpha) u) :
    interaction (nearParameters N p q alpha) u ≤
      sharpConstant N p q alpha * momentProduct (nearParameters N p q alpha) u := by
  by_cases hnz : NonzeroAE u
  · obtain ⟨B, hB, hbound⟩ := normalized_interactions_bounded hp
    have hb : BddAbove (normalizedInteractionValues N p q alpha) := by
      refine ⟨B, ?_⟩
      rintro d ⟨v, hV, rfl⟩
      exact (le_abs_self _).trans (hbound v hV)
    have hnorm := normalizedProfile_admissible hp hu hnz
    have hclass : normalizedProfile (nearParameters N p q alpha) u ∈ normalizedClass N q :=
      ⟨hnorm.1, hnorm.2, normalizedProfile_massL2 hp hu hnz,
        normalizedProfile_localLq hp hu hnz⟩
    have hQ : quotient (nearParameters N p q alpha) u ≤ sharpConstant N p q alpha := by
      rw [← normalizedProfile_interaction_eq_quotient hp hu hnz]
      exact le_csSup hb ⟨normalizedProfile (nearParameters N p q alpha) u, hclass, rfl⟩
    exact (div_le_iff₀ (momentProduct_pos hu hp.q_pos hnz)).mp hQ
  · have hz : u =ᵐ[lebesgue N] 0 := not_not.mp hnz
    rw [P2Mass.interaction_eq_zero_of_ae_zero hp.p_pos hz]
    apply mul_nonneg (sharpConstant_pos hp).le
    exact mul_nonneg (Real.rpow_nonneg (massL2_nonneg u) _)
      (Real.rpow_nonneg (localLq_nonneg q u) _)

/-- EVERY original full-real own-P ground attains the same literal supremum;
only the accepted unrestricted ground comparison is used. -/
theorem ground_quotient_eq_sharpConstant {N : ℕ} {p q alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (nearParameters N p q alpha) u) :
    quotient (nearParameters N p q alpha) u = sharpConstant N p q alpha := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  obtain ⟨B, hB, hbound⟩ := normalized_interactions_bounded hp
  have hb : BddAbove (normalizedInteractionValues N p q alpha) := by
    refine ⟨B, ?_⟩
    rintro d ⟨v, hV, rfl⟩
    exact (le_abs_self _).trans (hbound v hV)
  have hnorm := normalizedProfile_admissible hp had hnz
  have hclass : normalizedProfile (nearParameters N p q alpha) u ∈ normalizedClass N q :=
    ⟨hnorm.1, hnorm.2, normalizedProfile_massL2 hp had hnz,
      normalizedProfile_localLq hp had hnz⟩
  have hle : interaction (nearParameters N p q alpha)
      (normalizedProfile (nearParameters N p q alpha) u) ≤ sharpConstant N p q alpha :=
    le_csSup hb ⟨normalizedProfile (nearParameters N p q alpha) u, hclass, rfl⟩
  have hge : sharpConstant N p q alpha ≤ interaction (nearParameters N p q alpha)
      (normalizedProfile (nearParameters N p q alpha) u) := by
    apply csSup_le ((normalizedClass_nonempty hp.1 hp.q_pos).image _)
    rintro d ⟨v, hV, rfl⟩
    exact ground_normalized_interaction_ge hu (show AdmissibleFunction
      (nearParameters N p q alpha) v from ⟨hV.1, hV.2.1⟩) hV.2.2.1 hV.2.2.2
  exact (normalizedProfile_interaction_eq_quotient hp had hnz).symm.trans (le_antisymm hle hge)

/-- Uniform original interaction continuity transfers to the actual bounded
suprema, with the same parameter-only window and no selected maximizer. -/
theorem exists_sharpConstant_lipschitz_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
        |sharpConstant N p q alpha - sharpConstant N p q beta| ≤ L * |alpha - beta| := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_normalized_interaction_lipschitz_window hN hpLower hpUpper hq
  have hp2 := newton_admissible hN hpLower hq
  have hclassNonempty := normalizedClass_nonempty hp2.1 hp2.q_pos
  refine ⟨epsilon, L, hepsilon, hL, hadm, ?_⟩
  have hSup : ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
      sharpConstant N p q alpha ≤ sharpConstant N p q beta + L * |alpha - beta| := by
    intro alpha beta halpha hbeta
    obtain ⟨B, hB, hBbound⟩ := normalized_interactions_bounded (hadm beta hbeta)
    have hb : BddAbove (normalizedInteractionValues N p q beta) := by
      refine ⟨B, ?_⟩
      rintro d ⟨u, hU, rfl⟩
      exact (le_abs_self _).trans (hBbound u hU)
    apply csSup_le (hclassNonempty.image _)
    rintro d ⟨u, hU, rfl⟩
    have hD := hbound alpha beta halpha hbeta u
      (show AdmissibleFunction (nearParameters N p q 2) u from ⟨hU.1, hU.2.1⟩)
      hU.2.2.1 hU.2.2.2
    have hUbeta : interaction (nearParameters N p q beta) u ≤ sharpConstant N p q beta :=
      le_csSup hb ⟨u, hU, rfl⟩
    have hdiff := (abs_le.mp hD).2
    linarith
  intro alpha beta halpha hbeta
  have hAB := hSup alpha beta halpha hbeta
  have hBA := hSup beta alpha hbeta halpha
  rw [abs_sub_comm beta alpha] at hBA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sharpConstant_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ContinuousAt (fun alpha : ℝ => sharpConstant N p q alpha) 2 := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_sharpConstant_lipschitz_window hN hpLower hpUpper hq
  apply Metric.continuousAt_iff.mpr
  intro eta heta
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨min epsilon (eta / (L + 1)), lt_min hepsilon (div_pos heta hL1), ?_⟩
  intro alpha halpha
  have halphaAbs : |alpha - 2| < min epsilon (eta / (L + 1)) := by
    simpa only [Real.dist_eq] using halpha
  have hnear : |alpha - 2| < epsilon := halphaAbs.trans_le (min_le_left _ _)
  have hsmall : |alpha - 2| < eta / (L + 1) := halphaAbs.trans_le (min_le_right _ _)
  have htwo : |(2 : ℝ) - 2| < epsilon := by simpa only [sub_self, abs_zero] using hepsilon
  have hC := hbound alpha 2 hnear htwo
  have hLeta : L * |alpha - 2| < eta := by
    calc
      _ ≤ (L + 1) * |alpha - 2| :=
        mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) (abs_nonneg _)
      _ < eta := by simpa only [mul_comm] using (lt_div_iff₀ hL1).mp hsmall
  simpa only [Real.dist_eq] using hC.trans_lt hLeta

/-- Common positive finite bounds are selected before every nearby alpha.
The true constant at two is positive and its continuity is already proved. -/
theorem exists_sharpConstant_bounded_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        lower ≤ sharpConstant N p q alpha ∧ sharpConstant N p q alpha ≤ upper := by
  have hp2 := newton_admissible hN hpLower hq
  have hC2 : 0 < sharpConstant N p q 2 := sharpConstant_pos hp2
  have hcont := sharpConstant_continuousAt_two hN hpLower hpUpper hq
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousAt_iff.mp hcont
    (sharpConstant N p q 2 / 2) (half_pos hC2)
  obtain ⟨eta, heta, hadm⟩ := exists_admissible_window hN hpLower hq
  refine ⟨min delta eta, sharpConstant N p q 2 / 2,
    3 * sharpConstant N p q 2 / 2, lt_min hdelta heta, half_pos hC2,
    by positivity, ?_⟩
  intro alpha halpha
  have hd : |alpha - 2| < delta := halpha.trans_le (min_le_left _ _)
  have he : |alpha - 2| < eta := halpha.trans_le (min_le_right _ _)
  have hC := hclose (x := alpha) (by simpa only [Real.dist_eq] using hd)
  have hCabs : |sharpConstant N p q alpha - sharpConstant N p q 2| <
      sharpConstant N p q 2 / 2 := by simpa only [Real.dist_eq] using hC
  have hineq := abs_lt.mp hCabs
  exact ⟨hadm alpha he, by linarith [hineq.1], by linarith [hineq.2]⟩

end TfcTf000.NearNewtonSharpConstant
end
end


section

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

noncomputable section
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
end
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original arbitrary-q radial extraction with the actual two Fatou bounds

F043 / TF008, all-ground-state-compactness Section 4. The paid original
ground moments give convergent scalar moment sequences, hence real bounds
at every positive radius. The frozen positive-radius Helly theorem and
countable-sphere nullity are consumed unchanged. The necessary Fatou delta
retains varying finite original moments instead of imposing unit moments.
No positive mass, strong limit, endpoint recovery, original limit ground,
existence or weighted capture is assumed or concluded by this milestone.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonRadialExtraction

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

def momentEnvelope (N : ℕ) (r M R : ℝ) : ℝ :=
  (M / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

/-- The original ball integral pays the nonunit positive-radius envelope. -/
theorem radial_le_momentEnvelope {N : ℕ} {r M R : ℝ} {u : Profile N}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hu : MemLp u (ENNReal.ofReal r) (lebesgue N))
    (w : WeakRadialWitness u) (hM : localLq r u ≤ M) :
    w.radial R ≤ momentEnvelope N r M R := by
  have hvol := CriticalProfile.ball_real_pos (N := N) hR
  have hbound := CriticalProfile.radial_power_integral_bound hN hr hR hu
    w.antitone w.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w)
  have hpower : w.radial R ^ r ≤ M / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).mpr (hbound.trans hM)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (w.nonnegative R hR) r)
    hpower (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (w.nonnegative R hR) hr.ne',
    CriticalProfile.ball_real_eq hR, momentEnvelope] using hroot

/-- Actual finite moment convergence supplies Fatou's limiting bound; the
entire varying sequence is retained, with no unit normalization assumption. -/
theorem power_moment_fatou_of_tendsto {N : ℕ} {r M : ℝ} (hr : 0 < r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hM : Tendsto (fun n => localLq r (f n)) atTop (𝓝 M))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    MemLp v (ENNReal.ofReal r) (lebesgue N) ∧ localLq r v ≤ M := by
  let B : ℕ → Space N → ℝ≥0∞ := fun n x => ENNReal.ofReal (absPow r (f n) x)
  have hI (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr (hf n)
  have hB : ∀ n, AEMeasurable (B n) (lebesgue N) := fun n =>
    (hI n).aemeasurable.ennreal_ofReal
  have hBint (n : ℕ) : (∫⁻ x, B n x ∂lebesgue N) = ENNReal.ofReal (localLq r (f n)) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hIntlim : Tendsto (fun n => ∫⁻ x, B n x ∂lebesgue N) atTop (𝓝 (ENNReal.ofReal M)) :=
    (ENNReal.tendsto_ofReal hM).congr (fun n => (hBint n).symm)
  have hMnonneg : 0 ≤ M := ge_of_tendsto' hM (fun n => localLq_nonneg r (f n))
  have hpowcont : Continuous (fun z : ℝ => |z| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hBpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => B n x) atTop
      (𝓝 (ENNReal.ofReal (absPow r v x))) := by
    filter_upwards [hpoint] with x hx
    simpa only [B, absPow, Function.comp_def] using
      ENNReal.tendsto_ofReal ((hpowcont.tendsto (v x)).comp hx)
  have heq : (∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N) =
      ∫⁻ x, liminf (fun n => B n x) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hBpoint] with x hx
    exact hx.liminf_eq.symm
  have hbound : (∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N) ≤ ENNReal.ofReal M := by
    rw [heq]
    exact (lintegral_liminf_le' (u := atTop) hB).trans_eq hIntlim.liminf_eq
  have hmeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hpoint
  have hpmeas : AEStronglyMeasurable (absPow r v) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |v x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs] using (hmeas.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖absPow r v x‖ ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun x => by
      change ENNReal.ofReal |(|v x| ^ r)| = ENNReal.ofReal (|v x| ^ r)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hint : Integrable (absPow r v) (lebesgue N) := by
    refine ⟨hpmeas, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [hnorm]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  constructor
  · apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top).mp
    change Integrable (fun x => |v x| ^ r) (lebesgue N) at hint
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using hint
  · change (∫ x, absPow r v x ∂lebesgue N) ≤ M
    rw [integral_eq_lintegral_of_nonneg_ae (f := absPow r v)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hpmeas]
    simpa only [ENNReal.toReal_ofReal hMnonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- Every bounded original radial sequence has one actual spatial AE limit;
its two endpoint moments are only Fatou bounds at this stage. -/
theorem radial_sequence_ae_subsequence {N : ℕ} {q M2 Mq : ℝ}
    (hN : 1 ≤ N) (hq : 0 < q) {u : ℕ → Profile N}
    (w : ∀ n, WeakRadialWitness (u n))
    (hu2 : ∀ n, MemLp (u n) 2 (lebesgue N))
    (huq : ∀ n, MemLp (u n) (ENNReal.ofReal q) (lebesgue N))
    (hM2 : Tendsto (fun n => massL2 (u n)) atTop (𝓝 M2))
    (hMq : Tendsto (fun n => localLq q (u n)) atTop (𝓝 Mq)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ M2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ Mq := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨M, hM⟩ := hM2.bddAbove_range
  have hmem2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hmoment2 (n : ℕ) : localLq 2 (u n) ≤ M := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hM ⟨n, rfl⟩
  have hbound (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ n, (w n).radial R ≤ C :=
    ⟨momentEnvelope N 2 M R, fun n =>
      radial_le_momentEnvelope hN (by norm_num) hR (hmem2 n) (w n) (hmoment2 n)⟩
  obtain ⟨sigma, hsigma, F, hFanti, hFnonneg, hcountable, hlim⟩ :=
    CriticalProfile.positive_radius_helly_subsequence
      (fun n => (w n).antitone) (fun n => (w n).nonnegative) hbound
  let v : Profile N := OriginalRearrangement.radialRepresentative (N := N) F
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have heq : ∀ᵐ x ∂lebesgue N, ∀ n, u n x = (w n).radial ‖x‖ :=
    ae_all_iff.mpr (fun n => (w n).ae_eq)
  have hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hne, heq, CriticalProfile.ae_norm_not_mem_countable hN hcountable]
      with x hxne hxeq hxgood
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
      by_contra hn
      exact hxgood ⟨hxpos, hn⟩
    have htarget : v x = F ‖x‖ := by
      simp only [v, OriginalRearrangement.radialRepresentative, if_neg hxne]
    rw [htarget]
    exact (hlim ‖x‖ hxpos hc).congr (fun n => (hxeq (sigma n)).symm)
  have hrepr : v =ᵐ[lebesgue N] fun x => F ‖x‖ := by
    filter_upwards [hne] with x hxne
    simp only [v, OriginalRearrangement.radialRepresentative, if_neg hxne]
  let wv : WeakRadialWitness v := ⟨F, hFanti, hFnonneg, hrepr⟩
  have hnonnegative : NonnegativeAE v := Eventually.of_forall
    (OriginalRearrangement.radialRepresentative_nonnegative hFnonneg)
  have hmeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu2 (sigma n)).aestronglyMeasurable) hpoint
  have hM2sub : Tendsto (fun n => localLq 2 (u (sigma n))) atTop (𝓝 M2) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2, Function.comp_def] using
      hM2.comp hsigma.tendsto_atTop
  have hMqsub : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 Mq) :=
    hMq.comp hsigma.tendsto_atTop
  have hfatou2 := power_moment_fatou_of_tendsto (by norm_num : (0 : ℝ) < 2)
    (fun n => hmem2 (sigma n)) hM2sub hpoint
  have hfatouq := power_moment_fatou_of_tendsto hq
    (fun n => huq (sigma n)) hMqsub hpoint
  refine ⟨sigma, hsigma, v, wv, hnonnegative, hmeas, hpoint, ?_, ?_, hfatouq.1, hfatouq.2⟩
  · simpa only [ENNReal.ofReal_ofNat] using hfatou2.1
  · simpa only [localLq, absPow, Real.rpow_two, massL2] using hfatou2.2

/-- No favorable ground family is selected: the actual common moments pay
the extraction inputs for every original weak-radial ground sequence. -/
theorem original_ground_ae_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N p q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAcommon : Tendsto (fun n => commonMass N p q (alpha n)) atTop
      (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N p q (alpha n)) atTop
      (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  exact radial_sequence_ae_subsequence (by omega) hp2.q_pos w
    (fun n => (hu n).isPohozaevCompetitor.1.1)
    (fun n => (hu n).isPohozaevCompetitor.1.2) hA hB

end TfcTf000.NearNewtonRadialExtraction
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual nonunit original intermediate-power radial convergence

F043 / TF008, all-ground-state-compactness Section 4. The actual q-moment
envelope is integrable near zero for s<q; the actual L2 envelope is
integrable at infinity for s>2. The existing generic power-integrability
and eLpNorm transport proofs are consumed at these precise scopes.
One spatial AE subsequence works at EVERY 2<s<q. Endpoint recovery,
nonzero/ground status, existence and weighted capture remain unpaid.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonIntermediate

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments
open TfcTf000.NearNewtonRadialExtraction

private theorem momentEnvelope_rpow {N : ℕ} {a s M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) :
    momentEnvelope N a M R ^ s =
      M ^ (s / a) * CriticalProfile.radialEnvelope N a R ^ s := by
  have hb : 0 < R ^ N * AlphaZero.unitVolume N :=
    mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)
  have he : (1 / a) * s = s / a := by ring
  calc
    _ = (M / (R ^ N * AlphaZero.unitVolume N)) ^ (s / a) := by
      unfold momentEnvelope
      rw [← Real.rpow_mul (div_nonneg hM hb.le), he]
    _ = (M * (1 / (R ^ N * AlphaZero.unitVolume N))) ^ (s / a) := by
      congr 1
      ring
    _ = M ^ (s / a) * (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (s / a) :=
      Real.mul_rpow hM (one_div_pos.mpr hb).le
    _ = _ := by
      unfold CriticalProfile.radialEnvelope
      rw [← Real.rpow_mul (one_div_pos.mpr hb).le, he]

private theorem coreMomentEnvelope_integrable {N : ℕ} {a s M : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hsa : s < a) (hM : 0 ≤ M) :
    Integrable ((Metric.ball (0 : Space N) 2).indicator
      (fun x => momentEnvelope N a M ‖x‖ ^ s)) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : (0 : ℝ) < N := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hfrac : s / a < 1 := (div_lt_iff₀ ha).mpr (by simpa only [one_mul] using hsa)
  have he : -(N : ℝ) < -(N : ℝ) * (s / a) := by
    nlinarith [mul_lt_mul_of_pos_left hfrac hNr]
  have hi := (CriticalProfile.corePower_integrable hN he).const_mul
    (M ^ (s / a) * AlphaZero.unitVolume N ^ (-(s / a)))
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  apply hi.congr
  filter_upwards [hne] with x hxne
  by_cases hx : x ∈ Metric.ball (0 : Space N) 2
  · simp only [indicator_of_mem hx]
    rw [momentEnvelope_rpow hM (norm_pos_iff.mpr hxne),
      CriticalProfile.radialEnvelope_rpow (norm_pos_iff.mpr hxne)]
    ring
  · simp only [indicator_of_notMem hx, mul_zero]

private theorem exteriorMomentEnvelope_integrable {N : ℕ} {a s M : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (has : a < s) (hM : 0 ≤ M) :
    Integrable ((CriticalProfile.exteriorSet N 1).indicator
      (fun x => momentEnvelope N a M ‖x‖ ^ s)) (lebesgue N) := by
  have hi := (CriticalProfile.exteriorEnvelopePower_integrable hN ha has).const_mul
    (M ^ (s / a))
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ CriticalProfile.exteriorSet N 1
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    simpa only [indicator_of_mem hx] using (momentEnvelope_rpow hM hxpos).symm
  · simp only [indicator_of_notMem hx, mul_zero]

private theorem weakRadial_ae_momentEnvelope {N : ℕ} {a M : ℝ} {f : Profile N}
    (hN : 1 ≤ N) (ha : 0 < a)
    (hf : MemLp f (ENNReal.ofReal a) (lebesgue N))
    (w : WeakRadialWitness f) (hM : localLq a f ≤ M) :
    ∀ᵐ x ∂lebesgue N, x ≠ 0 → ‖f x‖ ≤ momentEnvelope N a M ‖x‖ := by
  filter_upwards [w.ae_eq] with x hx hxne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  rw [hx, Real.norm_eq_abs, abs_of_nonneg (w.nonnegative _ hxpos)]
  exact radial_le_momentEnvelope hN ha hxpos hf w hM

/-- Paid nonunit q/L2 envelopes give actual whole-space power convergence.
The two endpoint bounds remain inequalities rather than assumed equalities. -/
theorem radial_intermediate_power_tendsto {N : ℕ} {q s M2 Mq : ℝ}
    (hN : 1 ≤ N) (hs2 : 2 < s) (hsq : s < q)
    {u : ℕ → Profile N} {v : Profile N}
    (w : ∀ n, WeakRadialWitness (u n)) (wv : WeakRadialWitness v)
    (hu2 : ∀ n, MemLp (u n) 2 (lebesgue N))
    (huq : ∀ n, MemLp (u n) (ENNReal.ofReal q) (lebesgue N))
    (hv2 : MemLp v 2 (lebesgue N))
    (hvq : MemLp v (ENNReal.ofReal q) (lebesgue N))
    (hM2 : ∀ n, massL2 (u n) ≤ M2) (hMq : ∀ n, localLq q (u n) ≤ Mq)
    (hvM2 : massL2 v ≤ M2) (hvMq : localLq q v ≤ Mq)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq s (u n - v)) atTop (𝓝 (0 : ℝ)) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hs : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hs2
  have hq : 0 < q := hs.trans hsq
  have hM2nn : 0 ≤ M2 := (massL2_nonneg (u 0)).trans (hM2 0)
  have hMqnn : 0 ≤ Mq := (localLq_nonneg q (u 0)).trans (hMq 0)
  let A : Profile N := (Metric.ball (0 : Space N) 2).indicator
    (fun x => momentEnvelope N q Mq ‖x‖ ^ s)
  let B : Profile N := (CriticalProfile.exteriorSet N 1).indicator
    (fun x => momentEnvelope N 2 M2 ‖x‖ ^ s)
  let bound : Profile N := fun x => 2 * (A x + B x)
  let F : ℕ → Profile N := fun n => absPow s (u n - v)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |u n x - v x| ^ s) (lebesgue N)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hu2 n).aestronglyMeasurable.sub hv2.aestronglyMeasurable).norm.aemeasurable.pow_const s).aestronglyMeasurable
  have hI : Integrable bound (lebesgue N) := by
    exact (((coreMomentEnvelope_integrable hN hq hsq hMqnn).add
      (exteriorMomentEnvelope_integrable hN (by norm_num) hs2 hM2nn)).const_mul 2).congr
        (Eventually.of_forall fun x => rfl)
  have hAnn (x : Space N) : 0 ≤ A x := by
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · simp only [A, indicator_of_mem hx]
      exact Real.rpow_nonneg (Real.rpow_nonneg
        (div_nonneg hMqnn (mul_nonneg (pow_nonneg (norm_nonneg x) _)
          (AlphaZero.unitVolume_pos N).le)) _) _
    · simp only [A, indicator_of_notMem hx, le_refl]
  have hBnn (x : Space N) : 0 ≤ B x := by
    by_cases hx : x ∈ CriticalProfile.exteriorSet N 1
    · simp only [B, indicator_of_mem hx]
      exact Real.rpow_nonneg (Real.rpow_nonneg
        (div_nonneg hM2nn (mul_nonneg (pow_nonneg (norm_nonneg x) _)
          (AlphaZero.unitVolume_pos N).le)) _) _
    · simp only [B, indicator_of_notMem hx, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hu2r (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2
  have hM2r (n : ℕ) : localLq 2 (u n) ≤ M2 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hM2 n
  have hvM2r : localLq 2 v ≤ M2 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hvM2
  have henvq (n : ℕ) := weakRadial_ae_momentEnvelope hN hq (huq n) (w n) (hMq n)
  have henv2 (n : ℕ) := weakRadial_ae_momentEnvelope hN (by norm_num) (hu2r n) (w n) (hM2r n)
  have hvenvq := weakRadial_ae_momentEnvelope hN hq hvq wv hvMq
  have hvenv2 := weakRadial_ae_momentEnvelope hN (by norm_num) hv2r wv hvM2r
  have hbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖F n x‖ ≤ bound x := by
    filter_upwards [hne, (w n).ae_eq, wv.ae_eq,
      henvq n, henv2 n, hvenvq, hvenv2] with x hxne hueq hveq huqenv hu2env hvqenv hv2env
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hux : 0 ≤ u n x := by rw [hueq]; exact (w n).nonnegative _ hxpos
    have hvx : 0 ≤ v x := by rw [hveq]; exact wv.nonnegative _ hxpos
    have hFnorm : ‖F n x‖ = |u n x - v x| ^ s := by
      change ‖(|u n x - v x| ^ s : ℝ)‖ = |u n x - v x| ^ s
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hFnorm]
    have hdiff := CriticalProfile.nonnegative_power_difference_le hs.le hux hvx
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · have hup : u n x ^ s ≤ momentEnvelope N q Mq ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hux _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hux] using huqenv hxne
      have hvp : v x ^ s ≤ momentEnvelope N q Mq ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hvx _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hvx] using hvqenv hxne
      have hAval : A x = momentEnvelope N q Mq ‖x‖ ^ s := indicator_of_mem hx _
      change |u n x - v x| ^ s ≤ 2 * (A x + B x)
      rw [hAval]
      linarith [hBnn x]
    · have hnorm : 2 ≤ ‖x‖ := by
        exact le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
      have hxe : x ∈ CriticalProfile.exteriorSet N 1 := by change 1 < ‖x‖; linarith
      have hup : u n x ^ s ≤ momentEnvelope N 2 M2 ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hux _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hux] using hu2env hxne
      have hvp : v x ^ s ≤ momentEnvelope N 2 M2 ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hvx _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hvx] using hv2env hxne
      have hBval : B x = momentEnvelope N 2 M2 ‖x‖ ^ s := indicator_of_mem hxe _
      change |u n x - v x| ^ s ≤ 2 * (A x + B x)
      rw [hBval]
      linarith [hAnn x]
  have hpowcont : Continuous (fun z : ℝ => |z| ^ s) :=
    continuous_abs.rpow_const (fun _ => Or.inr hs.le)
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    have hz : Tendsto (fun n => u n x - v x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hx.sub_const (v x)
    simpa only [F, absPow, Pi.sub_apply, Function.comp_def, abs_zero, Real.zero_rpow hs.ne'] using
      (hpowcont.tendsto (0 : ℝ)).comp hz
  have hi := tendsto_integral_of_dominated_convergence bound hF hI hbound hlim
  simpa only [localLq, F, integral_zero] using hi

/-- The same original-ground Helly subsequence converges at every strict
intermediate exponent. No original family or endpoint equality is assumed. -/
theorem original_ground_intermediate_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N p q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 ∧
        ∀ s : ℝ, 2 < s → s < q →
          MemLp v (ENNReal.ofReal s) (lebesgue N) ∧
          Tendsto (fun n => localLq s (u (sigma n) - v)) atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) (ENNReal.ofReal s) (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB⟩ :=
    original_ground_ae_subsequence hN hpLower hpUpper hq halpha hu w
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAcommon : Tendsto (fun n => commonMass N p q (alpha n)) atTop
      (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N p q (alpha n)) atTop
      (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  obtain ⟨M2, hM2⟩ := hA.bddAbove_range
  obtain ⟨Mq, hMq⟩ := hB.bddAbove_range
  have hAupper : commonMass N p q 2 ≤ M2 :=
    le_of_tendsto' hA (fun n => hM2 ⟨n, rfl⟩)
  have hBupper : commonLocal N p q 2 ≤ Mq :=
    le_of_tendsto' hB (fun n => hMq ⟨n, rfl⟩)
  have hu2 (n : ℕ) : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  have hu2r (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2
  refine ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro s hs2 hsq
  have hs : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hs2
  have hv_s := CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
    hs2.le hsq.le hv2r hvq
  have hu_s (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal s) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hs2.le hsq.le (hu2r (sigma n)) (huq (sigma n))
  have hlimit := radial_intermediate_power_tendsto (by omega : 1 ≤ N) hs2 hsq
    (fun n => w (sigma n)) wv (fun n => hu2 (sigma n)) (fun n => huq (sigma n)) hv2 hvq
    (fun n => hM2 ⟨sigma n, rfl⟩) (fun n => hMq ⟨sigma n, rfl⟩)
    (hvA.trans hAupper) (hvB.trans hBupper) hpoint
  refine ⟨hv_s, hlimit, ?_⟩
  exact CriticalProfile.eLpNorm_tendsto_zero_of_power_error hs
    (Eventually.of_forall fun n => (hu_s n).sub hv_s) hlimit

end TfcTf000.NearNewtonIntermediate
end
end


section

/-!
# Actual density limits from the original intermediate-power subsequence

F043 / TF008, original all-ground-state-compactness Section 4. Literal Lp
norm continuity pays the true varying power moments. The source's min
argument gives finite variable-moment strong convergence for r>=1; the
fixed unit-moment result is not applied to nonunit original grounds.
The same extracted subsequence works for every 1<=r with 2<p*r<q.
No endpoint equality, nonzero/ground limit or weighted capture is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonDensityConvergence

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

private theorem nonnegative_power_error_le {r a b : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| ^ r ≤ |a ^ r - b ^ r| := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  by_cases hab : b ≤ a
  · have hpow : b ^ r ≤ a ^ r := Real.rpow_le_rpow hb hab hr0
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hab) hb hr
    simp only [sub_add_cancel] at hsum
    linarith
  · have hba : a ≤ b := le_of_not_ge hab
    have hpow : a ^ r ≤ b ^ r := Real.rpow_le_rpow ha hba hr0
    rw [abs_sub_comm a b, abs_sub_comm (a ^ r) (b ^ r),
      abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hba) ha hr
    simp only [sub_add_cancel] at hsum
    linarith

private theorem localPower_eq_norm_toLp_rpow {N : ℕ} {r : ℝ} {f : Profile N}
    (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    localLq r f = ‖hf.toLp f‖ ^ r := by
  have hi := hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] at hi
  change eLpNorm f (ENNReal.ofReal r) (lebesgue N) =
    ENNReal.ofReal ((localLq r f) ^ r⁻¹) at hi
  rw [Lp.norm_toLp f hf, hi,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg r f) _)]
  exact (Real.rpow_inv_rpow (localLq_nonneg r f) hr.ne').symm

private theorem density_memLp_of_power {N : ℕ} {p r : ℝ} {f : Profile N}
    (hp : 0 < p) (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal (p*r)) (lebesgue N)) :
    MemLp (absPow p f) (ENNReal.ofReal r) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow p f) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |f x| ^ p) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  apply (CriticalProfile.finite_power_integrable (mul_pos hp hr) hf).congr
  filter_upwards with x
  simp only [absPow, ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (f x))]

/-- Literal density moments, with the original absolute-value convention. -/
theorem density_moment_eq {N : ℕ} (p r : ℝ) (f : Profile N) :
    localLq r (absPow p f) = localLq (p*r) f := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (f x))]

/-- Actual Lp norm continuity pays the power moment, rather than assuming it. -/
theorem power_moment_tendsto_of_eLpNorm {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (herror : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal r) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞))) :
    Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr⟩
  let F : ℕ → Lp ℝ (ENNReal.ofReal r) (lebesgue N) := fun n => (hf n).toLp (f n)
  let V : Lp ℝ (ENNReal.ofReal r) (lebesgue N) := hv.toLp v
  have hdist : Tendsto (fun n => dist (F n) V) atTop (𝓝 (0 : ℝ)) := by
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herror
    simpa only [F, V, Lp.dist_edist, Lp.edist_toLp_toLp,
      ENNReal.toReal_zero, Function.comp_def] using hreal
  have hLp : Tendsto F atTop (𝓝 V) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnorm := hLp.norm.rpow_const (Or.inr hr0.le)
  simpa only [F, V, ← localPower_eq_norm_toLp_rpow hr0] using hnorm

/-- The original min/Scheffe passage retains converging finite moments,
including nonunit and varying input moments, at every r>=1. -/
theorem variable_power_error_tendsto {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Profile N} {v : Profile N}
    (hfn : ∀ n, NonnegativeAE (f n)) (hvn : NonnegativeAE v)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (hmoment : Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq r (f n-v)) atTop (𝓝 (0 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hFi (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0 (hf n)
  have hVi : Integrable (absPow r v) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0 hv
  let G : ℕ → Profile N := fun n x => min (absPow r (f n) x) (absPow r v x)
  let H : ℕ → Profile N := fun n x => |absPow r (f n) x - absPow r v x|
  have hGmeas (n : ℕ) : AEStronglyMeasurable (G n) (lebesgue N) :=
    ((hFi n).aemeasurable.min hVi.aemeasurable).aestronglyMeasurable
  have hGbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖G n x‖ ≤ absPow r v x := by
    filter_upwards with x
    have hnn : 0 ≤ G n x := le_min
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_right _ _
  have hGi (n : ℕ) : Integrable (G n) (lebesgue N) := hVi.mono' (hGmeas n) (hGbound n)
  have hGpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => G n x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [hpoint] with x hx
    have hpx : Tendsto (fun n => absPow r (f n) x) atTop (𝓝 (absPow r v x)) :=
      hx.abs.rpow_const (Or.inr hr0.le)
    simpa only [G, min_self] using hpx.min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => absPow r v x) atTop (𝓝 (absPow r v x)))
  have hGlim := tendsto_integral_of_dominated_convergence (absPow r v)
    hGmeas hVi hGbound hGpoint
  change Tendsto (fun n => ∫ x, G n x ∂lebesgue N) atTop (𝓝 (localLq r v)) at hGlim
  have hHi (n : ℕ) : Integrable (H n) (lebesgue N) := by
    exact ((hFi n).sub hVi).norm.congr (Eventually.of_forall fun x => by
      simp only [H, Pi.sub_apply, Real.norm_eq_abs])
  have hmin (a b : ℝ) : |a-b| = a+b-2*min a b := by
    by_cases hab : a ≤ b
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · have hba : b ≤ a := le_of_not_ge hab
      rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  have hHint (n : ℕ) : (∫ x, H n x ∂lebesgue N) =
      localLq r (f n) + localLq r v - 2*(∫ x, G n x ∂lebesgue N) := by
    have hsum : Integrable (fun x => absPow r (f n) x + absPow r v x) (lebesgue N) :=
      ((hFi n).add hVi).congr (Eventually.of_forall fun x => rfl)
    calc
      _ = ∫ x, (absPow r (f n) x + absPow r v x) - 2 * G n x ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => hmin _ _
      _ = _ := by
        rw [integral_sub hsum ((hGi n).const_mul 2),
          integral_add (hFi n) hVi, integral_const_mul]
        rfl
  have hHlim : Tendsto (fun n => ∫ x, H n x ∂lebesgue N) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n => localLq r (f n) + localLq r v -
        2 * (∫ x, G n x ∂lebesgue N)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [two_mul, sub_self] using
        (hmoment.add_const (localLq r v)).sub (hGlim.const_mul 2)
    exact ht.congr (fun n => (hHint n).symm)
  have hupper (n : ℕ) : localLq r (f n-v) ≤ ∫ x, H n x ∂lebesgue N := by
    apply integral_mono_ae (CriticalProfile.finite_power_integrable hr0 ((hf n).sub hv)) (hHi n)
    filter_upwards [hfn n, hvn] with x hfx hvx
    simpa only [absPow, Pi.sub_apply, H, abs_of_nonneg hfx, abs_of_nonneg hvx] using
      nonnegative_power_error_le hr hfx hvx
  exact squeeze_zero (fun n => localLq_nonneg r (f n-v)) hupper hHlim

/-- Intermediate raw strong convergence pays both actual density norm limits.
This supporting statement introduces no positivity assumption on raw profiles. -/
theorem density_power_error_tendsto {N : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : 1 ≤ r) (hpr : 1 ≤ p*r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal (p*r)) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal (p*r)) (lebesgue N))
    (herror : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal (p*r)) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq r (absPow p (f n)-absPow p v)) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n => eLpNorm (absPow p (f n)-absPow p v)
      (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hfd (n : ℕ) := density_memLp_of_power hp hr0 (hf n)
  have hvd := density_memLp_of_power hp hr0 hv
  have hm : Tendsto (fun n => localLq r (absPow p (f n))) atTop
      (𝓝 (localLq r (absPow p v))) := by
    simpa only [density_moment_eq] using power_moment_tendsto_of_eLpNorm hpr hf hv herror
  have hpd : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow p (f n) x) atTop (𝓝 (absPow p v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr hp.le)
  have hlim := variable_power_error_tendsto hr
    (fun n => Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hfd hvd hm hpd
  exact ⟨hlim, CriticalProfile.eLpNorm_tendsto_zero_of_power_error hr0
    (Eventually.of_forall fun n => (hfd n).sub hvd) hlim⟩

/-- EVERY original-ground sequence has one actual density subsequence at
all strict intermediate power exponents, before any endpoint recovery. -/
theorem original_ground_density_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N p q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 ∧
        ∀ r : ℝ, 1 ≤ r → 2 < p*r → p*r < q →
          MemLp (absPow p v) (ENNReal.ofReal r) (lebesgue N) ∧
          Tendsto (fun n => localLq r (absPow p (u (sigma n))-absPow p v))
            atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (absPow p (u (sigma n))-absPow p v)
            (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hmiddle⟩ :=
    NearNewtonIntermediate.original_ground_intermediate_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have hu2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro r hr hpr2 hprq
  obtain ⟨hvpr, hIpr, hEpr⟩ := hmiddle (p*r) hpr2 hprq
  have hupr (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (p*r)) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hpr2.le hprq.le (hu2 (sigma n)) (huq (sigma n))
  have hlim := density_power_error_tendsto hp2.p_pos hr (by linarith : 1 ≤ p*r)
    hupr hvpr hEpr hpoint
  exact ⟨density_memLp_of_power hp2.p_pos (zero_lt_one.trans_le hr) hvpr, hlim.1, hlim.2⟩

end TfcTf000.NearNewtonDensityConvergence
end
end


section

/-!
# The actual fixed Newton interaction on the original subsequence

F043 / TF008, first implication in all-ground-state-compactness (4.3).
The existing kernel/exponent theorem is applied on a smaller moment
interval to make its public closed bounds strict for the original p,q.
This auxiliary parameter tuple is only an exponent-choice input; it is
never used as a solution or ground-state family. Mixed Young integrability
and the quantitative bound are reused. No endpoint equality, nonzero
limit, varying-alpha interaction limit or all-ground capture is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonFixedInteraction

open TfcTf000.AlphaZero TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters
  TfcTf000.NearNewtonGroundMoments TfcTf000.NearNewtonInteraction

/-- Strict intermediate density powers follow by reusing the already
proved split-exponent package on a smaller moment interval. -/
theorem exists_strict_split_exponents {params : Parameters}
    (hp : params.IsAdmissible) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        2 < params.p * rn ∧ params.p * rn < params.q ∧
        ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ)) ∧
      (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        2 < params.p * rf ∧ params.p * rf < params.q ∧
        (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf) := by
  let crit : ℝ := 2 * (params.N : ℝ) / ((params.N : ℝ) + params.alpha)
  obtain ⟨p', hp'lo, hp'p⟩ := exists_between hp.2.2.2.1
  have hp'0 : 0 < p' :=
    (div_pos hp.N_add_alpha_pos hp.N_pos_real).trans hp'lo
  have hchi : crit < params.q / params.p := by
    apply (lt_div_iff₀ hp.p_pos).2
    calc
      crit * params.p = 2 * (params.N : ℝ) * params.p /
          ((params.N : ℝ) + params.alpha) := by dsimp [crit]; ring
      _ < params.q := hp.2.2.2.2
  obtain ⟨b, hcb, hbq⟩ := exists_between hchi
  let aux : Parameters :=
    { N := params.N, alpha := params.alpha, p := p', q := p' * b }
  have haux : aux.IsAdmissible := by
    change 1 ≤ params.N ∧ 0 < params.alpha ∧ params.alpha < (params.N : ℝ) ∧
      ((params.N : ℝ) + params.alpha) / (params.N : ℝ) < p' ∧
      2 * (params.N : ℝ) * p' / ((params.N : ℝ) + params.alpha) < p' * b
    refine ⟨hp.1, hp.alpha_pos, hp.alpha_lt_N, hp'lo, ?_⟩
    calc
      _ = p' * crit := by dsimp [crit]; ring
      _ < p' * b := mul_lt_mul_of_pos_left hcb hp'0
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := haux.exists_split_exponents
  change (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
      2 ≤ p' * rn ∧ p' * rn ≤ p' * b ∧
      ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ)) at hn
  change (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
      2 ≤ p' * rf ∧ p' * rf ≤ p' * b ∧
      (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf) at hf
  have hstrict (r : ℝ) (hr : 1 < r) (hlo : 2 ≤ p' * r)
      (hhi : p' * r ≤ p' * b) : 2 < params.p * r ∧ params.p * r < params.q := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hrb : r ≤ b := (mul_le_mul_iff_of_pos_left hp'0).mp hhi
    refine ⟨hlo.trans_lt (mul_lt_mul_of_pos_right hp'p hr0), ?_⟩
    have hrq : r < params.q / params.p := hrb.trans_lt hbq
    have hmul := (lt_div_iff₀ hp.p_pos).1 hrq
    simpa only [mul_comm] using hmul
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  exact ⟨rn, rf, tn, tf,
    ⟨hn1, hn2, htn, hbn, (hstrict rn hn1 hnlo hnhi).1,
      (hstrict rn hn1 hnlo hnhi).2, hnker⟩,
    ⟨hf1, hf2, htf, hbf, (hstrict rf hf1 hflo hfhi).1,
      (hstrict rf hf1 hflo hfhi).2, hfker⟩⟩

private theorem pairEnergy_difference_eq {N : ℕ} {r t : ℝ} {K f g : Profile N}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    pairEnergy K f f - pairEnergy K g g =
      pairEnergy K (f-g) f + pairEnergy K g (f-g) := by
  have hff : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hf hf hK
  have hgg : Integrable (pairIntegrand K g g) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hg hg hK
  have hdf : Integrable (pairIntegrand K (f-g) f) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance (hf.sub hg) hf hK
  have hgd : Integrable (pairIntegrand K g (f-g)) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hg (hf.sub hg) hK
  unfold pairEnergy
  rw [← integral_sub hff hgg, ← integral_add hdf hgd]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [Pi.sub_apply, Pi.add_apply, pairIntegrand]
    ring

/-- Genuine fixed-kernel pair-energy continuity from the actual finite
power error. Both norm factors and all mixed integral identities are paid. -/
theorem pairEnergy_tendsto_of_power_error {N : ℕ} {r t : ℝ}
    (hr : 1 ≤ r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    {K : Profile N} {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (herror : Tendsto (fun n => localLq r (f n-v)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => pairEnergy K (f n) (f n)) atTop (𝓝 (pairEnergy K v v)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrecip : 0 < 1 / r := one_div_pos.mpr hr0
  have hE : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal r) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) :=
    CriticalProfile.eLpNorm_tendsto_zero_of_power_error hr0
      (Eventually.of_forall fun n => (hf n).sub hv) herror
  have hM := NearNewtonDensityConvergence.power_moment_tendsto_of_eLpNorm hr hf hv hE
  have hErrNorm : Tendsto (fun n => momentNorm r (f n-v)) atTop (𝓝 (0 : ℝ)) := by
    have h := herror.rpow_const (Or.inr hrecip.le)
    simpa only [momentNorm, localLq, absPow, Real.zero_rpow hrecip.ne'] using h
  have hFnNorm : Tendsto (fun n => momentNorm r (f n)) atTop (𝓝 (momentNorm r v)) := by
    simpa only [momentNorm, localLq, absPow] using hM.rpow_const (Or.inr hrecip.le)
  have hbound (n : ℕ) : |pairEnergy K (f n) (f n) - pairEnergy K v v| ≤
      momentNorm r (f n-v) * (momentNorm r (f n) + momentNorm r v) * momentNorm t K := by
    have h1 := NearNewtonYoung.mixed_pairEnergy_abs_bound hr0 ht hbalance
      ((hf n).sub hv) (hf n) hK
    have h2 := NearNewtonYoung.mixed_pairEnergy_abs_bound hr0 ht hbalance
      hv ((hf n).sub hv) hK
    change |pairEnergy K (f n-v) (f n)| ≤
      momentNorm r (f n-v) * momentNorm r (f n) * momentNorm t K at h1
    change |pairEnergy K v (f n-v)| ≤
      momentNorm r v * momentNorm r (f n-v) * momentNorm t K at h2
    calc
      _ = |pairEnergy K (f n-v) (f n) + pairEnergy K v (f n-v)| := by
        rw [pairEnergy_difference_eq hr0 ht hbalance (hf n) hv hK]
      _ ≤ |pairEnergy K (f n-v) (f n)| + |pairEnergy K v (f n-v)| := abs_add_le _ _
      _ ≤ momentNorm r (f n-v) * momentNorm r (f n) * momentNorm t K +
          momentNorm r v * momentNorm r (f n-v) * momentNorm t K := add_le_add h1 h2
      _ = _ := by ring
  have hmajor : Tendsto (fun n =>
      momentNorm r (f n-v) * (momentNorm r (f n) + momentNorm r v) * momentNorm t K)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (hErrNorm.mul (hFnNorm.add tendsto_const_nhds)).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => momentNorm t K) atTop (𝓝 (momentNorm t K)))
  have habs := squeeze_zero (fun n => abs_nonneg _) hbound hmajor
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using habs)

/-- Every original-ground sequence has one subsequence with the literal
fixed Newton interaction limit. No endpoint recovery is inserted. -/
theorem original_ground_fixed_interaction_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        AdmissibleFunction (nearParameters N p q 2) v ∧
        massL2 v ≤ commonMass N p q 2 ∧ localLq q v ≤ commonLocal N p q 2 ∧
        Tendsto (fun n => interaction (nearParameters N p q 2) (u (sigma n)))
          atTop (𝓝 (interaction (nearParameters N p q 2) v)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hdensity⟩ :=
    NearNewtonDensityConvergence.original_ground_density_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have hvad : AdmissibleFunction (nearParameters N p q 2) v := ⟨hv2, hvq⟩
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (u (sigma n)) := by
    have hraw : AdmissibleFunction (nearParameters N p q (alpha (sigma n)))
        (u (sigma n)) := (hu (sigma n)).isPohozaevCompetitor.1
    exact hraw
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := exists_strict_split_exponents hp2
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  have hnear : MemLp (rieszNearKernel N 2) (ENNReal.ofReal tn) (lebesgue N) :=
    rieszNearKernel_memLp hp2.1 hp2.alpha_pos hp2.alpha_lt_N (zero_lt_one.trans htn) hnker
  have hfar : MemLp (rieszFarKernel N 2) (ENNReal.ofReal tf) (lebesgue N) :=
    rieszFarKernel_memLp hp2.1 hp2.alpha_pos hp2.alpha_lt_N (zero_lt_one.trans htf) hfker
  obtain ⟨hvNear, hNearError, hNearLpError⟩ := hdensity rn hn1.le hnlo hnhi
  obtain ⟨hvFar, hFarError, hFarLpError⟩ := hdensity rf hf1.le hflo hfhi
  have huNear (n : ℕ) : MemLp (absPow p (u (sigma n))) (ENNReal.ofReal rn) (lebesgue N) :=
    (huad n).density_memLp hp2 (zero_lt_one.trans hn1) hnlo.le hnhi.le
  have huFar (n : ℕ) : MemLp (absPow p (u (sigma n))) (ENNReal.ofReal rf) (lebesgue N) :=
    (huad n).density_memLp hp2 (zero_lt_one.trans hf1) hflo.le hfhi.le
  have hNearLim := pairEnergy_tendsto_of_power_error hn1.le htn hbn
    huNear hvNear hnear hNearError
  have hFarLim := pairEnergy_tendsto_of_power_error hf1.le htf hbf
    huFar hvFar hfar hFarError
  have hsplit (a : Profile N) (ha : AdmissibleFunction (nearParameters N p q 2) a) :
      interaction (nearParameters N p q 2) a =
        pairEnergy (rieszNearKernel N 2) (absPow p a) (absPow p a) +
          pairEnergy (rieszFarKernel N 2) (absPow p a) (absPow p a) := by
    have han := ha.density_memLp hp2 (zero_lt_one.trans hn1) hnlo.le hnhi.le
    have haf := ha.density_memLp hp2 (zero_lt_one.trans hf1) hflo.le hfhi.le
    have hiN : Integrable (pairIntegrand (rieszNearKernel N 2) (absPow p a) (absPow p a))
        ((lebesgue N).prod (lebesgue N)) :=
      YoungEnergy.trilinear_integrable_of_one_lt_t (zero_lt_one.trans hn1) htn hbn han han hnear
    have hiF : Integrable (pairIntegrand (rieszFarKernel N 2) (absPow p a) (absPow p a))
        ((lebesgue N).prod (lebesgue N)) :=
      YoungEnergy.trilinear_integrable_of_one_lt_t (zero_lt_one.trans hf1) htf hbf haf haf hfar
    rw [interaction_eq_pairEnergy hp2 ha]
    change pairEnergy (rieszKernel N 2) (absPow p a) (absPow p a) = _
    unfold pairEnergy
    rw [← integral_add hiN hiF]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [pairIntegrand, Pi.add_apply]
      rw [congrFun (rieszKernel_eq_near_add_far N 2) (z.1-z.2)]
      ring
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hvad, hvA, hvB, ?_⟩
  have hfun : (fun n => interaction (nearParameters N p q 2) (u (sigma n))) =
      fun n => pairEnergy (rieszNearKernel N 2) (absPow p (u (sigma n))) (absPow p (u (sigma n))) +
        pairEnergy (rieszFarKernel N 2) (absPow p (u (sigma n))) (absPow p (u (sigma n))) := by
    funext n
    exact hsplit (u (sigma n)) (huad n)
  rw [hfun, hsplit v hvad]
  exact hNearLim.add hFarLim

end TfcTf000.NearNewtonFixedInteraction
end
end
end
