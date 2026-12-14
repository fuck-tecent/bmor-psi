import Conjectures.Tfc.Tf000.ConstraintConsequences
import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf010.AlphaZeroBall
import Conjectures.Tfc.Tf010.NearNewtonInteraction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
