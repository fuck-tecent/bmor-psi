import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart094

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: FullAdmissibleSeed

namespace Wu2008DoubleSieve.FullAdmissibleSeed

open Real Set MeasureTheory

open scoped Classical

noncomputable section

def seed (s : ℝ) : ℝ := max 0 ((7/2-s)/750)

def movingKernel (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if truncatedSixthLowerAdmissibleRegion δ v.1 v.2 then
    seed (truncatedSixthLowerS δ v.1 v.2) /
      (v.1*v.2*(truncatedSixthLowerC δ-v.1-v.2)) else 0

def uniformKernel (d : ℝ) (v : ℝ × ℝ) : ℝ :=
  if truncatedSixthLowerAdmissibleRegion d v.1 v.2 then
    seed (truncatedSixthLowerS 0 v.1 v.2) /
      (v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2)) else 0

def Gamma (d : ℝ) : ℝ := 4 * ∫ v : ℝ × ℝ, uniformKernel d v

def Gamma6 : ℝ := Gamma (1/1000)

theorem seed_nonneg (s : ℝ) : 0 ≤ seed s := le_max_left _ _

theorem seed_antitone : Antitone seed := by
  intro s t h
  exact max_le_max le_rfl (by linarith)

theorem seed_lower {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (hs : 2 ≤ s) (hsHi : s ≤ 5) :
    seed s ≤ wuImprovementLimit false δ s := by
  apply max_le
  · exact wuImprovementLimit_nonneg false hδ (by linarith) (by linarith) (by linarith)
  · by_cases h : s < 7/2
    · exact (SecondFunctionalSmallDelta.h_strict hδ hδhi hs h).le
    · have hn := wuImprovementLimit_nonneg false hδ (by linarith)
        (show 1 ≤ s by linarith) (show s ≤ 10 by linarith)
      linarith

theorem region_mono {δ d x y : ℝ} (h : δ ≤ d)
    (hv : truncatedSixthLowerAdmissibleRegion d x y) :
    truncatedSixthLowerAdmissibleRegion δ x y := by
  rcases hv with ⟨⟨ha,hb,hc,he,hf⟩,hg⟩
  refine ⟨⟨ha,hb,hc,he,?_⟩,?_⟩ <;>
    unfold truncatedSixthLowerC at * <;> linarith

theorem denominator_pos {δ x y : ℝ} (hδ : 0 ≤ δ)
    (hv : truncatedSixthLowerAdmissibleRegion δ x y) :
    0 < x*y*(truncatedSixthLowerC δ-x-y) := by
  have hb := truncatedSixthLower_region_bounds hδ hv.1
  have ha := truncatedSixthLower_parameters.1
  exact mul_pos (mul_pos hb.1 hb.2.1) (by linarith [hb.2.2.1])

theorem moving_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (v : ℝ × ℝ) :
    0 ≤ movingKernel δ v := by
  unfold movingKernel
  split_ifs with hv
  · exact div_nonneg (seed_nonneg _) (denominator_pos hδ hv).le
  · exact le_rfl

theorem moving_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (v : ℝ × ℝ) : movingKernel δ v ≤ truncatedSixthMassHKernel δ v := by
  unfold movingKernel truncatedSixthMassHKernel
  split_ifs with hv
  · have hb := truncatedSixthLower_region_bounds hδ.le hv.1
    exact div_le_div_of_nonneg_right (seed_lower hδ hδhi hb.2.2.2.1 hb.2.2.2.2)
      (denominator_pos hδ.le hv).le
  · exact le_rfl

theorem uniform_nonneg {d : ℝ} (hd : 0 ≤ d) (v : ℝ × ℝ) :
    0 ≤ uniformKernel d v := by
  unfold uniformKernel
  split_ifs with hv
  · exact div_nonneg (seed_nonneg _) (denominator_pos le_rfl (region_mono hd hv)).le
  · exact le_rfl

theorem uniform_le_moving {δ d : ℝ} (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    (v : ℝ × ℝ) : uniformKernel d v ≤ movingKernel δ v := by
  by_cases hv : truncatedSixthLowerAdmissibleRegion d v.1 v.2
  · have hvδ := region_mono hδd hv
    have hv0 := region_mono hδ hvδ
    rw [uniformKernel, ite_eq_left hv, movingKernel, ite_eq_left hvδ]
    have hb := truncatedSixthLower_region_bounds hδ hvδ.1
    have hs : truncatedSixthLowerS δ v.1 v.2 ≤ truncatedSixthLowerS 0 v.1 v.2 := by
      unfold truncatedSixthLowerS truncatedSixthLowerC
      exact div_le_div_of_nonneg_right (by linarith) truncatedSixthLower_parameters.1.le
    have hz : v.1*v.2*(truncatedSixthLowerC δ-v.1-v.2) ≤
        v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.1.le hb.2.1.le)
      unfold truncatedSixthLowerC
      linarith
    exact div_le_div₀ (seed_nonneg _) (seed_antitone hs) (denominator_pos hδ hvδ) hz
  · rw [uniformKernel, ite_eq_right hv]
    exact moving_nonneg hδ v

theorem moving_measurable (δ : ℝ) : Measurable (movingKernel δ) := by
  have hs : Measurable (fun v : ℝ × ℝ => seed (truncatedSixthLowerS δ v.1 v.2)) := by
    unfold seed truncatedSixthLowerS
    fun_prop
  have hd : Measurable (fun v : ℝ × ℝ => v.1*v.2*(truncatedSixthLowerC δ-v.1-v.2)) := by fun_prop
  exact (hs.div hd).ite (truncatedSixthMass_regions_measurable δ).2 measurable_const

theorem uniform_measurable (d : ℝ) : Measurable (uniformKernel d) := by
  have hs : Measurable (fun v : ℝ × ℝ => seed (truncatedSixthLowerS 0 v.1 v.2)) := by
    unfold seed truncatedSixthLowerS
    fun_prop
  have hd : Measurable (fun v : ℝ × ℝ => v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2)) := by fun_prop
  exact (hs.div hd).ite (truncatedSixthMass_regions_measurable d).2 measurable_const

theorem moving_integrable {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    Integrable (movingKernel δ) := by
  apply ((truncatedSixthMass_kernels_integrable hδ (by linarith)).2).mono'
    (moving_measurable δ).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (moving_nonneg hδ.le v)]
    exact moving_lower hδ hδhi v)

theorem uniform_integrable {d : ℝ} (hd : 0 < d) (hdhi : d ≤ 1/1000) :
    Integrable (uniformKernel d) := by
  apply (moving_integrable hd hdhi).mono' (uniform_measurable d).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (uniform_nonneg hd.le v)]
    exact uniform_le_moving hd.le le_rfl v)

theorem full_moving_payment {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    4 * (∫ v : ℝ × ℝ, movingKernel δ v) ≤ truncatedSixthLowerHadmdelta δ := by
  rw [(truncatedSixthMass_literal_integrals hδ (by linarith)).2]
  exact mul_le_mul_of_nonneg_left (integral_mono (moving_integrable hδ hδhi)
    (truncatedSixthMass_kernels_integrable hδ (by linarith)).2 (moving_lower hδ hδhi)) (by norm_num)

theorem uniform_payment {δ d : ℝ} (hδ : 0 < δ) (hδd : δ ≤ d) (hdhi : d ≤ 1/1000) :
    Gamma d ≤ truncatedSixthLowerHadmdelta δ := by
  have hd : 0 < d := hδ.trans_le hδd
  have hδhi := hδd.trans hdhi
  exact (mul_le_mul_of_nonneg_left (integral_mono (uniform_integrable hd hdhi)
    (moving_integrable hδ hδhi) (uniform_le_moving hδ.le hδd))
    (by norm_num : (0 : ℝ) ≤ 4)).trans (full_moving_payment hδ hδhi)

theorem uniform_actual_lower {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hdhi : d ≤ 1/1000) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ d ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 →
        ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
          (truncatedSixthLowerF6lin + Gamma d - ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
          (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
            ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
            ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨a,ha,_,hc⟩ := truncatedSixthZeroDelta_actual_lower hε
  refine ⟨min a d,lt_min ha hd,min_le_right _ _,?_⟩
  intro δ hδ hδsmall
  obtain ⟨T,hT,ht⟩ := hc δ hδ (hδsmall.trans_le (min_le_left _ _))
  refine ⟨T,hT,?_⟩
  intro N hN he
  have hg := uniform_payment hδ (hδsmall.le.trans (min_le_right _ _)) hdhi
  have hm := mul_le_mul_of_nonneg_right
    (show truncatedSixthLowerF6lin+Gamma d-ε ≤ truncatedSixthLowerF6lin+truncatedSixthLowerHadmdelta δ-ε by linarith)
    (truncatedSixthClosure_scale_nonneg (hT.trans hN))
  have hm' : (truncatedSixthLowerF6lin+Gamma d-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      (truncatedSixthLowerF6lin+truncatedSixthLowerHadmdelta δ-ε)*wuSingularSeries N*N/log N^(2 : ℕ) := by
    simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using hm
  exact hm'.trans (ht N hN he)

theorem actual_count_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (truncatedSixthLowerF6lin+Gamma6-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
        ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
        ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨d,hd,_,hc⟩ := uniform_actual_lower (d := 1/1000) hε (by norm_num) le_rfl
  exact hc (d/2) (half_pos hd) (half_lt_self hd)

end

end Wu2008DoubleSieve.FullAdmissibleSeed

end

section

-- Source: FullAdmissibleCount

namespace Wu2008DoubleSieve.FullAdmissiblePositive

open Real

open scoped Classical

theorem first_second_fifth_sixth_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) +
        (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  have heps : 0 < ε/6 := by positivity
  obtain ⟨T1,hT1,h1⟩ := BaseLowerCounts.actual_count_lower
    BaseLowerCounts.original_exponents.1 BaseLowerCounts.original_exponents.2.1 heps
  obtain ⟨T2,_,h2⟩ := BaseHGain.original_F2_actual_count heps
  obtain ⟨T5,_,h5⟩ := fifthH_actual_improved_lower heps
  obtain ⟨T6,_,h6⟩ := FullAdmissibleSeed.actual_count_lower heps
  refine ⟨max T1 (max T2 (max T5 T6)),hT1.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hN1 := (le_max_left T1 (max T2 (max T5 T6))).trans hN
  have hN256 := (le_max_right T1 (max T2 (max T5 T6))).trans hN
  have hN2 := (le_max_left T2 (max T5 T6)).trans hN256
  have hN56 := (le_max_right T2 (max T5 T6)).trans hN256
  have hN5 := (le_max_left T5 T6).trans hN56
  have hN6 := (le_max_right T5 T6).trans hN56
  have ha := h1 N hN1 he
  have hb := h2 N hN2 he
  have hc := h5 N hN5 he
  have hd := h6 N hN6 he
  change ((8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))+
    8*BaseHGain.originalGain)-ε/6)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
    (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) at hb
  ring_nf at ha hb hc hd ⊢
  linarith only [ha,hb,hc,hd]

end Wu2008DoubleSieve.FullAdmissiblePositive

namespace Wu2008DoubleSieve.FullAdmissibleMother

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open TruncatedElevenSignedLower SingleUpperHIntegral

open scoped Classical

theorem first_six_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) := by
  obtain ⟨TP, hTP, hP⟩ := FullAdmissiblePositive.first_second_fifth_sixth_actual_lower (half_pos hε)
  obtain ⟨TS, _hTS, hS⟩ :=
    HighSixLowHJoin.actual_pair_integral_psi_upper hδ hδhi (half_pos hε)
  refine ⟨max TP TS, hTP.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hp := hP N ((le_max_left _ _).trans hN) he
  have hs := hS N ((le_max_right _ _).trans hN) he
  unfold truncatedSixthMassScale at hs
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (Gdelta δ (1/3) + Gdelta δ truncatedSixthLowerSigma - gainH34 δ -
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ + ε/2)*
          (wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ _ := by linarith only [hp, hs]

theorem first_six_sub_ninth_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) -
        (variableS3Main N ((N : ℝ)^truncatedSixthLowerBeta)
          ((N : ℝ)^truncatedSixthLowerSigma) : ℝ) := by
  obtain ⟨T6, _hT6, h6⟩ := first_six_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T9, hT9, h9⟩ := original_ninth_upper (half_pos hε)
  refine ⟨max T6 T9, hT9.trans (le_max_right _ _), ?_⟩
  intro N hN he
  have hs := h6 N ((le_max_left _ _).trans hN) he
  have hn := h9 N ((le_max_right _ _).trans hN) he
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (8*J9 + ε/2)*wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := sub_le_sub hs hn

theorem truncated_fixed_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let u := (N : ℝ)^truncatedSixthLowerSigma
      let v := (N : ℝ)^(1/3 : ℝ)
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*(lowerS2 N w u : ℝ) - (lowerS3 N z v : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T, hT, h⟩ := first_six_sub_ninth_actual_lower hδ hδhi hε
  refine ⟨T, hT, ?_⟩
  intro N hN he
  dsimp only
  rw [fixed_expression_literal]
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
    (sub_le_sub_right (h N hN he) _) _) _) _

theorem truncated_fixed_physical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ :=
    SeventhEighth.fixed_weighted_switching_epsilon (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  dsimp only
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  dsimp only at ha
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  have hz : SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha := rfl
  have hw : SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta := rfl
  have hu : SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma := rfl
  have hv : SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) := rfl
  rw [hz, hw, hu, hv] at hb
  push_cast at hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_all_physical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_physical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ := TruncatedFourPhysical.original_sums_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  dsimp only at ha hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

end Wu2008DoubleSieve.FullAdmissibleMother

namespace Wu2008DoubleSieve.FullAdmissibleMother

open Real SingleUpperClassicalLimit SingleUpperHIntegral

open TruncatedElevenClassicalCountLower

noncomputable def psiCoefficient (δ : ℝ) : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
    truncatedSixthLowerF6lin + FullAdmissibleSeed.Gamma6 -
    Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
    4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

end Wu2008DoubleSieve.FullAdmissibleMother

namespace Wu2008DoubleSieve.FullAdmissibleCount

open Real SingleUpperHIntegral HighSixDeltaLimit

noncomputable section

theorem fixed_coefficient_identity (δ : ℝ) :
    FullAdmissibleMother.psiCoefficient δ = HighSixLowHMother.psiCoefficient δ +
      (8*BaseHGain.originalGain+fifthHGain+(FullAdmissibleSeed.Gamma6-47/481250)) := by
  unfold FullAdmissibleMother.psiCoefficient HighSixLowHMother.psiCoefficient
  ring

theorem fixed_same_mother_identity (δ : ℝ) :
    FullAdmissibleMother.psiCoefficient δ = HighSixPsiMother.psiCoefficient δ + gainH34 δ +
      (8*BaseHGain.originalGain+fifthHGain+(FullAdmissibleSeed.Gamma6-47/481250)) := by
  rw [fixed_coefficient_identity, ParentPhase9HalfWeightCount.same_mother_identity]

def unroundedCoefficient : ℝ := Phase20.unroundedCoefficient+
  (2*BaseHGain.originalGain+fifthHGain/4)+(FullAdmissibleSeed.Gamma6-47/481250)/4

theorem Qnew_identity : unroundedCoefficient =
    JointHMotherPayment.unroundedCoefficient+(FullAdmissibleSeed.Gamma6-47/481250)/4 := by
  rfl

end

end Wu2008DoubleSieve.FullAdmissibleCount

end

section

-- Source: U8MotherInsertion

noncomputable section

open Finset Real

open Wu2008DoubleSieve Wu2008DoubleSieve.SeventhEighth

open scoped Classical

namespace U8MotherInsertion

def small (N : ℕ) : Finset NinthLabel :=
  (physicalT8 N).filter fun x => (x.1.1 : ℝ) < (N : ℝ)^(1/10 : ℝ)

def large (N : ℕ) : Finset NinthLabel :=
  (physicalT8 N).filter fun x => (N : ℝ)^(1/10 : ℝ) ≤ (x.1.1 : ℝ)

def largePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (eighthPairs N).filter fun t => (N : ℝ)^(1/10 : ℝ) ≤ (t.1 : ℝ)

theorem physicalT8_card_split (N : ℕ) :
    (physicalT8 N).card = (small N).card + (large N).card := by
  have h := card_filter_add_card_filter_not (s := physicalT8 N)
    (p := fun x : NinthLabel => (x.1.1 : ℝ) < (N : ℝ)^(1/10 : ℝ))
  simpa only [not_lt, small, large] using h.symm

theorem large_eq_physical_pairs (N : ℕ) : large N = physical N (largePairs N) := by
  ext x
  obtain ⟨⟨a,b⟩,r⟩ := x
  simp only [large, physicalT8, physical, largePairs, mem_filter, mem_sigma, mem_range]
  tauto

theorem original_normalization {N : ℕ} (hN : 0 < N) :
    wuSingularSeries N * N / log N^(2 : ℕ) =
      MathlibNt.SieveTheory.SingularSeries.liuSingularSeries N * N / log N^(2 : ℕ) := by
  rw [wuSingularSeries_eq_liu N hN]

theorem large_classical_mass_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((large N).card : ℝ) ≤
        ((8+ε)*wuSingularSeries N/log N)*classicalMass N (largePairs N) +
          ε*wuSingularSeries N*N/log N^(2 : ℕ) := by
  obtain ⟨T,hT,h⟩ := classicalPhysical_upper_coefficient_eight hε
  refine ⟨T,hT,?_⟩
  intro N hN he
  rw [large_eq_physical_pairs]
  apply h N hN he
  intro p hp
  exact eighth_classicalPairGeometry (hT.trans hN) p (mem_filter.mp hp).1

theorem mother_with_literal_split {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (FullAdmissibleMother.psiCoefficient δ + 16*J7 + 8*J8 +
        8*FourRoughClosedMass.I10 + 8*FourRoughClosedMass.I11 - ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((physicalT7 N).card : ℝ) - ((small N).card : ℝ) - ((large N).card : ℝ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
          (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T,hT,h⟩ := FullAdmissibleMother.truncated_fixed_all_physical_lower hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN he
  have hm := h N hN he
  rw [physicalT8_card_split, Nat.cast_add] at hm
  convert hm using 1
  unfold FullAdmissibleMother.psiCoefficient
  ring

end U8MotherInsertion

end

end

section

-- Source: U8LargeClassical

noncomputable section

open Finset Set Real Filter MeasureTheory

open Wu2008DoubleSieve Wu2008DoubleSieve.SeventhEighth

open scoped Classical Topology Interval

namespace U8MotherInsertion

def oldSmallIntegral : ℝ :=
  ∫ t in alpha..(1/10), log (2-3*t)/(t*(1-t))

def largeIntegral : ℝ :=
  ∫ t in (1/10 : ℝ)..(1/3), log (2-3*t)/(t*(1-t))

theorem J8_split : J8 = oldSmallIntegral + largeIntegral := by
  have hsmall : IntervalIntegrable (fun t => log (2-3*t)/(t*(1-t))) volume alpha (1/10) :=
    (eighth_integrand_continuous.mono (by
      intro t ht
      exact ⟨ht.1,ht.2.trans (by norm_num)⟩)).intervalIntegrable_of_Icc (by norm_num [alpha])
  have hlarge : IntervalIntegrable (fun t => log (2-3*t)/(t*(1-t))) volume (1/10) (1/3) :=
    (eighth_integrand_continuous.mono (by
      intro t ht
      exact ⟨(by norm_num [alpha] : alpha ≤ 1/10).trans ht.1,ht.2⟩)).intervalIntegrable_of_Icc (by norm_num)
  exact (intervalIntegral.integral_add_adjacent_intervals hsmall hlarge).symm

theorem largeIntegral_nonneg : 0 ≤ largeIntegral := by
  apply intervalIntegral.integral_nonneg (by norm_num : (1/10 : ℝ) ≤ 1/3)
  intro t ht
  exact div_nonneg (log_nonneg (by linarith [ht.2]))
    (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))

theorem largeIntegral_eq_pairInner :
    largeIntegral = ∫ t in (1/10 : ℝ)..(1/3), pairInner pairLower8 t/t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (1/10 : ℝ) ≤ 1/3)] at ht
  dsimp only
  rw [pairInner8_eq_log ⟨(by norm_num [alpha] : alpha ≤ 1/10).trans ht.1,ht.2⟩]
  rw [div_div, mul_comm (1-t) t]

theorem large_pairSum_le_nested {N : ℕ} (hN : 512 ≤ N) :
    classicalPairSum N (largePairs N) ≤ pairNested N (1/10) pairLower8 := by
  apply classicalPairSum_le_pairNested (by omega) _ _ _ (by norm_num)
  intro p hp
  obtain ⟨hold,hcut⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,_,_,_,hvb,hab,hsize⟩ := lowerPairs_data (mem_filter.mp hold).1
  obtain ⟨hl,_,_,_⟩ := classical_pair_log_geometry (by omega) ha hb hab hcut hvb hsize
  obtain ⟨_,hu,hv,htop⟩ := eighth_pair_log_domain (by omega) hold
  exact ⟨ha,hb,⟨hl,hu.le⟩,hv,htop.le⟩

theorem large_pairSum_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      classicalPairSum N (largePairs N) ≤ largeIntegral+ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (pairNested_eventually_le hε)
  refine ⟨max T 512,le_max_right _ _,?_⟩
  intro N hN
  have h512 := (le_max_right T 512).trans hN
  have h := hT N ((le_max_left T 512).trans hN) (1/10) pairLower8
    (by norm_num) (by norm_num) (fun t ht => pairLower8_bounds ht)
    (fun x _ y _ => pairLower8_lipschitz x y)
  rw [← largeIntegral_eq_pairInner] at h
  exact (large_pairSum_le_nested h512).trans h

theorem large_mass_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      classicalMass N (largePairs N) ≤ (largeIntegral+ε)*N/log N := by
  let η := min 1 (ε/(largeIntegral+2))
  have hJ := largeIntegral_nonneg
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηE : η*(largeIntegral+2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < largeIntegral+2)).mp (min_le_right _ _)
  have hc : (1+η)*(largeIntegral+η) ≤ largeIntegral+ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le]
  obtain ⟨Tp,hTp⟩ := eventually_atTop.mp (classicalMass_sharp_pair_bound hη)
  obtain ⟨Tq,hTq,hq⟩ := large_pairSum_upper hη
  refine ⟨max Tp Tq,hTq.trans (le_max_right _ _),?_⟩
  intro N hN
  have h512 := hTq.trans ((le_max_right Tp Tq).trans hN)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp := hTp N ((le_max_left Tp Tq).trans hN) (largePairs N)
    (fun p hp => eighth_classicalPairGeometry h512 p (mem_filter.mp hp).1)
  have hpair := hq N ((le_max_right Tp Tq).trans hN)
  calc
    _ ≤ (1+η)*((N : ℝ)/log N)*(largeIntegral+η) :=
      hp.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
    _ = ((1+η)*(largeIntegral+η))*((N : ℝ)/log N) := by ring
    _ ≤ (largeIntegral+ε)*((N : ℝ)/log N) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem large_integral_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((large N).card : ℝ) ≤
        (8*largeIntegral+ε)*wuSingularSeries N*N/log N^(2 : ℕ) := by
  let η := min 1 (ε/(largeIntegral+10))
  have hJ := largeIntegral_nonneg
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηE : η*(largeIntegral+10) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < largeIntegral+10)).mp (min_le_right _ _)
  have hc : (8+η)*(largeIntegral+η)+η ≤ 8*largeIntegral+ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le]
  obtain ⟨Ts,hTs,hs⟩ := large_classical_mass_upper hη
  obtain ⟨Tm,_,hm⟩ := large_mass_upper hη
  refine ⟨max Ts Tm,hTs.trans (le_max_left _ _),?_⟩
  intro N hN he
  have h512 := hTs.trans ((le_max_left Ts Tm).trans hN)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N (by omega)
  have hsN := hs N ((le_max_left Ts Tm).trans hN) he
  have hmN := hm N ((le_max_right Ts Tm).trans hN)
  have hmul := mul_le_mul_of_nonneg_left hmN
    (show 0 ≤ (8+η)*wuSingularSeries N/log N by positivity)
  have hscale : 0 ≤ wuSingularSeries N*N/log N^(2 : ℕ) := by positivity
  calc
    _ ≤ ((8+η)*wuSingularSeries N/log N)*((largeIntegral+η)*N/log N) +
          η*wuSingularSeries N*N/log N^(2 : ℕ) := hsN.trans (add_le_add hmul le_rfl)
    _ = ((8+η)*(largeIntegral+η)+η)*(wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ (8*largeIntegral+ε)*(wuSingularSeries N*N/log N^(2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hc hscale
    _ = _ := by ring

end U8MotherInsertion

end

end

section

-- Source: U8MotherSmallResidual

noncomputable section

open Finset Real

open Wu2008DoubleSieve Wu2008DoubleSieve.SeventhEighth

open Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

namespace U8MotherInsertion

theorem fixed_small_debit {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (FullAdmissibleMother.psiCoefficient δ+8*oldSmallIntegral-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) - ((small N).card : ℝ) ≤
          (truncatedSixthFixedExpression N : ℝ) := by
  have heps : 0 < ε/5 := by positivity
  obtain ⟨Ta,hTa,ha⟩ := mother_with_literal_split hδ hδhi heps
  obtain ⟨T7,_,h7⟩ := seventh_eighth_physical_classical_upper heps
  obtain ⟨Th,_,hh⟩ := large_integral_upper heps
  obtain ⟨Tf,_,hf⟩ := FourClassical.physical10_physical11_sum_classical_upper heps
  refine ⟨max Ta (max T7 (max Th Tf)),hTa.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hNa := (le_max_left Ta (max T7 (max Th Tf))).trans hN
  have hN7hf := (le_max_right Ta (max T7 (max Th Tf))).trans hN
  have hN7 := (le_max_left T7 (max Th Tf)).trans hN7hf
  have hNhf := (le_max_right T7 (max Th Tf)).trans hN7hf
  have hNh := (le_max_left Th Tf).trans hNhf
  have hNf := (le_max_right Th Tf).trans hNhf
  have ham := ha N hNa he
  have h7m := (h7 N hN7 he).1
  have hhm := hh N hNh he
  have hfm := hf N hNf he
  rw [J8_split] at ham
  ring_nf at ham h7m hhm hfm ⊢
  linarith only [ham,h7m,hhm,hfm]

theorem ordinary_small_debit {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (FullAdmissibleMother.psiCoefficient δ+8*oldSmallIntegral-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) - ((small N).card : ℝ) ≤
          4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨T1,hT1,hmain⟩ := fixed_small_debit hδ hδhi (half_pos hε)
  obtain ⟨T2,_,herror⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨T3,_,hcutoff⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max T1 (max T2 T3),hT1.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hN1 := (le_max_left T1 (max T2 T3)).trans hN
  have hN23 := (le_max_right T1 (max T2 T3)).trans hN
  have hN2 := (le_max_left T2 T3).trans hN23
  have hN3 := (le_max_right T2 T3).trans hN23
  have hm := hmain N hN1 he
  have hp := herror N hN2
  have hf := truncatedSixth_fixed_le_count (by have := hT1.trans hN1; omega) he (hcutoff N hN3)
  ring_nf at hm hp ⊢
  linarith only [hm,hp,hf]

end U8MotherInsertion

end

end

section

-- Source: FullAdmissibleStrength

namespace Wu2008DoubleSieve.FullAdmissibleStrength

open Real Set MeasureTheory FullAdmissibleSeed

open scoped Classical

noncomputable section

def a : ℝ := truncatedSixthLowerAlpha

def b : ℝ := truncatedSixthLowerBeta

def v : ℝ := (1/2-1/1000)/2

def L : ℝ := 1/2-(7/2)*a

def U : ℝ := 1/2-1/1000-2*a

def R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc b v

def p0 : ℝ := -(v-b)

def p1 : ℝ := (U+L)*(v-b)-(v^2-b^2)

def p2 : ℝ := (U+L)*(v^2-b^2)/2-(v^3-b^3)/3-L*U*(v-b)

def moment : ℝ := (p0*b^3/3+p1*b^2/2+p2*b)-(p0*a^3/3+p1*a^2/2+p2*a)

end

end Wu2008DoubleSieve.FullAdmissibleStrength

end

section

-- Source: U8CanonicalMother

noncomputable section

open Finset Real

open scoped Interval

open Wu2008DoubleSieve

namespace U8CanonicalMother

abbrev L : ℝ := OriginalU8.SymbolicSmallGain.L

abbrev I : ℝ := OriginalU8.Weighted.originalSmallIntegral

def M (N : ℕ) : ℝ := wuSingularSeries N * N / log N ^ (2 : ℕ)

theorem small_eq_physicalSmall (N : ℕ) :
    U8MotherInsertion.small N = U8Literal.physicalSmall N := rfl

theorem scale_eq_liu {N : ℕ} (hN : 0 < N) :
    M N = MathlibNt.SieveTheory.SingularSeries.liuSingularSeries N * N /
      log N ^ (2 : ℕ) := U8MotherInsertion.original_normalization hN

theorem L_eq_oldSmallIntegral : L = U8MotherInsertion.oldSmallIntegral := rfl

theorem ordinary_replacement {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (FullAdmissibleMother.psiCoefficient δ + 8*L - 8*I - ε) * M N ≤
        4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨Tm,hTm,hm⟩ := U8MotherInsertion.ordinary_small_debit hδ hδhi (half_pos hε)
  obtain ⟨Ts,hs⟩ := OriginalU8.Weighted.physicalSmall_original_integral (ε/2) (half_pos hε)
  refine ⟨max Tm Ts,hTm.trans (le_max_left _ _),?_⟩
  intro N hN heven
  have hmN := hm N ((le_max_left _ _).trans hN) heven
  have hsN := hs N ((le_max_right _ _).trans hN) heven
  have h512 : 512 ≤ N := hTm.trans ((le_max_left _ _).trans hN)
  have hnorm := scale_eq_liu (show 0 < N by omega)
  rw [← small_eq_physicalSmall] at hsN
  rw [← L_eq_oldSmallIntegral] at hmN
  have hsM : ((U8MotherInsertion.small N).card : ℝ) ≤ (8*I+ε/2)*M N := by
    rw [hnorm]
    convert hsN using 1
    ring
  have hmM : (FullAdmissibleMother.psiCoefficient δ+8*L-ε/2)*M N -
      ((U8MotherInsertion.small N).card : ℝ) ≤
        4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
    convert hmN using 1
    dsimp [M]
    ring
  nlinarith only [hmM,hsM]

open SingleUpperHIntegral HighSixDeltaLimit

def Q : ℝ := FullAdmissibleCount.unroundedCoefficient

def improvedCoefficient : ℝ := Q + 2*(L-I)

end U8CanonicalMother

end

end

section

-- Source: SixthExactEnvelopeGap

namespace Wu2008DoubleSieve.SixthExactEnvelopeGap

open Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison TotalEndpointComparison

open ClassicalLossBottleneck ClassicalAnalyticLeaves SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable section

open SixthReciprocalTightPayment (chord)

open GlobalSignedActualComparison

def correctedChord (l u t : ℝ) : ℝ := chord l u t-(t-l)*(u-t)/(l*u^2)

def X (x : ℝ) : ℝ := correctedChord a b x

def Y (y : ℝ) : ℝ := correctedChord b (lam-a) y

def Z (z : ℝ) : ℝ := correctedChord (2*a) (1/2-a-b) z

def C (c : ℝ) : ℝ := correctedChord (1/2-b) (1/2-a) c

def envelope (u t : ℝ) : ℝ := (t-1)^5/10*correctedChord 1 u t*(correctedChord 2 (u+1) (t+1))^3

def first (x y : ℝ) : ℝ :=
  envelope ((1/2-a-b)/a-1) ((1/2-x-y)/a-1)*X x*Y y*Z (1/2-x-y)

def second (x : ℝ) : ℝ :=
  (envelope ((1/2-a-b)/(2*a)) ((1/2-x-b)/(2*a))+
   envelope ((1/2-3*a)/b) ((1/2-x-2*a)/b))*
  ((2/3)*(1/2-x-2*a)*((1/2-x-2*a)^2+3*(1/2-x)^2))*C (1/2-x)^4*X x

def outerPoly (w : ℝ) : ℝ :=
    (323383146042311727232165416944420113993332663037463275866070609/90104606177813220638327373177359975893860705396633600000000)*w^6+
    (182556832035386318699340877048478393443152835320373055735861398749625033910898379167074380839832913393419/22256084677010972382619182593724005220862675184111657208016730856023830396604019750000000000000000000)*w^7+
    (-2335760533834098215056960639672524242102146333304757985510001286978885484070927634438481171444326412897300061856885217775650043543/1332186347710419725078765422324030124755363722628240536050971205544866298817735262497707351824973594213000000000000000000000)*w^8+
    (5331603291884793111518348305397771762578385237125131376862120148268203937947937213099466606662596532972637355474133523158248609471953652584411061526834651/148245894202615775902525323161110107328709915906008185632756451720600088190092918485880943294498239726057871849495608243084786200000000000000000000)*w^9+
    (-1513662178538211770084536739708113966800891532879415153766048151202747194663148725750607264004768407897674979565047072996104557671704648913137425109222353892609/3768906277218719786802286333195598539445402627053154937292081817811715608521171964165096362894411218437992589978100483166766225545640000000000000000000)*w^10+
    (45032900132952553128221524275730379032813798605620671925807309975774089659873679492970718658299739436759826070634460308093526229311292520788037376164890516101998980080961/15129716585895590877956998916111474088215030889381659490883887569411507957236727672859218653827239009528178085745967510786664463169818651646375000000000000000000)*w^11+
    (-35721428472445569046544191512266286110681804979090493674205328429414695439043834949316591407884972141585836084697998284285905508325600570408389574410165154745854657554669/2266309835335261879083711349431399724725691173444132073530457499995066379169995268611367010559419990331544012844056159729486493789653834088500000000000000000000)*w^12+
    (6849032805845505793943083169979428902411439862906796986264502959240156656207896284685775298258005446810304633138644739608953827622538097708703283600324856667862832840647/111237429889702713590408701617183050134864021997527518172206921520793441480296423648130743236735285393835223931396499749397665013408036085250000000000000000000)*w^13+
    (-19274309909677239406692890090166417452190316508087551622065846867736965211152976193327520067864712792329666612688758559913283781208514870025049366508847028194276876676433/107814739739250322403011510798192802438406667474526671459215939320153643280902687535880566521758815074024909348891992064800813782226250359550000000000000000000)*w^14+
    (442965784021349085554581056165713858025396604834987403968137775344009509463884748080635055197299201377587428893895552292886101865429119252908339438814106505407896437397771/1155157925777682025746551901409208597554357151512785765634456492715931892295385937884434641304558732935981171595271343551437290523852682423750000000000000000000)*w^15+
    (-10921912936595631298998568798360892211076805771725039081314296341035455718137031894363970856806794794857346390546502946413044028323417400618982836785735089489856763972589/17602406488040868963756981354806988153209251832575783095382194174718962168310642863000908819878990216167332138594610949355234903220612303600000000000000000000)*w^16+
    (187884139711209536097593469409723642463363405082092309298459035107859287717856445488209728688155721810610593907032065711370329072867803332562396849175025174011903010241287/190426033825169400607916434656548326384718269825138017122771009708323318002633318245191649960509075974901138590250791179388450316659351284400000000000000000000)*w^17+
    (-23268519884119094575994779771327174363338881354884260717532992172487000412459628173784908703066454109954459018252022529944545381404064212265437535255090635883448508221520923/8569171522132623027356239559544674687312322142131210770524695436874549310118499321033624248222908418870551236561285603072480264249670807798000000000000000000000)*w^18+
    (435309324976494170267607071510453489437993481161682744230595238045851511739658976718841230507756088818574439060764474413834735639758949472310570505218534919986400188897277/45226183033477732644380153230930227516370589083470279066658114805726788025625413083233016865620905544039020415184562905104756950206595930045000000000000000000)*w^19+
    (-21951066332921582325520015897650352813325885285488870824288199862346324311843549343092661510867774188850522329782121679406707610970566028649468565871043028352206793379240737/793441807604872502532985144402284693269659457604741738011545873784680491677638826021631874835454483228754744126044963247451876319413963685000000000000000000000)*w^20+
    (24897891783568111788320390961603272045197473615340343185076827813482468461822422252333818065194894627601380208454224917690158408595518813501489301906114741518718990427812001/416556948992558063829817200811199463966571215242489412456061583736957258130760383661356734288613603695096240666173605704912235067692330934625000000000000000000)*w^21+
    (-3069289380375692156860247327416996606592668895974499738100390196891935213291856720544787856281308621515602076879648188827882266273/31278401511245566205641105734101134354093566505075568836442522516211435053680827985580459441612019916500000000000000)*w^22+
    (2012640512658927588217089282978716139820383823350191364307265119708768661844453959222918554814530172215086471188218868343867372241/16350073517242000516585123451916502048730727945834956437231318588019613778060432810644331071751737683625000000000000)*w^23+
    (-494884214838433085263867510994356316946858940511187372408708146500566008889585483404230803987627216979121754661977059741585196563/4265236569715304482587423509195609230103668159783032114060343979483377507320112907124608105674366352250000000000000)*w^24+
    (4985465355780349020780555404239611734896244946345291247565302374003818166156454888231180513547639034498625116959874823791186229/63470782287430126228979516505887042114637919044390358840183690170883593858930251594116192048725689765625000000000)*w^25+
    (-11410810010447583119222421598139226275007903207443269124925343976108975135266639765819023272691215851640804131199907628616160887/330048067894636656390693485830612618996117179030829865968955188888594688066437308289404198653373586781250000000000)*w^26+
    (1304141025036721609285429406514219288243356762634876059663443502810665400712862683029506477712156391742485526575545585580603383/171371112176061340818244694565895013709522381419853968868495963461385703419111679304113718531559362367187500000000)*w^27

def payment : ℝ := 4*(outerPoly (lam-b-a)-outerPoly (lam-2*b))

theorem payment_rational : payment = (11036726496519919987780901435819626201841517000401837945251056530389368913723288380055532071672428435311320178062325328718978963653148524253025527956005385187525447730565941302932147477524031040128023365976586586894375722557/234562539606843733228117857091250685817985987735981971345332115530887076804158478399636356319868884658695042406405529821007715356574687649878449962867253279346819241226147718229743925875264465369113432841781248000000000000000) := by
  norm_num [payment,outerPoly,lam,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

theorem payment_bounds : (47052/1000000:ℝ) < payment ∧ payment < 47053/1000000 := by
  rw [payment_rational]
  norm_num

end

end Wu2008DoubleSieve.SixthExactEnvelopeGap

end

section

-- Source: FourMovingLogChord

namespace Wu2008DoubleSieve.FourMovingLogChord

open Real Set MeasureTheory FourRoughClosedMass ClassicalLogFourBounds







open scoped Interval

noncomputable section

def p : ℝ := log (lam-alpha)-log beta

def q : ℝ := log (lam-beta)-log beta

open SharpLogRecurrence

open JointLogTotalComparison TotalEndpointComparison ClassicalAnalyticLeaves



open GlobalSignedActualComparison



end

end Wu2008DoubleSieve.FourMovingLogChord

end

section

-- Source: FifthReciprocalAffineUpper

namespace Wu2008DoubleSieve.FifthReciprocalAffineUpper

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpMassBalance SharpLogRecurrence

open FifthLogTotalMagnitude

open scoped Interval

noncomputable section

def coefficient : ℝ := hi FifthClassicalShape.q-FifthClassicalShape.q/(FifthClassicalShape.q-1)

def rate : ℝ := coefficient/(s0*FifthClassicalShape.q*a^2)

theorem coefficient_nonneg : 0 ≤ coefficient := by norm_num [coefficient, hi, JointLogTotalComparison.V, lowerLog, upperLog, FifthClassicalShape.q, SharpMassBalance.a, truncatedSixthLowerAlpha]

theorem reciprocal_chord {z : ℝ} (hz : s0 ≤ z) (hq : z ≤ FifthClassicalShape.q) :
    1/z ≤ (s0+FifthClassicalShape.q-z)/(s0*FifthClassicalShape.q) := by
  have hp := FifthClassicalShape.parameters
  have hs : 0 < s0 := by linarith [hp.1]
  have hz0 := hs.trans_le hz
  have hq0 := hs.trans hp.2.1
  apply (div_le_div_iff₀ hz0 (mul_pos hs hq0)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hq)]

theorem scalar_upper {z : ℝ} (hz : s0 ≤ z) (hq : z ≤ FifthClassicalShape.q) :
    log (z-1)/z ≤ cap-coefficient*(z-s0)/(s0*FifthClassicalShape.q) := by
  have hp := FifthClassicalShape.parameters
  have hs : 0 < s0 := by linarith [hp.1]
  have hz0 := hs.trans_le hz
  have hQ := (endpoint_logs (show 3 ≤ FifthClassicalShape.q by linarith [hp.1,hp.2.1])).2
  have ht := log_tangent (show 0 < z-1 by linarith [hp.1,hz])
    (show 0 < FifthClassicalShape.q-1 by linarith [hp.1,hp.2.1])
  rw [show z-1-(FifthClassicalShape.q-1)=z-FifthClassicalShape.q by ring] at ht
  have hdiv := div_le_div_of_nonneg_right (show log (z-1) ≤ hi FifthClassicalShape.q+
    (z-FifthClassicalShape.q)/(FifthClassicalShape.q-1) by linarith only [ht,hQ]) hz0.le
  have he : (hi FifthClassicalShape.q+(z-FifthClassicalShape.q)/(FifthClassicalShape.q-1))/z =
    1/(FifthClassicalShape.q-1)+coefficient/z := by unfold coefficient; field_simp; ring
  rw [he] at hdiv
  have hr := mul_le_mul_of_nonneg_left (reciprocal_chord hz hq) coefficient_nonneg
  have hid : 1/(FifthClassicalShape.q-1)+coefficient*((s0+FifthClassicalShape.q-z)/(s0*FifthClassicalShape.q)) =
      cap-coefficient*(z-s0)/(s0*FifthClassicalShape.q) := by
    unfold cap coefficient
    field_simp [hs.ne', (hs.trans hp.2.1).ne']; ring
  simp only [div_eq_mul_inv,one_mul] at hdiv hr hid ⊢
  linarith only [hdiv,hr,hid]

theorem kernel_upper {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    FifthActualIntegralRecovery.logRegular x y ≤ kernel (cap/a) (-rate) x y := by
  have ha := truncatedSixthLower_parameters.1
  have hx0 := ha.trans_le hx
  have hy0 := hx0.trans_le hxy
  have hp := FifthActualIntegralRecovery.parameter_range hx hxy hy
  have hh := scalar_upper hp.1 hp.2
  have h := div_le_div_of_nonneg_right hh (mul_pos ha (mul_pos hx0 hy0)).le
  have hz : 0 < 1/2-x-y := by
    have hb : b < 1/4 := by norm_num [b,truncatedSixthLowerBeta]
    linarith [hxy.trans hy]
  rw [FifthActualIntegralRecovery.log_literal hx hxy hy]
  convert h using 1 <;>
    (dsimp [kernel,rate,s0,truncatedSixthLowerS,truncatedSixthLowerC];
     field_simp [ha.ne',hx0.ne',hy0.ne',hz.ne']; ring)

def descent (D : ℝ) : ℝ := 4*rate*(b*D^2-(b-a)*D)

open JointLogTotalComparison TotalEndpointComparison

open GlobalSignedActualComparison



end

end Wu2008DoubleSieve.FifthReciprocalAffineUpper

end

section

-- Source: U8ActualThreshold

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve

namespace U8ActualThreshold

open OriginalU8.SymbolicSmallGain (a b a_lt_b)

open SharpLogRecurrence (lowerLog upperLog)

open JointLogTotalComparison (V)

def ratio : ℝ := b*(1-a)/(a*(1-b))

def weight (t : ℝ) : ℝ := (b-t)/(t*(1-t)^2)

def primitive (t : ℝ) : ℝ := b*(log t-log (1-t))+(b-1)/(1-t)

def weightMass : ℝ := b*log ratio-(b-a)/(1-a)

def weightLower : ℝ := b*lowerLog ratio-(b-a)/(1-a)

def weightUpper : ℝ := b*V ratio-(b-a)/(1-a)

def gainLower : ℝ := 2*lowerLog (2-3*b)*weightLower

def gainUpper : ℝ := 2*V (2-3*a)*weightUpper

theorem domain {t : ℝ} (ht : t ∈ Icc a b) :
    0 < t ∧ 0 < 1-t ∧ 0 ≤ b-t := by
  dsimp [a,b] at ht ⊢
  constructor
  · linarith [ht.1]
  constructor <;> linarith [ht.2]

theorem weight_nonneg {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ weight t := by
  obtain ⟨hp,hq,hr⟩ := domain ht
  exact div_nonneg hr (mul_pos hp (sq_pos_of_pos hq)).le

theorem weight_integrable : IntervalIntegrable weight volume a b := by
  have hn : Continuous (fun t : ℝ => b-t) := continuous_const.sub continuous_id
  have hd : Continuous (fun t : ℝ => t*(1-t)^2) :=
    continuous_id.mul ((continuous_const.sub continuous_id).pow 2)
  have hw : ContinuousOn weight (uIcc a b) := hn.continuousOn.div hd.continuousOn (fun t ht => by
    rw [uIcc_of_le a_lt_b.le] at ht
    obtain ⟨hp,hq,_⟩ := domain ht
    exact (mul_pos hp (sq_pos_of_pos hq)).ne')
  exact hw.intervalIntegrable

theorem primitive_derivative {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt primitive (weight t) t := by
  obtain ⟨hp,hq,_⟩ := domain ht
  have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  convert (((Real.hasDerivAt_log hp.ne').sub (h.log hq.ne')).const_mul b).add
    ((hasDerivAt_const t (b-1)).div h hq.ne') using 1 <;>
    first | rfl | (dsimp [primitive,weight]; field_simp; ring)

theorem weight_integral : (∫ t in a..b, weight t) = weightMass := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := primitive) (f' := weight)
    (fun t ht => primitive_derivative (by
      rw [uIcc_of_le a_lt_b.le] at ht
      exact ht)) weight_integrable
  rw [hi]
  have ha : (a : ℝ) ≠ 0 := by norm_num [a]
  have hb : (b : ℝ) ≠ 0 := by norm_num [b]
  have hac : (1-a : ℝ) ≠ 0 := by norm_num [a]
  have hbc : (1-b : ℝ) ≠ 0 := by norm_num [b]
  unfold primitive weightMass ratio
  rw [log_div (mul_ne_zero hb hac) (mul_ne_zero ha hbc),
    log_mul hb hac,log_mul ha hbc]
  field_simp
  ring

theorem weight_bounds : weightLower ≤ weightMass ∧ weightMass ≤ weightUpper := by
  have hl := SharpLogRecurrence.log_lower (show (1 : ℝ) ≤ ratio by norm_num [ratio,a,b])
  have hu := JointLogTotalComparison.log_le_V (show (1 : ℝ) ≤ ratio by norm_num [ratio,a,b])
  dsimp [weightLower,weightMass,weightUpper,b]
  constructor <;> linarith only [hl,hu]

theorem endpoint_log_bounds {t : ℝ} (ht : t ∈ Icc a b) :
    lowerLog (2-3*b) ≤ log (2-3*t) ∧ log (2-3*t) ≤ V (2-3*a) := by
  have hl := SharpLogRecurrence.log_lower (show (1 : ℝ) ≤ 2-3*b by norm_num [b])
  have hu := JointLogTotalComparison.log_le_V (show (1 : ℝ) ≤ 2-3*a by norm_num [a])
  have hp : 0 < 2-3*b := by norm_num [b]
  have ht0 : 0 < 2-3*t := hp.trans_le (by linarith [ht.2])
  exact ⟨hl.trans (Real.log_le_log hp (by linarith [ht.2])),
    (Real.log_le_log ht0 (by linarith [ht.1])).trans hu⟩

theorem exact_weight_gain_bounds :
    gainLower ≤ 2*(U8CanonicalMother.L-U8CanonicalMother.I) ∧
    2*(U8CanonicalMother.L-U8CanonicalMother.I) ≤ gainUpper := by
  have hl := intervalIntegral.integral_mono_on a_lt_b.le
    (weight_integrable.const_mul (lowerLog (2-3*b)))
    OriginalU8.SymbolicSmallGain.gain_integrable (fun t ht => by
      calc
        lowerLog (2-3*b)*weight t = weight t*lowerLog (2-3*b) := mul_comm _ _
        _ ≤ weight t*log (2-3*t) :=
          mul_le_mul_of_nonneg_left (endpoint_log_bounds ht).1 (weight_nonneg ht)
        _ = (b-t)*log (2-3*t)/(t*(1-t)^2) := by unfold weight; ring)
  have hu := intervalIntegral.integral_mono_on a_lt_b.le
    OriginalU8.SymbolicSmallGain.gain_integrable
    (weight_integrable.const_mul (V (2-3*a))) (fun t ht => by
      calc
        (b-t)*log (2-3*t)/(t*(1-t)^2) = weight t*log (2-3*t) := by
          unfold weight; ring
        _ ≤ weight t*V (2-3*a) :=
          mul_le_mul_of_nonneg_left (endpoint_log_bounds ht).2 (weight_nonneg ht)
        _ = V (2-3*a)*weight t := mul_comm _ _)
  rw [intervalIntegral.integral_const_mul,weight_integral] at hl hu
  have hl0 : 0 ≤ lowerLog (2-3*b) := by norm_num [lowerLog,b]
  have hu0 : 0 ≤ V (2-3*a) := by norm_num [V,upperLog,lowerLog,a]
  have hwl := mul_le_mul_of_nonneg_left weight_bounds.1 hl0
  have hwu := mul_le_mul_of_nonneg_left weight_bounds.2 hu0
  change gainLower ≤ 2*(OriginalU8.SymbolicSmallGain.L-OriginalU8.Weighted.originalSmallIntegral) ∧
    2*(OriginalU8.SymbolicSmallGain.L-OriginalU8.Weighted.originalSmallIntegral) ≤ gainUpper
  rw [OriginalU8.SymbolicSmallGain.gain_identity]
  unfold gainLower gainUpper
  constructor <;> linarith only [hl,hu,hwl,hwu]

theorem actual_identity : U8CanonicalMother.improvedCoefficient =
    JointHMotherPayment.unroundedCoefficient +
      (FullAdmissibleSeed.Gamma6-47/481250)/4 +
      2*(U8CanonicalMother.L-U8CanonicalMother.I) := by
  rw [U8CanonicalMother.improvedCoefficient,U8CanonicalMother.Q,
    FullAdmissibleCount.Qnew_identity]

theorem gainLower_exact : gainLower =
    118807398821384/25822353100838967 := by
  norm_num [gainLower,weightLower,ratio,a,b,lowerLog]

end U8ActualThreshold

end

end

section

-- Source: GlobalLowerSlack

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve

namespace GlobalLowerSlack

open ClassicalAnalyticLeaves

open FixedCoefficientUpperEnclosure (a b)

open SharpLogRecurrence (lowerLog)

open JointLogTotalComparison (V)

def fifthFloor : ℝ := FifthLogTotalMagnitude.endpoint
  (FifthLogTotalMagnitude.f0/a) (FifthLogTotalMagnitude.slope/a^2)

def fifthLogSlack : ℝ := FifthActualIntegralRecovery.logIntegral-fifthFloor

def fifthRecurrence : ℝ := fifthPairFlin-FifthActualIntegralRecovery.logIntegral

def sixthLogSlack : ℝ := ClassicalLossBottleneck.sixthLogIntegral-AnalyticTotalThreshold.sixthEndpoint

def sixthRecurrence : ℝ := truncatedSixthLowerF6lin-ClassicalLossBottleneck.sixthLogIntegral

def jSlack : ℝ := AnalyticTotalThreshold.jLoss-JointJLossStrength.recovery

def jPaymentSlack : ℝ := JointJLossStrength.recovery-JointJLossStrength.fixedRecovery

def fourSlack : ℝ := AnalyticTotalThreshold.fourLoss-FourActualCapRecovery.recovery

def highSlack : ℝ := BaseGSharedActualRecovery.highKernel-ExactWeightTripleEnclosure.highLower

def middleSlack : ℝ := BaseGSharedActualRecovery.middleKernel-ExactWeightTripleEnclosure.middleLower

def realSlack : ℝ := AnalyticTotalThreshold.baseLoss+highSlack+middleSlack+
  BaseGSharedActualRecovery.lowKernel+jSlack+jPaymentSlack+fifthLogSlack+fifthRecurrence+
  sixthLogSlack+sixthRecurrence+fourSlack

def analyticPaymentSlack : ℝ := GlobalSignedActualComparison.lowerCollected log log-
  GlobalLogRelationPayment.lowerRepaid lowerLog V

def retainedPaymentSlack : ℝ := Phase18.g18+Phase20.psiPaymentLoss-3/10000

def scalarRate : ℝ := (FifthLogTotalMagnitude.slope+1/(2*(FifthClassicalShape.q-1)^2))/FifthClassicalShape.q

def densityRate : ℝ := scalarRate/(a^3*b^2)

def fifthGain : ℝ := (5/3)*densityRate*(b-a)^4

end GlobalLowerSlack

end

end

section

-- Source: BaseSharedSlack

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve

open ClassicalAnalyticLeaves

open FixedCoefficientUpperEnclosure (a s)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u)

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace BaseSharedSlack

theorem trapezoid_defect {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    log (1+z)+z^3/24 ≤ z*(2+z)/(2*(1+z)) := by
  let F : ℝ → ℝ := fun x => x*(2+x)/(2*(1+x))-log (1+x)-x^3/24
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (x^2/(2*(1+x)^2)-x^2/8) x := by
    have hn : 1+x ≠ 0 := by linarith [hx.1]
    convert (((((hasDerivAt_id x).mul ((hasDerivAt_id x).const_add 2)).div
      (((hasDerivAt_id x).const_add 1).const_mul 2) (mul_ne_zero (by norm_num) hn)).sub
      (((hasDerivAt_id x).const_add 1).log hn)).sub
      (((hasDerivAt_id x).pow 3).div_const 24)) using 1 <;>
      first | rfl | (dsimp; field_simp [hn]; ring)
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh := interior_subset hx
      rw [(hd x hh).deriv]
      apply sub_nonneg.mpr
      have hx0 : 0 < 1+x := by linarith [hh.1]
      apply (le_div_iff₀ (show 0 < 2*(1+x)^2 by positivity)).2
      have hb : (1+x)^2 ≤ 4 := by nlinarith [hh.1,hh.2]
      nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb)]
  have hh := hm (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1) ⟨hz,hz1⟩ hz
  have hzero : F 0=0 := by norm_num [F]
  rw [hzero] at hh
  dsimp [F] at hh
  linarith only [hh]

theorem initial_density_defect {v : ℝ} (hv : 3 ≤ v) (hv4 : v ≤ 4) :
    (v-3)^3/72 ≤ (v-3)/(2*(v-2))-log (v-2)/(v-1) := by
  have h := trapezoid_defect (show 0 ≤ v-3 by linarith) (show v-3 ≤ 1 by linarith)
  rw [show 1+(v-3)=v-2 by ring,show 2+(v-3)=v-1 by ring] at h
  have hn : 0 < v-1 := by linarith
  have hn2 : v-2 ≠ 0 := by linarith
  have hh := div_le_div_of_nonneg_right h hn.le
  have he : ((v-3)*(v-1)/(2*(v-2)))/(v-1)=(v-3)/(2*(v-2)) := by
    field_simp
  rw [he,add_div] at hh
  have hb : (v-3)^3/72 ≤ ((v-3)^3/24)/(v-1) := by
    apply (le_div_iff₀ hn).2
    have hp := mul_nonneg (pow_nonneg (show 0 ≤ v-3 by linarith) 3)
      (show 0 ≤ 4-v by linarith)
    nlinarith only [hp]
  linarith only [hh,hb]

theorem upper_recurrence_defect {v : ℝ} (hv : 3 ≤ v) (hv4 : v ≤ 4) :
    wuUpperCoefficient v+(v-3)^4/288 ≤ (v-1-log (v-2))/2 := by
  let F : ℝ → ℝ := fun x => (x-1-log (x-2))/2-wuUpperCoefficient x-(x-3)^4/288
  have hd (x : ℝ) (hx : x ∈ Icc (3:ℝ) 4) : HasDerivAt F
      ((x-3)/(2*(x-2))-log (x-2)/(x-1)-(x-3)^3/72) x := by
    have hn : x-2 ≠ 0 := by linarith [hx.1]
    convert (((((hasDerivAt_id x).sub_const 1).sub
      (((hasDerivAt_id x).sub_const 2).log hn)).div_const 2).sub
      (JointSharedTightEnclosure.initial_derivative hx.1 (by linarith [hx.2])) |>.sub
      (((((hasDerivAt_id x).sub_const 3).pow 4)).div_const 288)) using 1 <;>
      first | rfl | (dsimp; field_simp [hn]; ring)
  have hm : MonotoneOn F (Icc (3:ℝ) 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh := interior_subset hx
      rw [(hd x hh).deriv]
      exact sub_nonneg.mpr (initial_density_defect hh.1 hh.2)
  have hh := hm (by norm_num : (3:ℝ) ∈ Icc (3:ℝ) 4) ⟨hv,hv4⟩ hv
  have he : wuUpperCoefficient 3=1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have hzero : F 3=0 := by norm_num [F,he]
  rw [hzero] at hh
  dsimp [F] at hh
  linarith only [hh]

theorem low_pointwise_gain {v : ℝ} (hv : 3 ≤ v) (hv4 : v ≤ 4) :
    (v-3)^4/288 ≤ SharedRationalEnvelope.p v-wuUpperCoefficient v := by
  have hh := upper_recurrence_defect hv hv4
  have hl := SharpLogRecurrence.log_lower (show 1 ≤ v-2 by linarith)
  unfold SharedRationalEnvelope.p
  linarith only [hh,hl]

def rate : ℝ := 16*(8-24*s)/288

def density (t : ℝ) : ℝ := rate*(u t-3)^4

def lowGain : ℝ := rate*a/5

def gain : ℝ := 122829709442/361709124148125

theorem low_density_gain {t : ℝ} (ht : t ∈ Icc (c 4) s) :
    density t ≤ SharedRationalEnvelope.weight t*
      (SharedRationalEnvelope.p (u t)-wuUpperCoefficient (u t)) := by
  obtain ⟨ht0,hd,hu3,hu4⟩ := SharedRationalEnvelope.geometry ht
  have hs : 0 < 8-24*s := by linarith [SharedRationalEnvelope.window_order.2.2]
  have hden : t*(1/2-t) ≤ 1/16 := by nlinarith [sq_nonneg (t-1/4)]
  have hw : 16*(8-24*s) ≤ SharedRationalEnvelope.weight t := by
    apply (le_div_iff₀ (mul_pos ht0 hd)).2
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hden),ht.2]
  have hp := low_pointwise_gain hu3 hu4
  have hm := mul_le_mul hw hp (by positivity : 0 ≤ (u t-3)^4/288)
    (by linarith : 0 ≤ SharedRationalEnvelope.weight t)
  unfold density rate
  nlinarith only [hm]

theorem lowGain_ftc : (∫ t in c 4..s, density t) = lowGain := by
  have hc : Continuous density := by unfold density u; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t => -rate*a/5*(u t-3)^5) (density t) t := by
    convert (((((hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)).div_const a).sub_const 3).pow 5
      |>.const_mul (-rate*a/5)) using 1 <;>
      first | rfl | (dsimp [density,u]; field_simp [truncatedSixthLower_parameters.1.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have h4 : u (c 4)=4 := by norm_num [u,a,c,truncatedSixthLowerAlpha]
  have h3 : u s=3 := by norm_num [u,a,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  rw [h4,h3]
  dsimp [lowGain]; ring

theorem low_gain_paid : lowGain ≤ BaseGSharedActualRecovery.lowKernel := by
  have ho := SharedRationalEnvelope.window_order
  have hU : ContinuousOn (fun t => wuUpperCoefficient (u t)) (Icc (c 4) s) := by
    apply continuousOn_wuUpperCoefficient.comp (by unfold u; fun_prop)
    intro t ht
    change 0 < u t
    linarith [(SharedRationalEnvelope.geometry ht).2.2.1]
  have hnum : Continuous (fun t : ℝ => 8-24*t) :=
    continuous_const.sub (continuous_id.const_mul 24)
  have hden : Continuous (fun t : ℝ => t*(1/2-t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hw : ContinuousOn SharedRationalEnvelope.weight (Icc (c 4) s) :=
    hnum.continuousOn.div hden.continuousOn (fun t ht =>
      mul_ne_zero (SharedRationalEnvelope.geometry ht).1.ne'
        (SharedRationalEnvelope.geometry ht).2.1.ne')
  have hi := (hw.mul (SharedRationalEnvelope.p_continuous.sub hU)).intervalIntegrable_of_Icc
    (μ := volume) ho.2.1
  have hd : Continuous density := by unfold density u; fun_prop
  have hm := intervalIntegral.integral_mono_on ho.2.1 (hd.intervalIntegrable _ _) hi
    (fun t ht => low_density_gain ht)
  rw [lowGain_ftc] at hm
  rw [BaseGSharedActualRecovery.low_explicit]
  exact hm

def block : ℝ := (AnalyticTotalThreshold.baseLoss+GlobalLowerSlack.highSlack+
  GlobalLowerSlack.middleSlack+BaseGSharedActualRecovery.lowKernel)/4

end BaseSharedSlack

end

end

section

-- Source: SixthRetainedSlack

noncomputable section

open Real Set MeasureTheory

open Wu2008DoubleSieve

namespace SixthRetainedSlack

def gFloor : ℝ := (1071/10000)*HighSixPhase9.sourceP

def psiFloor : ℝ := HighSixPhase9.sourceP*
  ((HighSix.right-HighSix.left)/(HighSix.left*(1/2-HighSix.left)))-Phase20.fixedPsi

def gain : ℝ := gFloor+psiFloor-3/10000

def block : ℝ := AnalyticTotalThreshold.sixthLoss/4+GlobalLowerSlack.retainedPaymentSlack

end SixthRetainedSlack

end

end

section

-- Source: OldPackageWidth

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open SharpLogRecurrence JointLogTotalComparison GlobalSignedActualComparison

open FixedCoefficientUpperEnclosure (a b)

namespace OldPackageWidth

def shared (f : ℝ → ℝ) : ℝ :=
  (base f+ExactWeightTripleEnclosure.upperEnvelope f f-
    ExactWeightTripleEnclosure.lowerEnvelope f f)/4-BaseSharedSlack.gain

def j (f : ℝ → ℝ) : ℝ :=
  (UnroundedPayments.weightedJUpper-SignedTotalCorrelation.jTwo*
    (upperLog 2-(f (4/3)+f (3/2)))-jLower f-JointJLossStrength.fixedRecovery)/4

def fifth (f : ℝ → ℝ) : ℝ :=
  (2*(FifthLogTotalMagnitude.cap/a)*(f (b/a))^2-
    FifthReciprocalAffineUpper.descent (f (b/a))-
    (2*(FifthLogTotalMagnitude.f0/a)*(f (b/a))^2+
      4*(FifthLogTotalMagnitude.slope/a^2)*(b*(f (b/a))^2-(b-a)*f (b/a)))-
    GlobalLowerSlack.fifthGain)/4

end OldPackageWidth

end

end

section

-- Source: JJointEnvelope

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open SharpLogRecurrence SharpJBalance JCubicActualMass

open scoped Interval

namespace JJointEnvelope

theorem scalar {q d U L : ℝ} (hq : 1 ≤ q) (hd : 0 < d)
    (hU : U=upperLog q/d) (hL : L=lowerLog q/d) :
    log q/d ≤ (3/5)*U+(2/5)*L := by
  have h := div_le_div_of_nonneg_right (JointLogTotalComparison.log_le_V hq) hd.le
  rw [hU,hL]
  unfold JointLogTotalComparison.V at h
  convert h using 1
  ring

def upper7 : ℝ := (7/6)*log ((1/3)/s)+(1/6)*(1/s-3)+(4/3)*log ((1-s)/(2/3))-
  (8/3)*(3/2-1/(1-s))-(1/6)*log ((1-2*s)/(1/3))

def upper8 : ℝ := (25/36)*log ((1/3)/a)+(4/9)*log ((1-a)/(2/3))-
  (8/9)*(3/2-1/(1-a))-(1/4)*log (2-3*a)

def upper9 : ℝ := ninthA*log (s/b)+ninthB*log ((1-b)/(1-s))+
  ninthC*(1/(1-s)-1/(1-b))+ninthD*log ((1-s-b)/(1-2*s))

theorem seventh : SeventhEighth.J7 ≤ (3/5)*upper7+(2/5)*fullMass 1 3 s (1/3) := by
  have hs0 : 0 < s := by norm_num [s,SeventhEighth.sigma,SeventhEighth.alpha]
  have hs : s ≤ (1/3:ℝ) := SeventhEighth.classical_parameters.2.2.le
  have hi := packet_integrable (A := 7/6) (E := 1/6) (B := 4/3) (C := -8/3)
    (D := -1/3) (d := 1) (e := 2) hs0 hs (by norm_num) (by norm_num) (by norm_num)
  have hl := full_integrable 1 3 hs0 hs (by norm_num)
  have hp (t : ℝ) (ht : t ∈ Icc s (1/3:ℝ)) :
      log ((1-2*t)/t)/(t*(1-t)) ≤
      (3/5)*packet (7/6) (1/6) (4/3) (-8/3) (-1/3) 1 2 t+(2/5)*fullDensity 1 3 t := by
    have ht0 := hs0.trans_le ht.1
    have ht1 : 0 < 1-t := by linarith [ht.2]
    have ht2 : 0 < 1-2*t := by linarith [ht.2]
    apply scalar ((le_div_iff₀ ht0).2 (by linarith [ht.2])) (mul_pos ht0 ht1)
    · dsimp [packet,upperLog]
      field_simp [(show 1-t*2 ≠ 0 by linarith),
        (show 1-t*2+t ≠ 0 by linarith),
        (show 1-t*3+t^2*2 ≠ 0 by nlinarith [mul_pos ht1 ht2])]
      ring
    · rw [fullDensity_eq 1 3 ht0.ne' ht1.ne']
      dsimp [lowerLog]; field_simp; ring
  have h := intervalIntegral.integral_mono_on hs SeventhEighth.J7_integrable
    ((hi.const_mul (3/5)).add (hl.const_mul (2/5))) hp
  rw [intervalIntegral.integral_add (hi.const_mul _) (hl.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    packet_integral hs0 hs (by norm_num) (by norm_num) (by norm_num),
    full_integral 1 3 hs0 hs (by norm_num)] at h
  change SeventhEighth.J7 ≤ _ at h
  dsimp [upper7]
  norm_num at h ⊢
  linarith only [h]

theorem eighth : SeventhEighth.J8 ≤ (3/5)*upper8+(2/5)*fullMass (1/3) 1 a (1/3) := by
  have ha : 0 < a := SeventhEighth.classical_parameters.1
  have hab : a ≤ (1/3:ℝ) := SeventhEighth.classical_parameters.2.1.le.trans
    SeventhEighth.classical_parameters.2.2.le
  have hi := packet_integrable (A := 25/36) (E := 0) (B := 4/9) (C := -8/9)
    (D := -3/4) (d := 2) (e := 3) ha hab (by norm_num) (by norm_num) (by norm_num)
  have hl := full_integrable (1/3) 1 ha hab (by norm_num)
  have hp (t : ℝ) (ht : t ∈ Icc a (1/3:ℝ)) :
      log (2-3*t)/(t*(1-t)) ≤
      (3/5)*packet (25/36) 0 (4/9) (-8/9) (-3/4) 2 3 t+(2/5)*fullDensity (1/3) 1 t := by
    have ht0 := ha.trans_le ht.1
    have ht1 : 0 < 1-t := by linarith [ht.2]
    have ht2 : 0 < 2-3*t := by linarith [ht.2]
    have ht3 : 3-3*t ≠ 0 := by linarith
    apply scalar (by linarith [ht.2]) (mul_pos ht0 ht1)
    · dsimp [packet,upperLog]
      field_simp [ht3,(show 2-t*3 ≠ 0 by linarith),
        (show 2-t*3+1 ≠ 0 by linarith),
        (show 6-t*15+t^2*9 ≠ 0 by nlinarith [mul_pos ht1 ht2])]
      ring
    · rw [fullDensity_eq (1/3) 1 ht0.ne' ht1.ne']
      dsimp [lowerLog]; field_simp [ht3]; ring
  have h := intervalIntegral.integral_mono_on hab SeventhEighth.J8_integrable
    ((hi.const_mul (3/5)).add (hl.const_mul (2/5))) hp
  rw [intervalIntegral.integral_add (hi.const_mul _) (hl.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    packet_integral ha hab (by norm_num) (by norm_num) (by norm_num),
    full_integral (1/3) 1 ha hab (by norm_num)] at h
  change SeventhEighth.J8 ≤ _ at h
  dsimp [upper8]
  norm_num at h ⊢
  linarith only [h]

theorem ninth : J9 ≤ (3/5)*upper9+(2/5)*fullMass (1-2*s) 1 b s := by
  have hb : 0 < b := by norm_num [b,ninthProfileK2]
  have hbs : b ≤ s := by norm_num [b,s,SeventhEighth.sigma,SeventhEighth.alpha,ninthProfileK2]
  have hs0 := hb.trans_le hbs
  have hs3 : s < 1/3 := SeventhEighth.classical_parameters.2.2
  have hs1 : s < 1 := by linarith
  have hi := packet_integrable (A := ninthA) (E := 0) (B := ninthB) (C := ninthC)
    (D := ninthD) (d := 1-s) (e := 1) hb hbs hs1 (by norm_num) (by linarith)
  have hl := full_integrable (1-2*s) 1 hb hbs hs1
  have hp (t : ℝ) (ht : t ∈ Icc b s) :
      log ((1-s-t)/s)/(t*(1-t)) ≤
      (3/5)*packet ninthA 0 ninthB ninthC ninthD (1-s) 1 t+(2/5)*fullDensity (1-2*s) 1 t := by
    have ht0 := hb.trans_le ht.1
    have ht1 : 0 < 1-t := by linarith [ht.2]
    have ht2 : 0 < 1-s-t := by linarith [ht.2]
    have hsne : 1-s ≠ 0 := by linarith
    apply scalar ((le_div_iff₀ hs0).2 (by linarith [ht.2])) (mul_pos ht0 ht1)
    · dsimp [packet,upperLog,ninthA,ninthB,ninthC,ninthD]; field_simp [hsne]; ring
    · rw [fullDensity_eq (1-2*s) 1 ht0.ne' ht1.ne']
      dsimp [lowerLog]; field_simp; ring
  have h := intervalIntegral.integral_mono_on hbs J9_integrable
    ((hi.const_mul (3/5)).add (hl.const_mul (2/5))) hp
  rw [intervalIntegral.integral_add (hi.const_mul _) (hl.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    packet_integral hb hbs hs1 (by norm_num) (by linarith),
    full_integral (1-2*s) 1 hb hbs hs1] at h
  change J9 ≤ _ at h
  dsimp [upper9]
  norm_num at h ⊢
  rw [show 1-s-s=1-2*s by ring] at h
  exact h

def upperMass : ℝ := 16*upper7+8*upper8+8*upper9

theorem complete_mixture : JFourRemainingMagnitude.actualJ ≤
    (3/5)*upperMass+(2/5)*JFourRemainingMagnitude.jLowerReal := by
  unfold JFourRemainingMagnitude.actualJ JFourRemainingMagnitude.jLowerReal upperMass
  linarith only [seventh,eighth,ninth]

def newJLower : ℝ := (UnroundedPayments.weightedJUpper-SignedTotalCorrelation.jTwo*
  (SignedTotalCorrelation.d2-SignedTotalCorrelation.e2)-
  ((3/5)*upperMass+(2/5)*JFourRemainingMagnitude.jLowerReal))

def upperPacket (f : ℝ → ℝ) : ℝ :=
  16*((7/6)*f ((1/3)/s)+(1/6)*(1/s-3)+(4/3)*f ((1-s)/(2/3))-
    (8/3)*(3/2-1/(1-s))-(1/6)*f ((1-2*s)/(1/3)))+
  8*((25/36)*(2*(f (4/3)+f (3/2))+f (((1/3)/a)/4))+
    (4/9)*f ((1-a)/(2/3))-(8/9)*(3/2-1/(1-a))-(1/4)*f (2-3*a))+
  8*(ninthA*(f (4/3)+f (3/2)+f ((s/b)/2))+ninthB*f ((1-b)/(1-s))+
    ninthC*(1/(1-s)-1/(1-b))+ninthD*f ((1-s-b)/(1-2*s)))

theorem upper_packet_identity : upperMass=upperPacket log := by
  unfold upperMass upper7 upper8 upper9 upperPacket
  rw [log_split_four (by norm_num [a,SeventhEighth.alpha] : (0:ℝ)<(1/3)/a),
    log_split_two (by norm_num [b,s,ninthProfileK2,SeventhEighth.sigma,SeventhEighth.alpha] : 0<s/b),
    GlobalSignedActualComparison.log_two]

def gainPacket (f : ℝ → ℝ) : ℝ :=
  (UnroundedPayments.weightedJUpper-SignedTotalCorrelation.jTwo*(upperLog 2-(f (4/3)+f (3/2)))-
    ((3/5)*upperPacket f+(2/5)*GlobalSignedActualComparison.jLower f)-
    JointJLossStrength.fixedRecovery)/4

theorem gain_packet_identity : (newJLower-JointJLossStrength.fixedRecovery)/4=gainPacket log := by
  unfold newJLower gainPacket
  rw [upper_packet_identity,GlobalSignedActualComparison.j_lower_identity]
  unfold SignedTotalCorrelation.d2 SignedTotalCorrelation.e2
  rw [GlobalSignedActualComparison.log_two]
  ring

end JJointEnvelope

end

end

section

-- Source: JJointPayment

noncomputable section

open Real Wu2008DoubleSieve

open SharpLogRecurrence JointLogTotalComparison GlobalSignedActualComparison

namespace JJointPayment

def paid (L H : ℝ → ℝ) : ℝ :=
  (114311567583583563540341792601841747680791898253530810311531720945444318808651217185998477364750392365556807/43017824535733324069161959611446598064430140623688666430097655351517060915657750515605921807214144732088000)+
  (23343409479070814/1325818019511839835)*L (4/3)+
  (23343409479070814/1325818019511839835)*L (3/2)+
  (-106/15)*H (2654/2181)+
  (-112/15)*H (5781/5308)+
  (2/5)*L (1800/1327)+
  (-5/6)*H (1327/1200)+
  (-8/15)*H (3681/2654)+
  (3/10)*L (2354/1327)+
  (-6386323159298400/3273624739535407)*H (74881/66350)+
  (-3496183680/2336752783)*H (240187/198481)+
  (2654/9635)*L (27551/20600)+
  (-224/405)*H (1227/800)

theorem collected (f : ℝ → ℝ) : JJointEnvelope.gainPacket f = paid f f := by
  unfold paid
  norm_num [JJointEnvelope.gainPacket,JJointEnvelope.upperPacket,jLower,SharpJBalance.ninthB,SharpJBalance.ninthC,SharpJBalance.ninthD,JCorrelatedResidualTight.C,JCorrelatedResidualTight.R,
    JCubicPrimitive.rationalPart,JCubicPrimitive.crossRatio,SharpJBalance.a,SharpJBalance.s,
    SharpJBalance.b,ninthProfileK2,SeventhEighth.sigma,SeventhEighth.alpha,
    UnroundedPayments.weightedJUpper,UnroundedPayments.j7Upper,UnroundedPayments.j8Upper,
    UnroundedPayments.j9Upper,SignedTotalCorrelation.jTwo,SharpJBalance.ninthA,
    JointJLossStrength.fixedRecovery,JointJLossStrength.massPayment,upperLog,lowerLog]
  ring

theorem lower_payment : paid lowerLog V ≤ JJointEnvelope.gainPacket log := by
  rw [collected]
  have l0 := log_lower (by norm_num : (1:ℝ) ≤ (5781/5308))
  have h0 := log_le_V (by norm_num : (1:ℝ) ≤ (5781/5308))
  have l1 := log_lower (by norm_num : (1:ℝ) ≤ (1327/1200))
  have h1 := log_le_V (by norm_num : (1:ℝ) ≤ (1327/1200))
  have l2 := log_lower (by norm_num : (1:ℝ) ≤ (74881/66350))
  have h2 := log_le_V (by norm_num : (1:ℝ) ≤ (74881/66350))
  have l3 := log_lower (by norm_num : (1:ℝ) ≤ (240187/198481))
  have h3 := log_le_V (by norm_num : (1:ℝ) ≤ (240187/198481))
  have l4 := log_lower (by norm_num : (1:ℝ) ≤ (2654/2181))
  have h4 := log_le_V (by norm_num : (1:ℝ) ≤ (2654/2181))
  have l5 := log_lower (by norm_num : (1:ℝ) ≤ (4/3))
  have h5 := log_le_V (by norm_num : (1:ℝ) ≤ (4/3))
  have l6 := log_lower (by norm_num : (1:ℝ) ≤ (27551/20600))
  have h6 := log_le_V (by norm_num : (1:ℝ) ≤ (27551/20600))
  have l7 := log_lower (by norm_num : (1:ℝ) ≤ (1800/1327))
  have h7 := log_le_V (by norm_num : (1:ℝ) ≤ (1800/1327))
  have l8 := log_lower (by norm_num : (1:ℝ) ≤ (3681/2654))
  have h8 := log_le_V (by norm_num : (1:ℝ) ≤ (3681/2654))
  have l9 := log_lower (by norm_num : (1:ℝ) ≤ (3/2))
  have h9 := log_le_V (by norm_num : (1:ℝ) ≤ (3/2))
  have l10 := log_lower (by norm_num : (1:ℝ) ≤ (1227/800))
  have h10 := log_le_V (by norm_num : (1:ℝ) ≤ (1227/800))
  have l11 := log_lower (by norm_num : (1:ℝ) ≤ (2354/1327))
  have h11 := log_le_V (by norm_num : (1:ℝ) ≤ (2354/1327))
  unfold paid
  linarith only [l0,h0,l1,h1,l2,h2,l3,h3,l4,h4,l5,h5,l6,h6,l7,h7,l8,h8,l9,h9,l10,h10,l11,h11]

def gain : ℝ := paid lowerLog V

theorem gain_bounds : (2639/1000000:ℝ) < gain ∧ gain < 2640/1000000 := by
  norm_num [gain,paid,lowerLog,upperLog,V]

end JJointPayment

end

end

section

-- Source: MiddleInitialFTC

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u)

namespace MiddleInitialFTC



def h : ℝ := 1327/200

def W (v : ℝ) : ℝ := -8/v+16/(h-v)

def partialDensity (v : ℝ) : ℝ :=
  (12/11)*v+8942741/7640325+(299524880/916839)/v+
  (-8547286566790892748321251/2986096125885620562045000)/(h-v)+
  (-1151264258336/12882918447)/(v-1)+(136261088/3810387)/(v-1)^2+
  (-93056/10143)/(v-1)^3+
  (-1766372040448/5150827583)/(v+2)+(815308800/2982529)/(v+2)^2+
  (-3881472/1727)/(v+2)^3

def polePrimitive (p A B C v : ℝ) : ℝ :=
  A*log (v-p)-B/(v-p)-C/(2*(v-p)^2)

def primitive (v : ℝ) : ℝ :=
  (6/11)*v^2+(8942741/7640325)*v+(299524880/916839)*log v-
  (-8547286566790892748321251/2986096125885620562045000)*log (h-v)+
  polePrimitive 1 (-1151264258336/12882918447) (136261088/3810387) (-93056/10143) v+
  polePrimitive (-2) (-1766372040448/5150827583) (815308800/2982529) (-3881472/1727) v

def gainReal : ℝ := primitive 5-primitive 4

open scoped Interval

end MiddleInitialFTC

end

end

section

-- Source: MiddleInitialPayment

noncomputable section

open Real Wu2008DoubleSieve

open SharpLogRecurrence JointLogTotalComparison

namespace MiddleInitialPayment

open MiddleInitialFTC

def paid (L H : ℝ → ℝ) : ℝ :=
  54184986258433847/7671098066888025+
  (299524880/916839)*L (5/4)-
  (8547286566790892748321251/2986096125885620562045000)*H (527/327)-
  (1151264258336/12882918447)*H (4/3)-
  (1766372040448/5150827583)*H (7/6)

theorem collected : gainReal = paid log log := by
  have h54 := log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)
  have h43 := log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)
  have h76 := log_div (by norm_num : (7:ℝ) ≠ 0) (by norm_num : (6:ℝ) ≠ 0)
  have hh := log_div (by norm_num : (527/200:ℝ) ≠ 0) (by norm_num : (327/200:ℝ) ≠ 0)
  norm_num at hh
  norm_num [gainReal,primitive,polePrimitive,paid,h]
  linarith only [h54,h43,h76,hh]

end MiddleInitialPayment

end

end

section

-- Source: GammaFullUpper

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FullAdmissibleSeed

open FullAdmissibleStrength (a b v L U)

namespace GammaFullUpper

def m : ℝ := a+b

def c : ℝ := L-m

def denominator : ℝ := a*(U-a)*(1/2-U)

def K : ℝ := 1/(4*c*750*a*denominator)

def p0 : ℝ := v-b

def p1 : ℝ := v^2-b^2-2*m*(v-b)

def p2 : ℝ := (v^3-b^3)/3-m*(v^2-b^2)+m^2*(v-b)

def moment : ℝ := (p0*b^3/3+p1*b^2/2+p2*b)-(p0*a^3/3+p1*a^2/2+p2*a)

end GammaFullUpper

end

end

section

-- Source: Row4LogProfile

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open SecondFunctionalParameters SecondFunctionalSignedCore SecondFunctionalRationalCost

open scoped Interval

namespace Row4LogProfile

def positiveSource (a b : ℝ) : ℝ :=
  -(3-a)^2*(1/36+1/(3*(2*a-3)*(a-1))) +
    (2/a)*(1-2/(b-1)-(a-2)*((((b-1)/2)^2-1)/(2*((b-1)/2))))

def sourceD : ℝ := positiveSource row4.s row4.S +
  positiveSource row4.kappa3 row4.kappa1 -
  (3-row4.kappa2)^2/(2*(row4.kappa2-2)*(row4.kappa2-1)) -
  (2/(1-2*(1/1000)))*(31667784024997/755387500000000)

def H0 : ℝ := sourceD/5

theorem source_margin : (1/60 : ℝ) < sourceD := by
  norm_num [sourceD, positiveSource, row4]

theorem H0_margin : (1/300 : ℝ) < H0 := by
  unfold H0
  linarith only [source_margin]

theorem H0_pos : 0 < H0 := by linarith only [H0_margin]

theorem actual_D_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    sourceD < D row4 δ := by
  have hd : 0 < 1-2*δ := by linarith
  have hS := positiveKernel_original_strict_lower (a := row4.s) (b := row4.S)
    (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4])
  have hk := positiveKernel_original_strict_lower (a := row4.kappa3) (b := row4.kappa1)
    (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4])
  have hl := directedL_upper (c := row4.kappa2)
    (by norm_num [row4]) (by norm_num [row4])
  have hp0 : 0 ≤ 2/(1-2*δ) := by positivity
  have hp1 : 2/(1-2*δ) ≤ (2 : ℝ)/(1-2*(1/1000)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hcost := (mul_le_mul_of_nonneg_left row4_cost_upper hp0).trans
    (mul_le_mul_of_nonneg_right hp1 (by norm_num : (0 : ℝ) ≤ 31667784024997/755387500000000))
  change positiveSource row4.s row4.S < _ at hS
  change positiveSource row4.kappa3 row4.kappa1 < _ at hk
  unfold sourceD D
  linarith only [hS,hk,hl,hcost]

theorem actual_H_lower {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (hs : 1 ≤ s) (ht : s ≤ 5/2) : H0 < wuImprovementLimit true δ s := by
  have h := SecondFunctionalStrictMargins.actual_core_lower (3 : Fin 4) hδ (by linarith)
  change D row4 δ/5 ≤ wuImprovementLimit true δ row4.s at h
  rw [(show row4.s = (5/2 : ℝ) by norm_num [row4])] at h
  have hm := wuImprovementLimit_upper_antitone_initial hδ (by linarith)
    (show s ∈ Icc 1 3 from ⟨hs, by linarith⟩)
    (show (5/2 : ℝ) ∈ Icc 1 3 by norm_num) ht
  unfold H0
  linarith only [h,hm,actual_D_lower hδ hδhi]

def profile (s : ℝ) : ℝ := max 0 (H0*log ((5/2)/(s-1)))

theorem original_ftc {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 7/2) :
    (∫ u in (s-1)..(5/2 : ℝ), H0/u) = H0*log ((5/2)/(s-1)) := by
  have hab : s-1 ≤ (5/2 : ℝ) := by linarith
  have hc : ContinuousOn (fun u : ℝ => H0/u) (Icc (s-1) (5/2)) :=
    continuousOn_const.div continuousOn_id (fun u hu => by change u ≠ 0; linarith [hu.1])
  have hd (u : ℝ) (hu : u ∈ uIcc (s-1) (5/2 : ℝ)) :
      HasDerivAt (fun u : ℝ => H0*log u) (H0/u) u := by
    rw [uIcc_of_le hab] at hu
    simpa only [div_eq_mul_inv] using
      (Real.hasDerivAt_log (show u ≠ 0 by linarith [hu.1])).const_mul H0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hab)]
  rw [Real.log_div (by norm_num : (5/2 : ℝ) ≠ 0) (by linarith : s-1 ≠ 0)]
  ring

theorem profile_lower {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (hs : 2 ≤ s) (ht : s ≤ 5) : profile s ≤ wuImprovementLimit false δ s := by
  apply max_le
  · exact wuImprovementLimit_nonneg false hδ (by linarith) (by linarith) (by linarith)
  · by_cases h : s ≤ 7/2
    · have hab : s-1 ≤ (5/2 : ℝ) := by linarith
      have hc : ContinuousOn (fun u : ℝ => H0/u) (Icc (s-1) (5/2)) :=
        continuousOn_const.div continuousOn_id (fun u hu => by change u ≠ 0; linarith [hu.1])
      have hi := intervalIntegral.integral_mono_on hab
        (hc.intervalIntegrable_of_Icc hab)
        (SecondFunctionalSmallDelta.actual_kernel_integrable hδ hδhi hs h)
        (fun u hu => div_le_div_of_nonneg_right
          (actual_H_lower hδ hδhi (by linarith [hu.1]) hu.2).le (by linarith [hu.1]))
      rw [original_ftc hs h] at hi
      have hn := wuImprovementLimit_nonneg false (δ := δ) (s := (7/2 : ℝ))
        hδ (by linarith) (by norm_num) (by norm_num)
      have hx := wuImprovementLimit_lower_cross (δ := δ) (s := s)
        (t := (7/2 : ℝ)) hδ (by linarith) hs h (by norm_num)
      norm_num only at hx
      linarith only [hi,hn,hx]
    · have hn := wuImprovementLimit_nonneg false (δ := δ) (s := s)
        hδ (by linarith) (by linarith) (by linarith)
      have hl : log ((5/2)/(s-1)) ≤ 0 := Real.log_nonpos
        (div_nonneg (by norm_num) (by linarith)) ((div_le_one (by linarith : 0 < s-1)).2 (by linarith))
      exact (mul_nonpos_of_nonneg_of_nonpos H0_pos.le hl).trans hn

end Row4LogProfile

end

end

section

-- Source: FullSourceLog

namespace FullSourceLog

open Real Set MeasureTheory Wu2008DoubleSieve Row4LogProfile

open scoped Classical

noncomputable section

def uniformKernel (d : ℝ) (v : ℝ × ℝ) : ℝ :=
  if truncatedSixthLowerAdmissibleRegion d v.1 v.2 then
    profile (truncatedSixthLowerS 0 v.1 v.2) /
      (v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2)) else 0

def Gamma (d : ℝ) : ℝ := 4 * ∫ v : ℝ × ℝ, uniformKernel d v

def GammaLog6 : ℝ := Gamma (1/1000)

end

end FullSourceLog

end

section

-- Source: FullSourceLogGain

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve Row4LogProfile

namespace FullSourceLog

def sourceLogGain : ℝ := GammaLog6-FullAdmissibleSeed.Gamma6

end FullSourceLog

end

end

section

-- Source: FullLogMother

namespace Wu2008DoubleSieve.FullLogPositive

open Real

open scoped Classical

end Wu2008DoubleSieve.FullLogPositive

namespace Wu2008DoubleSieve.FullLogMother

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open TruncatedElevenSignedLower SingleUpperHIntegral

open scoped Classical

end Wu2008DoubleSieve.FullLogMother

namespace Wu2008DoubleSieve.FullLogMother

open Real SingleUpperClassicalLimit SingleUpperHIntegral

open TruncatedElevenClassicalCountLower

noncomputable def psiCoefficient (δ : ℝ) : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
    truncatedSixthLowerF6lin + FullSourceLog.GammaLog6 -
    Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
    4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

end Wu2008DoubleSieve.FullLogMother

namespace Wu2008DoubleSieve.FullLogCount

open Real SingleUpperHIntegral HighSixDeltaLimit

noncomputable section

theorem fixed_coefficient_identity (δ : ℝ) :
    FullLogMother.psiCoefficient δ = HighSixLowHMother.psiCoefficient δ +
      (8*BaseHGain.originalGain+fifthHGain+(FullSourceLog.GammaLog6-47/481250)) := by
  unfold FullLogMother.psiCoefficient HighSixLowHMother.psiCoefficient
  ring

theorem fixed_same_mother_identity (δ : ℝ) :
    FullLogMother.psiCoefficient δ = HighSixPsiMother.psiCoefficient δ + gainH34 δ +
      (8*BaseHGain.originalGain+fifthHGain+(FullSourceLog.GammaLog6-47/481250)) := by
  rw [fixed_coefficient_identity, ParentPhase9HalfWeightCount.same_mother_identity]

end

end Wu2008DoubleSieve.FullLogCount

end

section

-- Source: LogP2

noncomputable section

open Finset Real

open Wu2008DoubleSieve U8CanonicalMother

namespace LogP2

open SingleUpperHIntegral HighSixDeltaLimit

def Qlog : ℝ := Phase20.unroundedCoefficient +
  (2*BaseHGain.originalGain+fifthHGain/4) +
  (FullSourceLog.GammaLog6-47/481250)/4 + 2*(L-I)

theorem coefficient_identity : Qlog = U8CanonicalMother.improvedCoefficient +
    FullSourceLog.sourceLogGain/4 := by
  unfold Qlog U8CanonicalMother.improvedCoefficient U8CanonicalMother.Q
    FullAdmissibleCount.unroundedCoefficient FullSourceLog.sourceLogGain
  ring

theorem coefficient_difference : Qlog = U8CanonicalMother.improvedCoefficient +
    (FullSourceLog.GammaLog6-FullAdmissibleSeed.Gamma6)/4 := coefficient_identity

end LogP2

end

end

section

-- Source: SixthSlotCore

open Finset Real Wu2008DoubleSieve

open Wu2008DoubleSieve.TruncatedElevenSignedLower

open Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

open Wu2008DoubleSieve.SeventhEighth U8MotherInsertion

namespace SixthSlotCore

noncomputable section

def sixth (N : ℕ) : ℝ :=
  (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
    ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
    ((N : ℝ)^truncatedSixthLowerLambda) : ℝ)

def remainder (N : ℕ) : ℝ :=
  (truncatedSixthFixedExpression N : ℝ) - sixth N + ((small N).card : ℝ)

def positiveCoefficient : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
  8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) +
  (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin

def remainderCoefficient (δ : ℝ) : ℝ :=
  FullLogMother.psiCoefficient δ - truncatedSixthLowerF6lin -
    FullSourceLog.GammaLog6 + 8*oldSmallIntegral

theorem positive_without_sixth {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (positiveCoefficient-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) := by
  have heps : 0 < ε/5 := by positivity
  obtain ⟨T1,hT1,h1⟩ := BaseLowerCounts.actual_count_lower
    BaseLowerCounts.original_exponents.1 BaseLowerCounts.original_exponents.2.1 heps
  obtain ⟨T2,_,h2⟩ := BaseHGain.original_F2_actual_count heps
  obtain ⟨T5,_,h5⟩ := fifthH_actual_improved_lower heps
  refine ⟨max T1 (max T2 T5),by omega,?_⟩
  intro N hN he
  have ha := h1 N (by omega) he
  have hb := h2 N (by omega) he
  have hc := h5 N (by omega) he
  change ((8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))+
    8*BaseHGain.originalGain)-ε/5)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
    (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) at hb
  unfold positiveCoefficient
  ring_nf at ha hb hc ⊢
  linarith only [ha,hb,hc]

theorem remainder_actual_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (remainderCoefficient δ-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤ remainder N := by
  have heps : 0 < ε/9 := by positivity
  obtain ⟨Tp,_,hp⟩ := positive_without_sixth heps
  obtain ⟨Tu,_,hu⟩ := HighSixLowHJoin.actual_pair_integral_psi_upper hδ hδhi heps
  obtain ⟨T9,hT9,h9⟩ := original_ninth_upper heps
  obtain ⟨Tw,_,hw⟩ := fixed_weighted_switching_epsilon heps
  obtain ⟨Tf,_,hf⟩ := TruncatedFourPhysical.original_sums_upper heps
  obtain ⟨T7,_,h7⟩ := seventh_eighth_physical_classical_upper heps
  obtain ⟨Tl,_,hl⟩ := large_integral_upper heps
  obtain ⟨Tq,_,hq⟩ := FourClassical.physical10_physical11_sum_classical_upper heps
  refine ⟨max Tp (max Tu (max T9 (max Tw (max Tf (max T7 (max Tl Tq)))))),by omega,?_⟩
  intro N hN he
  have hpN := hp N (by omega) he
  have huN := hu N (by omega) he
  have h9N := h9 N (by omega) he
  have hwN := hw N (by omega) he
  have hfN := hf N (by omega) he
  have h7N := (h7 N (by omega) he).1
  have hlN := hl N (by omega) he
  have hqN := hq N (by omega) he
  change _ ≤ _ * (wuSingularSeries N*N/log N^(2 : ℕ)) at huN
  have hz : SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha := rfl
  have hw' : SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta := rfl
  have hu' : SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma := rfl
  have hv : SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) := rfl
  rw [hz, hw', hu', hv] at hwN
  rw [physicalT8_card_split, Nat.cast_add] at hwN
  push_cast at hwN
  unfold remainder sixth
  rw [fixed_expression_literal]
  unfold remainderCoefficient FullLogMother.psiCoefficient
  rw [J8_split]
  unfold positiveCoefficient at hpN
  ring_nf at hpN huN h9N hwN hfN h7N hlN hqN ⊢
  linarith only [hpN,huN,h9N,hwN,hfN,h7N,hlN,hqN]

theorem ordinary_remainder {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (remainderCoefficient δ-ε)*wuSingularSeries N*N/log N^(2 : ℕ) +
        sixth N - ((small N).card : ℝ) ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨T1,hT1,hmain⟩ := remainder_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T2,_,herror⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨T3,_,hcutoff⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max T1 (max T2 T3),by omega,?_⟩
  intro N hN he
  have hm := hmain N (by omega) he
  have hp := herror N (by omega)
  have hf := truncatedSixth_fixed_le_count (by omega) he (hcutoff N (by omega))
  unfold remainder at hm
  ring_nf at hm hp ⊢
  linarith only [hm,hp,hf]

end

end SixthSlotCore

end

section

-- Source: SixthSlotAssembly

open Real Wu2008DoubleSieve U8CanonicalMother

open Wu2008DoubleSieve.SingleUpperHIntegral Wu2008DoubleSieve.HighSixDeltaLimit

namespace SixthSlotAssembly

noncomputable section

def SixthLower (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
    (truncatedSixthLowerF6lin+c-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      SixthSlotCore.sixth N

def Q (c : ℝ) : ℝ := LogP2.Qlog + (c-FullSourceLog.GammaLog6)/4

theorem ordinary_replacement {c δ ε : ℝ} (h6 : SixthLower c)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (FullLogMother.psiCoefficient δ+c-FullSourceLog.GammaLog6+8*L-8*I-ε)*
        U8CanonicalMother.M N ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  have heps : 0 < ε/3 := by positivity
  obtain ⟨Tr,hTr,hr⟩ := SixthSlotCore.ordinary_remainder hδ hδhi heps
  obtain ⟨T6,_,h6N⟩ := h6 (ε/3) heps
  obtain ⟨Ts,hs⟩ := OriginalU8.Weighted.physicalSmall_original_integral (ε/3) heps
  refine ⟨max Tr (max T6 Ts),by omega,?_⟩
  intro N hN he
  have hrN := hr N (by omega) he
  have hfN := h6N N (by omega) he
  have hsN := hs N (by omega) he
  have hnorm := scale_eq_liu (show 0 < N by omega)
  rw [← small_eq_physicalSmall] at hsN
  have hsM : ((U8MotherInsertion.small N).card : ℝ) ≤
      (8*I+ε/3)*U8CanonicalMother.M N := by
    rw [hnorm]
    convert hsN using 1
    ring
  unfold SixthSlotCore.remainderCoefficient at hrN
  rw [← L_eq_oldSmallIntegral] at hrN
  dsimp [U8CanonicalMother.M] at hsM ⊢
  ring_nf at hrN hfN hsM ⊢
  linarith only [hrN,hfN,hsM]

theorem coefficient_payment (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      4*Q c-ε ≤ FullLogMother.psiCoefficient δ+c-FullSourceLog.GammaLog6+
        8*L-8*I-ε/3 := by
  have herror := Phase18.B18_pos
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha,ha1,hclose⟩ := coefficient_close he
  let δ : ℝ := min (a/2) (ε/(12*(Phase18.B18+1)))
  have hδ : 0 < δ := lt_min (half_pos ha) (div_pos hε (by positivity))
  have hδa : δ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hδhi : δ ≤ 1/100 := hδa.le.trans ha1
  have hδb : δ ≤ ε/(12*(Phase18.B18+1)) := min_le_right _ _
  have hpay : 12*(Phase18.B18+1)*δ ≤ ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 12*(Phase18.B18+1))).mp hδb
    nlinarith only [hh]
  have hbudget : 4*Phase18.B18*δ ≤ ε/3 := by nlinarith only [hpay,hδ]
  have hcoef := (abs_lt.mp (hclose δ hδ hδa)).1
  have hh := Phase18.gain18_linear_error hδ hδhi
  refine ⟨δ,hδ,hδhi,?_⟩
  rw [FullLogCount.fixed_same_mother_identity]
  unfold Q LogP2.Qlog Phase20.unroundedCoefficient
  linarith only [hcoef,hh,hbudget]

theorem ordinary_P2 {c : ℝ} (h6 : SixthLower c) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (Q c-η)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) := by
  obtain ⟨δ,hδ,hδhi,hcoef⟩ := coefficient_payment c (show 0 < 4*η by positivity)
  obtain ⟨T,hT,hcount⟩ := ordinary_replacement h6 hδ hδhi (show 0 < (4*η)/3 by positivity)
  refine ⟨δ,hδ,hδhi,T,hT,?_⟩
  intro N hN he
  have hc := hcount N hN he
  have hs : 0 ≤ U8CanonicalMother.M N :=
    (HighSixPhase6.original_scale_positive (hT.trans hN)).le
  have hm := (mul_le_mul_of_nonneg_right hcoef hs).trans hc
  change _ ≤ 4*((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
    ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) at hm
  have hid : (Q c-η)*U8CanonicalMother.M N =
      ((4*Q c-4*η)*U8CanonicalMother.M N)/4 := by ring
  rw [hid]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith only [hm])

end

end SixthSlotAssembly

end

section

-- Source: FiniteSameMother

open Wu2008DoubleSieve

namespace FiniteSameMother

noncomputable section

def Qn (n : ℕ) : ℝ := LogP2.Qlog + (DirectFiniteF6.C n-FullSourceLog.GammaLog6)/4

theorem supplied_sixth (n : ℕ) : SixthSlotAssembly.SixthLower (DirectFiniteF6.C n) := by
  intro ε hε
  exact DirectFiniteF6.actual_count_lower n hε

theorem ordinary_P2 (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (Qn n-η)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) :=
  SixthSlotAssembly.ordinary_P2 (supplied_sixth n) η hη

end

end FiniteSameMother

end

section

-- Source: FeedbackBound

namespace FeedbackLimit

open Wu2008DoubleSieve NodeExtension ActualNineFeedback Set Filter

open scoped Topology

noncomputable section

def B (i : Fin 9) : ℝ := wuUpperCoefficient (upperNode i)

theorem actualNine_le_B {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) (i : Fin 9) :
    actualNine δ i ≤ B i := by
  have hs := upperNode_bounds i
  have hd' : δ < 1 / 2 := by linarith
  exact (wuImprovementLimit_le_fixed_depth true 0 hd hd' hs.1 (by linarith)).trans
    (wuImprovementAtInfinity_upper_bound (by omega) hd hd' hs.1 (by linarith))

theorem lowerIterate_le_B (n : ℕ) (i : Fin 9) : lowerIterate n i ≤ B i := by
  by_contra h
  have hμ : 0 < lowerIterate n i - B i := sub_pos.mpr (lt_of_not_ge h)
  have hr := marginRadius_pos (debitIterate_nonneg n i) hμ
  obtain ⟨δ, hd, hs⟩ := exists_between hr
  have hh : δ ≤ 1 / 10 := hs.le.trans (min_le_left _ _)
  have hp := deltaLoss_mul_lt_margin (debitIterate_nonneg n i) hμ hd hs
  have ha := (finite_actual_nine hd hh n i).trans (actualNine_le_B hd hh i)
  linarith only [hp, ha]

theorem lowerIterate_bdd (i : Fin 9) : BddAbove (range (fun n => lowerIterate n i)) :=
  ⟨B i, by rintro _ ⟨n, rfl⟩; exact lowerIterate_le_B n i⟩

def Ainf (i : Fin 9) : ℝ := ⨆ n : ℕ, lowerIterate n i

theorem lowerIterate_tendsto (i : Fin 9) :
    Tendsto (fun n => lowerIterate n i) atTop (𝓝 (Ainf i)) :=
  tendsto_atTop_ciSup (lowerIterate_monotone i) (lowerIterate_bdd i)

end

end FeedbackLimit

end

section

-- Source: FeedbackFixedPoint

namespace FeedbackLimit

open Wu2008DoubleSieve NodeExtension ActualNineFeedback Set Filter

open scoped Topology BigOperators

noncomputable section

theorem matrixApply_tendsto {m k : ℕ} (M : Fin m → Fin k → ℝ)
    {x : ℕ → Fin k → ℝ} {z : Fin k → ℝ}
    (h : ∀ j, Tendsto (fun n => x n j) atTop (𝓝 (z j))) (i : Fin m) :
    Tendsto (fun n => matrixApply M (x n) i) atTop (𝓝 (matrixApply M z i)) := by
  exact tendsto_finsetSum _ (fun j _ => (h j).const_mul (M i j))

end

end FeedbackLimit

end

section

-- Source: FeedbackIntegral

namespace FeedbackLimit

open Wu2008DoubleSieve NodeExtension ActualNineFeedback DirectFiniteF6

open Set Filter MeasureTheory QuarterTrim

open scoped Topology Classical

noncomputable section

def Winf : Fin 21 → ℝ := matrixApply transferMatrix Ainf

def Cinf : ℝ := Gamma Winf 0

theorem transferredLower_tendsto (j : Fin 21) :
    Tendsto (fun n => transferredLower n j) atTop (𝓝 (Winf j)) :=
  matrixApply_tendsto transferMatrix lowerIterate_tendsto j

theorem eval_map_tendsto (L : List (Fin 21)) {w : ℕ → Fin 21 → ℝ}
    {z : Fin 21 → ℝ} (h : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (z j))) (s : ℝ) :
    Tendsto (fun n => Wu08Staircase.eval (L.map (row (w n))) s) atTop
      (𝓝 (Wu08Staircase.eval (L.map (row z)) s)) := by
  induction L with
  | nil => simpa only [List.map_nil, Wu08Staircase.eval] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  | cons j L ih =>
    simp only [List.map_cons, row, Wu08Staircase.eval]
    split_ifs <;> first | exact h j | exact ih

theorem profile_tendsto (s : ℝ) :
    Tendsto (fun n => profile (transferredLower n) s) atTop (𝓝 (profile Winf s)) :=
  eval_map_tendsto _ transferredLower_tendsto s

theorem uniform_tendsto (v : ℝ × ℝ) :
    Tendsto (fun n => uniform (transferredLower n) 0 v) atTop (𝓝 (uniform Winf 0 v)) := by
  unfold uniform
  split_ifs
  · exact (profile_tendsto (u v.1 v.2)).div_const _
  · exact tendsto_const_nhds

theorem C_tendsto : Tendsto C atTop (𝓝 Cinf) := by
  have hd := tendsto_integral_of_dominated_convergence
    (uniform (matrixApply transferMatrix B) 0)
    (fun n => (uniform_integrable (transferredLower n) le_rfl).aestronglyMeasurable)
    (uniform_integrable (matrixApply transferMatrix B) le_rfl)
    (fun n => Filter.Eventually.of_forall (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (uniform_nonneg (transferredLower_nonneg n) le_rfl v)]
      exact uniform_mono (fun j => matrixApply_mono transferMatrix_nonneg
        (lowerIterate_le_B n) j) le_rfl v))
    (Filter.Eventually.of_forall uniform_tendsto)
  exact hd.const_mul 4

end

end FeedbackLimit

end

section

-- Source: FeedbackP2

namespace FeedbackLimit

open Wu2008DoubleSieve NodeExtension ActualNineFeedback DirectFiniteF6 Filter

open scoped Topology

noncomputable section

theorem supplied_sixth : SixthSlotAssembly.SixthLower Cinf := by
  intro ε hε
  have he : Cinf - ε/2 < Cinf := by linarith
  obtain ⟨n, hn⟩ := (C_tendsto.eventually_const_lt he).exists
  obtain ⟨T, hT, hcount⟩ := actual_count_lower n (half_pos hε)
  refine ⟨T, hT, ?_⟩
  intro N hN hEven
  have hcoef : truncatedSixthLowerF6lin + Cinf - ε ≤
      truncatedSixthLowerF6lin + C n - ε/2 := by linarith only [hn]
  have hm := mul_le_mul_of_nonneg_right hcoef
    (truncatedSixthClosure_scale_nonneg (show 4 ≤ N by omega))
  have hm' : (truncatedSixthLowerF6lin+Cinf-ε)*wuSingularSeries N*N/Real.log N^(2 : ℕ) ≤
      (truncatedSixthLowerF6lin+C n-ε/2)*wuSingularSeries N*N/Real.log N^(2 : ℕ) := by
    simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using hm
  exact hm'.trans (hcount N hN hEven)

def Qinf : ℝ := LogP2.Qlog + (Cinf - FullSourceLog.GammaLog6)/4

theorem ordinary_P2 (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (Qinf-η)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) :=
  SixthSlotAssembly.ordinary_P2 supplied_sixth η hη

end

end FeedbackLimit

end

section

-- Source: PositiveCoreFullCross

namespace PositiveCoreResume

open Wu2008DoubleSieve Set MeasureTheory Real

open scoped Interval

noncomputable section

theorem linear_tail (a b : ℝ) (_hab : a ≤ b) :
    (∫ u in a..b, b-u) = (b-a)^2/2 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => -(b-v)^2/2) (b-u) u := by
    intro u
    convert! (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 2).neg.div_const 2 using 1 ; dsimp only [Pi.sub_apply, id_eq] ; ring
  have hi : IntervalIntegrable (fun u : ℝ => b-u) volume a b :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  convert h using 1 ; ring

theorem quadratic_tail (a b : ℝ) :
    (∫ u in a..b, (b-u)^2) = (b-a)^3/3 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => -(b-v)^3/3) ((b-u)^2) u := by
    intro u
    convert! (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 3).neg.div_const 3 using 1 ; dsimp only [Pi.sub_apply, id_eq] ; ring
  have hi : IntervalIntegrable (fun u : ℝ => (b-u)^2) volume a b :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  convert h using 1 ; ring

theorem H_full_cross {δ s : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/1000)
    (hs : 3 ≤ s) (ht : s ≤ 9/2) :
    (9/2-s)^2/5250 ≤ wuImprovementLimit true δ s := by
  have hab : s-1 ≤ 7/2 := by linarith
  have hi := wuImprovementLimit_div_intervalIntegrable false hδ
    (by linarith : δ < 1/2) (by linarith : 1 ≤ s-1) hab (by norm_num : (7/2 : ℝ) ≤ 10)
  have hm : (∫ u in (s-1)..(7/2 : ℝ), (7/2-u)/2625) ≤
      ∫ u in (s-1)..(7/2 : ℝ), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on hab
      (((continuous_const.sub continuous_id).div_const 2625).intervalIntegrable _ _) hi
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hl : (7/2-u)/750 ≤ wuImprovementLimit false δ u := by
      by_cases he : u < 7/2
      · exact (SecondFunctionalSmallDelta.h_strict hδ hd (by linarith [hu.1]) he).le
      · have heq : u = 7/2 := by linarith [hu.2]
        rw [heq]; norm_num only [sub_self, zero_div]
        exact wuImprovementLimit_nonneg false hδ (by linarith) (by norm_num) (by norm_num)
    apply (le_div_iff₀ hu0).mpr
    have hh := mul_nonneg (show 0 ≤ 7/2-u by linarith [hu.2])
      (show 0 ≤ 7/2-u by linarith [hu.2])
    dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq] at *
    nlinarith only [hl, hh]
  rw [intervalIntegral.integral_div, linear_tail _ _ hab] at hm
  have hx := wuImprovementLimit_upper_cross hδ (by linarith : δ ≤ 1/10)
    (by linarith : 2 ≤ s) ht (by norm_num : (9/2 : ℝ) ≤ 10)
  have hn := wuImprovementLimit_nonneg true hδ (by linarith : δ < 1/2)
    (by norm_num : (1 : ℝ) ≤ 9/2) (by norm_num : (9/2 : ℝ) ≤ 10)
  norm_num at hx
  nlinarith only [hm,hx,hn]

theorem h_full_cross {δ s : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/1000)
    (hs : 4 ≤ s) (ht : s ≤ 11/2) :
    (11/2-s)^3/70875 ≤ wuImprovementLimit false δ s := by
  have hab : s-1 ≤ 9/2 := by linarith
  have hi := wuImprovementLimit_div_intervalIntegrable true hδ
    (by linarith : δ < 1/2) (by linarith : 1 ≤ s-1) hab (by norm_num : (9/2 : ℝ) ≤ 10)
  have hm : (∫ u in (s-1)..(9/2 : ℝ), (9/2-u)^2/(47250/2)) ≤
      ∫ u in (s-1)..(9/2 : ℝ), wuImprovementLimit true δ u/u := by
    apply intervalIntegral.integral_mono_on hab
      ((((continuous_const.sub continuous_id).pow 2).div_const (47250/2)).intervalIntegrable _ _) hi
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hl := H_full_cross hδ hd (by linarith [hu.1] : 3 ≤ u) hu.2
    have hh := mul_nonneg (sq_nonneg (9/2-u)) (show 0 ≤ 9/2-u by linarith [hu.2])
    apply (le_div_iff₀ hu0).mpr
    dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq] at *
    nlinarith only [hl,hh]
  rw [intervalIntegral.integral_div, quadratic_tail] at hm
  have hx := wuImprovementLimit_lower_cross hδ (by linarith : δ ≤ 1/10)
    (by linarith : 2 ≤ s) ht (by norm_num : (11/2 : ℝ) ≤ 10)
  have hn := wuImprovementLimit_nonneg false hδ (by linarith : δ < 1/2)
    (by norm_num : (1 : ℝ) ≤ 11/2) (by norm_num : (11/2 : ℝ) ≤ 10)
  norm_num at hx
  nlinarith only [hm,hx,hn]

end

end PositiveCoreResume

end

section

-- Source: Wu04ClassicalTelescope

namespace Wu04ClassicalTelescope

open Wu2008DoubleSieve Real SecondFunctionalParameters

open Wu04FullPsiLower Wu04FullPsiSharp

noncomputable section

def ds : ℝ := d row1.S

def dk : ℝ := d row1.kappa1

def rationalPart : ℝ :=
  88971942442008073670136702578423/1122766184207112210284453021013300

def collected : ℝ := rationalPart +
  (4-ds)*log (6/5) + (6-ds-dk)*log (17/16) +
  (17/3-ds-dk)*log (190/153) + (23/3-ds-dk)*log (20/19) +
  (1/3-ds-dk)*log (253/200) + (1/3-ds)*log (254/253) -
  ds*log (177/127) - log (10/9)

end

end Wu04ClassicalTelescope

end

section

-- Source: Wu04MainTail

namespace Wu04MainTail

open Wu2008DoubleSieve Real Set MeasureTheory LiLiuPrereqBuchstab

open SecondFunctionalFourSevenths SharpLogRecurrence JointLogTotalComparison

noncomputable section

def cap : ℝ := 634483/1118040

theorem cap_identity : cap = (8/7+V (7/4))/3 := by
  norm_num [cap,V,upperLog,lowerLog]

theorem cap_bounds : (1:ℝ)/2 ≤ cap ∧ cap < 4/7 := by norm_num [cap]

theorem tangent {y : ℝ} (hy : 0 < y) :
    log y ≤ (4/7)*y + V (7/4)-1 := by
  have h := log_le_sub_one_of_pos (div_pos hy (by norm_num : (0:ℝ)<7/4))
  rw [log_div hy.ne' (by norm_num)] at h
  have hv := log_le_V (by norm_num : (1:ℝ)≤7/4)
  linarith only [h,hv]

theorem seed {u : ℝ} (hu : 1 ≤ cap*u) (hu3 : u ≤ 3) : buchstab u ≤ cap := by
  have hc : 0 < cap := by norm_num [cap]
  have hu0 : 0 < u := by nlinarith
  by_cases h2 : u ≤ 2
  · rw [buchstab_eq_one_div (by have := cap_bounds.2; nlinarith) h2]
    exact (div_le_iff₀ hu0).2 (by nlinarith only [hu])
  · rw [buchstab_log_segment (le_of_not_ge h2) hu3]
    apply (div_le_iff₀ hu0).2
    have ht := tangent (y:=u-1) (by linarith)
    have hi := cap_identity
    have hb := cap_bounds.2
    nlinarith only [ht,hi,hb,hu3]

theorem step {v : ℝ} (hv : 3 ≤ v)
    (hh : ∀ t : ℝ, 1 ≤ cap*t → t ≤ v → buchstab t ≤ cap)
    {u : ℝ} (hvu : v ≤ u) (hu : u ≤ v+1) : buchstab u ≤ cap := by
  have hcap := cap_bounds.1
  have hcv : 1 ≤ cap*v := by nlinarith
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (show v-1 ≤ u-1 by linarith)
    (continuous_buchstab.intervalIntegrable (v-1) (u-1))
    (intervalIntegrable_const (c:=cap))
    (fun t ht => hh t (by nlinarith [ht.1]) (by linarith [ht.2]))
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have he := buchstab_increment (by linarith : 2 ≤ v) hvu
  have hb := mul_le_mul_of_nonneg_left (hh v hcv le_rfl) (by linarith : 0 ≤ v)
  have hub : u*buchstab u ≤ u*cap := by nlinarith only [hi,he,hb]
  exact (mul_le_mul_iff_right₀ (by linarith : 0<u)).mp hub

theorem tail_prefix (n : ℕ) : ∀ u : ℝ, 1 ≤ cap*u → u ≤ (n:ℝ)+3 → buchstab u ≤ cap := by
  induction n with
  | zero => simpa using fun u hu hu3 => seed (u:=u) hu hu3
  | succ n ih =>
    intro u hu hu'
    by_cases hn : u ≤ (n:ℝ)+3
    · exact ih u hu hn
    · apply step (v:=(n:ℝ)+3) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) ih (le_of_not_ge hn)
      push_cast at hu'
      linarith

theorem buchstab_le {u : ℝ} (hu : 1 ≤ cap*u) : buchstab u ≤ cap := by
  obtain ⟨n,hn⟩ := exists_nat_gt u
  exact tail_prefix n u hu (by linarith)

end

end Wu04MainTail

end

section

-- Source: Wu08G6TableGeometryRecovery

namespace Wu08G6TableGeometryRecovery

open Set QuarterTrim DirectFiniteF6

open scoped Classical

noncomputable section

def publishedReducedDomain : Set (ℝ × ℝ) :=
  {v | alpha ≤ v.1 ∧ v.1 ≤ beta ∧ beta ≤ v.2 ∧
    v.1 + v.2 ≤ 1 / 2 - 2 * alpha}

end

end Wu08G6TableGeometryRecovery

end
