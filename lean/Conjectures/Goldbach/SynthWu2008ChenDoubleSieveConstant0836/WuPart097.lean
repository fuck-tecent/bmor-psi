import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart095

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: PositiveSecondCount

namespace PositiveSecondPayment

open Wu2008DoubleSieve Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open Wu2008DoubleSieve.BaseLowerCounts

noncomputable section

def secondGain : ℝ := (11/2-(1/(2*(25/206 : ℝ))))^3/70875

theorem secondGain_pos : 0 < secondGain := by norm_num [secondGain]

theorem second_h_uniform {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    secondGain ≤ wuImprovementLimit false δ ((1/2-δ)/(25/206)) := by
  have hs : (4 : ℝ) ≤ (1/2-δ)/(25/206) := by norm_num; linarith
  have ht : (1/2-δ)/(25/206) ≤ (11/2 : ℝ) := by norm_num; linarith
  have hl := PositiveCoreResume.h_full_cross hδ hδhi hs ht
  have hp : (11/2-(1/(2*(25/206 : ℝ))))^3 ≤
      (11/2-(1/2-δ)/(25/206))^3 := by
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
    linarith
  exact (div_le_div_of_nonneg_right hp (by norm_num)).trans hl

theorem second_actual_count {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        (sieveCount N 1 N ((N : ℝ)^(25/206 : ℝ)) : ℝ) := by
  by_cases hzero : (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε ≤ 0
  · refine ⟨4, le_rfl, ?_⟩
    intro N hN _he
    have hs : 0 ≤ wuSingularSeries N * N / log N^(2 : ℕ) :=
      truncatedSixthClosure_scale_nonneg hN
    have h := mul_nonpos_of_nonpos_of_nonneg hzero hs
    have hn : (0 : ℝ) ≤ sieveCount N 1 N ((N : ℝ)^(25/206 : ℝ)) := by
      unfold sieveCount
      positivity
    have h' : ((8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤ 0 := by
      simpa only [mul_div_assoc, mul_assoc] using h
    exact h'.trans hn
  · have htarget : 0 < (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε := lt_of_not_ge hzero
    obtain ⟨δ, η, hδ, hδhi, hη, hs, hs10, hclose⟩ := choose_parameters (κ := (25/206 : ℝ)) (by norm_num) (by norm_num) hε
    have hc : 0 < (1/2 : ℝ)-δ := by linarith
    have hh := second_h_uniform hδ hδhi
    change secondGain ≤ wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ)) at hh
    have hg : 8*secondGain ≤ 4*wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))/(1/2-δ) := by
      apply (le_div_iff₀ hc).mpr
      have hp := secondGain_pos
      nlinarith
    have hclose : (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε/2 <
        4*(wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))+
          wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))-η)/(1/2-δ) := by
      have he : 4*(wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))+
          wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))-η)/(1/2-δ) =
          4*(wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))-η)/(1/2-δ)+
          4*wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))/(1/2-δ) := by ring
      rw [he]
      linarith
    let b := wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))+
      wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))-η
    let B := 4*b/(1/2-δ)
    have hB : 0 < B := by dsimp [B, b]; linarith
    have hb : 0 ≤ b := by
      have h := (lt_div_iff₀ hc).mp hB
      nlinarith
    obtain ⟨T, hT4, hT⟩ := fixed_delta_li_with_h hδ (by linarith) hs hs10 hη
    obtain ⟨M, hM⟩ := exists_nat_ge (4*B/ε)
    refine ⟨max T M, hT4.trans (le_max_left _ _), ?_⟩
    intro N hN he
    have hNT : T ≤ N := (le_max_left _ _).trans hN
    have hN4 : 4 ≤ N := hT4.trans hNT
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast ((le_max_right T M).trans hN)
    have hbudget : 4*B ≤ (N : ℝ)*ε := (div_le_iff₀ hε).mp (hM.trans hMN)
    have hsmall : B*(2/(N : ℝ)) ≤ ε/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hNr).mpr
      nlinarith
    have hcoef : (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε ≤ B*(1-2/(N : ℝ)) := by
      change (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε/2 < B at hclose
      nlinarith
    have hscale : 0 ≤ wuSingularSeries N * N / log N^(2 : ℕ) :=
      truncatedSixthClosure_scale_nonneg hN4
    have hmain := mul_le_mul_of_nonneg_right hcoef hscale
    have hmain' : ((8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*secondGain)-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        B*(1-2/(N : ℝ))*wuSingularSeries N*N/log N^(2 : ℕ) := by
      simpa only [mul_div_assoc, mul_assoc] using hmain
    exact hmain'.trans ((normalized_li_lower hN4 hc hb).trans (hT N hNT he))

end

end PositiveSecondPayment

end

section

-- Source: PositiveCoreFifth

namespace PositiveCoreResume

open Wu2008DoubleSieve Set MeasureTheory Real

noncomputable section

def fifthProfile (v : ℝ × ℝ) : ℝ :=
  (11/2 - max 4 (truncatedSixthLowerS 0 v.1 v.2))^3/70875

def fullSeed : ℝ := (11/2-5)^3/70875

def fifthMinorant (v : ℝ × ℝ) : ℝ :=
  fifthPairRegion.indicator (fun v => fifthProfile v /
    (v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2))) v

def fifthGain : ℝ := 4 * ∫ v : ℝ × ℝ, fifthMinorant v

theorem profile_seed {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    fullSeed ≤ fifthProfile v := by
  have hb := fifthPair_region_bounds (δ := 0) le_rfl (by norm_num) hv
  have hm : max 4 (truncatedSixthLowerS 0 v.1 v.2) ≤ 5 :=
    max_le (by norm_num) hb.2.2.2.2
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11/2-5)
    (show 11/2-5 ≤ 11/2-max 4 (truncatedSixthLowerS 0 v.1 v.2) by linarith) 3
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem fullSeed_pos : 0 < fullSeed := by norm_num [fullSeed]

theorem profile_lower {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/1000)
    {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    fifthProfile v ≤ wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2) := by
  have hb := fifthPair_region_bounds hδ.le hd hv
  have h0 := fifthPair_region_bounds (δ := 0) le_rfl (by norm_num) hv
  have hs : truncatedSixthLowerS δ v.1 v.2 ≤ truncatedSixthLowerS 0 v.1 v.2 := by
    unfold truncatedSixthLowerS truncatedSixthLowerC
    apply div_le_div_of_nonneg_right _ truncatedSixthLower_parameters.1.le
    linarith
  have ht : max 4 (truncatedSixthLowerS 0 v.1 v.2) ≤ 5 := max_le (by norm_num) h0.2.2.2.2
  have hl := h_full_cross hδ hd (le_max_left 4 (truncatedSixthLowerS 0 v.1 v.2))
    (ht.trans (by norm_num))
  exact hl.trans (wuImprovementLimit_lower_antitone hδ (by linarith)
    ⟨hb.2.2.2.1, hb.2.2.2.2.trans (by norm_num)⟩
    ⟨(by norm_num : (2 : ℝ) ≤ 4).trans (le_max_left _ _), ht.trans (by norm_num)⟩
    (hs.trans (le_max_right _ _)))

theorem minorant_integrable : Integrable fifthMinorant := by
  have hc : Continuous fifthProfile := by
    unfold fifthProfile truncatedSixthLowerS truncatedSixthLowerC
    fun_prop
  have hd : ContinuousOn (fun v : ℝ × ℝ =>
      v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2)) fifthPairRegion := by fun_prop
  have hz : ∀ v ∈ fifthPairRegion,
      v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2) ≠ 0 := by
    intro v hv
    have hb := fifthPair_region_bounds (δ := 0) le_rfl (by norm_num) hv
    exact (mul_pos (mul_pos hb.1 hb.2.1) (by linarith [hb.2.2.1, truncatedSixthLower_parameters.1])).ne'
  exact (ContinuousOn.integrableOn_compact fifthPair_region_compact
    (hc.continuousOn.div hd hz)).integrable_indicator fifthPair_region_compact.measurableSet

theorem minorant_le_actual {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/1000) (v : ℝ × ℝ) :
    fifthMinorant v ≤ fifthHOnlyKernel δ v := by
  by_cases hv : v ∈ fifthPairRegion
  · rw [fifthMinorant, indicator_of_mem hv, fifthHOnlyKernel, ite_eq_left hv]
    have hb := fifthH_denominator_bounds hδ hd hv
    have h0 := fifthPair_region_bounds (δ := 0) le_rfl (by norm_num) hv
    have hn := fullSeed_pos.le.trans (profile_seed hv)
    have hden : v.1*v.2*(truncatedSixthLowerC δ-v.1-v.2) ≤
        v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h0.1.le h0.2.1.le)
      unfold truncatedSixthLowerC; linarith
    exact (div_le_div_of_nonneg_left hn hb.1 hden).trans
      (div_le_div_of_nonneg_right (profile_lower hδ hd hv) hb.1.le)
  · simp [fifthMinorant, fifthHOnlyKernel, hv]

theorem fifth_gain_uniform {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/1000) :
    fifthGain ≤ fifthHOnlyIntegral δ := by
  have h := integral_mono minorant_integrable (fifthH_only_integrable hδ hd)
    (minorant_le_actual hδ hd)
  unfold fifthGain fifthHOnlyIntegral
  linarith

theorem fifth_count {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairFlin+fifthGain-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        (fifthPairCount N : ℝ) := by
  obtain ⟨δ,hδ,hd,hclose⟩ := fifthPair_Fdelta_close (half_pos hε)
  obtain ⟨T,hT,hcount⟩ := fifthH_actual_Fdelta_lower hδ hd (half_pos hε)
  have hc := (abs_lt.mp hclose).1
  have hg := fifth_gain_uniform hδ hd
  have hsplit := fifthH_actual_integral_split hδ hd
  have hcoef : fifthPairFlin+fifthGain-ε ≤ fifthHFdelta δ-ε/2 := by linarith
  refine ⟨T,hT,fun N hN he => ?_⟩
  have hm := (mul_le_mul_of_nonneg_right hcoef
    (truncatedSixthClosure_scale_nonneg (hT.trans hN))).trans (hcount N hN he)
  simpa only [truncatedSixthMassScale,mul_div_assoc,mul_assoc] using hm

end

end PositiveCoreResume

end

section

-- Source: PositiveCoreMother

namespace PositiveCoreResume

open Wu2008DoubleSieve Real Finset

open Wu2008DoubleSieve.TruncatedElevenSignedLower

open Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

open Wu2008DoubleSieve.SeventhEighth U8MotherInsertion

noncomputable section

def fifthIncrement : ℝ := fifthGain-fifthHGain

theorem positive_rebuilt {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.positiveCoefficient+fifthIncrement-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
          (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
          (fifthPairCount N : ℝ) := by
  have hε5 : 0 < ε/5 := by positivity
  obtain ⟨Ta,ha,hA⟩ := BaseLowerCounts.actual_count_lower
    BaseLowerCounts.original_exponents.1 BaseLowerCounts.original_exponents.2.1 hε5
  obtain ⟨Tb,_,hB⟩ := BaseHGain.original_F2_actual_count hε5
  obtain ⟨Tc,_,hC⟩ := fifth_count hε5
  refine ⟨max Ta (max Tb Tc),by omega,fun N hN he => ?_⟩
  have h1 := hA N (by omega) he
  have h2 := hB N (by omega) he
  have h5 := hC N (by omega) he
  change ((8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))+
    8*BaseHGain.originalGain)-ε/5)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
    (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) at h2
  unfold SixthSlotCore.positiveCoefficient fifthIncrement
  ring_nf at h1 h2 h5 ⊢
  linarith only [h1,h2,h5]

theorem remainder_rebuilt {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.remainderCoefficient δ+fifthIncrement-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) ≤ SixthSlotCore.remainder N := by
  have heps : 0 < ε/9 := by positivity
  obtain ⟨Tp,_,hp⟩ := positive_rebuilt heps
  obtain ⟨Tu,_,hu⟩ := HighSixLowHJoin.actual_pair_integral_psi_upper hδ hd heps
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
  rw [show SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha from rfl,
    show SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta from rfl,
    show SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma from rfl,
    show SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) from rfl] at hwN
  rw [physicalT8_card_split, Nat.cast_add] at hwN
  push_cast at hwN
  unfold SixthSlotCore.remainder SixthSlotCore.sixth
  rw [fixed_expression_literal]
  unfold SixthSlotCore.remainderCoefficient FullLogMother.psiCoefficient
  rw [J8_split]
  unfold SixthSlotCore.positiveCoefficient at hpN
  ring_nf at hpN huN h9N hwN hfN h7N hlN hqN ⊢
  linarith only [hpN,huN,h9N,hwN,hfN,h7N,hlN,hqN]

theorem ordinary_rebuilt {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.remainderCoefficient δ+fifthIncrement-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) + SixthSlotCore.sixth N -
        ((small N).card : ℝ) ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨Ta,ha,hA⟩ := remainder_rebuilt hδ hd (half_pos hε)
  obtain ⟨Tb,_,hB⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨Tc,_,hC⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max Ta (max Tb Tc),by omega,fun N hN he => ?_⟩
  have h1 := hA N (by omega) he
  have h2 := hB N (by omega)
  have h3 := truncatedSixth_fixed_le_count (by omega) he (hC N (by omega))
  unfold SixthSlotCore.remainder at h1
  ring_nf at h1 h2 ⊢
  linarith only [h1,h2,h3]

end

end PositiveCoreResume

end

section

-- Source: PositiveCoreP2

namespace PositiveCoreResume

open Wu2008DoubleSieve Real U8CanonicalMother

noncomputable section

def Qpositive : ℝ := FeedbackLimit.Qinf + fifthIncrement/4

theorem signed_count {δ ε : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (FullLogMother.psiCoefficient δ+FeedbackLimit.Cinf-FullSourceLog.GammaLog6+
        fifthIncrement+8*L-8*I-ε)*U8CanonicalMother.M N ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  have hε3 : 0 < ε/3 := by positivity
  obtain ⟨Tr,hTr,hr⟩ := ordinary_rebuilt hδ hd hε3
  obtain ⟨T6,_,h6⟩ := FeedbackLimit.supplied_sixth (ε/3) hε3
  obtain ⟨Ts,hs⟩ := OriginalU8.Weighted.physicalSmall_original_integral (ε/3) hε3
  refine ⟨max Tr (max T6 Ts),by omega,fun N hN he => ?_⟩
  have hrN := hr N (by omega) he
  have h6N := h6 N (by omega) he
  have hsN := hs N (by omega) he
  have hnorm := scale_eq_liu (show 0 < N by omega)
  rw [← small_eq_physicalSmall] at hsN
  have hsM : ((U8MotherInsertion.small N).card : ℝ) ≤ (8*I+ε/3)*U8CanonicalMother.M N := by
    rw [hnorm]
    convert hsN using 1
    ring
  unfold SixthSlotCore.remainderCoefficient at hrN
  rw [← L_eq_oldSmallIntegral] at hrN
  dsimp [U8CanonicalMother.M] at hsM ⊢
  ring_nf at hrN h6N hsM ⊢
  linarith only [hrN,h6N,hsM]

theorem ordinary_P2 (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (Qpositive-η)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) := by
  obtain ⟨δ,hδ,hd,hcoef⟩ := SixthSlotAssembly.coefficient_payment FeedbackLimit.Cinf
    (show 0 < 4*η by positivity)
  obtain ⟨T,hT,hcount⟩ := signed_count hδ hd (show 0 < (4*η)/3 by positivity)
  refine ⟨δ,hδ,hd,T,hT,fun N hN he => ?_⟩
  have hc := hcount N hN he
  have hm0 : 0 ≤ U8CanonicalMother.M N := (HighSixPhase6.original_scale_positive (hT.trans hN)).le
  have hcoef' : 4*Qpositive-4*η ≤
      FullLogMother.psiCoefficient δ+FeedbackLimit.Cinf-FullSourceLog.GammaLog6+
        fifthIncrement+8*L-8*I-(4*η)/3 := by
    unfold Qpositive FeedbackLimit.Qinf SixthSlotAssembly.Q at *
    linarith only [hcoef]
  have hm := (mul_le_mul_of_nonneg_right hcoef' hm0).trans hc
  change _ ≤ 4*((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
    ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) at hm
  nlinarith only [hm]

end

end PositiveCoreResume

end

section

-- Source: PositiveTwoMother

namespace PositiveTwoPayment

open Wu2008DoubleSieve Real Finset PositiveCoreResume PositiveSecondPayment

open Wu2008DoubleSieve.TruncatedElevenSignedLower

open Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

open Wu2008DoubleSieve.SeventhEighth U8MotherInsertion

noncomputable section

structure PositiveCounts (g2 g5 : ℝ) : Prop where
  second : ∀ ε : ℝ, 0 < ε →
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))+8*g2)-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) ≤
          (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ)
  fifth : ∀ ε : ℝ, 0 < ε →
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (fifthPairFlin+g5-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        (fifthPairCount N : ℝ)

def increment (g2 g5 : ℝ) : ℝ :=
  8*(g2-BaseHGain.originalGain)+(g5-fifthHGain)

theorem two_counts : PositiveCounts secondGain fifthGain := by
  constructor
  · intro ε hε
    exact second_actual_count hε
  · intro ε hε
    exact fifth_count hε

theorem positive_rebuilt {g2 g5 : ℝ} (counts : PositiveCounts g2 g5) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.positiveCoefficient+increment g2 g5-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
          (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
          (fifthPairCount N : ℝ) := by
  have hε5 : 0 < ε/5 := by positivity
  obtain ⟨Ta,ha,hA⟩ := BaseLowerCounts.actual_count_lower
    BaseLowerCounts.original_exponents.1 BaseLowerCounts.original_exponents.2.1 hε5
  obtain ⟨Tb,_,hB⟩ := counts.second (ε/5) hε5
  obtain ⟨Tc,_,hC⟩ := counts.fifth (ε/5) hε5
  refine ⟨max Ta (max Tb Tc),by omega,fun N hN he => ?_⟩
  have h1 := hA N (by omega) he
  have h2 := hB N (by omega) he
  have h5 := hC N (by omega) he
  change ((8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))+
    8*g2)-ε/5)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
    (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) at h2
  unfold SixthSlotCore.positiveCoefficient increment
  ring_nf at h1 h2 h5 ⊢
  linarith only [h1,h2,h5]

theorem remainder_rebuilt {g2 g5 : ℝ} (counts : PositiveCounts g2 g5) {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.remainderCoefficient δ+increment g2 g5-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) ≤ SixthSlotCore.remainder N := by
  have heps : 0 < ε/9 := by positivity
  obtain ⟨Tp,_,hp⟩ := positive_rebuilt counts heps
  obtain ⟨Tu,_,hu⟩ := HighSixLowHJoin.actual_pair_integral_psi_upper hδ hd heps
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
  rw [show SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha from rfl,
    show SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta from rfl,
    show SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma from rfl,
    show SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) from rfl] at hwN
  rw [physicalT8_card_split, Nat.cast_add] at hwN
  push_cast at hwN
  unfold SixthSlotCore.remainder SixthSlotCore.sixth
  rw [fixed_expression_literal]
  unfold SixthSlotCore.remainderCoefficient FullLogMother.psiCoefficient
  rw [J8_split]
  unfold SixthSlotCore.positiveCoefficient at hpN
  ring_nf at hpN huN h9N hwN hfN h7N hlN hqN ⊢
  linarith only [hpN,huN,h9N,hwN,hfN,h7N,hlN,hqN]

theorem ordinary_rebuilt {g2 g5 : ℝ} (counts : PositiveCounts g2 g5) {δ ε : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.remainderCoefficient δ+increment g2 g5-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) + SixthSlotCore.sixth N -
        ((small N).card : ℝ) ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨Ta,ha,hA⟩ := remainder_rebuilt counts hδ hd (half_pos hε)
  obtain ⟨Tb,_,hB⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨Tc,_,hC⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max Ta (max Tb Tc),by omega,fun N hN he => ?_⟩
  have h1 := hA N (by omega) he
  have h2 := hB N (by omega)
  have h3 := truncatedSixth_fixed_le_count (by omega) he (hC N (by omega))
  unfold SixthSlotCore.remainder at h1
  ring_nf at h1 h2 ⊢
  linarith only [h1,h2,h3]

end

end PositiveTwoPayment

end

section

-- Source: PositiveTwoP2

namespace PositiveTwoPayment

open Wu2008DoubleSieve Real U8CanonicalMother PositiveCoreResume PositiveSecondPayment

noncomputable section

def Qof (g2 g5 : ℝ) : ℝ := FeedbackLimit.Qinf + increment g2 g5/4

def Qtwo : ℝ := Qpositive + 2*(secondGain-BaseHGain.originalGain)

theorem Qtwo_eq_Qof : Qtwo = Qof secondGain fifthGain := by
  unfold Qtwo Qof Qpositive increment fifthIncrement
  ring

end

end PositiveTwoPayment

end

section

-- Source: QtwoWeightedMoment

namespace QtwoWeightedMoment

open Real Set MeasureTheory Wu2008DoubleSieve

open FixedCoefficientUpperEnclosure (a b)

noncomputable section

def meanXY : ℝ := a*b+7*(b-a)^2/30

def rate : ℝ := GlobalLowerSlack.scalarRate/a^3

def gain : ℝ := (5/3)*rate*(b-a)^4/meanXY

end

end QtwoWeightedMoment

end

section

-- Source: QtwoWholeLower

namespace QtwoWholeLower

open Real Wu2008DoubleSieve PositiveCoreResume PositiveSecondPayment

open FixedCoefficientUpperEnclosure (a b)

noncomputable section

def classicalFloor : ℝ := GlobalLogRelationPayment.lowerRational+QtwoWeightedMoment.gain/4+
  BaseSharedSlack.gain+SixthRetainedSlack.gain

theorem Qtwo_identity : PositiveTwoPayment.Qtwo =
    JointHMotherPayment.unroundedCoefficient+(FeedbackLimit.Cinf-47/481250)/4+
      2*(U8CanonicalMother.L-U8CanonicalMother.I)+
      (fifthGain-fifthHGain)/4+2*(secondGain-BaseHGain.originalGain) := by
  have hi := U8ActualThreshold.actual_identity
  have hl := LogP2.coefficient_difference
  unfold PositiveTwoPayment.Qtwo Qpositive fifthIncrement FeedbackLimit.Qinf
  linarith only [hi,hl]

def fullFloor : ℝ := classicalFloor+(FeedbackLimit.Cinf-47/481250)/4+
  U8ActualThreshold.gainLower+(fifthGain-fifthHGain)/4+
  2*(secondGain-BaseHGain.originalGain)

def remainder : ℝ :=
  (GlobalLowerSlack.realSlack-QtwoWeightedMoment.gain+GlobalLowerSlack.analyticPaymentSlack)/4+
  GlobalLowerSlack.retainedPaymentSlack-BaseSharedSlack.gain-SixthRetainedSlack.gain+
  (2*(U8CanonicalMother.L-U8CanonicalMother.I)-U8ActualThreshold.gainLower)

end

end QtwoWholeLower

end

section

-- Source: Wu08OriginalFirstSteps

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve ClassicalAnalyticLeaves

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace Wu08OriginalFirstSteps

def k (v : ℝ) : ℝ := log (max 1 (v-1))/max 1 v

def B (s : ℝ) : ℝ := ∫ v in (2:ℝ)..(s-1), k v

def C (s : ℝ) : ℝ := ∫ v in (3:ℝ)..(s-1), B v/max 1 v

def D (s : ℝ) : ℝ := ∫ v in (4:ℝ)..(s-1), C v/max 1 v

def E (s : ℝ) : ℝ := ∫ v in (5:ℝ)..(s-1), D v/max 1 v

theorem k_continuous : Continuous k := by
  unfold k
  apply Continuous.div
  · apply Continuous.log (by fun_prop)
    intro x
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)).ne'
  · exact continuous_const (y := (1 : ℝ)) |>.max (continuous_id (X := ℝ))
  · intro x
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)).ne'

theorem moving_continuous {f : ℝ → ℝ} (hf : Continuous f) (l : ℝ) :
    Continuous (fun s : ℝ => ∫ v in l..(s-1), f v) := by
  apply gamma5Gain_moving_integral (f := fun (_s v : ℝ) => f v)
  · exact hf.comp continuous_snd
  · fun_prop
  · fun_prop

theorem div_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun v : ℝ => f v/max 1 v) := by
  apply hf.div (by fun_prop)
  intro x
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)).ne'

theorem B_continuous : Continuous B := moving_continuous k_continuous 2

theorem C_continuous : Continuous C := moving_continuous (div_continuous B_continuous) 3

theorem D_continuous : Continuous D := moving_continuous (div_continuous C_continuous) 4

theorem k_literal {v : ℝ} (hv : 2 ≤ v) : k v = log (v-1)/v := by
  simp only [k,max_eq_right (show (1:ℝ) ≤ v-1 by linarith),
    max_eq_right (show (1:ℝ) ≤ v by linarith)]

theorem reciprocal_integrable {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    IntervalIntegrable (fun v : ℝ => 1/v) volume l r := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div continuousOn_id (fun v hv => by
    rw [uIcc_of_le hlr] at hv
    exact (hl.trans_le hv.1).ne')

theorem upper_initial {s : ℝ} (hs : 3 ≤ s) (hs5 : s ≤ 5) :
    wuUpperCoefficient s = 1+B s := by
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2:ℝ) ≤ 3) hs
  have hi : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have he : (∫ v in (2:ℝ)..(s-1), wuLowerCoefficient v/v) = B s := by
    unfold B
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [uIcc_of_le (show (2:ℝ) ≤ s-1 by linarith)] at hv
    have hvinit : wuLowerCoefficient v = log (v-1) :=
      jr1965f_normalized_firstInterval hv.1 (by linarith [hv.2])
    rw [hvinit,k_literal hv.1]
  norm_num only [show (3:ℝ)-1=2 by norm_num,hi] at hr
  linarith only [hr,he]

theorem lower_middle {s : ℝ} (hs : 4 ≤ s) (hs6 : s ≤ 6) :
    wuLowerCoefficient s = log (s-1)+C s := by
  have ho : (3:ℝ) ≤ s-1 := by linarith
  have hi := reciprocal_integrable (by norm_num : (0:ℝ)<3) ho
  have hb := (div_continuous B_continuous).intervalIntegrable (μ := volume) 3 (s-1)
  have he : (∫ v in (3:ℝ)..(s-1), wuUpperCoefficient v/v) =
      (∫ v in (3:ℝ)..(s-1), 1/v)+C s := by
    unfold C
    rw [← intervalIntegral.integral_add hi hb]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [uIcc_of_le ho] at hv
    rw [upper_initial hv.1 (by linarith [hv.2]),max_eq_right (show (1:ℝ) ≤ v by linarith [hv.1])]
    ring
  have hr := wuLowerCoefficient_sub_eq_integral (by norm_num : (2:ℝ) ≤ 4) hs
  norm_num only [show (4:ℝ)-1=3 by norm_num,BaseRecurrenceLower.lower_four_value] at hr
  rw [integral_reciprocal (by norm_num) ho] at he
  linarith only [hr,he]

theorem B_difference (s : ℝ) :
    B s-B 5 = ∫ v in (4:ℝ)..(s-1), k v := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (k_continuous.intervalIntegrable (μ := volume) 2 4) (k_continuous.intervalIntegrable (μ := volume) 4 (s-1))
  norm_num [B] at *
  linarith only [h]

theorem C_difference (s : ℝ) :
    C s-C 6 = ∫ v in (5:ℝ)..(s-1), B v/max 1 v := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((div_continuous B_continuous).intervalIntegrable (μ := volume) 3 5)
    ((div_continuous B_continuous).intervalIntegrable (μ := volume) 5 (s-1))
  norm_num [C] at *
  linarith only [h]

end Wu08OriginalFirstSteps

end

end

section

-- Source: Wu08OriginalFirstFormula

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve ClassicalAnalyticLeaves

namespace Wu08OriginalFirstSteps

theorem upper_middle {s : ℝ} (hs : 5 ≤ s) (hs7 : s ≤ 7) :
    wuUpperCoefficient s = 1+B s+D s := by
  have ho : (4:ℝ) ≤ s-1 := by linarith
  have hk := k_continuous.intervalIntegrable (μ := volume) 4 (s-1)
  have hc := (div_continuous C_continuous).intervalIntegrable (μ := volume) 4 (s-1)
  have he : (∫ v in (4:ℝ)..(s-1), wuLowerCoefficient v/v) =
      (∫ v in (4:ℝ)..(s-1), k v)+D s := by
    unfold D
    rw [← intervalIntegral.integral_add hk hc]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [uIcc_of_le ho] at hv
    rw [lower_middle hv.1 (by linarith [hv.2]),k_literal (by linarith [hv.1]),
      max_eq_right (show (1:ℝ) ≤ v by linarith [hv.1])]
    ring
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2:ℝ) ≤ 5) hs
  norm_num only [show (5:ℝ)-1=4 by norm_num,upper_initial (by norm_num : (3:ℝ) ≤ 5) le_rfl] at hr
  have hb := B_difference s
  linarith only [hr,he,hb]

theorem lower_terminal {s : ℝ} (hs : 6 ≤ s) (hs8 : s ≤ 8) :
    wuLowerCoefficient s = log (s-1)+C s+E s := by
  have ho : (5:ℝ) ≤ s-1 := by linarith
  have hi := reciprocal_integrable (by norm_num : (0:ℝ)<5) ho
  have hb := (div_continuous B_continuous).intervalIntegrable (μ := volume) 5 (s-1)
  have hd := (div_continuous D_continuous).intervalIntegrable (μ := volume) 5 (s-1)
  have he : (∫ v in (5:ℝ)..(s-1), wuUpperCoefficient v/v) =
      (∫ v in (5:ℝ)..(s-1), 1/v)+
      (∫ v in (5:ℝ)..(s-1), B v/max 1 v)+E s := by
    unfold E
    rw [← intervalIntegral.integral_add hi hb,← intervalIntegral.integral_add (hi.add hb) hd]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [uIcc_of_le ho] at hv
    rw [upper_middle hv.1 (by linarith [hv.2]),max_eq_right (show (1:ℝ) ≤ v by linarith [hv.1])]
    ring
  have hr := wuLowerCoefficient_sub_eq_integral (by norm_num : (2:ℝ) ≤ 6) hs
  norm_num only [show (6:ℝ)-1=5 by norm_num,lower_middle (by norm_num : (4:ℝ) ≤ 6) le_rfl] at hr
  rw [integral_reciprocal (by norm_num) ho] at he
  have hc := C_difference s
  linarith only [hr,he,hc]

theorem B_nonneg {s : ℝ} (hs : 3 ≤ s) : 0 ≤ B s := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro v _hv
  exact div_nonneg (log_nonneg (le_max_left _ _))
    (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_left _ _))

theorem C_nonneg {s : ℝ} (hs : 4 ≤ s) : 0 ≤ C s := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro v hv
  exact div_nonneg (B_nonneg hv.1)
    (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_left _ _))

end Wu08OriginalFirstSteps

end

end

section

-- Source: Wu08TerminalAlignment

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve

namespace Wu08TerminalAlignment

open Wu08OriginalFirstSteps

def firstMain : ℝ := 8*(log (1127/200)+C (1327/200)+E (1327/200))

def secondMain : ℝ := 8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))

def thirdMain : ℝ := SingleUpperClassicalLimit.Glin (1/3)

def fourthMain : ℝ := SingleUpperClassicalLimit.Glin truncatedSixthLowerSigma

def fifthMain : ℝ := fifthPairFlin

def sixthMain : ℝ := truncatedSixthLowerF6lin

def seventhMain : ℝ := 8*SeventhEighth.J7

def eighthMain : ℝ := 8*SeventhEighth.J8-8*(U8CanonicalMother.L-U8CanonicalMother.I)

def ninthMain : ℝ := 8*J9

def tenthCurrent : ℝ := 8*FourRoughClosedMass.I10

def eleventhCurrent : ℝ := 8*FourRoughClosedMass.I11

theorem first_exact : 8*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) = firstMain := by
  have h := lower_terminal (by norm_num : (6:ℝ) ≤ 1327/200) (by norm_num : (1327/200:ℝ) ≤ 8)
  norm_num [truncatedSixthLowerAlpha] at h ⊢
  rw [h]
  rfl

theorem second_exact : secondMain = 8*(log (78/25)+C (103/25)) := by
  have h := lower_middle (by norm_num : (4:ℝ) ≤ 103/25) (by norm_num : (103/25:ℝ) ≤ 6)
  norm_num at h
  simpa only [secondMain,truncatedSixthLowerBeta,show (1:ℝ)/(2*(25/206))=103/25 by norm_num] using congrArg (fun x : ℝ => 8*x) h

theorem Qtwo_terminal_exact : PositiveTwoPayment.Qtwo =
    (3*firstMain+secondMain-thirdMain-fourthMain+fifthMain+sixthMain-
      2*seventhMain-eighthMain-ninthMain-tenthCurrent-eleventhCurrent+
      8*PositiveSecondPayment.secondGain+PositiveCoreResume.fifthGain+
      FeedbackLimit.Cinf+4*Phase20.rawPsi+4*Phase18.g18)/4 := by
  rw [QtwoWholeLower.Qtwo_identity,JointHMotherPayment.unrounded_coefficient_identity]
  unfold TruncatedElevenClassicalCountLower.classicalCoefficient
  have h1 := first_exact
  unfold secondMain thirdMain fourthMain fifthMain sixthMain seventhMain eighthMain
    ninthMain tenthCurrent eleventhCurrent
  linarith only [h1]

end Wu08TerminalAlignment

end

end

section

-- Source: Wu08OriginalFourWeights

noncomputable section

open Real Set MeasureTheory

open scoped Interval

open Wu2008DoubleSieve FourRoughClosedMass

namespace Wu08OriginalFourWeights

def original (O : ℝ → ℝ) : ℝ :=
  (36/5)*(∫ x in alpha..(1/10:ℝ), O x/(1-x))+
    8*(∫ x in (1/10:ℝ)..beta, O x)

def missing (O : ℝ → ℝ) : ℝ :=
  8*(∫ x in alpha..(1/10:ℝ), ((1/10-x)/(1-x))*O x)

def original10 : ℝ := original regularOuter10

def original11 : ℝ := original regularOuter11

def debit10 : ℝ := missing regularOuter10

def debit11 : ℝ := missing regularOuter11

theorem parameters : alpha ≤ (1/10:ℝ) ∧ (1/10:ℝ) ≤ beta ∧ beta < 1 := by
  norm_num [alpha,beta,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

theorem weighted_integrable {O : ℝ → ℝ} (hO : Continuous O) :
    IntervalIntegrable (fun x => O x/(1-x)) volume alpha (1/10:ℝ) := by
  apply ContinuousOn.intervalIntegrable
  apply hO.continuousOn.div (by fun_prop)
  intro x hx
  rw [uIcc_of_le parameters.1] at hx
  linarith [hx.2]

theorem missing_integrable {O : ℝ → ℝ} (hO : Continuous O) :
    IntervalIntegrable (fun x => ((1/10-x)/(1-x))*O x) volume alpha (1/10:ℝ) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul _ hO.continuousOn
  have hnum : Continuous (fun x : ℝ => 1/10-x) := continuous_const.sub continuous_id
  have hden : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  apply hnum.continuousOn.div hden.continuousOn
  intro x hx
  rw [uIcc_of_le parameters.1] at hx
  linarith [hx.2]

theorem exact_debit {O : ℝ → ℝ} (hO : Continuous O) :
    8*(∫ x in alpha..beta, O x) = original O+missing O := by
  have hi := hO.intervalIntegrable (μ := volume) alpha (1/10:ℝ)
  have hj := hO.intervalIntegrable (μ := volume) (1/10:ℝ) beta
  have hw := weighted_integrable hO
  have hd := missing_integrable hO
  have hp : (36/5)*(∫ x in alpha..(1/10:ℝ), O x/(1-x))+
      8*(∫ x in alpha..(1/10:ℝ), ((1/10-x)/(1-x))*O x) =
      8*(∫ x in alpha..(1/10:ℝ), O x) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hw.const_mul (36/5)) (hd.const_mul 8),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [uIcc_of_le parameters.1] at hx
    have hn : 1-x ≠ 0 := by linarith [hx.2]
    field_simp [hn]
    ring
  have ha := intervalIntegral.integral_add_adjacent_intervals hi hj
  unfold original missing
  linarith only [hp,ha]

theorem outer10_nonneg {x : ℝ} (hx : x ∈ Icc alpha beta) : 0 ≤ regularOuter10 x := by
  apply intervalIntegral.integral_nonneg hx.2
  intro y hy
  apply intervalIntegral.integral_nonneg hy.2
  intro z hz
  exact intervalIntegral.integral_nonneg_of_forall hz.2 (regularKernel_nonneg x y z)

theorem outer11_nonneg {x : ℝ} (hx : x ∈ Icc alpha beta) : 0 ≤ regularOuter11 x := by
  apply intervalIntegral.integral_nonneg hx.2
  intro y hy
  apply intervalIntegral.integral_nonneg hy.2
  intro z hz
  apply intervalIntegral.integral_nonneg_of_forall
    (by linarith [hz.2,fixed_geometry.2.2.2.2.2.2.1])
  exact regularKernel_nonneg x y z

theorem actual_tenth_debit : Wu08TerminalAlignment.tenthCurrent = original10+debit10 := by
  unfold Wu08TerminalAlignment.tenthCurrent original10 debit10
  rw [I10_eq_regular]
  exact exact_debit regularOuter10_continuous

theorem actual_eleventh_debit : Wu08TerminalAlignment.eleventhCurrent = original11+debit11 := by
  unfold Wu08TerminalAlignment.eleventhCurrent original11 debit11
  rw [I11_eq_regular]
  exact exact_debit regularOuter11_continuous

theorem Qtwo_original_weight_debits : PositiveTwoPayment.Qtwo =
    (3*Wu08TerminalAlignment.firstMain+Wu08TerminalAlignment.secondMain-
      Wu08TerminalAlignment.thirdMain-Wu08TerminalAlignment.fourthMain+
      Wu08TerminalAlignment.fifthMain+Wu08TerminalAlignment.sixthMain-
      2*Wu08TerminalAlignment.seventhMain-Wu08TerminalAlignment.eighthMain-
      Wu08TerminalAlignment.ninthMain-original10-original11+
      8*PositiveSecondPayment.secondGain+PositiveCoreResume.fifthGain+
      FeedbackLimit.Cinf+4*Phase20.rawPsi+4*Phase18.g18-debit10-debit11)/4 := by
  rw [Wu08TerminalAlignment.Qtwo_terminal_exact,actual_tenth_debit,actual_eleventh_debit]
  ring

end Wu08OriginalFourWeights

end

end

section

-- Source: Wu08FirstPrimeFourOriginalSource

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour

def originalPairAmount (N : ℕ) (ξ ρ δ η : ℝ) (A : ℕ)
    (P : Bool → Key → Finset ℕ) (z : Bool → Key → ℝ) : ℝ :=
  ((large N false).card : ℝ)+(large N true).card+
  (smallPrefix N false ξ).card+(smallPrefix N true ξ).card+
  (∑ k ∈ occupied N false ξ ρ, cellAmount N false ξ ρ δ η (z false k) A (P false k) k)+
  (∑ k ∈ occupied N true ξ ρ, cellAmount N true ξ ρ δ η (z true k) A (P true k) k)

theorem original_pair_global_level_upper (A : ℕ) {ξ ε δ η κ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hε : 0 < ε)
    (hεa : ε < truncatedSixthLowerAlpha) (hεδ : ε < δ) (hδ : δ < 1/2)
    (hη : 0 < η) (hηu : η < 1/8) (hκ : 0 < κ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N → ∀ ρ : ℝ,
      1 < ρ → ρ ≤ 5/4 → ∀ P : Bool → Key → Finset ℕ, ∀ z : Bool → Key → ℝ,
      (∀ e k, k ∈ occupied N e ξ ρ → ∀ p ∈ P e k, p.Prime) →
      (∀ e k, k ∈ occupied N e ξ ρ → ∀ p ∈ P e k, p.Coprime N) →
      (∀ e k, k ∈ occupied N e ξ ρ → ∀ p ∈ P e k, (p : ℝ) < z e k) →
      (TruncatedFourPhysical.Q10 N : ℝ)+(TruncatedFourPhysical.Q11 N : ℝ) ≤
        originalPairAmount N ξ ρ δ η A P z+κ*wuSingularSeries N*N/log N^2 := by
  obtain ⟨Ns,hs⟩ := small_global_level_upper A hξ hξ1 hε hεa hεδ hδ hη hηu
  obtain ⟨T,_,ht⟩ := TruncatedFourPhysical.original_tenth_eleventh_upper hκ
  refine ⟨max Ns (T : ℝ),?_⟩
  intro N hN he ρ hρ hρu P z hP hPN hcut
  have hNs := (le_max_left _ _).trans hN
  have hT : T ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have h10 := hs N hNs false ρ hρ hρu (P false) (z false) (hP false) (hPN false) (hcut false)
  have h11 := hs N hNs true ρ hρ hρu (P true) (z true) (hP true) (hPN true) (hcut true)
  have hraw := ht N hT he
  have hsplit10 : ((small N false).card : ℝ)+(large N false).card =
      (TruncatedFourPhysical.Physical10 N).card := by exact_mod_cast original_card_split N false
  have hsplit11 : ((small N true).card : ℝ)+(large N true).card =
      (TruncatedFourPhysical.Physical11 N).card := by exact_mod_cast original_card_split N true
  unfold originalPairAmount
  linarith only [h10,h11,hraw,hsplit10,hsplit11]

end Wu08FirstPrimeFour

end

end

section

-- Source: Wu08FourNormalizationFibres

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.Normalization

theorem product_fibre (N : ℕ) (L : Finset Long) (V : Finset ℕ)
    (hL : ∀ t ∈ L, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2) (v : ℕ) :
    (∑ p ∈ products L ×ˢ V, if p.1*p.2=v then alpha L p.1*beta N p.2 else 0) ≤
      (fouvryTau 9 v : ℝ) := by
  have hb (a : ℕ) := fouvryG9_prime_copN_beta_bounds N a
  change ∀ a : ℕ, 0 ≤ beta N a ∧ beta N a ≤ (fouvryTau 1 a : ℝ) at hb
  have ha (m : ℕ) : alpha L m ≤ (fouvryTau 8 m : ℝ) :=
    (le_abs_self _).trans (alpha_order_eight L hL m)
  by_cases hv : v=0
  · subst v
    have hz : ∀ p ∈ products L ×ˢ V,
        (if p.1*p.2=0 then alpha L p.1*beta N p.2 else 0)=0 := by
      intro p _
      split_ifs with hp
      · rcases Nat.mul_eq_zero.mp hp with hm | hn
        · have hzero : alpha L p.1=0 := le_antisymm (by simpa [hm] using ha p.1) (alpha_nonneg _ _)
          simp [hzero]
        · have hzero : beta N p.2=0 := le_antisymm (by simpa [hn] using (hb p.2).2) (hb p.2).1
          simp [hzero]
      · rfl
    simp only [sum_congr rfl hz, sum_const_zero]
    positivity
  · rw [← sum_filter]
    calc
      _ ≤ ∑ p ∈ (products L ×ˢ V).filter (fun p => p.1*p.2=v),
          (fouvryTau 8 p.1 : ℝ)*(fouvryTau 1 p.2 : ℝ) := by
        apply sum_le_sum
        intro p _
        exact mul_le_mul (ha p.1) (hb p.2).2 (hb p.2).1 (Nat.cast_nonneg _)
      _ ≤ ∑ p ∈ v.divisorsAntidiagonal,
          (fouvryTau 8 p.1 : ℝ)*(fouvryTau 1 p.2 : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hv⟩
        · intro p _ _; positivity
      _ = _ := by
        norm_cast
        rw [← ArithmeticFunction.mul_apply]
        congr 1
        simp only [fouvryTau, ← pow_add]

theorem output_fibre (N : ℕ) (L : Finset Long) (V : Finset ℕ)
    (hL : ∀ t ∈ L, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2) (r : ℕ) :
    (∑ p ∈ products L ×ˢ V, if output N p.1 p.2=r then alpha L p.1*beta N p.2 else 0) ≤
      (fouvryTau 9 (N+r) : ℝ)+(fouvryTau 9 (N-r) : ℝ) := by
  calc
    _ ≤ ∑ p ∈ products L ×ˢ V,
        ((if p.1*p.2=N+r then alpha L p.1*beta N p.2 else 0)+
        (if p.1*p.2=N-r then alpha L p.1*beta N p.2 else 0)) := by
      apply sum_le_sum
      intro p _
      have hw := mul_nonneg (alpha_nonneg L p.1) (beta_nonneg N p.2)
      by_cases hh : output N p.1 p.2=r
      · obtain hp | hm := fouvryG9_natAbs_product_values N p.1 p.2 r hh
        · simp only [ite_eq_left hh,ite_eq_left hp]; split_ifs <;> linarith
        · simp only [ite_eq_left hh,ite_eq_left hm]; split_ifs <;> linarith
      · simp only [ite_eq_right hh]; split_ifs <;> linarith
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add (product_fibre N L V hL (N+r)) (product_fibre N L V hL (N-r))

theorem output_fibre_uniform {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ L : Finset Long, ∀ V : Finset ℕ,
      (∀ t ∈ L, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2) →
      ∀ r : ℕ, r ≤ 4*N →
      (∑ p ∈ products L ×ˢ V, if output N p.1 p.2=r then alpha L p.1*beta N p.2 else 0) ≤
        2*C*(5*(N : ℝ))^κ := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_le_const_rpow (k := 9) (by norm_num) hκ
  refine ⟨C,hC,?_⟩
  intro N L V hL r hr
  have ht : ∀ v : ℕ, v ≤ 5*N → (fouvryTau 9 v : ℝ) ≤ C*(5*(N : ℝ))^κ := by
    intro v hv
    by_cases hv0 : v=0
    · subst v; simp only [fouvryTau,ArithmeticFunction.map_zero,Nat.cast_zero]; positivity
    · exact (hτ v (Nat.pos_of_ne_zero hv0)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast hv) hκ.le) hC.le)
  have hplus := ht (N+r) (by omega)
  have hminus := ht (N-r) (by omega)
  have hf := output_fibre N L V hL r
  linarith

theorem cell_output_support {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {k : Key} (hbig : 3 ≤ ρ^k.1)
    {p : ℕ × ℕ} (hp : p ∈ products (longCell N e ξ ρ k) ×ˢ shortCell ρ k) :
    output N p.1 p.2 ≤ 4*N := by
  obtain ⟨hm,ha⟩ := mem_product.mp hp
  obtain ⟨t,ht,he⟩ := mem_image.mp hm
  obtain ⟨_,_,_,_,_,hface,_⟩ := mem_filter.mp ht
  have hshort := (shortCell_mem hρ hρu k hbig p.2).mp ha
  have hbound : (p.2 : ℝ) ≤ (5/4 : ℝ)*ρ^k.1 := by
    have hh := hshort.2
    rw [pow_succ] at hh
    nlinarith [pow_pos (by linarith : 0 < ρ) k.1]
  have hmult := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg p.1)
  rw [he] at hface
  have hprod : (p.1 : ℝ)*p.2 ≤ 4*N := by nlinarith
  have hnat : p.1*p.2 ≤ 4*N := by exact_mod_cast hprod
  unfold output
  omega

theorem cell_remainder_majorant {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ e : Bool, ∀ ξ ρ : ℝ,
      1 < ρ → ρ ≤ 5/4 → ∀ k : Key, 3 ≤ ρ^k.1 →
      ∀ d : ℕ, 0 < d → d ≤ N →
      |bilinearDiscrepancy (products (longCell N e ξ ρ k)) (shortCell ρ k)
        (alpha (longCell N e ξ ρ k)) (beta N) N d| ≤ C*(N : ℝ)^(1+κ)/d.totient := by
  obtain ⟨C,hC,hfib⟩ := output_fibre_uniform hκ
  refine ⟨20*C*(5 : ℝ)^κ,by positivity,?_⟩
  intro N hN e ξ ρ hρ hρu k hbig d hd hdN
  let L := longCell N e ξ ρ k
  let V := shortCell ρ k
  have hh := fouvryG9RemainderMajorant_discrepancy (products L) V (alpha L) (beta N) N hN
    (2*C*(5*(N : ℝ))^κ) (by positivity)
    (fun p _ => mul_nonneg (alpha_nonneg L p.1) (beta_nonneg N p.2))
    (fun _ hp => cell_output_support hρ hρu hbig hp)
    (hfib N L V (fun t ht => longLabels_positive (mem_filter.mp ht).1)) d hd hdN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  convert hh using 1
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hn.le,Real.rpow_add hn,Real.rpow_one]
  ring

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08FourNormalizationTransport

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace Wu08FirstPrimeFour.Normalization

theorem exceptional_total (A : ℕ) {ξ ρ δ η : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hδ : 0 ≤ δ) (hδu : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool,
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∑ k ∈ occupied N e ξ ρ,
        ∑ t ∈ outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k),
          |exceptional N (longCell N e ξ ρ k) (shortCell ρ k) (P k)
            (level N ρ δ k) η (z k) t|) ≤ (N : ℝ)/log (N : ℝ)^A := by
  let μ := g9TransportMu δ η
  obtain ⟨C,hC,hrem⟩ := cell_remainder_majorant (g9TransportMu_pos hδu hη)
  let G : ℝ := (1/log ρ+1)^3
  let B : ℝ := 16*exp (8*(η⁻¹)^3)*C
  obtain ⟨Ne,he⟩ := eventually_atTop.mp (g9Transport_eventually_envelope (G*B) A
    (g9TransportMu_pos hδu hη))
  obtain ⟨Nw,hw⟩ := g9WF_exists_internal_level_gate hδ hδu hη 0
  obtain ⟨Nb,hb⟩ := eventually_atTop.mp (g9Scale_eventually_const_mul_rpow_le 6 0
    truncatedSixthLowerAlpha (by norm_num [truncatedSixthLowerAlpha]))
  refine ⟨max Ne (max Nw Nb),?_⟩
  intro N hN e P z
  obtain ⟨hn,hl,hpay⟩ := he N ((le_max_left _ _).trans hN)
  have hnw := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hnb := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hsix : (6 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by simpa using hb N hnb
  let H := C*(N : ℝ)^(1+μ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hlocal : ∀ k ∈ occupied N e ξ ρ,
      (∑ t ∈ outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k),
        |exceptional N (longCell N e ξ ρ k) (shortCell ρ k) (P k)
          (level N ρ δ k) η (z k) t|) ≤ B*(N : ℝ)^(1-μ)*log (N : ℝ)^2 := by
    intro k hk
    obtain ⟨_,_,_,hTlo,hThi⟩ := occupied_geometry hξ hρ hρu hk
    have hbig : 3 ≤ ρ^k.1 := by nlinarith
    have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
    obtain ⟨_,hq,_,hd,hqn⟩ := hw N _ hnw hT hThi
    let Q := level N ρ δ k
    let D := outerInternalLevel Q η
    have hq0 : 0 ≤ Q := zero_le_one.trans hq
    have hr : ∀ d ∈ Icc 1 ⌊Q⌋₊,
        |bilinearDiscrepancy (products (longCell N e ξ ρ k)) (shortCell ρ k)
          (alpha (longCell N e ξ ρ k)) (beta N) N d| ≤ H/d.totient := by
      intro d hdmem
      obtain ⟨hd1,hdq⟩ := mem_Icc.mp hdmem
      have hdn : d ≤ N := by exact_mod_cast ((Nat.le_floor_iff hq0).mp hdq).trans hqn
      exact hrem N (by exact_mod_cast hn) e ξ ρ hρ hρu k hbig d (by omega) hdn
    have hex := outerUpperFamily_exceptional_remainder_budget (P k) (z k) hd hη hηu
      ⌊Q⌋₊ (bilinearDiscrepancy (products (longCell N e ξ ρ k)) (shortCell ρ k)
        (alpha (longCell N e ξ ρ k)) (beta N) N) H hH hr
    have hcard := (outerTags_card_and_wellFactorable true (P k) (z k) hd hη hηu).1.le
    change (∑ t ∈ outerTags true (P k) D η (z k),
      |exceptional N (longCell N e ξ ρ k) (shortCell ρ k) (P k) Q η (z k) t|) ≤ _ at hex
    calc
      _ ≤ _ := hex
      _ ≤ exp (8*(η⁻¹)^3)*H*(4/D^(η^2))*(1+log (⌊Q⌋₊ : ℝ))^2 := by
        have hD : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) hd
        gcongr
        change D ≤ D
        exact le_rfl
      _ ≤ _ := g9Transport_one hn hl hT hThi hδ hδu hη hηu hC.le
  calc
    _ ≤ ∑ _k ∈ occupied N e ξ ρ, B*(N : ℝ)^(1-μ)*log (N : ℝ)^2 := sum_le_sum hlocal
    _ = ((occupied N e ξ ρ).card : ℝ)*(B*(N : ℝ)^(1-μ)*log (N : ℝ)^2) := by simp
    _ ≤ (G*log (N : ℝ)^3)*(B*(N : ℝ)^(1-μ)*log (N : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (occupied_card hρ hl) (by dsimp [B]; positivity)
    _ = (G*B)*(N : ℝ)^(1-μ)*log (N : ℝ)^5 := by ring
    _ ≤ _ := hpay

def cellMain (N : ℕ) (e : Bool) (ξ ρ δ η z : ℝ) (P : Finset ℕ) (k : Key) : ℝ :=
  ∑ m ∈ products (longCell N e ξ ρ k), ∑ a ∈ shortCell ρ k,
    alpha (longCell N e ξ ρ k) m*beta N a*
      outerDensity true P (outerInternalLevel (level N ρ δ k) η) η z
        (progressionDensity (m*a))

theorem cellAmount_total (A : ℕ) {ξ ρ δ η : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hδ : 0 ≤ δ) (hδu : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool,
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∑ k ∈ occupied N e ξ ρ, cellAmount N e ξ ρ δ η (z k) (A+5) (P k) k) ≤
        (∑ k ∈ occupied N e ξ ρ, cellMain N e ξ ρ δ η (z k) (P k) k)+
        (∑ k ∈ occupied N e ξ ρ, lowRectangle N (longCell N e ξ ρ k) (shortCell ρ k) (z k))+
        (N : ℝ)/log (N : ℝ)^A := by
  obtain ⟨Nt,ht⟩ := tag_error_total (A+1) hξ hξ1 hρ hρu hδ hδu hη hηu
  obtain ⟨Ne,he⟩ := exceptional_total (A+1) hξ hρ hρu hδ hδu hη hηu
  refine ⟨max Nt (max Ne (exp 2)),?_⟩
  intro N hN e P z
  have htag := ht N ((le_max_left _ _).trans hN) e P z
  have hex := he N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) e P z
  have hnl : exp 2 ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hl : 2 ≤ log (N : ℝ) := by simpa only [log_exp] using log_le_log (exp_pos 2) hnl
  have herr : (N : ℝ)/log (N : ℝ)^(A+1)+(N : ℝ)/log (N : ℝ)^(A+1) ≤
      (N : ℝ)/log (N : ℝ)^A := by
    have hp : 0 < log (N : ℝ) := by linarith
    apply (le_div_iff₀ (pow_pos hp A)).mpr
    rw [pow_succ]
    field_simp
    nlinarith
  have hpoint : ∀ k ∈ occupied N e ξ ρ,
      cellAmount N e ξ ρ δ η (z k) (A+5) (P k) k ≤
        cellMain N e ξ ρ δ η (z k) (P k) k +
        lowRectangle N (longCell N e ξ ρ k) (shortCell ρ k) (z k) +
        ((outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k)).card : ℝ)*
          ((4*ρ^k.2*((2/3 : ℝ)*ρ^k.1))/log (4*ρ^k.2*((2/3 : ℝ)*ρ^k.1))^((A+1)+4)) +
        ∑ t ∈ outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k),
          |exceptional N (longCell N e ξ ρ k) (shortCell ρ k) (P k)
            (level N ρ δ k) η (z k) t| := by
    intro k _
    unfold cellAmount cellMain
    dsimp only
    rw [g9IntegerFibreCenter_outerDensity]
    have hneg : -(∑ t ∈ outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k),
        exceptional N (longCell N e ξ ρ k) (shortCell ρ k) (P k) (level N ρ δ k) η (z k) t) ≤
      ∑ t ∈ outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k),
        |exceptional N (longCell N e ξ ρ k) (shortCell ρ k) (P k) (level N ρ δ k) η (z k) t| := by
      rw [← sum_neg_distrib]
      exact sum_le_sum (fun _ _ => neg_le_abs _)
    linarith only [hneg]
  have hs := sum_le_sum hpoint
  simp only [sum_add_distrib] at hs
  linarith only [hs,htag,hex,herr]

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08FourNormalizationLow

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace Wu08FirstPrimeFour.Normalization

theorem low_from_fibres (N : ℕ) (L : Finset Long) (V : Finset ℕ) (z J : ℝ)
    (hz : 0 ≤ z) (hzN : z ≤ 4*N)
    (hf : ∀ r : ℕ, r ≤ 4*N →
      (∑ p ∈ products L ×ˢ V, if output N p.1 p.2=r then alpha L p.1*beta N p.2 else 0) ≤ J) :
    lowRectangle N L V z ≤ J*((⌊z⌋₊ : ℝ)+1) := by
  let W := fun p : ℕ × ℕ => alpha L p.1*beta N p.2
  have hw (p : ℕ × ℕ) : 0 ≤ W p := mul_nonneg (alpha_nonneg _ _) (beta_nonneg _ _)
  have hpoint : ∀ p : ℕ × ℕ,
      W p*(if (output N p.1 p.2 : ℝ)<z then 1 else 0) ≤
        ∑ r ∈ range (⌊z⌋₊+1), if output N p.1 p.2=r then W p else 0 := by
    intro p
    by_cases hp : (output N p.1 p.2 : ℝ)<z
    · have hm : output N p.1 p.2 ∈ range (⌊z⌋₊+1) :=
        mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hz).mpr hp.le))
      simp only [ite_eq_left hp,mul_one]
      rw [sum_eq_single (output N p.1 p.2)]
      · simp
      · intro b _ hb; exact ite_eq_right (Ne.symm hb)
      · exact fun h => (h hm).elim
    · simp only [ite_eq_right hp,mul_zero]
      apply sum_nonneg
      intro r _; split_ifs <;> simp only [hw,le_refl]
  calc
    _ = ∑ p ∈ products L ×ˢ V, W p*(if (output N p.1 p.2 : ℝ)<z then 1 else 0) := by
      rw [sum_product]; rfl
    _ ≤ ∑ p ∈ products L ×ˢ V, ∑ r ∈ range (⌊z⌋₊+1),
        if output N p.1 p.2=r then W p else 0 := sum_le_sum (fun p _ => hpoint p)
    _ = ∑ r ∈ range (⌊z⌋₊+1), ∑ p ∈ products L ×ˢ V,
        if output N p.1 p.2=r then W p else 0 := sum_comm
    _ ≤ ∑ _r ∈ range (⌊z⌋₊+1), J := by
      apply sum_le_sum
      intro r hr
      have hrz := (Nat.le_floor_iff hz).mp (Nat.le_of_lt_succ (mem_range.mp hr))
      exact hf r (by exact_mod_cast hrz.trans hzN)
    _ = _ := by simp; ring

theorem low_total (A : ℕ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool, ∀ ξ : ℝ, ∀ z : Key → ℝ,
      (∀ k ∈ occupied N e ξ ρ, 0 ≤ z k ∧ z k ≤ (N : ℝ)^(1/2 : ℝ)) →
      (∑ k ∈ occupied N e ξ ρ, lowRectangle N (longCell N e ξ ρ k) (shortCell ρ k) (z k)) ≤
        (N : ℝ)/log (N : ℝ)^A := by
  obtain ⟨C,hC,hfib⟩ := output_fibre_uniform (κ := (1/4 : ℝ)) (by norm_num)
  let G : ℝ := (1/log ρ+1)^3
  let B : ℝ := 4*C*(5 : ℝ)^(1/4 : ℝ)
  obtain ⟨Ne,he⟩ := eventually_atTop.mp
    (g9Transport_eventually_envelope (G*B) A (μ := (1/4 : ℝ)) (by norm_num))
  refine ⟨Ne,?_⟩
  intro N hN e ξ z hz
  obtain ⟨hn,hl,hpay⟩ := he N hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hnHalf : (N : ℝ)^(1/2 : ℝ) ≤ N := by
    simpa using (rpow_le_rpow_of_exponent_le hn (show (1/2 : ℝ) ≤ 1 by norm_num))
  have hnHalf1 : 1 ≤ (N : ℝ)^(1/2 : ℝ) := one_le_rpow hn (by norm_num)
  have hlocal : ∀ k ∈ occupied N e ξ ρ,
      lowRectangle N (longCell N e ξ ρ k) (shortCell ρ k) (z k) ≤
        B*(N : ℝ)^(1-(1/4 : ℝ))*log (N : ℝ)^2 := by
    intro k hk
    let J : ℝ := 2*C*(5*(N : ℝ))^(1/4 : ℝ)
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hlow := low_from_fibres N (longCell N e ξ ρ k) (shortCell ρ k) (z k) J
      (hz k hk).1 (by have hh := (hz k hk).2.trans hnHalf; linarith)
      (hfib N _ _ (fun t ht => longLabels_positive (mem_filter.mp ht).1))
    have hround : (⌊z k⌋₊ : ℝ)+1 ≤ 2*(N : ℝ)^(1/2 : ℝ) := by
      have hh := (Nat.floor_le (hz k hk).1).trans (hz k hk).2
      linarith
    have heq : J*(2*(N : ℝ)^(1/2 : ℝ)) = B*(N : ℝ)^(1-(1/4 : ℝ)) := by
      dsimp [J,B]
      rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hn0.le]
      have he : (N : ℝ)^(1/4 : ℝ)*(N : ℝ)^(1/2 : ℝ) = (N : ℝ)^(1-(1/4 : ℝ)) := by
        rw [← rpow_add hn0]; norm_num
      calc
        _ = (4*C*(5 : ℝ)^(1/4 : ℝ))*((N : ℝ)^(1/4 : ℝ)*(N : ℝ)^(1/2 : ℝ)) := by ring
        _ = _ := by rw [he]
    calc
      _ ≤ J*((⌊z k⌋₊ : ℝ)+1) := hlow
      _ ≤ J*(2*(N : ℝ)^(1/2 : ℝ)) := mul_le_mul_of_nonneg_left hround hJ
      _ = B*(N : ℝ)^(1-(1/4 : ℝ)) := heq
      _ ≤ _ := le_mul_of_one_le_right (by dsimp [B]; positivity)
        (by nlinarith only [hl,sq_nonneg (log (N : ℝ)-1)])
  calc
    _ ≤ ∑ _k ∈ occupied N e ξ ρ, B*(N : ℝ)^(1-(1/4 : ℝ))*log (N : ℝ)^2 := sum_le_sum hlocal
    _ = ((occupied N e ξ ρ).card : ℝ)*(B*(N : ℝ)^(1-(1/4 : ℝ))*log (N : ℝ)^2) := by simp
    _ ≤ (G*log (N : ℝ)^3)*(B*(N : ℝ)^(1-(1/4 : ℝ))*log (N : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (occupied_card hρ hl) (by dsimp [B]; positivity)
    _ = (G*B)*(N : ℝ)^(1-(1/4 : ℝ))*log (N : ℝ)^5 := by ring
    _ ≤ _ := hpay

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08FourNormalizationOriginal

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.Normalization

def properPrimes (N : ℕ) : Finset ℕ := fouvryG9SievePrimes N (sqrt N)

def properMain (N : ℕ) (e : Bool) (ξ ρ δ η : ℝ) : ℝ :=
  ∑ k ∈ occupied N e ξ ρ, cellMain N e ξ ρ δ η (sqrt N) (properPrimes N) k

def properPairCore (N : ℕ) (ξ ρ δ η : ℝ) : ℝ :=
  ((large N false).card : ℝ)+(large N true).card+
  (smallPrefix N false ξ).card+(smallPrefix N true ξ).card+
  properMain N false ξ ρ δ η+properMain N true ξ ρ δ η

theorem originalPairAmount_paid (A : ℕ) {ξ ρ δ η : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hδ : 0 ≤ δ) (hδu : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      originalPairAmount N ξ ρ δ η (A+6) (fun _ _ => properPrimes N) (fun _ _ => sqrt N) ≤
        properPairCore N ξ ρ δ η+(N : ℝ)/log (N : ℝ)^A := by
  obtain ⟨Nc,hc⟩ := cellAmount_total (A+1) hξ hξ1 hρ hρu hδ hδu hη hηu
  obtain ⟨Nl,hlow⟩ := low_total (A+1) hρ
  refine ⟨max Nc (max Nl (exp 4)),?_⟩
  intro N hN
  have hNc := (le_max_left _ _).trans hN
  have hNl := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNe := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hl : 4 ≤ log (N : ℝ) := by simpa only [log_exp] using log_le_log (exp_pos 4) hNe
  have hfamily : ∀ e : Bool,
      (∑ k ∈ occupied N e ξ ρ, cellAmount N e ξ ρ δ η (sqrt N) (A+6) (properPrimes N) k) ≤
        properMain N e ξ ρ δ η+2*((N : ℝ)/log (N : ℝ)^(A+1)) := by
    intro e
    have hc' := hc N hNc e (fun _ => properPrimes N) (fun _ => sqrt N)
    have hl' := hlow N hNl e ξ (fun _ => sqrt N)
      (fun _ _ => ⟨sqrt_nonneg _,by rw [sqrt_eq_rpow]⟩)
    change _ ≤ properMain N e ξ ρ δ η+_+_ at hc'
    linarith only [hc',hl']
  have hpay : 4*((N : ℝ)/log (N : ℝ)^(A+1)) ≤ (N : ℝ)/log (N : ℝ)^A := by
    have hp : 0 < log (N : ℝ) := by linarith
    apply (le_div_iff₀ (pow_pos hp A)).mpr
    rw [pow_succ]
    field_simp
    nlinarith
  have h10 := hfamily false
  have h11 := hfamily true
  unfold originalPairAmount properPairCore
  linarith only [h10,h11,hpay]

theorem original_pair_paid_upper (A : ℕ) {ξ ρ ε δ η κ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hε : 0 < ε) (hεa : ε < truncatedSixthLowerAlpha) (hεδ : ε < δ)
    (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) (hκ : 0 < κ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
      (TruncatedFourPhysical.Q10 N : ℝ)+(TruncatedFourPhysical.Q11 N : ℝ) ≤
        properPairCore N ξ ρ δ η+(N : ℝ)/log (N : ℝ)^A+
          κ*wuSingularSeries N*N/log N^2 := by
  obtain ⟨Nu,hu⟩ := original_pair_global_level_upper (A+6) hξ hξ1 hε hεa hεδ hδ hη hηu hκ
  obtain ⟨Np,hp⟩ := originalPairAmount_paid A hξ hξ1 hρ hρu
    (hε.le.trans hεδ.le) hδ hη hηu
  refine ⟨max Nu Np,?_⟩
  intro N hN he
  have hraw := hu N ((le_max_left _ _).trans hN) he ρ hρ hρu
    (fun _ _ => properPrimes N) (fun _ _ => sqrt N)
    (fun _ _ _ p hp => (fouvryG9SievePrimes_mem N p (sqrt N) |>.mp hp).1)
    (fun _ _ _ p hp => (fouvryG9SievePrimes_mem N p (sqrt N) |>.mp hp).2.1)
    (fun _ _ _ p hp => (fouvryG9SievePrimes_mem N p (sqrt N) |>.mp hp).2.2)
  exact hraw.trans (add_le_add (hp N ((le_max_right _ _).trans hN)) le_rfl)

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08PrefixSelberg

noncomputable section

open Finset Real Filter

open scoped Classical

open U8Literal.SmallProduct U8Literal.SmallProduct.TwoDimensional

namespace Wu08FirstPrimeFour.Prefix

def siftedProducts (N : ℕ) (ξ Z : ℝ) : Finset ℕ :=
  (interval N ξ (1,1)).filter fun m =>
    (twoLinear N (1,1) m).Coprime ((sievePrimes Z).prod id)

theorem unit_rootCount (N : ℕ) {m : ℕ} (hm : Squarefree m) :
    residueRootCount m N 1 = nuN N m := by
  rw [residueRootCount_squarefree hm, nuN]
  apply prod_congr rfl
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpP⟩
  have ha : ¬p ∣ 1 := hpP.not_dvd_one
  rw [residueRootCount_prime]
  by_cases hN : p ∣ N
  · rw [ite_eq_left hN, localRoots_card_one_of_dvd_N ha hN]
  · rw [ite_eq_right hN, localRoots_card_two ha hN]

theorem unit_quadratic_optimal (N : ℕ) (hN : Even N) (ξ Z R : ℝ)
    (hR : 1 ≤ R) :
    quadratic N ξ (1,1) (carrier Z R) (optimalWeight N hN Z R) =
      ((interval N ξ (1,1)).card : ℝ) / denominator N Z R +
        quadraticRemainder N ξ (1,1) (carrier Z R) (optimalWeight N hN Z R) := by
  rw [quadratic_eq_main_add_remainder]
  have hm : (∑ d ∈ carrier Z R, ∑ f ∈ carrier Z R,
      optimalWeight N hN Z R d * optimalWeight N hN Z R f *
        (residueRootCount (Nat.lcm d f) N (1*1) : ℝ) /
          Nat.lcm d f) = mainMatrix N Z R (optimalWeight N hN Z R) := by
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro f hf
    rw [show (1*1) = 1 by norm_num,
      unit_rootCount N (sieve_lcm_squarefree (carrier_dvd hd) (carrier_dvd hf)),
      nuN_cast_eq_rootCount]
  rw [hm, mainMatrix_optimal N hN Z hR]
  ring

theorem unit_interval_card (N : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ((interval N ξ (1,1)).card : ℝ) ≤ ξ*N := by
  have hs : interval N ξ (1,1) ⊆ Icc 1 ⌊ξ*N⌋₊ := by
    intro m hm
    obtain ⟨_,hlo,_,hhi⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨hlo,Nat.le_floor (by simpa using hhi)⟩
  have hc : (interval N ξ (1,1)).card ≤ ⌊ξ*N⌋₊ := by
    simpa using card_le_card hs
  exact (show ((interval N ξ (1,1)).card : ℝ) ≤ ⌊ξ*N⌋₊ by exact_mod_cast hc).trans
    (Nat.floor_le (mul_nonneg hξ (Nat.cast_nonneg N)))

theorem siftedProducts_upper (N : ℕ) (hN : Even N) {ξ Z R : ℝ}
    (hξ : 0 ≤ ξ) (hR : 1 ≤ R) :
    ((siftedProducts N ξ Z).card : ℝ) ≤
      ξ*N / denominator N Z R + 2*(R+1)^2*R^4 := by
  have hden : 0 < denominator N Z R := by
    rw [← denominator_eq N hN]
    exact TruncatedSelberg.G_pos _ hR
  have hs : ((siftedProducts N ξ Z).card : ℝ) ≤
      quadratic N ξ (1,1) (carrier Z R) (optimalWeight N hN Z R) := by
    rw [← square_eq_quadratic]
    calc
      _ = ∑ _m ∈ siftedProducts N ξ Z, (1 : ℝ) := by simp
      _ = ∑ m ∈ siftedProducts N ξ Z,
          (divisorSum (carrier Z R) (optimalWeight N hN Z R) (twoLinear N (1,1) m))^2 := by
        apply sum_congr rfl
        intro m hm
        rw [divisorSum_eq_one (carrier_one hR) (fun _ hd => carrier_dvd hd)
          (optimalWeight_one N hN Z hR) (mem_filter.mp hm).2,one_pow]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  rw [unit_quadratic_optimal N hN ξ Z R hR] at hs
  exact hs.trans (add_le_add (div_le_div_of_nonneg_right (unit_interval_card N hξ) hden.le)
    ((le_abs_self _).trans (optimal_remainder_bound N hN ξ Z R (1,1) hR)))

end Wu08FirstPrimeFour.Prefix

end

end

section

-- Source: Wu08PrefixActual

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

open U8Literal.SmallProduct U8Literal.SmallProduct.TwoDimensional

namespace Wu08FirstPrimeFour.Prefix

def product (x : Physical) : ℕ := fourModulusProduct x.1*x.2

def primes (x : Physical) : Fin 4 → ℕ := ![x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2]

def multiplicity : ℝ := (1/truncatedSixthLowerAlpha)^4

theorem product_data {N : ℕ} {e : Bool} {x : Physical}
    (hx : x ∈ LastPrimeFour.original N e) :
    0 < product x ∧ product x < N ∧ (N-product x).Prime ∧
      LiLiuPrereqBuchstab.Rough (LastPrimeFour.z N) (product x) := by
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  obtain ⟨ha,_,hza,hb,_,hc,_,hab,hbc,_,hn,hr,hd,_,hcd,_,_,hs,hout⟩ :=
    LastPrimeFour.original_data hx
  have hid : product ⟨(a,b,c,d),n⟩ = LastPrimeFour.cofactor (a,b,c,n)*d := by
    simp only [product,fourModulusProduct,LastPrimeFour.cofactor]
    ring
  have hp : 0 < product ⟨(a,b,c,d),n⟩ := by
    dsimp [product,fourModulusProduct]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos)
      (by omega)
  refine ⟨hp,hid ▸ hs,hid ▸ hout,?_⟩
  intro p hpp hpm
  have hzb : LastPrimeFour.z N ≤ (b : ℝ) := hza.trans (by exact_mod_cast hab.le)
  have hzc : LastPrimeFour.z N ≤ (c : ℝ) := hzb.trans (by exact_mod_cast hbc.le)
  have hzd : LastPrimeFour.z N ≤ (d : ℝ) := hzc.trans (by exact_mod_cast hcd.le)
  change p ∣ a*b*c*d*n at hpm
  rcases hpp.dvd_mul.mp hpm with hpm | hpn
  · rcases hpp.dvd_mul.mp hpm with hpm | hpd
    · rcases hpp.dvd_mul.mp hpm with hpm | hpc
      · rcases hpp.dvd_mul.mp hpm with hpa | hpb
        · exact (ha.eq_one_or_self_of_dvd p hpa |>.resolve_left hpp.ne_one).symm ▸ hza
        · exact (hb.eq_one_or_self_of_dvd p hpb |>.resolve_left hpp.ne_one).symm ▸ hzb
      · exact (hc.eq_one_or_self_of_dvd p hpc |>.resolve_left hpp.ne_one).symm ▸ hzc
    · exact (hd.eq_one_or_self_of_dvd p hpd |>.resolve_left hpp.ne_one).symm ▸ hzd
  · exact hzb.trans (hr p hpp hpn)

theorem product_prime_divisors {N : ℕ} {e : Bool} {x : Physical}
    (hx : x ∈ LastPrimeFour.original N e) : ∀ j : Fin 4,
    (primes x j).Prime ∧ primes x j ∣ product x ∧
      (N : ℝ)^truncatedSixthLowerAlpha ≤ primes x j := by
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  obtain ⟨ha,_,hza,hb,_,hc,_,hab,hbc,_,_,_,hd,_,hcd,_⟩ :=
    LastPrimeFour.original_data hx
  have hzb : (N : ℝ)^truncatedSixthLowerAlpha ≤ (b : ℝ) :=
    hza.trans (by exact_mod_cast hab.le)
  have hzc : (N : ℝ)^truncatedSixthLowerAlpha ≤ (c : ℝ) :=
    hzb.trans (by exact_mod_cast hbc.le)
  have hzd : (N : ℝ)^truncatedSixthLowerAlpha ≤ (d : ℝ) :=
    hzc.trans (by exact_mod_cast hcd.le)
  have hda : a ∣ a*b*c*d*n := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) d) n
  have hdb : b ∣ a*b*c*d*n := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) d) n
  have hdc : c ∣ a*b*c*d*n := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left c (a*b)) d) n
  have hdd : d ∣ a*b*c*d*n := dvd_mul_of_dvd_left (dvd_mul_left d (a*b*c)) n
  simp only [primes,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.forall_fin_zero,and_true,product,fourModulusProduct]
  exact ⟨⟨ha,hda,hza⟩,⟨hb,hdb,hzb⟩,⟨hc,hdc,hzc⟩,hd,hdd,hzd⟩

theorem primes_fibre_injective {N : ℕ} {e : Bool} (S : Finset Physical)
    (hS : S ⊆ LastPrimeFour.original N e) (m : ℕ) :
    Set.InjOn primes (S.filter fun x => product x=m) := by
  rintro ⟨⟨a,b,c,d⟩,n⟩ hx ⟨⟨a',b',c',d'⟩,n'⟩ hy h
  obtain ⟨hx,hmx⟩ := mem_filter.mp hx
  obtain ⟨_,hmy⟩ := mem_filter.mp hy
  have ha : a=a' := congrFun h 0
  have hb : b=b' := congrFun h 1
  have hc : c=c' := congrFun h 2
  have hd : d=d' := congrFun h 3
  subst a'; subst b'; subst c'; subst d'
  have hp : 0 < fourModulusProduct (a,b,c,d) :=
    Nat.pos_of_mul_pos_right (product_data (hS hx)).1
  have hn : n=n' := Nat.eq_of_mul_eq_mul_left hp (hmx.trans hmy.symm)
  subst n'
  rfl

theorem product_fibre_bound {N : ℕ} {e : Bool} (hN : 1 < N) (S : Finset Physical)
    (hS : S ⊆ LastPrimeFour.original N e) (m : ℕ) :
    ((S.filter fun x => product x=m).card : ℝ) ≤ multiplicity := by
  by_cases hh : (S.filter fun x => product x=m).Nonempty
  · obtain ⟨x,hx⟩ := hh
    obtain ⟨hx,hmx⟩ := mem_filter.mp hx
    have hd := product_data (hS hx)
    apply omega3_prime_labels_card_le _ primes (primes_fibre_injective S hS m) hN
      (hmx ▸ hd.1) (hmx ▸ hd.2.1.le)
      (by norm_num [truncatedSixthLowerAlpha])
    intro y hy j
    obtain ⟨hy,hmy⟩ := mem_filter.mp hy
    simpa only [← hmy] using product_prime_divisors (hS hy) j
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    unfold multiplicity
    positivity

theorem smallPrefix_product_maps {N : ℕ} {e : Bool} {ξ Z : ℝ}
    (hZ : Z ≤ LastPrimeFour.z N) (hZo : Z ≤ (1-ξ)*N) :
    Set.MapsTo product (smallPrefix N e ξ) (siftedProducts N ξ Z) := by
  intro x hx
  obtain ⟨hx,hcut⟩ := mem_filter.mp hx
  obtain ⟨hx,_⟩ := mem_filter.mp hx
  have hd := product_data hx
  have hcut' : (product x : ℝ) ≤ ξ*N := by
    simpa only [product,firstProduct,not_lt] using hcut
  have hi : product x ∈ interval N ξ (1,1) := by
    apply mem_filter.mpr
    simpa only [Prod.fst,Prod.snd,one_mul] using
      And.intro (mem_range.mpr (by omega : product x < N+1))
        (And.intro (Nat.succ_le_of_lt hd.1) (And.intro hd.2.1 hcut'))
  apply mem_filter.mpr
  refine ⟨hi,?_⟩
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hp,hpZ⟩ := mem_sievePrimes.mp hp
  have hpm : ¬p ∣ product x := fun h =>
    (not_lt_of_ge (hd.2.2.2 p hp h)) (hpZ.trans_le hZ)
  have hpo : p < N-product x := by
    have hout : (1-ξ)*N ≤ (N-product x : ℕ) := by
      rw [Nat.cast_sub hd.2.1.le]
      nlinarith only [hcut']
    exact_mod_cast hpZ.trans_le (hZo.trans hout)
  have hc1 := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have hc2 := Nat.coprime_of_lt_prime hp.ne_zero hpo hd.2.2.1
  simpa only [twoLinear,Prod.fst,Prod.snd,one_mul,id_eq] using hc1.mul_left hc2

theorem smallPrefix_selberg_upper {N : ℕ} {e : Bool} (hN : 1 < N) (he : Even N)
    {ξ Z R : ℝ} (hξ : 0 ≤ ξ) (hR : 1 ≤ R)
    (hZ : Z ≤ LastPrimeFour.z N) (hZo : Z ≤ (1-ξ)*N) :
    ((smallPrefix N e ξ).card : ℝ) ≤ multiplicity *
      (ξ*N / denominator N Z R + 2*(R+1)^2*R^4) := by
  have hS : smallPrefix N e ξ ⊆ LastPrimeFour.original N e :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hmaps := smallPrefix_product_maps (e := e) hZ hZo
  have hf := card_eq_sum_card_fiberwise hmaps
  have hmult : 0 ≤ multiplicity := by unfold multiplicity; positivity
  calc
    _ = ∑ m ∈ siftedProducts N ξ Z,
        (((smallPrefix N e ξ).filter fun x => product x=m).card : ℝ) := by
      rw [hf,Nat.cast_sum]
    _ ≤ ∑ _m ∈ siftedProducts N ξ Z, multiplicity :=
      sum_le_sum fun m _ => product_fibre_bound hN _ hS m
    _ = multiplicity * (siftedProducts N ξ Z).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (siftedProducts_upper N he hξ hR) hmult

end Wu08FirstPrimeFour.Prefix

end

end

section

-- Source: Wu08PrefixPayment

noncomputable section

open Finset Real Filter

open scoped Classical Topology

open Wu2008DoubleSieve

open U8Literal.SmallProduct U8Literal.SmallProduct.TwoDimensional

open MathlibNt.SieveTheory

namespace Wu08FirstPrimeFour.Prefix

def exponent : ℝ := truncatedSixthLowerAlpha/2

def prefixConstant : ℝ := multiplicity*64/exponent^2

theorem multiplicity_pos : 0 < multiplicity := by
  norm_num [multiplicity,truncatedSixthLowerAlpha]

theorem exponent_pos : 0 < exponent := by norm_num [exponent,truncatedSixthLowerAlpha]

theorem prefixConstant_pos : 0 < prefixConstant := by
  unfold prefixConstant
  exact div_pos (mul_pos multiplicity_pos (by norm_num)) (pow_pos exponent_pos 2)

theorem smallPrefix_proportional {ξ κ : ℝ} (hξ : 0 ≤ ξ) (hξu : ξ ≤ 1/2)
    (hκ : 0 < κ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ e : Bool,
      ((smallPrefix N e ξ).card : ℝ) ≤
        (prefixConstant*ξ+κ) * (wuSingularSeries N*N/log N^2) := by
  have hb := exponent_pos
  have hsmall : exponent < 1/15 := by norm_num [exponent,truncatedSixthLowerAlpha]
  have hden := eventually_denominator_two_log hb
  have hE := (polynomial_remainder_littleO hb hsmall).def
    (show 0 < (κ/multiplicity)*SingularSeries.liuUniversalProduct by
      exact mul_pos (div_pos hκ multiplicity_pos) SingularSeries.liuUniversalProduct_pos)
  have hall : ∀ᶠ N : ℕ in atTop, Even N → ∀ e : Bool,
      ((smallPrefix N e ξ).card : ℝ) ≤
        (prefixConstant*ξ+κ) * (wuSingularSeries N*N/log N^2) := by
    filter_upwards [hden,hE,eventually_ge_atTop (4 : ℕ)] with N hDN hEN hN
    intro he e
    have hN1 : 1 < N := by omega
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN1)
    have hS : 0 < SingularSeries.liuSingularSeries N := SingularSeries.liuSingularSeries_pos N
    have hZ : (N : ℝ)^exponent < LastPrimeFour.z N := by
      apply rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN1)
      norm_num [exponent,truncatedSixthLowerAlpha]
    have hzout : LastPrimeFour.z N ≤ (1-ξ)*N := by
      apply le_trans (b := (N : ℝ)^(1/3 : ℝ))
      · apply rpow_le_rpow_of_exponent_le hN1r
        norm_num [LastPrimeFour.z,truncatedSixthLowerAlpha]
      · exact cubeRoot_le_output_floor hN hξu
    have hR := one_le_rpow hN1r hb.le
    have hD := hDN he _ hZ
    have hbase : 0 < (exponent^2/64)*(log N)^2/SingularSeries.liuSingularSeries N := by
      exact div_pos (mul_pos (div_pos (pow_pos hb 2) (by norm_num)) (pow_pos hlog 2)) hS
    have hmain : multiplicity*(ξ*N/denominator N (LastPrimeFour.z N) ((N : ℝ)^exponent)) ≤
        (prefixConstant*ξ)*(SingularSeries.liuSingularSeries N*N/log N^2) := by
      calc
        _ = (multiplicity*ξ*N)*(1/denominator N (LastPrimeFour.z N) ((N : ℝ)^exponent)) := by ring
        _ ≤ (multiplicity*ξ*N)*(1/((exponent^2/64)*(log N)^2/SingularSeries.liuSingularSeries N)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hbase hD)
            (mul_nonneg (mul_nonneg multiplicity_pos.le hξ) hNp.le)
        _ = _ := by unfold prefixConstant; field_simp
    have hdom : 2*((N : ℝ)^exponent+1)^2*((N : ℝ)^exponent)^4 ≤
        8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^exponent+1)^2*((N : ℝ)^exponent)^4 := by
      have hp : 1 ≤ (N : ℝ)^(3/5 : ℝ) := one_le_rpow hN1r (by norm_num)
      gcongr
      linarith
    have hrem : multiplicity*(2*((N : ℝ)^exponent+1)^2*((N : ℝ)^exponent)^4) ≤
        κ*(SingularSeries.liuSingularSeries N*N/log N^2) := by
      have hn0 : 0 ≤ (N : ℝ)/(log N)^2 := by positivity
      have hr0 : 0 ≤ 8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^exponent+1)^2*((N : ℝ)^exponent)^4 := by positivity
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr0,abs_of_nonneg hn0] at hEN
      calc
        _ ≤ multiplicity*(8*(N : ℝ)^(3/5 : ℝ)*((N : ℝ)^exponent+1)^2*((N : ℝ)^exponent)^4) :=
          mul_le_mul_of_nonneg_left hdom multiplicity_pos.le
        _ ≤ multiplicity*(((κ/multiplicity)*SingularSeries.liuUniversalProduct)*(N/log N^2)) :=
          mul_le_mul_of_nonneg_left hEN multiplicity_pos.le
        _ ≤ multiplicity*(((κ/multiplicity)*SingularSeries.liuSingularSeries N)*(N/log N^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (SingularSeries.liuUniversalProduct_le_liuSingularSeries N)
              (div_nonneg hκ.le multiplicity_pos.le)) hn0) multiplicity_pos.le
        _ = _ := by field_simp [multiplicity_pos.ne']
    have hh := smallPrefix_selberg_upper (e := e) hN1 he hξ hR le_rfl hzout
    rw [mul_add] at hh
    have hs : wuSingularSeries N*N/log N^2 =
        SingularSeries.liuSingularSeries N*N/log N^2 :=
      U8CanonicalMother.scale_eq_liu (by omega)
    rw [hs]
    calc
      _ ≤ _ := hh
      _ ≤ (prefixConstant*ξ)*(SingularSeries.liuSingularSeries N*N/log N^2)+
          κ*(SingularSeries.liuSingularSeries N*N/log N^2) := add_le_add hmain hrem
      _ = _ := by ring
  obtain ⟨T,hT⟩ := eventually_atTop.mp hall
  exact ⟨max T 4,le_max_right _ _,fun N hN => hT N ((le_max_left _ _).trans hN)⟩

theorem smallPrefix_pair_payment {σ ξmax : ℝ} (hσ : 0 < σ) (hmax : 0 < ξmax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ min ξmax (1/2) ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N : ℕ, T ≤ N → Even N →
        ((smallPrefix N false ξ).card : ℝ)+(smallPrefix N true ξ).card ≤
          σ*(wuSingularSeries N*N/log N^2) := by
  let ξ := min (min ξmax (1/2)) (σ/(4*prefixConstant))
  have hξ : 0 < ξ := lt_min (lt_min hmax (by norm_num))
    (div_pos hσ (mul_pos (by norm_num) prefixConstant_pos))
  have hξu : ξ ≤ min ξmax (1/2) := min_le_left _ _
  have hp : prefixConstant*ξ ≤ σ/4 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) prefixConstant_pos)).mp
      (min_le_right (min ξmax (1/2)) (σ/(4*prefixConstant)))
    change ξ*(4*prefixConstant) ≤ σ at hh
    linarith
  obtain ⟨T,hT,hu⟩ := smallPrefix_proportional hξ.le (hξu.trans (min_le_right _ _))
    (show 0 < σ/4 by positivity)
  refine ⟨ξ,hξ,hξu,T,hT,?_⟩
  intro N hN he
  have hscale : 0 ≤ wuSingularSeries N*N/log N^2 := by
    exact div_nonneg (mul_nonneg (wuSingularSeries_pos N (by omega)).le (Nat.cast_nonneg N)) (sq_nonneg _)
  have h0 := hu N hN he false
  have h1 := hu N hN he true
  have hpay := mul_le_mul_of_nonneg_right hp hscale
  nlinarith only [h0,h1,hpay]

end Wu08FirstPrimeFour.Prefix

end

end

section

-- Source: Wu08FourMainSupport

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.Normalization

theorem longCell_prime_support {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hρ : 1 < ρ) {k : Key} {t : Long} (ht : t ∈ longCell N e ξ ρ k) :
    0 < longProduct t ∧ longProduct t < N ∧
      (∀ p ∈ (longProduct t).primeFactors,
        (N : ℝ)^truncatedSixthLowerAlpha ≤ (p : ℝ)) ∧
      (longProduct t).primeFactors.card ≤ 20 := by
  obtain ⟨htL,_,_,hzb,_,hface,_⟩ := mem_filter.mp ht
  obtain ⟨_,hb,_,hc,_,hd,_,hbc,hcd,_,_,_,hn,hr⟩ := mem_filter.mp htL
  have hbp := hb.pos
  have hcp := hc.pos
  have hdp := hd.pos
  have hm : 0 < longProduct t := by unfold longProduct; positivity
  have hmN : longProduct t < N := by
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hρ.le (n := k.1))
      (Nat.cast_nonneg (longProduct t))
    exact_mod_cast (show (longProduct t : ℝ) < N by linarith)
  have hf : ∀ p ∈ (longProduct t).primeFactors,
      (N : ℝ)^truncatedSixthLowerAlpha ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    change p ∣ t.1*t.2.1*t.2.2.1*t.2.2.2 at hpd
    have hbz : (N : ℝ)^truncatedSixthLowerAlpha ≤ (t.1 : ℝ) := hzb
    have hbcR : (t.1 : ℝ) ≤ t.2.1 := by exact_mod_cast hbc.le
    have hcdR : (t.2.1 : ℝ) ≤ t.2.2.1 := by exact_mod_cast hcd.le
    rcases hpp.dvd_mul.mp hpd with hleft | hnD
    · rcases hpp.dvd_mul.mp hleft with hleft | hdD
      · rcases hpp.dvd_mul.mp hleft with hbD | hcD
        · have he : p=t.1 := (Nat.dvd_prime hb).mp hbD |>.resolve_left hpp.ne_one
          simpa only [he] using hbz
        · have he : p=t.2.1 := (Nat.dvd_prime hc).mp hcD |>.resolve_left hpp.ne_one
          simpa only [he] using hbz.trans hbcR
      · have he : p=t.2.2.1 := (Nat.dvd_prime hd).mp hdD |>.resolve_left hpp.ne_one
        simpa only [he] using hbz.trans (hbcR.trans hcdR)
    · have hmin := (LiLiuPrereqBuchstab.rough_iff_minFac (by omega : t.2.2.2 ≠ 1)).mp hr
      exact hbz.trans (hmin.trans (by exact_mod_cast Nat.minFac_le_of_dvd hpp.two_le hnD))
  refine ⟨hm,hmN,hf,?_⟩
  have he : (longProduct t).primeFactors =
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.largePrimeDivisors
        (longProduct t) ((N : ℝ)^truncatedSixthLowerAlpha) := by
    symm
    exact filter_eq_self.mpr hf
  rw [he]
  exact largePrimeDivisors_card_le_twenty hm hmN (by norm_num [truncatedSixthLowerAlpha])

theorem cell_full_cofactor_support {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k : Key} (hk : k ∈ occupied N e ξ ρ) (hbig : 3 ≤ ρ^k.1)
    {m a : ℕ} (hm : m ∈ products (longCell N e ξ ρ k))
    (ha : a ∈ shortCell ρ k) (haβ : beta N a ≠ 0) :
    0 < m*a ∧
      (∀ p ∈ (m*a).primeFactors, (N : ℝ)^truncatedSixthLowerAlpha/2 ≤ (p : ℝ)) ∧
      (m*a).primeFactors.card ≤ 21 := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  obtain ⟨hm0,_,hf,hcard⟩ := longCell_prime_support hρ ht
  have hap : a.Prime := by
    by_contra hh
    simp [beta,primeSWBeta,hh] at haβ
  have hgeom := occupied_geometry hξ hρ hρu hk
  have has := (shortCell_mem hρ hρu k hbig a).mp ha
  have hlow : (N : ℝ)^truncatedSixthLowerAlpha/2 ≤ (a : ℝ) := by
    have hpow := pow_pos (by linarith : 0 < ρ) k.1
    linarith [hgeom.2.2.2.1]
  refine ⟨Nat.mul_pos hm0 hap.pos,?_,?_⟩
  · intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hpd with hpm | hpa
    · have hh := hf p (Nat.mem_primeFactors.mpr ⟨hpp,hpm,hm0.ne'⟩)
      have hh0 := rpow_nonneg (Nat.cast_nonneg N) truncatedSixthLowerAlpha
      linarith
    · have he : p=a := (Nat.dvd_prime hap).mp hpa |>.resolve_left hpp.ne_one
      simpa only [he] using hlow
  · rw [Nat.primeFactors_mul hm0.ne' hap.ne_zero]
    have hc := card_union_le (longProduct t).primeFactors a.primeFactors
    have haC : a.primeFactors.card=1 := by simp [hap]
    omega

def cellMass (N : ℕ) (e : Bool) (ξ ρ : ℝ) (k : Key) : ℝ :=
  ∑ m ∈ products (longCell N e ξ ρ k), ∑ a ∈ shortCell ρ k,
    alpha (longCell N e ξ ρ k) m*beta N a

def fullEulerCorrection (N : ℕ) : ℝ :=
  (1+1/((N : ℝ)^truncatedSixthLowerAlpha/2-2))^21

theorem cellMass_labels (N : ℕ) (e : Bool) (ξ ρ : ℝ) (k : Key) :
    cellMass N e ξ ρ k = ∑ _t ∈ longCell N e ξ ρ k, ∑ a ∈ shortCell ρ k, beta N a := by
  rw [alpha_sum (longCell N e ξ ρ k) (fun _ => ∑ a ∈ shortCell ρ k, beta N a)]
  simp only [cellMass,mul_sum]

theorem cell_euler_upper {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hEven : Even N) (hbigN : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2)
    {k : Key} (hk : k ∈ occupied N e ξ ρ) :
    (∑ m ∈ products (longCell N e ξ ρ k), ∑ a ∈ shortCell ρ k,
      alpha (longCell N e ξ ρ k) m*beta N a*
        (∏ p ∈ properPrimes N, (1-progressionDensity (m*a) p))) ≤
      g9BaseEuler (properPrimes N)*fullEulerCorrection N*cellMass N e ξ ρ k := by
  have hg := occupied_geometry hξ hρ hρu hk
  have hbig : 3 ≤ ρ^k.1 := by linarith [hg.2.2.2.1]
  let L : ℝ := (N : ℝ)^truncatedSixthLowerAlpha/2
  let C : ℝ := 1+1/(L-2)
  have hC : 1 ≤ C := by dsimp [C,L]; have := one_div_nonneg.mpr (show 0 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2-2 by linarith); linarith
  have hP := fouvryG9SievePrimes_odd hEven (sqrt N)
  unfold cellMass
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  by_cases hz : beta N a = 0
  · simp [hz]
  obtain ⟨hm0,hrough,hcard⟩ := cell_full_cofactor_support hξ hρ hρu hk hbig hm ha hz
  have hpoint : ∀ p ∈ properPrimes N,
      1-progressionDensity (m*a) p ≤
        (1-1/((p : ℝ)-1))*(if p ∣ m*a then C else 1) := by
    intro p hp
    rw [progressionDensity_prime _ (hP p hp).1]
    by_cases hd : p ∣ m*a
    · rw [ite_eq_right (fun hh => (hP p hp).1.coprime_iff_not_dvd.mp hh hd),ite_eq_left hd,sub_zero]
      exact g9_euler_factor_payment hbigN (hrough p (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hd,hm0.ne'⟩))
    · rw [ite_eq_left ((hP p hp).1.coprime_iff_not_dvd.mpr hd),ite_eq_right hd,mul_one]
  have hsub : (properPrimes N).filter (fun p => p ∣ m*a) ⊆ (m*a).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hd,hm0.ne'⟩
  have hprod : (∏ p ∈ properPrimes N, (1-progressionDensity (m*a) p)) ≤
      g9BaseEuler (properPrimes N)*fullEulerCorrection N := by
    calc
      _ ≤ ∏ p ∈ properPrimes N, (1-1/((p : ℝ)-1))*(if p ∣ m*a then C else 1) :=
        Finset.prod_le_prod₀ (fun p hp => sub_nonneg.mpr (progressionDensity_prime_nonneg_lt_one
          (m*a) (hP p hp).1 (hP p hp).2).2.le) hpoint
      _ = g9BaseEuler (properPrimes N)*C^((properPrimes N).filter (fun p => p ∣ m*a)).card := by
        rw [prod_mul_distrib,← prod_filter]
        simp only [prod_const,g9BaseEuler]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hC ((card_le_card hsub).trans hcard))
        (g9_baseEuler_nonneg _ (fun p hp => (hP p hp).2))
  simpa only [mul_comm (g9BaseEuler (properPrimes N)*fullEulerCorrection N)] using
    mul_le_mul_of_nonneg_left hprod (mul_nonneg (alpha_nonneg _ _) (beta_nonneg _ _))

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08LargeSieve

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.Large

open LastPrimeFour

def family (N : ℕ) (e : Bool) : LabelledPhysical.Family Index N :=
  (LastPrimeFour.family N e).restrictLabels fun t => (N : ℝ)^(1/10 : ℝ) < t.1

theorem family_fibre {N : ℕ} (hN : 1 < N) (e : Bool) (m : ℕ) :
    ((family N e).layerFibre m).card ≤ layerBound := by
  apply (card_le_card (s := (family N e).layerFibre m)
    (t := (LastPrimeFour.family N e).layerFibre m) ?_).trans (fibre_card_le hN e m)
  intro t ht
  obtain ⟨ht,hm⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hm⟩

theorem R1_paid {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, ∀ Z : ℝ,
      (family N e).R1 (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z ≤ ε*N/log N^2 := by
  obtain ⟨C,hC,T1,hT1,hd⟩ := LabelledPhysical.Family.R1_log_saving_of_card.{0}
    3 truncatedSixthLowerAlpha 1 layerBound (by norm_num)
    (by norm_num [truncatedSixthLowerAlpha]) (by norm_num) hδ
  obtain ⟨T2,hT2,hpay⟩ := ninth_log_cube_error_budget hC hε
  refine ⟨max T1 T2,hT2.trans (le_max_right _ _),?_⟩
  intro N hN e Z
  have hn : 1 < N := by omega
  have hh := hd N ((le_max_left _ _).trans hN) Index (family N e)
    (family_fibre hn e)
    (fun t ht => label_balanced hn (mem_filter.mp ht).1)
    (fun _ _ => le_rfl) Z
  rw [show (3 : ℝ)=((3 : ℕ) : ℝ) by norm_num,rpow_natCast] at hh
  exact hh.trans (hpay N ((le_max_right _ _).trans hN))

theorem R2_le (N : ℕ) (e : Bool) (D : ℕ) (Z : ℝ) :
    (family N e).R2 D Z ≤ fourR2 N e D Z := by
  rw [fourR2_eq]
  exact (LastPrimeFour.family N e).restrictLabels_R2_le _ D Z

theorem high_output_maps (N : ℕ) (e : Bool) (Z : ℝ) :
    Set.MapsTo LastPrimeFour.switch
      ((large N e).filter fun x => ¬(fourOutput N x : ℝ)<Z)
      ((family N e).labels.sigma fun t => ((family N e).primes t).filter
        fun d => Sifted N (N-(family N e).cofactor t*d) Z) := by
  rintro ⟨⟨a,b,c,d⟩,n⟩ hx
  obtain ⟨hx,hZ⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨ht,hd⟩ := mem_sigma.mp (original_maps hx)
  obtain ⟨hd,hprime⟩ := mem_filter.mp hd
  have hid : fourOutput N ⟨(a,b,c,d),n⟩ = N-cofactor (a,b,c,n)*d := by
    unfold fourOutput fourModulusProduct cofactor
    congr 1
    ring
  rw [hid] at hZ
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨ht,lt_of_not_ge ha⟩,
    mem_filter.mpr ⟨hd,ninth_prime_sifted hprime (le_of_not_gt hZ)⟩⟩

theorem finite_upper {N D : ℕ} (hN : 1 < N) (e : Bool) (he : Even N)
    (Z : ℝ) (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    ((large N e).card : ℝ) ≤ (family N e).mass * ordinaryRosserMainSum true N 1 D Z +
      (family N e).R1 D Z + fourR2 N e D Z + fourSmallBudget Z := by
  have hhigh := card_le_card_of_injOn LastPrimeFour.switch (high_output_maps N e Z)
    switch_injective.injOn
  have hhighR : ((((large N e).filter fun x => ¬(fourOutput N x : ℝ)<Z).card : ℕ) : ℝ) ≤
      (family N e).sifted Z := by
    rw [card_sigma] at hhigh
    change _ ≤ ∑ t ∈ (family N e).labels,
      (1 : ℝ)*(((family N e).primes t).filter fun d =>
        Sifted N (N-(family N e).cofactor t*d) Z).card
    simp only [one_mul]
    exact_mod_cast hhigh
  have hlo : (((large N e).filter fun x => (fourOutput N x : ℝ)<Z).card : ℝ) ≤ fourSmallBudget Z := by
    apply le_trans _ (fourSmallLabels_card_le hN e Z)
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hsplit : ((((large N e).filter fun x => (fourOutput N x : ℝ)<Z).card : ℕ) : ℝ)+
      (((large N e).filter fun x => ¬(fourOutput N x : ℝ)<Z).card : ℝ) = (large N e).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := large N e) (fun x => (fourOutput N x : ℝ)<Z)
  have hu := (family N e).upper_finite he D Z hD hZ
  have hr := R2_le N e D Z
  linarith only [hhighR,hlo,hsplit,hu,hr]

theorem all_errors_paid {δ ε : ℝ} (hδ : 0 < δ) (hδu : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool,
      (family N e).R1 (⌊(N : ℝ)^(1/2-δ)⌋₊+1) (sqrt ((N : ℝ)^(1/2-δ))) +
      fourR2 N e (⌊(N : ℝ)^(1/2-δ)⌋₊+1) (sqrt ((N : ℝ)^(1/2-δ))) +
      fourSmallBudget (sqrt ((N : ℝ)^(1/2-δ))) ≤ ε*N/log N^2 := by
  obtain ⟨T1,hT1,h1⟩ := R1_paid hδ (show 0 < ε/3 by positivity)
  obtain ⟨T2,_,h2⟩ := fourR2_error_paid (show 0 < ε/3 by positivity)
  obtain ⟨T3,_,h3⟩ := fourSmall_error_paid (show 0 < ε/3 by positivity)
  refine ⟨max T1 (max T2 T3),hT1.trans (le_max_left _ _),?_⟩
  intro N hN e
  have hp1 := h1 N ((le_max_left _ _).trans hN) e (sqrt ((N : ℝ)^(1/2-δ)))
  have hp2 := h2 N ((le_max_left T2 T3).trans ((le_max_right _ _).trans hN)) e δ hδ hδu
  have hp3 := h3 N ((le_max_right T2 T3).trans ((le_max_right _ _).trans hN)) δ hδ
  calc
    _ ≤ ε/3*N/log N^2 + ε/3*N/log N^2 + ε/3*N/log N^2 := by
      exact add_le_add (add_le_add hp1 hp2) hp3
    _ = _ := by ring

theorem source_error_paid {δ ρ ε : ℝ} (hδ : 0 < δ) (hδu : δ < 1/2)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ e : Bool,
      ((large N e).card : ℝ) ≤
        (fourDensityCoefficient δ ρ*wuSingularSeries N/log N)*(family N e).mass + ε*N/log N^2 := by
  obtain ⟨T1,_,h1⟩ := omega3_source_rosser_density hδ hδu hρ
  obtain ⟨T2,hT2,h2⟩ := all_errors_paid hδ hδu hε
  refine ⟨max T1 T2,hT2.trans (le_max_right _ _),?_⟩
  intro N hN he e
  have hN2 := (le_max_right T1 T2).trans hN
  have hg := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδu
  have hu := finite_upper (by omega) e he (sqrt ((N : ℝ)^(1/2-δ)))
    hg.2.2.2.2.1 hg.2.2.2.2.2.1
  have hm : 0 ≤ (family N e).mass := sum_nonneg (fun _ _ => by
    change (0 : ℝ) ≤ 1*(_ : ℕ)
    positivity)
  have hd := mul_le_mul_of_nonneg_left (h1 N ((le_max_left _ _).trans hN) he) hm
  change (family N e).mass * _ ≤ (family N e).mass *
    (fourDensityCoefficient δ ρ*wuSingularSeries N/log N) at hd
  have hp := h2 N hN2 e
  nlinarith only [hu,hd,hp]

theorem coefficient_eight {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ e : Bool,
      ((large N e).card : ℝ) ≤ ((8+ε)*wuSingularSeries N/log N)*(family N e).mass +
        ε*(wuSingularSeries N*N/log N^2) := by
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨d,hd,hdu,hcoef⟩ := four_density_parameters hε
  obtain ⟨T,hT,hu⟩ := source_error_paid hd hdu hd (mul_pos hε hC1)
  refine ⟨T,hT,?_⟩
  intro N hN he e
  have hNp : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N hNp
  have hm : 0 ≤ (family N e).mass := sum_nonneg (fun _ _ => by
    change (0 : ℝ) ≤ 1*(_ : ℕ)
    positivity)
  have hmain := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hC.le) hlog.le) hm
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ)) hNp (one_dvd N)
  have herr : (ε*wuSingularSeries 1)*N/log N^2 ≤ ε*(wuSingularSeries N*N/log N^2) := by
    calc
      _ ≤ (ε*wuSingularSeries N)*N/log N^2 := by gcongr
      _ = _ := by ring
  exact (hu N hN he e).trans (add_le_add hmain herr)

end Wu08FirstPrimeFour.Large

end

end

section

-- Source: Wu08FourMainDensity

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace Wu08FirstPrimeFour.Normalization

theorem occupied_level_gate {δ η : ℝ} (hδ : 0 ≤ δ) (hδu : δ < 1/4)
    (hη : 0 < η) (Q₀ : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool, ∀ ξ ρ : ℝ,
      0 < ξ → 1 < ρ → ρ ≤ 5/4 → ∀ k ∈ occupied N e ξ ρ,
      4 ≤ (N : ℝ) ∧ 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2 ∧
      1 ≤ (2/3 : ℝ)*ρ^k.1 ∧ 1 ≤ level N ρ δ k ∧ Q₀ ≤ level N ρ δ k ∧
      level N ρ δ k ≤ N ∧ 2 ≤ sqrt (N : ℝ) ∧ sqrt (N : ℝ) ≤ (level N ρ δ k)^2 := by
  obtain ⟨Nw,hw⟩ := g9WF_exists_internal_level_gate hδ (by linarith) hη Q₀
  obtain ⟨Ng,hg⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 8 0 truncatedSixthLowerAlpha
      (by norm_num [truncatedSixthLowerAlpha]))
  refine ⟨max 4 (max Nw Ng),?_⟩
  intro N hN e ξ ρ hξ hρ hρu k hk
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hnw := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hng := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hbig : (8 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by simpa using hg N hng
  obtain ⟨_,_,_,hTlo,hThi⟩ := occupied_geometry hξ hρ hρu hk
  have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
  obtain ⟨_,hQ1,hQ,_,hQN⟩ := hw N _ hnw hT hThi
  obtain ⟨hz,hzQ⟩ := g9WF_sqrt_cutoff hN4 hT hThi hδ hδu
  exact ⟨hN4,by linarith,hT,hQ1,hQ,hQN,hz,hzQ⟩

theorem properMain_density_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 1 < K ∧
    ∀ δ η : ℝ, 0 ≤ δ → δ < 1/4 → 0 < η → η < 1/8 →
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
    ∀ e : Bool, ∀ ξ ρ : ℝ, 0 < ξ → 1 < ρ → ρ ≤ 5/4 →
      (∀ k ∈ occupied N e ξ ρ, 0 ≤ fouvryG9UpperFactor N (level N ρ δ k) C K η) ∧
      properMain N e ξ ρ δ η ≤
        fouvryG9BaseEuler N (sqrt N)*fullEulerCorrection N*
          (∑ k ∈ occupied N e ξ ρ,
            fouvryG9UpperFactor N (level N ρ δ k) C K η*cellMass N e ξ ρ k) := by
  obtain ⟨C,hC,K,hK,hden⟩ := g9ProgressionDensity_upper
  refine ⟨C,hC,K,hK,?_⟩
  intro δ η hδ hδu hη hηu
  obtain ⟨Q₀,hQ₀,hupper⟩ := hden η hη hηu
  obtain ⟨Ng,hg⟩ := occupied_level_gate hδ hδu hη Q₀
  refine ⟨Ng,?_⟩
  intro N hN hEven e ξ ρ hξ hρ hρu
  have hlocal : ∀ k ∈ occupied N e ξ ρ,
      0 ≤ fouvryG9UpperFactor N (level N ρ δ k) C K η ∧
      cellMain N e ξ ρ δ η (sqrt N) (properPrimes N) k ≤
        fouvryG9BaseEuler N (sqrt N)*fullEulerCorrection N*
          (fouvryG9UpperFactor N (level N ρ δ k) C K η*cellMass N e ξ ρ k) := by
    intro k hk
    obtain ⟨hN4,hbig,_,_,hQ,hQN,hz,hzQ⟩ := hg N hN e ξ ρ hξ hρ hρu k hk
    have hq4 : 4 ≤ level N ρ δ k := hQ₀.trans hQ
    have hlq : 0 < log (level N ρ δ k) := log_pos (by linarith)
    have hlz : 0 < log (sqrt (N : ℝ)) := log_pos (by linarith)
    have hcoord : log (level N ρ δ k)/log (sqrt N) ≤ 3 := by
      apply (div_le_iff₀ hlz).mpr
      rw [log_sqrt (Nat.cast_nonneg N)]
      have hlog := log_le_log (by linarith : 0 < level N ρ δ k) hQN
      have hln : 0 ≤ log (N : ℝ) := log_nonneg (by linarith)
      linarith
    have hf : 0 ≤ fouvryG9UpperFactor N (level N ρ δ k) C K η := by
      unfold fouvryG9UpperFactor
      rw [jr1965F_eq_of_le_three hcoord]
      positivity
    refine ⟨hf,?_⟩
    have heuler := cell_euler_upper hξ hρ hρu hEven hbig hk
    have hmain : cellMain N e ξ ρ δ η (sqrt N) (properPrimes N) k ≤
        fouvryG9UpperFactor N (level N ρ δ k) C K η*
          (∑ m ∈ products (longCell N e ξ ρ k), ∑ a ∈ shortCell ρ k,
            alpha (longCell N e ξ ρ k) m*beta N a*
              (∏ p ∈ properPrimes N, (1-progressionDensity (m*a) p))) := by
      unfold cellMain
      simp only [mul_sum]
      apply sum_le_sum
      intro m _
      apply sum_le_sum
      intro a _
      have hh := hupper (level N ρ δ k) hQ (m*a) (properPrimes N)
        (fouvryG9SievePrimes_odd hEven _) (sqrt N) hz hzQ
        (fun p hp => (fouvryG9SievePrimes_mem N p _ |>.mp hp).2.2)
      exact (mul_le_mul_of_nonneg_left hh
        (mul_nonneg (alpha_nonneg _ _) (beta_nonneg _ _))).trans_eq (by unfold fouvryG9UpperFactor; ring)
    exact (hmain.trans (mul_le_mul_of_nonneg_left heuler hf)).trans_eq (by
      change _ = g9BaseEuler (properPrimes N)*fullEulerCorrection N*_
      ring)
  refine ⟨fun k hk => (hlocal k hk).1,?_⟩
  unfold properMain
  rw [mul_sum]
  exact sum_le_sum (fun k hk => (hlocal k hk).2)

theorem fullEulerCorrection_eventually {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → fullEulerCorrection N ≤ 1+ζ := by
  have hd : Tendsto (fun x : ℝ => x^truncatedSixthLowerAlpha/2-2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_rpow_atTop (by norm_num [truncatedSixthLowerAlpha] :
      0 < truncatedSixthLowerAlpha)).eventually (eventually_ge_atTop (2*(b+2)))] with x hx
    linarith
  have hi := tendsto_inv_atTop_zero.comp hd
  have ht : Tendsto (fun x : ℝ => (1+1/(x^truncatedSixthLowerAlpha/2-2))^21) atTop (nhds 1) := by
    simpa only [one_div,add_zero,one_pow,Function.comp_apply] using (hi.const_add 1).pow 21
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (1 : ℝ) < 1+ζ by linarith)))
  exact ⟨M,fun N hN => (hM N hN).le⟩

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08FourMainWeight

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace Wu08FirstPrimeFour.Normalization

def cellCoord (N : ℕ) (ρ : ℝ) (k : Key) : ℝ := log ((2/3 : ℝ)*ρ^k.1)/log N

def cellWeight (N : ℕ) (ρ : ℝ) (k : Key) : ℝ := (36/5)/(1-cellCoord N ρ k)

def familyDefect (Q C K η : ℝ) : ℝ :=
  C*(η+(η^8)⁻¹*exp (6*K+2)*log Q^(-(1/3 : ℝ)))

theorem level_log_geometry {N : ℕ} {ρ δ : ℝ} (hN : (4 : ℝ) ≤ N)
    {k : Key} (hT : 1 ≤ (2/3 : ℝ)*ρ^k.1)
    (hTu : (2/3 : ℝ)*ρ^k.1 ≤ (N : ℝ)^(1/10 : ℝ)) :
    0 ≤ cellCoord N ρ k ∧ cellCoord N ρ k ≤ 1/10 ∧
      log (level N ρ δ k) = ((5/9)*(1-cellCoord N ρ k)-δ)*log N := by
  have hn : (0 : ℝ) < N := by linarith
  have hln : 0 < log (N : ℝ) := log_pos (by linarith)
  have ht : 0 < (2/3 : ℝ)*ρ^k.1 := by linarith
  have hlo : 0 ≤ log ((2/3 : ℝ)*ρ^k.1) := log_nonneg hT
  have hhi := log_le_log ht hTu
  rw [log_rpow hn] at hhi
  refine ⟨div_nonneg hlo hln.le,(div_le_iff₀ hln).mpr (by linarith),?_⟩
  unfold level cellCoord
  rw [log_div (rpow_pos_of_pos hn _).ne' (rpow_pos_of_pos ht _).ne',log_rpow hn,log_rpow ht]
  field_simp
  ring

theorem cellWeight_bounds {N : ℕ} {ρ : ℝ} {k : Key}
    (_hx : 0 ≤ cellCoord N ρ k) (hxu : cellCoord N ρ k ≤ 1/10) :
    0 ≤ cellWeight N ρ k ∧ cellWeight N ρ k ≤ 8 := by
  have hp : 0 < 1-cellCoord N ρ k := by linarith
  constructor
  · exact div_nonneg (by norm_num) hp.le
  · unfold cellWeight
    apply (div_le_iff₀ hp).mpr
    linarith

theorem level_weight_loss {N : ℕ} {ρ δ : ℝ} (hN : (4 : ℝ) ≤ N)
    (hδ : 0 ≤ δ) (hδu : δ < 1/4) {k : Key}
    (hT : 1 ≤ (2/3 : ℝ)*ρ^k.1)
    (hTu : (2/3 : ℝ)*ρ^k.1 ≤ (N : ℝ)^(1/10 : ℝ)) :
    (1/4 : ℝ)*log N ≤ log (level N ρ δ k) ∧
      4*log N/log (level N ρ δ k) ≤ cellWeight N ρ k+32*δ := by
  obtain ⟨_,hxu,he⟩ := level_log_geometry (δ := δ) hN hT hTu
  have hln : 0 < log (N : ℝ) := log_pos (by linarith)
  let b : ℝ := (5/9)*(1-cellCoord N ρ k)
  have hb : 1/2 ≤ b := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  have hbd : 0 < b-δ := by linarith
  have hh : (1/8 : ℝ) ≤ b*(b-δ) := by
    have hm := mul_le_mul hb (show (1/4 : ℝ) ≤ b-δ by linarith) (by norm_num) hb0.le
    norm_num at hm
    exact hm
  constructor
  · rw [he]
    exact mul_le_mul_of_nonneg_right (by dsimp [b] at hb; linarith) hln.le
  · calc
      _ = 4/(b-δ) := by rw [he]; change 4*log (N : ℝ)/((b-δ)*log N)=_; field_simp
      _ = 4/b+4*δ/(b*(b-δ)) := by field_simp; ring
      _ ≤ 4/b+4*δ/(1/8 : ℝ) := add_le_add (le_refl _)
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*δ) (by norm_num) hh)
      _ = cellWeight N ρ k+32*δ := by unfold cellWeight b; field_simp; ring

theorem upperFactor_scaled {N : ℕ} {Q C K η : ℝ} (hN : (4 : ℝ) ≤ N)
    (hQ : 0 < Q) (hlQ : 0 < log Q) (hQN : Q ≤ N) :
    4*exp (-eulerMascheroniConstant)*fouvryG9UpperFactor N Q C K η =
      4*log N/log Q+4*exp (-eulerMascheroniConstant)*familyDefect Q C K η := by
  have hn : (0 : ℝ) < N := by linarith
  have hln : 0 < log (N : ℝ) := log_pos (by linarith)
  have hc : log Q/log (sqrt N) ≤ 3 := by
    rw [log_sqrt hn.le]
    apply (div_le_iff₀ (by positivity : 0 < log (N : ℝ)/2)).mpr
    have hh := log_le_log hQ hQN
    linarith
  unfold fouvryG9UpperFactor familyDefect
  rw [jr1965F_eq_of_le_three hc,log_sqrt hn.le,exp_neg]
  field_simp

theorem familyDefect_eventually (C K η : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ Q : ℝ,
      (1/4 : ℝ)*log N ≤ log Q →
      4*exp (-eulerMascheroniConstant)*familyDefect Q C K η ≤
        4*exp (-eulerMascheroniConstant)*C*η+ζ := by
  let D := 4*exp (-eulerMascheroniConstant)*C*(η^8)⁻¹*exp (6*K+2)
  have ht : Tendsto (fun y : ℝ => D*y^(-(1/3 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).const_mul D
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hζ))
  refine ⟨max 4 (exp (4*max M 1)),?_⟩
  intro N hN Q hQ
  have hn : (0 : ℝ) < N := by have := (le_max_left _ _).trans hN; linarith
  have he := (le_max_right _ _).trans hN
  have hl := (le_log_iff_exp_le hn).mpr he
  have hMQ : M ≤ log Q := by have := le_max_left M (1 : ℝ); linarith
  have hbound := (hM (log Q) hMQ).le
  calc
    _ = 4*exp (-eulerMascheroniConstant)*C*η+D*log Q^(-(1/3 : ℝ)) := by
      unfold familyDefect D
      ring
    _ ≤ _ := add_le_add (le_refl _) hbound

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08FourMainNormalized

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.Normalization

def plainGridMass (N : ℕ) (e : Bool) (ξ ρ : ℝ) : ℝ :=
  ∑ k ∈ occupied N e ξ ρ, cellMass N e ξ ρ k

def weightedGridMass (N : ℕ) (e : Bool) (ξ ρ : ℝ) : ℝ :=
  ∑ k ∈ occupied N e ξ ρ, cellWeight N ρ k*cellMass N e ξ ρ k

theorem cellMass_nonneg (N : ℕ) (e : Bool) (ξ ρ : ℝ) (k : Key) :
    0 ≤ cellMass N e ξ ρ k :=
  sum_nonneg (fun m _ => sum_nonneg (fun a _ => mul_nonneg (alpha_nonneg _ m) (beta_nonneg N a)))

theorem properMain_weighted_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ δ η ζ : ℝ,
    0 ≤ δ → δ < 1/4 → 0 < η → η < 1/8 → 0 < ζ →
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
    ∀ e : Bool, ∀ ξ ρ : ℝ, 0 < ξ → 1 < ρ → ρ ≤ 5/4 →
      properMain N e ξ ρ δ η ≤ (1+ζ)^2*(wuSingularSeries N/log N)*
        (weightedGridMass N e ξ ρ+
          (32*δ+4*exp (-eulerMascheroniConstant)*C*η+ζ)*plainGridMass N e ξ ρ) := by
  obtain ⟨C,hC,K,_,hmain⟩ := properMain_density_upper
  refine ⟨C,hC,?_⟩
  intro δ η ζ hδ hδu hη hηu hζ
  obtain ⟨Nm,hm⟩ := hmain δ η hδ hδu hη hηu
  obtain ⟨Ng,hg⟩ := occupied_level_gate hδ hδu hη 4
  obtain ⟨Ne,he⟩ := fullEulerCorrection_eventually hζ
  obtain ⟨Nf,hf⟩ := familyDefect_eventually C K η hζ
  obtain ⟨Nb,hb⟩ := fouvryG9BaseEuler_sqrt_upper ζ hζ
  refine ⟨max 4 (max Nm (max Ng (max Ne (max Nf Nb)))),?_⟩
  intro N hN hEven e ξ ρ hξ hρ hρu
  have hn4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hn0 : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have hln : 0 < log (N : ℝ) := log_pos (by linarith)
  have hNm := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNg := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNe := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNf := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hNb := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  obtain ⟨hfac,hbound⟩ := hm N hNm hEven e ξ ρ hξ hρ hρu
  let F := fun k => fouvryG9UpperFactor N (level N ρ δ k) C K η
  let S := wuSingularSeries N/log N
  let H := 4*exp (-eulerMascheroniConstant)
  let E := 32*δ+H*C*η+ζ
  have hS : 0 ≤ S := by
    dsimp [S]
    rw [wuSingularSeries_eq_liu N hn0]
    exact div_nonneg (MathlibNt.SieveTheory.SingularSeries.liuSingularSeries_pos N).le hln.le
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc : fullEulerCorrection N ≤ 1+ζ := he N hNe
  have hlocal : ∀ k ∈ occupied N e ξ ρ,
      H*F k ≤ cellWeight N ρ k+E := by
    intro k hk
    obtain ⟨_,_,hT,_,hq,hqN,_,_⟩ := hg N hNg e ξ ρ hξ hρ hρu k hk
    have hTu := (occupied_geometry hξ hρ hρu hk).2.2.2.2
    obtain ⟨hlow,hweight⟩ := level_weight_loss hn4 hδ hδu hT hTu
    have hlq : 0 < log (level N ρ δ k) := log_pos (by linarith)
    have hnorm := upperFactor_scaled (C := C) (K := K) (η := η)
      hn4 (by linarith : 0 < level N ρ δ k) hlq hqN
    have hdef := hf N hNf _ hlow
    dsimp only [H,F,E]
    rw [hnorm]
    linarith only [hweight,hdef]
  have hrawEuler : fouvryG9BaseEuler N (sqrt N) ≤ H*(1+ζ)*S := by
    have hh := (le_div_iff₀ hln).mpr (hb N hNb hEven)
    dsimp only [H,S]
    rw [wuSingularSeries_eq_liu N hn0]
    exact hh.trans_eq (by ring)
  have hsum0 : 0 ≤ ∑ k ∈ occupied N e ξ ρ, F k*cellMass N e ξ ρ k :=
    sum_nonneg (fun k hk => mul_nonneg (hfac k hk) (cellMass_nonneg _ _ _ _ _))
  have hb0 : 0 ≤ fouvryG9BaseEuler N (sqrt N) :=
    g9_baseEuler_nonneg (properPrimes N) (fun p hp => (fouvryG9SievePrimes_odd hEven _ p hp).2)
  have hmass : H*(∑ k ∈ occupied N e ξ ρ, F k*cellMass N e ξ ρ k) ≤
      weightedGridMass N e ξ ρ+E*plainGridMass N e ξ ρ := by
    unfold weightedGridMass plainGridMass
    simp only [mul_sum]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    simpa only [mul_assoc,add_mul] using mul_le_mul_of_nonneg_right
      (hlocal k hk) (cellMass_nonneg _ _ _ _ _)
  calc
    _ ≤ fouvryG9BaseEuler N (sqrt N)*fullEulerCorrection N*
        (∑ k ∈ occupied N e ξ ρ, F k*cellMass N e ξ ρ k) := hbound
    _ ≤ fouvryG9BaseEuler N (sqrt N)*(1+ζ)*
        (∑ k ∈ occupied N e ξ ρ, F k*cellMass N e ξ ρ k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb0) hsum0
    _ ≤ (H*(1+ζ)*S)*(1+ζ)*
        (∑ k ∈ occupied N e ξ ρ, F k*cellMass N e ξ ρ k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrawEuler (by linarith)) hsum0
    _ = (1+ζ)^2*S*(H*(∑ k ∈ occupied N e ξ ρ, F k*cellMass N e ξ ρ k)) := by ring
    _ ≤ (1+ζ)^2*S*(weightedGridMass N e ξ ρ+E*plainGridMass N e ξ ρ) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg _) hS)
    _ = _ := by dsimp [S,E,H]

end Wu08FirstPrimeFour.Normalization

end

end
