import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart085

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperLowEndpoint

namespace Wu2008DoubleSieve.SingleUpperLowEndpoint

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open SingleUpperQuadrature SingleUpperPrimePayment SingleUpperLowQuadrature

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem density_integrable {δ a b : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (ha : 1/15 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    IntervalIntegrable (fun t => weight δ t/t) volume a b := by
  obtain ⟨M,K,_hM,_hK,hreg⟩ := weight_regular
  have hc := (hreg δ hδ hδhi).1.div continuousOn_id
    (fun t ht => ne_of_gt (show 0 < t by linarith [ht.1]))
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hc.mono (fun t ht => ⟨ha.trans ht.1,ht.2.trans hb⟩)

theorem low_integral_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) :
    0 ≤ ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t := by
  have hab : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  have ht' : t ∈ Icc (1/15 : ℝ) (1/3) := by
    constructor
    · exact (by norm_num [truncatedSixthLowerAlpha] : (1/15 : ℝ) ≤ truncatedSixthLowerAlpha).trans ht.1
    · linarith [ht.2]
  exact div_nonneg (weight_nonneg hδ hδhi ht') (by linarith [ht'.1])

theorem overhang_upper : ∃ M : ℝ, 0 < M ∧
    ∀ δ a h : ℝ, 0 ≤ δ → δ ≤ 1/100 → 1/15 ≤ a →
      a ≤ truncatedSixthLowerAlpha → truncatedSixthLowerAlpha-a ≤ h →
    (∫ t in a..((1/2-δ)/2), weight δ t/t) ≤
      (∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t) + 15*M*h := by
  obtain ⟨M,K,hM,_hK,hreg⟩ := weight_regular
  refine ⟨M,hM,?_⟩
  intro δ a h hδ hδhi ha haα hgap
  have hα : (1/15 : ℝ) ≤ truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hαb : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hb : (1/2-δ)/2 ≤ 1/3 := by linarith
  have hαhi : truncatedSixthLowerAlpha ≤ (1/3 : ℝ) := by norm_num [truncatedSixthLowerAlpha]
  have hi1 := density_integrable hδ hδhi ha haα hαhi
  have hi2 := density_integrable hδ hδhi hα hαb hb
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hbound : |∫ t in a..truncatedSixthLowerAlpha, weight δ t/t| ≤
      15*M*(truncatedSixthLowerAlpha-a) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := truncatedSixthLowerAlpha) (C := 15*M)
      (f := fun t => weight δ t/t) (fun t ht => by
        rw [uIoc_of_le haα] at ht
        have ht' : t ∈ Icc (1/15 : ℝ) (1/3) := ⟨ha.trans ht.1.le,ht.2.trans hαhi⟩
        have ht0 : 0 < t := by linarith [ht'.1]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
        apply (div_le_iff₀ ht0).mpr
        have hmt := mul_le_mul_of_nonneg_left ht'.1 (show 0 ≤ 15*M by positivity)
        have hwt := (hreg δ hδ hδhi).2.1 t ht'
        nlinarith)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr haα)] using hh
  have hh := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 15*M by positivity)
  linarith [le_abs_self (∫ t in a..truncatedSixthLowerAlpha, weight δ t/t)]

theorem scalar_budget (I B ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 4*(1+t)^2*(I+B*t) ≤ 4*I+ε := by
  have hc : ContinuousAt (fun t : ℝ => 4*(1+t)^2*(I+B*t)) 0 := by fun_prop
  obtain ⟨u,hu,hbound⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨u/2,by positivity,?_⟩
  have hh := hbound (x := u/2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hu)]
    linarith)
  simp only [add_zero, mul_zero, one_pow, mul_one, Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).2]

theorem lowCount_classical_upper {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ r : ℝ,
      lowCount N δ r ≤
        (4*(∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t)+ε) *
          truncatedSixthMassScale N := by
  obtain ⟨L,hL,hPrime⟩ := packing_prime_upper
  obtain ⟨M,hM,hOver⟩ := overhang_upper
  let I := ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t
  let B := 15*M+1+50*(L/truncatedSixthLowerAlpha+1)
  have hα : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hI : 0 ≤ I := low_integral_nonneg hδ.le hδhi
  obtain ⟨t,ht,hbudget⟩ := scalar_budget I B ε hε
  obtain ⟨TL,hTL4,hLow⟩ := low_packing_upper hδ hδhi ht
  obtain ⟨TP,_hTP4,hP⟩ := hPrime t ht
  obtain ⟨TQ,_hTQ4,hQ⟩ := weighted_prime_quadrature ht
  have hgap : 0 < truncatedSixthLowerAlpha-(1/15 : ℝ) := by norm_num [truncatedSixthLowerAlpha]
  obtain ⟨TH,_hTH4,hH⟩ := mesh_small (lt_min ht hgap)
  obtain ⟨TI,_hTI4,hLi⟩ := trueLi_upper ht
  refine ⟨max TL (max TP (max TQ (max TH TI))),hTL4.trans (le_max_left _ _),?_⟩
  intro N hN he r
  have hNL : TL ≤ N := (le_max_left _ _).trans hN
  have htail : max TP (max TQ (max TH TI)) ≤ N := (le_max_right _ _).trans hN
  have hNP : TP ≤ N := (le_max_left _ _).trans htail
  have htail' : max TQ (max TH TI) ≤ N := (le_max_right _ _).trans htail
  have hNQ : TQ ≤ N := (le_max_left _ _).trans htail'
  have htail'' : max TH TI ≤ N := (le_max_right _ _).trans htail'
  have hNH : TH ≤ N := (le_max_left _ _).trans htail''
  have hNI : TI ≤ N := (le_max_right _ _).trans htail''
  have hN4 := hTL4.trans hNL
  have hN2 : 2 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlog := log_pos hNr
  let Δ := 1+log (N : ℝ)^(-4 : ℝ)
  have hpΔ : 0 < log (N : ℝ)^(-4 : ℝ) := rpow_pos_of_pos hlog _
  have hΔ : 1 < Δ := by dsimp [Δ]; linarith
  have hΔlo : 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ := le_rfl
  have hΔhi : Δ < 1+2*log (N : ℝ)^(-4 : ℝ) := by dsimp [Δ]; linarith
  have hmesh := hH N hNH Δ hΔlo hΔhi
  have hmesh_t : gamma5GainStep N Δ ≤ t := hmesh.trans (min_le_left _ _)
  have hmesh_gap : gamma5GainStep N Δ ≤ truncatedSixthLowerAlpha-1/15 :=
    hmesh.trans (min_le_right _ _)
  have hstart := packing_start_bounds hN2 hδhi hΔ
  have ha : 1/15 ≤ packingStart N δ Δ := by linarith [hstart.1]
  have hαb : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hab : packingStart N δ Δ ≤ (1/2-δ)/2 := hstart.2.le.trans hαb
  have hb : (1/2-δ)/2 ≤ 1/3 := by linarith
  have hpack := hP N hNP δ t Δ (packingStart N δ Δ) (packingSize N δ Δ)
    hδ.le hδhi ht.le hΔ ha (by rw [packing_endpoint]; exact hb)
  rw [packing_endpoint] at hpack
  have hquad := hQ N hNQ δ (packingStart N δ Δ) ((1/2-δ)/2)
    hδ.le hδhi ha hab hb
  have hover := hOver δ (packingStart N δ Δ) (gamma5GainStep N Δ)
    hδ.le hδhi ha hstart.2.le (by linarith [hstart.1])
  have hbracket : (∑ p ∈ primesIcc ((N : ℝ)^packingStart N δ Δ) ((N : ℝ)^((1/2-δ)/2)),
      weight δ (log p/log N)/(p : ℝ)) +
      50*(L*gamma5GainStep N Δ/truncatedSixthLowerAlpha+t) ≤ I+B*t := by
    have hfirst : (∑ p ∈ primesIcc ((N : ℝ)^packingStart N δ Δ) ((N : ℝ)^((1/2-δ)/2)),
        weight δ (log p/log N)/(p : ℝ)) ≤ I+15*M*gamma5GainStep N Δ+t := by
      dsimp [I]
      linarith [(abs_lt.mp hquad).2]
    have hpayM := mul_le_mul_of_nonneg_left hmesh_t (show 0 ≤ 15*M by positivity)
    have hpayL := mul_le_mul_of_nonneg_left hmesh_t (div_nonneg hL.le hα.le)
    have heq : I+B*t = I+15*M*t+t+50*(L*t/truncatedSixthLowerAlpha+t) := by
      dsimp [B]
      ring
    rw [heq]
    simp only [div_mul_eq_mul_div] at hpayL
    linarith only [hfirst,hpayM,hpayL]
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast hN2)
  have hnorm0 : 0 ≤ 4*logarithmicIntegral N*wuSingularSeries N/log N := by positivity
  have hscale : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    positivity
  have hnorm : 4*logarithmicIntegral N*wuSingularSeries N/log N ≤
      4*(1+t)*truncatedSixthMassScale N := by
    calc
      _ = logarithmicIntegral N*(4*wuSingularSeries N/log N) := by ring
      _ ≤ ((1+t)*(N : ℝ)/log N)*(4*wuSingularSeries N/log N) :=
        mul_le_mul_of_nonneg_right (hLi N hNI) (by positivity)
      _ = _ := by unfold truncatedSixthMassScale; ring
  have hpositive : 0 ≤ I+B*t := add_nonneg hI (mul_nonneg hB ht.le)
  calc
    lowCount N δ r ≤ packingMass N δ t Δ (packingStart N δ Δ) (packingSize N δ Δ) :=
      hLow N hNL he Δ hΔlo hΔhi r
    _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*(1+t)*
        ((∑ p ∈ primesIcc ((N : ℝ)^packingStart N δ Δ) ((N : ℝ)^((1/2-δ)/2)),
          weight δ (log p/log N)/(p : ℝ)) +
          50*(L*gamma5GainStep N Δ/truncatedSixthLowerAlpha+t)) := hpack
    _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*(1+t)*(I+B*t) :=
      mul_le_mul_of_nonneg_left hbracket (mul_nonneg hnorm0 (by positivity))
    _ ≤ (4*(1+t)*truncatedSixthMassScale N)*(1+t)*(I+B*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) hpositive
    _ = (4*(1+t)^2*(I+B*t))*truncatedSixthMassScale N := by ring
    _ ≤ (4*I+ε)*truncatedSixthMassScale N := mul_le_mul_of_nonneg_right hbudget hscale

end Wu2008DoubleSieve.SingleUpperLowEndpoint

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperClassicalAssembly

namespace Wu2008DoubleSieve.SingleUpperClassicalAssembly

open Real MeasureTheory SingleUpperCounts SingleUpperSplice SingleUpperQuadrature

open SingleUpperClassicalLimit SingleUpperLowEndpoint SingleUpperHighQuadrature

open scoped Classical Topology

theorem classical_integral_split {δ r : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100)
    (hrlo : (1/2-δ)/2 ≤ r) (hrhi : r ≤ 1/3) :
    4*(∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t) +
      4*(∫ t in ((1/2-δ)/2)..r, weight δ t/t) = Gdelta δ r := by
  have ha : (1/15 : ℝ) ≤ truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hab : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hb : (1/2-δ)/2 ≤ 1/3 := hrlo.trans hrhi
  have hi1 := density_integrable hδ hδhi ha hab hb
  have hi2 := density_integrable hδ hδhi (ha.trans hab) hrlo hrhi
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  unfold Gdelta
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [weight, div_div, mul_comm]

theorem actual_Gdelta_upper {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, (1/2-δ)/2 ≤ r → r ≤ 1/3 →
        (U N r : ℝ) ≤ (Gdelta δ r+ε)*truncatedSixthMassScale N := by
  obtain ⟨TL,hTL,hL⟩ := lowCount_classical_upper hδ hδhi (half_pos hε)
  obtain ⟨TH,_hTH,hH⟩ := actual_high_classical_upper hδ hδhi (half_pos hε)
  refine ⟨max TL TH,hTL.trans (le_max_left _ _),?_⟩
  intro N hN he r hrlo hrhi
  have hl := hL N ((le_max_left _ _).trans hN) he r
  have hh := hH N ((le_max_right _ _).trans hN) he r hrlo hrhi
  have hs := classical_integral_split hδ.le hδhi hrlo hrhi
  rw [count_split]
  change lowCount N δ r + highCount N δ r ≤ _
  calc
    _ ≤ (4*(∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), weight δ t/t)+ε/2)*truncatedSixthMassScale N +
        (4*(∫ t in ((1/2-δ)/2)..r, weight δ t/t)+ε/2)*truncatedSixthMassScale N := add_le_add hl hh
    _ = _ := by rw [← hs]; ring

theorem original_endpoint_bounds {δ : ℝ} (hδ : 0 ≤ δ) :
    (1/2-δ)/2 ≤ (1/3 : ℝ) ∧
    (1/2-δ)/2 ≤ truncatedSixthLowerSigma ∧ truncatedSixthLowerSigma ≤ 1/3 := by
  norm_num [truncatedSixthLowerSigma, truncatedSixthLowerAlpha] at *
  constructor <;> linarith

theorem original_third_fourth_Glin_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (U N (1/3) : ℝ) + (U N truncatedSixthLowerSigma : ℝ) ≤
        (Glin (1/3)+Glin truncatedSixthLowerSigma+ε)*truncatedSixthMassScale N := by
  obtain ⟨δ,hδ,hδhi,hclose⟩ := choose_common_delta (half_pos hε)
  obtain ⟨T,hT,h⟩ := actual_Gdelta_upper hδ hδhi (show 0 < ε/4 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN he
  have hb := original_endpoint_bounds hδ.le
  have h1 := h N hN he (1/3) hb.1 le_rfl
  have h2 := h N hN he truncatedSixthLowerSigma hb.2.1 hb.2.2
  have hN4 := hT.trans hN
  have hscale : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    have := (wuSingularSeries_pos N (by omega)).le
    positivity
  have hpaid := mul_le_mul_of_nonneg_right hclose.le hscale
  nlinarith [add_le_add h1 h2]

end Wu2008DoubleSieve.SingleUpperClassicalAssembly

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenSignedLower

namespace Wu2008DoubleSieve.TruncatedElevenSignedLower

open Finset Real

open SingleUpperCounts SingleUpperClassicalLimit

open scoped Classical

theorem ninth_cutoffs_literal (N : ℕ) :
    ninthProfileW N = (N : ℝ)^truncatedSixthLowerBeta ∧
    ninthProfileU N = (N : ℝ)^truncatedSixthLowerSigma := by
  constructor <;> rfl

theorem first_six_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) := by
  obtain ⟨TP, hTP, hP⟩ := first_second_fifth_sixth_actual_lower (half_pos hε)
  obtain ⟨TS, _hTS, hS⟩ :=
    SingleUpperClassicalAssembly.original_third_fourth_Glin_upper (half_pos hε)
  refine ⟨max TP TS, hTP.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hp := hP N ((le_max_left _ _).trans hN) he
  have hs := hS N ((le_max_right _ _).trans hN) he
  unfold truncatedSixthMassScale at hs
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (Glin (1/3) + Glin truncatedSixthLowerSigma + ε/2)*
          (wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ _ := by linarith only [hp, hs]

theorem original_ninth_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (variableS3Main N ((N : ℝ)^truncatedSixthLowerBeta)
        ((N : ℝ)^truncatedSixthLowerSigma) : ℝ) ≤
      (8*J9 + ε)*wuSingularSeries N*N/log N^(2 : ℕ) := by
  obtain ⟨T, hT, h⟩ := variableS3Main_upper_F9 hε
  refine ⟨T, hT, ?_⟩
  intro N hN he
  simpa only [(ninth_cutoffs_literal N).1, (ninth_cutoffs_literal N).2] using h N hN he

theorem first_six_sub_ninth_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 - ε)*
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
  obtain ⟨T6, _hT6, h6⟩ := first_six_actual_lower (half_pos hε)
  obtain ⟨T9, hT9, h9⟩ := original_ninth_upper (half_pos hε)
  refine ⟨max T6 T9, hT9.trans (le_max_right _ _), ?_⟩
  intro N hN he
  have hs := h6 N ((le_max_left _ _).trans hN) he
  have hn := h9 N ((le_max_right _ _).trans hN) he
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (8*J9 + ε/2)*wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := sub_le_sub hs hn

theorem truncated_expression_literal (N : ℕ) (z w u v V : ℝ) :
    truncatedSixthExpression N z w u v V =
      3*sieveCount N 1 N z + sieveCount N 1 N w +
        (∑ c ∈ primeWindow N z w, ∑ b ∈ primeWindow N z (c : ℝ),
          sieveCount N (b*c) N z) + truncatedSixthMass N z w u V -
        (∑ p ∈ primeWindow N z v, sieveCount N p N z) -
        (∑ p ∈ primeWindow N z u, sieveCount N p N z) -
        variableS3Main N w u - 2*lowerS2 N w u - lowerS3 N z v -
        (∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) -
        ∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ) := by
  unfold truncatedSixthExpression fourModulusQuotientEleven finiteElevenExpression
  rw [truncatedSixth_full_eq_original]
  unfold lowerS2 lowerS3 variableS3Main
  ring

theorem fixed_expression_literal (N : ℕ) :
    let z := (N : ℝ)^truncatedSixthLowerAlpha
    let w := (N : ℝ)^truncatedSixthLowerBeta
    let u := (N : ℝ)^truncatedSixthLowerSigma
    let v := (N : ℝ)^(1/3 : ℝ)
    let V := (N : ℝ)^truncatedSixthLowerLambda
    (truncatedSixthFixedExpression N : ℝ) =
      3*(sieveCount N 1 N z : ℝ) + (sieveCount N 1 N w : ℝ) +
        (fifthPairCount N : ℝ) + (truncatedSixthMass N z w u V : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) -
        (variableS3Main N w u : ℝ) - 2*(lowerS2 N w u : ℝ) -
        (lowerS3 N z v : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) := by
  dsimp only
  have h := congrArg (fun a : ℤ => (a : ℝ))
    (truncated_expression_literal N ((N : ℝ)^truncatedSixthLowerAlpha)
      ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
      ((N : ℝ)^(1/3 : ℝ)) ((N : ℝ)^truncatedSixthLowerLambda))
  simpa only [truncatedSixthFixedExpression, truncatedSixthLowerAlpha,
    truncatedSixthLowerBeta, truncatedSixthLowerSigma, truncatedSixthLowerLambda,
    fifthPairCount, U, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_sum] using h

theorem truncated_fixed_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let u := (N : ℝ)^truncatedSixthLowerSigma
      let v := (N : ℝ)^(1/3 : ℝ)
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*(lowerS2 N w u : ℝ) - (lowerS3 N z v : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T, hT, h⟩ := first_six_sub_ninth_actual_lower hε
  refine ⟨T, hT, ?_⟩
  intro N hN he
  dsimp only
  rw [fixed_expression_literal]
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
    (sub_le_sub_right (h N hN he) _) _) _) _

end Wu2008DoubleSieve.TruncatedElevenSignedLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedFourPhysical

namespace Wu2008DoubleSieve.TruncatedFourPhysical

open Finset Real

open scoped Classical

abbrev Quad := ℕ × ℕ × ℕ × ℕ

abbrev Label := Σ _ : Quad, ℕ

noncomputable def raw (N : ℕ) (S : Finset Quad) : Finset Label :=
  S.sigma fun t => sieveCarrier N (fourModulusProduct t) N t.2.1

noncomputable def physical (N : ℕ) (S : Finset Quad) : Finset Label :=
  S.sigma fun t => (range (N+1)).filter fun n =>
    1 < n ∧ LiLiuPrereqBuchstab.Rough (t.2.1 : ℝ) n ∧
      fourModulusProduct t*n < N ∧ (N-fourModulusProduct t*n).Prime

noncomputable def exceptional (N : ℕ) (S : Finset Quad) : Finset Label :=
  (raw N S).filter fun x => x.2 ∣ N ∨ N-x.2 = fourModulusProduct x.1

noncomputable def good (N : ℕ) (S : Finset Quad) : Finset Label :=
  (raw N S).filter fun x => ¬(x.2 ∣ N ∨ N-x.2 = fourModulusProduct x.1)

def switch (N : ℕ) (x : Label) : Label :=
  ⟨x.1, (N-x.2)/fourModulusProduct x.1⟩

theorem raw_mem {N : ℕ} {S : Finset Quad} {x : Label} (hx : x ∈ raw N S) :
    x.1 ∈ S ∧ x.2 ≤ N ∧ x.2.Prime ∧ fourModulusProduct x.1 ∣ N-x.2 ∧
      Sifted N ((N-x.2)/fourModulusProduct x.1) x.1.2.1 := by
  simpa only [raw, mem_sigma, sieveCarrier, mem_filter, mem_range,
    Nat.lt_succ_iff, and_assoc] using hx

theorem prime_lt_even {N p : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hp : p.Prime) (hpN : p ≤ N) : p < N := by
  rcases hp.eq_two_or_odd with h | h
  · omega
  · have hn := he.two_dvd
    have hm := Nat.mod_eq_zero_of_dvd hn
    omega

theorem quotient_rough {N D p : ℕ} {b : ℝ} (hpN : p ≤ N)
    (hd : D ∣ N-p) (hs : Sifted N ((N-p)/D) b) (hp : p.Prime)
    (hgood : ¬p ∣ N) : LiLiuPrereqBuchstab.Rough b ((N-p)/D) := by
  intro q hq hqn
  by_contra h
  have hqD : q ∣ N-p := by
    rw [← Nat.mul_div_cancel' hd]
    exact dvd_mul_of_dvd_right hqn D
  have hqcop : q.Coprime N := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hqN
    have hqp : q ∣ p := by
      have := Nat.dvd_sub hqN hqD
      simpa only [Nat.sub_sub_self hpN] using this
    have heq := (Nat.dvd_prime hp).mp hqp
    rcases heq with heq | heq
    · exact hq.ne_one heq
    · subst q
      exact hgood hqN
  exact hs q hq hqcop (lt_of_not_ge h) hqn

theorem domain_product_pos {N : ℕ} {z w V : ℝ} {t : Quad}
    (ht : t ∈ fourModulusDomain N z w V) : 0 < fourModulusProduct t := by
  rcases t with ⟨a,b,c,d⟩
  obtain ⟨ha,_,_,hb,_,hc,_,hd,_⟩ := fourModulusDomain_labels ht
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos

theorem good_maps {N : ℕ} {S : Finset Quad}
    (hN : 4 ≤ N) (he : Even N) :
    Set.MapsTo (switch N) (good N S) (physical N S) := by
  intro x hx
  obtain ⟨hx,hxgood⟩ := mem_filter.mp hx
  obtain ⟨ht,hpN,hp,hd,hs⟩ := raw_mem hx
  have hlt := prime_lt_even hN he hp hpN
  have hmul := Nat.mul_div_cancel' hd
  have hnpos : 0 < (N-x.2)/fourModulusProduct x.1 := by
    by_contra h
    have hz : (N-x.2)/fourModulusProduct x.1 = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, mul_zero] at hmul
    omega
  have hn1 : (N-x.2)/fourModulusProduct x.1 ≠ 1 := by
    intro hn
    rw [hn, mul_one] at hmul
    exact hxgood (Or.inr hmul.symm)
  change switch N x ∈ physical N S
  dsimp only [switch]
  apply mem_sigma.mpr
  refine ⟨ht, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  · change 1 < (N-x.2)/fourModulusProduct x.1 ∧ _
    refine ⟨by omega, quotient_rough hpN hd hs hp (fun h => hxgood (Or.inl h)), ?_, ?_⟩
    · rw [hmul]
      exact Nat.sub_lt (by omega) hp.pos
    · rw [hmul, Nat.sub_sub_self hpN]
      exact hp

theorem switch_inj {N : ℕ} {S : Finset Quad} :
    Set.InjOn (switch N) (raw N S) := by
  rintro ⟨t,p⟩ hx ⟨u,q⟩ hy h
  have ht : t = u := congrArg Sigma.fst h
  subst u
  have hn : (N-p)/fourModulusProduct t = (N-q)/fourModulusProduct t := by
    simpa only [switch, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  obtain ⟨_,hp,_,hd,_⟩ := raw_mem hx
  obtain ⟨_,hq,_,he,_⟩ := raw_mem hy
  dsimp only at hp hq hd he
  have hh := congrArg (fun n => fourModulusProduct t*n) hn
  rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' he] at hh
  have : p = q := by omega
  subst q
  rfl

theorem raw_le_physical_exceptional {N : ℕ} {S : Finset Quad}
    (hN : 4 ≤ N) (he : Even N) :
    (raw N S).card ≤ (physical N S).card + (exceptional N S).card := by
  have hg : (good N S).card ≤ (physical N S).card :=
    card_le_card_of_injOn (switch N) (good_maps hN he)
      (switch_inj.mono (filter_subset _ _))
  have hh := card_filter_add_card_filter_not (s := raw N S)
    (p := fun x => x.2 ∣ N ∨ N-x.2 = fourModulusProduct x.1)
  change (exceptional N S).card + (good N S).card = (raw N S).card at hh
  omega

theorem source_cast (N : ℕ) (S : Finset Quad) :
    ((∑ t ∈ S, sieveCount N (fourModulusProduct t) N (t.2.1 : ℝ) : ℤ) : ℝ) =
      ((raw N S).card : ℝ) := by
  simp only [raw, card_sigma, sieveCount, Int.cast_sum, Int.cast_natCast, Nat.cast_sum]

end Wu2008DoubleSieve.TruncatedFourPhysical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedFourExceptions

namespace Wu2008DoubleSieve.TruncatedFourPhysical

open Finset Real

open scoped Classical

noncomputable def exceptionalOutputs (N : ℕ) (X : ℝ) : Finset ℕ :=
  N.primeFactors ∪ (Icc 1 ⌊X⌋₊).image (fun k => N-k)

theorem exceptional_maps {N : ℕ} {z w V X : ℝ} {S : Finset Quad}
    (hN : 4 ≤ N) (hS : S ⊆ fourModulusDomain N z w V)
    (hcap : ∀ t ∈ S, (fourModulusProduct t : ℝ) ≤ X) :
    Set.MapsTo (fun x : Label => x.2) (exceptional N S) (exceptionalOutputs N X) := by
  intro x hx
  obtain ⟨hx,hbad⟩ := mem_filter.mp hx
  obtain ⟨ht,hpN,hp,_,_⟩ := raw_mem hx
  apply mem_union.mpr
  rcases hbad with hb | hu
  · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp,hb,by omega⟩)
  · right
    apply mem_image.mpr
    refine ⟨fourModulusProduct x.1, mem_Icc.mpr ⟨?_, Nat.le_floor (hcap _ ht)⟩, ?_⟩
    · exact domain_product_pos (hS ht)
    · rw [← hu, Nat.sub_sub_self hpN]

theorem exceptionalOutputs_card {N : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    ((exceptionalOutputs N X).card : ℝ) ≤ sqrt N + 1 + X := by
  have hh : (exceptionalOutputs N X).card ≤ N.primeFactors.card + ⌊X⌋₊ := by
    calc
      _ ≤ N.primeFactors.card + ((Icc 1 ⌊X⌋₊).image (fun k => N-k)).card := card_union_le _ _
      _ ≤ N.primeFactors.card + (Icc 1 ⌊X⌋₊).card := Nat.add_le_add_left (card_image_le) _
      _ = _ := by rw [Nat.card_Icc]; omega
  have hr : ((exceptionalOutputs N X).card : ℝ) ≤ (N.primeFactors.card : ℝ) + ⌊X⌋₊ :=
    by exact_mod_cast hh
  exact hr.trans (add_le_add (primeFactors_card_le_sqrt_add_one N) (Nat.floor_le hX))

theorem exceptional_fibre {N p : ℕ} {κ w V : ℝ} {S : Finset Quad}
    (hN : 4 ≤ N) (he : Even N) (hκ : 0 < κ)
    (hS : S ⊆ fourModulusDomain N ((N : ℝ)^κ) w V) :
    (((exceptional N S).filter (fun x => x.2 = p)).card : ℝ) ≤ (1/κ)^4 := by
  let F := (exceptional N S).filter (fun x => x.2 = p)
  by_cases hF : F.Nonempty
  · obtain ⟨x,hx⟩ := hF
    obtain ⟨hx,hxp⟩ := mem_filter.mp hx
    obtain ⟨_,hpN,hp,_,_⟩ := raw_mem (mem_filter.mp hx).1
    rw [hxp] at hpN hp
    have hpLt := prime_lt_even hN he hp hpN
    have hinj : Set.InjOn (fun x : Label => x.1) F := by
      rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
      have hq := (mem_filter.mp hx).2
      have hr := (mem_filter.mp hy).2
      dsimp only at h hq hr
      subst u
      subst q
      subst r
      rfl
    have hmaps : Set.MapsTo (fun x : Label => x.1) F
        ((fourModulusDomain N ((N : ℝ)^κ) w V).filter
          (fun t => fourModulusProduct t ∣ N-p)) := by
      intro y hy
      obtain ⟨hy,hyp⟩ := mem_filter.mp hy
      obtain ⟨ht,_,_,hd,_⟩ := raw_mem (mem_filter.mp hy).1
      rw [hyp] at hd
      exact mem_filter.mpr ⟨hS ht,hd⟩
    have hc := card_le_card_of_injOn (fun x : Label => x.1) hmaps hinj
    exact (show (F.card : ℝ) ≤ _ by exact_mod_cast hc).trans
      (fourModulus_divisor_fibre_le (by omega) (Nat.sub_pos_of_lt hpLt)
        (Nat.sub_le _ _) hκ)
  · have hz : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hz, card_empty, Nat.cast_zero]
    positivity

theorem exceptional_bound {N : ℕ} {κ w V X : ℝ} {S : Finset Quad}
    (hN : 4 ≤ N) (he : Even N) (hκ : 0 < κ) (hX : 0 ≤ X)
    (hS : S ⊆ fourModulusDomain N ((N : ℝ)^κ) w V)
    (hcap : ∀ t ∈ S, (fourModulusProduct t : ℝ) ≤ X) :
    ((exceptional N S).card : ℝ) ≤ (1/κ)^4 * (sqrt N + 1 + X) := by
  have hc := card_eq_sum_card_fiberwise (exceptional_maps hN hS hcap)
  rw [hc, Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ exceptionalOutputs N X, (1/κ)^4 :=
      sum_le_sum (fun _ _ => exceptional_fibre hN he hκ hS)
    _ = (1/κ)^4 * ((exceptionalOutputs N X).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exceptionalOutputs_card hX) (by positivity)

end Wu2008DoubleSieve.TruncatedFourPhysical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedFourGeometry

namespace Wu2008DoubleSieve.TruncatedFourPhysical

open Finset Real

open scoped Classical

noncomputable def T10 (N : ℕ) : Finset Quad :=
  s3DistinctQuadruples N (orderedTriples (primeWindow N
    ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^truncatedSixthLowerBeta)))

noncomputable def T11 (N : ℕ) : Finset Quad :=
  s3Upsilon11Range N ((N : ℝ)^truncatedSixthLowerAlpha)
    ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerLambda)

noncomputable def Physical10 (N : ℕ) : Finset Label := physical N (T10 N)

noncomputable def Physical11 (N : ℕ) : Finset Label := physical N (T11 N)

noncomputable def Q10 (N : ℕ) : ℤ :=
  ∑ t ∈ T10 N, sieveCount N (fourModulusProduct t) N (t.2.1 : ℝ)

noncomputable def Q11 (N : ℕ) : ℤ :=
  ∑ t ∈ T11 N, sieveCount N (fourModulusProduct t) N (t.2.1 : ℝ)

theorem physical_mem {N n : ℕ} {S : Finset Quad} {t : Quad}
    (hD : 0 < fourModulusProduct t) :
    (⟨t,n⟩ : Label) ∈ physical N S ↔ t ∈ S ∧ 1 < n ∧
      LiLiuPrereqBuchstab.Rough (t.2.1 : ℝ) n ∧
      fourModulusProduct t*n < N ∧ (N-fourModulusProduct t*n).Prime := by
  simp only [physical, mem_sigma, mem_filter, mem_range]
  constructor
  · rintro ⟨ht,_,hn,hr,hlt,hp⟩
    exact ⟨ht,hn,hr,hlt,hp⟩
  · rintro ⟨ht,hn,hr,hlt,hp⟩
    exact ⟨ht, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left n hD).trans hlt.le),hn,hr,hlt,hp⟩

theorem T10_sub (N : ℕ) : T10 N ⊆ fourModulusDomain N
    ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^truncatedSixthLowerBeta)
    ((N : ℝ)^truncatedSixthLowerLambda) := subset_union_left

theorem T11_sub (N : ℕ) : T11 N ⊆ fourModulusDomain N
    ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^truncatedSixthLowerBeta)
    ((N : ℝ)^truncatedSixthLowerLambda) := subset_union_right

theorem tenth_strict_cap {N : ℕ} {z w : ℝ} {t : Quad}
    (ht : t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w))) :
    (fourModulusProduct t : ℝ) < w^4 := by
  rcases t with ⟨a,b,c,d⟩
  obtain ⟨ha,_,_,hb,_,hc,_,hd,_,hdw,hab,hbc,hcd⟩ := mem_s3_first_quadruples.mp ht
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hcd' : (c : ℝ) < d := by exact_mod_cast hcd
  have haw := hab'.trans (hbc'.trans (hcd'.trans hdw))
  have hbw := hbc'.trans (hcd'.trans hdw)
  have hcw := hcd'.trans hdw
  calc
    _ = (a : ℝ)*b*c*d := by simp only [fourModulusProduct, Nat.cast_mul]
    _ < w*w*w*w := by gcongr
    _ = w^4 := by ring

theorem eleventh_strict_cap {N : ℕ} {z w V : ℝ} {t : Quad}
    (ht : t ∈ s3Upsilon11Range N z w V) :
    (fourModulusProduct t : ℝ) < w^2*V := by
  rcases t with ⟨a,b,c,d⟩
  obtain ⟨ha,_,_,hb,_,hc,_,hd,_,hab,hbc,hcw,_,_⟩ := mem_s3Upsilon11Range.mp ht
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have haw := hab'.trans (hbc'.trans hcw)
  have hbw := hbc'.trans hcw
  have hcd := fourModulus_moving_bound ht
  calc
    _ = (a : ℝ)*b*((c : ℝ)*d) := by simp only [fourModulusProduct, Nat.cast_mul]; ring
    _ < w*w*V := by gcongr
    _ = w^2*V := by ring

theorem fixed_exponents :
    0 < truncatedSixthLowerAlpha ∧
    4*truncatedSixthLowerBeta ≤ 1-truncatedSixthLowerAlpha ∧
    2*truncatedSixthLowerBeta+truncatedSixthLowerLambda ≤ 1-truncatedSixthLowerAlpha ∧
    (1/2 : ℝ) ≤ 1-truncatedSixthLowerAlpha := by
  norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerBeta, truncatedSixthLowerLambda]

theorem T10_cap {N : ℕ} (hN : 1 ≤ N) {t : Quad} (ht : t ∈ T10 N) :
    (fourModulusProduct t : ℝ) ≤ (N : ℝ)^(1-truncatedSixthLowerAlpha) := by
  apply (tenth_strict_cap ht).le.trans
  calc
    _ = (N : ℝ)^(4*truncatedSixthLowerBeta) := by
      rw [mul_comm (4 : ℝ), rpow_mul (Nat.cast_nonneg N)]
      norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) fixed_exponents.2.1

theorem T11_cap {N : ℕ} (hN : 1 ≤ N) {t : Quad} (ht : t ∈ T11 N) :
    (fourModulusProduct t : ℝ) ≤ (N : ℝ)^(1-truncatedSixthLowerAlpha) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (eleventh_strict_cap ht).le.trans
  calc
    _ = (N : ℝ)^(2*truncatedSixthLowerBeta+truncatedSixthLowerLambda) := by
      rw [rpow_add hN0, mul_comm (2 : ℝ), rpow_mul hN0.le]
      norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) fixed_exponents.2.2.1

theorem Physical10_mem (N : ℕ) (t : Quad) (n : ℕ) :
    (⟨t,n⟩ : Label) ∈ Physical10 N ↔ t ∈ T10 N ∧ 1 < n ∧
      LiLiuPrereqBuchstab.Rough (t.2.1 : ℝ) n ∧
      fourModulusProduct t*n < N ∧ (N-fourModulusProduct t*n).Prime := by
  by_cases ht : t ∈ T10 N
  · exact physical_mem (domain_product_pos (T10_sub N ht))
  · simp [Physical10, physical, ht]

theorem Physical11_mem (N : ℕ) (t : Quad) (n : ℕ) :
    (⟨t,n⟩ : Label) ∈ Physical11 N ↔ t ∈ T11 N ∧ 1 < n ∧
      LiLiuPrereqBuchstab.Rough (t.2.1 : ℝ) n ∧
      fourModulusProduct t*n < N ∧ (N-fourModulusProduct t*n).Prime := by
  by_cases ht : t ∈ T11 N
  · exact physical_mem (domain_product_pos (T11_sub N ht))
  · simp [Physical11, physical, ht]

end Wu2008DoubleSieve.TruncatedFourPhysical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedFourPayment

namespace Wu2008DoubleSieve.TruncatedFourPhysical

open Finset Real Filter

open scoped Classical

theorem root_and_one_power {N : ℕ} (hN : 1 ≤ N) :
    sqrt N + 1 + (N : ℝ)^(1-truncatedSixthLowerAlpha) ≤
      3*(N : ℝ)^(1-truncatedSixthLowerAlpha) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hroot : sqrt N ≤ (N : ℝ)^(1-truncatedSixthLowerAlpha) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hNr fixed_exponents.2.2.2
  have hone := one_le_rpow hNr (show 0 ≤ 1-truncatedSixthLowerAlpha by
    linarith [fixed_exponents.2.2.2])
  linarith

theorem all_exceptional_power {N : ℕ} (hN : 4 ≤ N) (he : Even N) :
    ((exceptional N (T10 N)).card : ℝ) + (exceptional N (T11 N)).card ≤
      6/truncatedSixthLowerAlpha^4 * (N : ℝ)^(1-truncatedSixthLowerAlpha) := by
  have hX : 0 ≤ (N : ℝ)^(1-truncatedSixthLowerAlpha) := rpow_nonneg (Nat.cast_nonneg N) _
  have h10 := exceptional_bound hN he fixed_exponents.1 hX (T10_sub N)
    (fun _ ht => T10_cap (by omega) ht)
  have h11 := exceptional_bound hN he fixed_exponents.1 hX (T11_sub N)
    (fun _ ht => T11_cap (by omega) ht)
  calc
    _ ≤ (1/truncatedSixthLowerAlpha)^4 *
        (sqrt N + 1 + (N : ℝ)^(1-truncatedSixthLowerAlpha)) +
      (1/truncatedSixthLowerAlpha)^4 *
        (sqrt N + 1 + (N : ℝ)^(1-truncatedSixthLowerAlpha)) := add_le_add h10 h11
    _ = (2*(1/truncatedSixthLowerAlpha)^4) *
        (sqrt N + 1 + (N : ℝ)^(1-truncatedSixthLowerAlpha)) := by ring
    _ ≤ (2*(1/truncatedSixthLowerAlpha)^4) *
        (3*(N : ℝ)^(1-truncatedSixthLowerAlpha)) :=
      mul_le_mul_of_nonneg_left (root_and_one_power (by omega)) (by positivity)
    _ = _ := by ring

theorem all_exceptional_payment {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      2 ≤ (N : ℝ)^truncatedSixthLowerAlpha ∧
      ((exceptional N (T10 N)).card : ℝ) + (exceptional N (T11 N)).card ≤
        ε*wuSingularSeries N*N/log N^(2 : ℕ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (fourModulus_power_budget fixed_exponents.1 (show 0 < ε/3 by positivity))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  obtain ⟨hN4,hcut,hpay⟩ := hT N ((le_max_right _ _).trans hN)
  refine ⟨hcut, (all_exceptional_power hN4 he).trans ?_⟩
  calc
    _ = 3*(2/truncatedSixthLowerAlpha^4 * (N : ℝ)^(1-truncatedSixthLowerAlpha)) := by ring
    _ ≤ 3*((ε/3)*wuSingularSeries N*N/log N^(2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hpay (by norm_num)
    _ = _ := by ring

theorem original_pair_finite {N : ℕ} (hN : 4 ≤ N) (he : Even N) :
    (Q10 N : ℝ) + (Q11 N : ℝ) ≤ (Physical10 N).card + (Physical11 N).card +
      ((exceptional N (T10 N)).card : ℝ) + (exceptional N (T11 N)).card := by
  unfold Q10 Q11
  rw [source_cast, source_cast]
  have h10 := raw_le_physical_exceptional (S := T10 N) hN he
  have h11 := raw_le_physical_exceptional (S := T11 N) hN he
  have hh : (raw N (T10 N)).card + (raw N (T11 N)).card ≤
      (Physical10 N).card + (Physical11 N).card +
      (exceptional N (T10 N)).card + (exceptional N (T11 N)).card := by
    unfold Physical10 Physical11
    omega
  exact_mod_cast hh

theorem original_tenth_eleventh_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (Q10 N : ℝ) + (Q11 N : ℝ) ≤ (Physical10 N).card + (Physical11 N).card +
        ε*wuSingularSeries N*N/log N^(2 : ℕ) := by
  obtain ⟨T,hT,hpay⟩ := all_exceptional_payment hε
  refine ⟨T,hT,?_⟩
  intro N hN he
  have hfinite := original_pair_finite (hT.trans hN) he
  have hp := (hpay N hN he).2
  linarith only [hfinite,hp]

theorem original_sums_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let V := (N : ℝ)^truncatedSixthLowerLambda
      ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
        sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ) : ℤ) : ℝ) +
      ((∑ t ∈ s3Upsilon11Range N z w V,
        sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ) : ℤ) : ℝ) ≤
      (Physical10 N).card + (Physical11 N).card + ε*wuSingularSeries N*N/log N^(2 : ℕ) :=
  original_tenth_eleventh_upper hε

end Wu2008DoubleSieve.TruncatedFourPhysical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughClosedMass

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Finset Real LiLiuPrereqBuchstab TruncatedFourPhysical

open scoped Classical

noncomputable section

abbrev alpha : ℝ := truncatedSixthLowerAlpha

abbrev beta : ℝ := truncatedSixthLowerBeta

abbrev lam : ℝ := truncatedSixthLowerLambda

private def wu1137_flatten : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ↪ Quad where
  toFun s := (s.1, s.2.1, s.2.2.1, s.2.2.2)
  inj' := by rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ he; simpa using he

noncomputable def labels (N : ℕ) (lower upper : ℕ → ℝ) : Finset Quad :=
  ((primesIcc ((N : ℝ)^alpha) ((N : ℝ)^beta)).sigma fun a =>
    (primesIcc a ((N : ℝ)^beta)).sigma fun b =>
      (primesIcc b ((N : ℝ)^beta)).sigma fun c =>
        primesIcc (lower c) (upper c)).map wu1137_flatten

noncomputable def labels10 (N : ℕ) : Finset Quad :=
  labels N (fun c => c) (fun _ => (N : ℝ)^beta)

noncomputable def labels11 (N : ℕ) : Finset Quad :=
  labels N (fun _ => (N : ℝ)^beta) (fun c => (N : ℝ)^lam / c)

noncomputable def cofactor (N : ℕ) (q : Quad) : Finset ℕ :=
  (roughNumbers ((N : ℝ) / fourModulusProduct q) q.2.1).erase 1

noncomputable def mass (N : ℕ) (S : Finset Quad) : ℝ :=
  ∑ q ∈ S, ((cofactor N q).card : ℝ)

noncomputable def rawMass10 (N : ℕ) : ℝ := mass N (labels10 N)

noncomputable def rawMass11 (N : ℕ) : ℝ := mass N (labels11 N)

noncomputable def strictFibre (N : ℕ) (q : Quad) : Finset ℕ :=
  (range (N+1)).filter fun n => 1 < n ∧ Rough (q.2.1 : ℝ) n ∧
    fourModulusProduct q*n < N

theorem mem_labels {N a b c d : ℕ} {l u : ℕ → ℝ} :
    (a,b,c,d) ∈ labels N l u ↔
    a ∈ primesIcc ((N : ℝ)^alpha) ((N : ℝ)^beta) ∧
    b ∈ primesIcc a ((N : ℝ)^beta) ∧
    c ∈ primesIcc b ((N : ℝ)^beta) ∧ d ∈ primesIcc (l c) (u c) := by
  have hflatten (w x y z : ℕ) : wu1137_flatten ⟨w, x, y, z⟩ = (w, x, y, z) := rfl
  simp [labels, hflatten, Prod.mk.injEq, and_assoc]

theorem strictFibre_subset {N : ℕ} {q : Quad} (hD : 0 < fourModulusProduct q) :
    strictFibre N q ⊆ cofactor N q := by
  intro n hn
  obtain ⟨_,hn1,hr,hlt⟩ := mem_filter.mp hn
  apply mem_erase.mpr
  refine ⟨by omega, mem_roughNumbers.mpr ⟨by omega, ?_, hr⟩⟩
  apply (le_div_iff₀ (by exact_mod_cast hD : (0 : ℝ) < fourModulusProduct q)).mpr
  have hm : (fourModulusProduct q : ℝ)*n ≤ N := by exact_mod_cast hlt.le
  nlinarith

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughGeometry

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Finset Set Real LiLiuPrereqBuchstab TruncatedFourPhysical

open scoped Classical

noncomputable section

def coord (N p : ℕ) : ℝ := log (p : ℝ) / log (N : ℝ)

def parameter (x y z t : ℝ) : ℝ := (1-x-y-z-t)/y

def density (x y z t : ℝ) : ℝ := buchstab (parameter x y z t)/y

def clippedDensity (x y z t : ℝ) : ℝ := buchstab (max 2 (parameter x y z t))/y

def kernel (x y z t : ℝ) : ℝ := buchstab (parameter x y z t)/(x*y^2*z*t)

theorem fixed_geometry :
    (1/15 : ℝ) ≤ alpha ∧ 0 < alpha ∧ alpha ≤ beta ∧ beta ≤ 1/3 ∧
    6*beta < 1 ∧ 4*beta+lam < 1 ∧ 2*beta ≤ lam ∧ lam-alpha ≤ 1/3 := by
  norm_num [alpha, beta, lam, truncatedSixthLowerAlpha, truncatedSixthLowerBeta,
    truncatedSixthLowerLambda]

theorem coord_bounds {N p : ℕ} (hN : 1 < N) (hp : 0 < p) {v w : ℝ}
    (hv : (N : ℝ)^v ≤ p) (hw : (p : ℝ) ≤ (N : ℝ)^w) :
    coord N p ∈ Icc v w := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hl := log_le_log (rpow_pos_of_pos hN0 v) hv
  have hu := log_le_log hp0 hw
  rw [log_rpow hN0] at hl hu
  exact ⟨(le_div_iff₀ hlog).mpr hl, (div_le_iff₀ hlog).mpr hu⟩

theorem coord_mono {N a b : ℕ} (hN : 1 < N) (ha : 0 < a) (hab : a ≤ b) :
    coord N a ≤ coord N b := by
  apply div_le_div_of_nonneg_right
  · exact log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
  · exact (log_pos (by exact_mod_cast hN)).le

theorem ten_coordinates {N a b c d : ℕ} (hN : 1 < N)
    (hq : (a,b,c,d) ∈ labels10 N) :
    alpha ≤ coord N a ∧ coord N a ≤ coord N b ∧ coord N b ≤ coord N c ∧
    coord N c ≤ coord N d ∧ coord N d ≤ beta := by
  have hw : 0 ≤ (N : ℝ)^beta := rpow_nonneg (Nat.cast_nonneg N) _
  obtain ⟨ha,hb,hc,hd⟩ := mem_labels.mp hq
  obtain ⟨hpa,hla,hua⟩ := (mem_primesIcc hw).mp ha
  obtain ⟨hpb,hlab,hub⟩ := (mem_primesIcc hw).mp hb
  obtain ⟨hpc,hlbc,huc⟩ := (mem_primesIcc hw).mp hc
  obtain ⟨hpd,hlcd,hud⟩ := (mem_primesIcc hw).mp hd
  have hld := hla.trans (hlab.trans (hlbc.trans hlcd))
  exact ⟨(coord_bounds hN hpa.pos hla hua).1,
    coord_mono hN hpa.pos (by exact_mod_cast hlab),
    coord_mono hN hpb.pos (by exact_mod_cast hlbc),
    coord_mono hN hpc.pos (by exact_mod_cast hlcd),
    (coord_bounds hN hpd.pos hld hud).2⟩

theorem eleven_coordinates {N a b c d : ℕ} (hN : 1 < N)
    (hq : (a,b,c,d) ∈ labels11 N) :
    alpha ≤ coord N a ∧ coord N a ≤ coord N b ∧ coord N b ≤ coord N c ∧
    coord N c ≤ beta ∧ beta ≤ coord N d ∧ coord N d ≤ lam-coord N c := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hw : 0 ≤ (N : ℝ)^beta := rpow_nonneg (Nat.cast_nonneg N) _
  have hv : 0 ≤ (N : ℝ)^lam / c := div_nonneg (rpow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg c)
  obtain ⟨ha,hb,hc,hd⟩ := mem_labels.mp hq
  obtain ⟨hpa,hla,hua⟩ := (mem_primesIcc hw).mp ha
  obtain ⟨hpb,hlab,hub⟩ := (mem_primesIcc hw).mp hb
  obtain ⟨hpc,hlbc,huc⟩ := (mem_primesIcc hw).mp hc
  obtain ⟨hpd,hld,hud⟩ := (mem_primesIcc hv).mp hd
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hpc.pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hpd.pos
  have hlo := log_le_log (rpow_pos_of_pos hN0 beta) hld
  rw [log_rpow hN0] at hlo
  have hup := log_le_log hd0 hud
  rw [log_div (rpow_pos_of_pos hN0 lam).ne' hc0.ne', log_rpow hN0] at hup
  refine ⟨(coord_bounds hN hpa.pos hla hua).1,
    coord_mono hN hpa.pos (by exact_mod_cast hlab),
    coord_mono hN hpb.pos (by exact_mod_cast hlbc),
    (coord_bounds hN hpc.pos (hla.trans (hlab.trans hlbc)) huc).2,
    (le_div_iff₀ hlog).mpr hlo, ?_⟩
  dsimp [coord]
  apply (div_le_iff₀ hlog).mpr
  calc
    log (d : ℝ) ≤ lam*log N-log c := hup
    _ = (lam-log c/log N)*log N := by field_simp

theorem ten_parameter {x y z t : ℝ}
    (hx : alpha ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzt : z ≤ t) (ht : t ≤ beta) :
    2 ≤ parameter x y z t := by
  have hy : 0 < y := fixed_geometry.2.1.trans_le (hx.trans hxy)
  apply (le_div_iff₀ hy).mpr
  have hf := fixed_geometry.2.2.2.2.1
  linarith

theorem eleven_parameter {x y z t : ℝ}
    (hx : alpha ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ beta)
    (ht : t ≤ lam-z) : 2 ≤ parameter x y z t := by
  have hy : 0 < y := fixed_geometry.2.1.trans_le (hx.trans hxy)
  apply (le_div_iff₀ hy).mpr
  have hf := fixed_geometry.2.2.2.2.2.1
  linarith

theorem ten_clip_identity {x y z t : ℝ}
    (hx : alpha ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzt : z ≤ t) (ht : t ≤ beta) :
    clippedDensity x y z t = density x y z t := by
  simp only [clippedDensity, density, max_eq_right (ten_parameter hx hxy hyz hzt ht)]

theorem eleven_clip_identity {x y z t : ℝ}
    (hx : alpha ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ beta)
    (ht : t ≤ lam-z) : clippedDensity x y z t = density x y z t := by
  simp only [clippedDensity, density, max_eq_right (eleven_parameter hx hxy hyz hz ht)]

theorem kernel_identity (x y z t : ℝ) :
    density x y z t / (x*y*z*t) = kernel x y z t := by
  unfold density kernel
  rw [div_div]
  congr 1
  ring

theorem actual_parameters {N a b c d : ℕ} (hN : 1 < N)
    (hq : (a,b,c,d) ∈ labels10 N ∪ labels11 N) :
    alpha ≤ coord N b ∧
    2 ≤ parameter (coord N a) (coord N b) (coord N c) (coord N d) := by
  rcases mem_union.mp hq with ht | ht
  · obtain ⟨ha,hab,hbc,hcd,hd⟩ := ten_coordinates hN ht
    exact ⟨ha.trans hab, ten_parameter ha hab hbc hcd hd⟩
  · obtain ⟨ha,hab,hbc,hc,_,hd⟩ := eleven_coordinates hN ht
    exact ⟨ha.trans hab, eleven_parameter ha hab hbc hc hd⟩

theorem actual_low_window {N a b c d : ℕ} (hN : 1 < N)
    (hq : (a,b,c,d) ∈ labels10 N ∪ labels11 N) :
    coord N a ∈ Icc (1/15 : ℝ) (1/3) ∧ coord N b ∈ Icc (1/15 : ℝ) (1/3) ∧
    coord N c ∈ Icc (1/15 : ℝ) (1/3) ∧ coord N d ∈ Icc (1/15 : ℝ) (1/3) := by
  obtain ⟨hlo,_,_,hhi,_,_,_,hlam⟩ := fixed_geometry
  rcases mem_union.mp hq with ht | ht
  · obtain ⟨ha,hab,hbc,hcd,hd⟩ := ten_coordinates hN ht
    constructor
    · constructor <;> linarith
    constructor
    · constructor <;> linarith
    constructor <;> constructor <;> linarith
  · obtain ⟨ha,hab,hbc,hc,hbd,hd⟩ := eleven_coordinates hN ht
    constructor
    · constructor <;> linarith
    constructor
    · constructor <;> linarith
    constructor <;> constructor <;> linarith

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughUniformUpper

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Finset Set Real LiLiuPrereqBuchstab TruncatedFourPhysical

open scoped Classical

noncomputable section

def mainTerm (N : ℕ) (q : Quad) : ℝ :=
  density (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2) /
    fourModulusProduct q

def mainMass (N : ℕ) (S : Finset Quad) : ℝ := ∑ q ∈ S, mainTerm N q

def reciprocalMass (S : Finset Quad) : ℝ := ∑ q ∈ S, 1 / (fourModulusProduct q : ℝ)

theorem actual_primes_lower {N a b c d : ℕ}
    (hq : (a,b,c,d) ∈ labels10 N ∪ labels11 N) :
    a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ (N : ℝ)^alpha ≤ b := by
  have hw : 0 ≤ (N : ℝ)^beta := rpow_nonneg (Nat.cast_nonneg N) _
  have hv : 0 ≤ (N : ℝ)^lam / c := div_nonneg (rpow_nonneg (Nat.cast_nonneg N) _) (Nat.cast_nonneg c)
  rcases mem_union.mp hq with ht | ht
  · obtain ⟨ha,hb,hc,hd⟩ := mem_labels.mp ht
    obtain ⟨hpa,hla,_⟩ := (mem_primesIcc hw).mp ha
    obtain ⟨hpb,hlab,_⟩ := (mem_primesIcc hw).mp hb
    exact ⟨hpa,hpb,((mem_primesIcc hw).mp hc).1,((mem_primesIcc hw).mp hd).1,hla.trans hlab⟩
  · obtain ⟨ha,hb,hc,hd⟩ := mem_labels.mp ht
    obtain ⟨hpa,hla,_⟩ := (mem_primesIcc hw).mp ha
    obtain ⟨hpb,hlab,_⟩ := (mem_primesIcc hw).mp hb
    exact ⟨hpa,hpb,((mem_primesIcc hw).mp hc).1,((mem_primesIcc hv).mp hd).1,hla.trans hlab⟩

theorem log_ratio_identity {N a b c d : ℕ} (hN : 1 < N)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) :
    log ((N : ℝ) / fourModulusProduct (a,b,c,d)) / log (b : ℝ) =
    parameter (coord N a) (coord N b) (coord N c) (coord N d) := by
  have hn : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne_zero
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne_zero
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  simp only [fourModulusProduct, Nat.cast_mul]
  rw [log_div hN0 (by positivity), log_mul (by positivity : (a : ℝ)*b*c ≠ 0) hd0,
    log_mul (by positivity : (a : ℝ)*b ≠ 0) hc0, log_mul ha0 hb0]
  unfold parameter coord
  field_simp
  ring

theorem actual_size_range {N a b c d : ℕ} (hN : 1 < N)
    (hq : (a,b,c,d) ∈ labels10 N ∪ labels11 N) :
    (N : ℝ) / fourModulusProduct (a,b,c,d) ≤ N ∧
    (b : ℝ) ≤ (N : ℝ) / fourModulusProduct (a,b,c,d) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := actual_primes_lower hq
  have hD : 0 < fourModulusProduct (a,b,c,d) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos
  have hD1 : (1 : ℝ) ≤ fourModulusProduct (a,b,c,d) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < fourModulusProduct (a,b,c,d) := by exact_mod_cast hD
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have hlb : 0 < log (b : ℝ) := log_pos (by exact_mod_cast hb.one_lt)
  refine ⟨(div_le_iff₀ hD0).mpr (by nlinarith), ?_⟩
  have hu := (actual_parameters hN hq).2
  rw [← log_ratio_identity hN ha hb hc hd] at hu
  have hlog := (le_div_iff₀ hlb).mp hu
  apply (log_le_log_iff hb0 (div_pos hN0 hD0)).mp
  linarith

theorem pointwise_normalization {N a b c d : ℕ} (hN : 1 < N)
    (hq : (a,b,c,d) ∈ labels10 N ∪ labels11 N) (tau : ℝ) :
    (buchstab (log ((N : ℝ) / fourModulusProduct (a,b,c,d)) / log (b : ℝ))+tau) *
      ((N : ℝ) / fourModulusProduct (a,b,c,d)) / log (b : ℝ) =
    ((N : ℝ)/log N) *
      (mainTerm N (a,b,c,d) + (tau / coord N b) / fourModulusProduct (a,b,c,d)) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := actual_primes_lower hq
  rw [log_ratio_identity hN ha hb hc hd]
  have hn : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  have hlb : log (b : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hb.one_lt)).ne'
  unfold mainTerm density coord
  field_simp

theorem actual_pointwise_upper {tau : ℝ} (htau : 0 < tau) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ q ∈ labels10 N ∪ labels11 N,
      ((cofactor N q).card : ℝ) ≤ ((N : ℝ)/log N) *
        (mainTerm N q + (tau/alpha) / fourModulusProduct q) := by
  obtain ⟨T,hT,hbound⟩ := NonunitRoughUniform.uniform_upper fixed_geometry.2.1 htau
  refine ⟨T,hT,?_⟩
  rintro N hNT ⟨a,b,c,d⟩ hq
  have hN : 1 < N := by omega
  obtain ⟨ha,hb,hc,hd,hlower⟩ := actual_primes_lower hq
  obtain ⟨hxN,hbx⟩ := actual_size_range hN hq
  have hs := (hbound N hNT _ _ hxN hlower).2 hbx
  change ((cofactor N (a,b,c,d)).card : ℝ) ≤ _ at hs
  rw [pointwise_normalization hN hq tau] at hs
  apply hs.trans
  have hy := (actual_parameters hN hq).1
  have he := div_le_div_of_nonneg_left htau.le fixed_geometry.2.1 hy
  have hD : (0 : ℝ) ≤ fourModulusProduct (a,b,c,d) := Nat.cast_nonneg _
  have hscale : 0 ≤ (N : ℝ)/log N := div_nonneg (Nat.cast_nonneg N)
    (log_pos (by exact_mod_cast hN)).le
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right he hD) _) hscale

theorem actual_main_upper {tau : ℝ} (htau : 0 < tau) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
    rawMass10 N ≤ ((N : ℝ)/log N) *
      (mainMass N (labels10 N)+(tau/alpha)*reciprocalMass (labels10 N)) ∧
    rawMass11 N ≤ ((N : ℝ)/log N) *
      (mainMass N (labels11 N)+(tau/alpha)*reciprocalMass (labels11 N)) := by
  obtain ⟨T,hT,hbound⟩ := actual_pointwise_upper htau
  refine ⟨T,hT,?_⟩
  intro N hN
  have hs (S : Finset Quad) (hS : S ⊆ labels10 N ∪ labels11 N) :
      mass N S ≤ ((N : ℝ)/log N) * (mainMass N S+(tau/alpha)*reciprocalMass S) := by
    calc
      mass N S ≤ ∑ q ∈ S, ((N : ℝ)/log N) *
          (mainTerm N q + (tau/alpha)/fourModulusProduct q) :=
        sum_le_sum fun q hq => hbound N hN q (hS hq)
      _ = _ := by
        rw [← mul_sum]
        congr 1
        simp only [mainMass, reciprocalMass, sum_add_distrib, mul_sum, mul_one_div]
  exact ⟨hs _ subset_union_left, hs _ subset_union_right⟩

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourProfiles

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real

open scoped Classical

abbrev Index := ℕ × ℕ × ℕ × ℕ

def cofactor (t : Index) : ℕ := t.1 * t.2.1 * t.2.2.1 * t.2.2.2

noncomputable def z (N : ℕ) : ℝ := (N : ℝ)^truncatedSixthLowerAlpha

noncomputable def w (N : ℕ) : ℝ := (N : ℝ)^truncatedSixthLowerBeta

noncomputable def v (N : ℕ) : ℝ := (N : ℝ)^truncatedSixthLowerLambda

noncomputable def lower (N : ℕ) (eleven : Bool) (t : Index) : ℝ :=
  if eleven then max (t.2.2.1 : ℝ) ((⌈w N⌉ : ℤ) - 1 : ℝ) else t.2.2.1

noncomputable def cap (N : ℕ) (eleven : Bool) (t : Index) : ℝ :=
  if eleven then v N / t.2.2.1 else w N

noncomputable def upper (N : ℕ) (eleven : Bool) (t : Index) : ℝ :=
  min (((⌈cap N eleven t⌉ : ℤ) : ℝ) - 1) (ninthProfileUpper N (cofactor t))

noncomputable def base (N : ℕ) : Finset Index :=
  ((range (N+1)) ×ˢ (range (N+1)) ×ˢ (range (N+1)) ×ˢ (range (N+1))).filter
    fun t => t.1.Prime ∧ t.1.Coprime N ∧ z N ≤ t.1 ∧
      t.2.1.Prime ∧ t.2.1.Coprime N ∧ t.2.2.1.Prime ∧ t.2.2.1.Coprime N ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ (t.2.2.1 : ℝ) < w N ∧
      1 < t.2.2.2 ∧ LiLiuPrereqBuchstab.Rough (t.2.1 : ℝ) t.2.2.2

noncomputable def labels (N : ℕ) (eleven : Bool) : Finset Index :=
  (base N).filter fun t =>
    (omega3ProfilePrimes N (lower N eleven t) (upper N eleven t)).Nonempty

theorem strict_ceiling (x : ℝ) (d : ℕ) :
    (d : ℝ) ≤ (⌈x⌉ : ℤ) - 1 ↔ (d : ℝ) < x := by
  have h : (d : ℤ) ≤ ⌈x⌉ - 1 ↔ (d : ℤ) < ⌈x⌉ := by omega
  have hc : (d : ℝ) ≤ (⌈x⌉ : ℤ) - 1 ↔ (d : ℤ) ≤ ⌈x⌉ - 1 := by
    constructor <;> intro hh <;> exact_mod_cast hh
  rw [hc, h, Int.lt_ceil]
  norm_cast

theorem closed_ceiling (x : ℝ) (d : ℕ) :
    ((⌈x⌉ : ℤ) : ℝ) - 1 < d ↔ x ≤ (d : ℝ) := by
  have h : ⌈x⌉ - 1 < (d : ℤ) ↔ ⌈x⌉ ≤ (d : ℤ) := by omega
  have hc : ((⌈x⌉ : ℤ) : ℝ) - 1 < d ↔ ⌈x⌉ - 1 < (d : ℤ) := by
    constructor <;> intro hh <;> exact_mod_cast hh
  rw [hc, h, Int.ceil_le]
  norm_cast

theorem lower_iff (N d : ℕ) (e : Bool) (t : Index) :
    lower N e t < (d : ℝ) ↔ t.2.2.1 < d ∧ (e = true → w N ≤ d) := by
  cases e <;> simp [lower, closed_ceiling]

theorem upper_iff {N : ℕ} (hN : 0 < N) (e : Bool) (t : Index)
    (hm : 0 < cofactor t) (d : ℕ) :
    (d : ℝ) ≤ upper N e t ↔ (d : ℝ) < cap N e t ∧ cofactor t*d < N := by
  simp only [upper, le_min_iff, strict_ceiling, ninthProfileUpper_nat_iff hN hm]

theorem base_data {N : ℕ} {t : Index} (ht : t ∈ base N) :
    t.1.Prime ∧ t.1.Coprime N ∧ z N ≤ t.1 ∧
      t.2.1.Prime ∧ t.2.1.Coprime N ∧ t.2.2.1.Prime ∧ t.2.2.1.Coprime N ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ (t.2.2.1 : ℝ) < w N ∧
      1 < t.2.2.2 ∧ LiLiuPrereqBuchstab.Rough (t.2.1 : ℝ) t.2.2.2 :=
  (mem_filter.mp ht).2

theorem base_pos {N : ℕ} {t : Index} (ht : t ∈ base N) : 0 < cofactor t := by
  obtain ⟨ha,_,_,hb,_,hc,_,_,_,_,hn,_⟩ := base_data ht
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) (by omega)

theorem labels_base {N : ℕ} {e : Bool} {t : Index} (ht : t ∈ labels N e) :
    t ∈ base N := (mem_filter.mp ht).1

theorem label_geometry {N : ℕ} {e : Bool} {t : Index} (ht : t ∈ labels N e) :
    0 < cofactor t ∧ 2 ≤ lower N e t ∧ lower N e t ≤ upper N e t ∧
      (cofactor t : ℝ) * upper N e t ≤ N := by
  have hb := labels_base ht
  obtain ⟨ha,_,_,hp,_,hc,_⟩ := base_data hb
  have hm := base_pos hb
  obtain ⟨d,hd⟩ := (mem_filter.mp ht).2
  obtain ⟨_,_,hlo,hup⟩ := mem_filter.mp hd
  have hc2 : (2 : ℝ) ≤ t.2.2.1 := by exact_mod_cast hc.two_le
  have hmR : (0 : ℝ) < cofactor t := by exact_mod_cast hm
  refine ⟨hm, ?_, hlo.le.trans hup, ?_⟩
  · cases e
    · exact hc2
    · exact hc2.trans (le_max_left _ _)
  · calc
      _ ≤ (cofactor t : ℝ) * ninthProfileUpper N (cofactor t) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hmR.le
      _ = (N : ℝ)-1 := by rw [ninthProfileUpper, mul_div_cancel₀ _ hmR.ne']
      _ ≤ N := by linarith

theorem label_balanced {N : ℕ} (hN : 1 < N) {e : Bool} {t : Index}
    (ht : t ∈ labels N e) :
    (N : ℝ)^truncatedSixthLowerAlpha ≤ cofactor t ∧
      (cofactor t : ℝ) ≤ (N : ℝ)^(1-truncatedSixthLowerAlpha) := by
  have hb := labels_base ht
  obtain ⟨ha,_,hza,hbP,_,hc,_,hab,hbc,_,hn,_⟩ := base_data hb
  have hm := base_pos hb
  have hmR : (0 : ℝ) ≤ cofactor t := Nat.cast_nonneg _
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨d,hd⟩ := (mem_filter.mp ht).2
  obtain ⟨_,_,hlo,hup⟩ := mem_filter.mp hd
  have hcd := ((lower_iff N d e t).mp hlo).1
  have hs := ((upper_iff (by omega) e t hm d).mp hup).2
  have ham : t.1 ≤ cofactor t := by
    unfold cofactor
    exact (Nat.le_mul_of_pos_right _ hbP.pos).trans
      ((Nat.le_mul_of_pos_right _ hc.pos).trans (Nat.le_mul_of_pos_right _ (by omega)))
  refine ⟨hza.trans (by exact_mod_cast ham), ?_⟩
  have had : (t.1 : ℝ) ≤ d := by exact_mod_cast (hab.le.trans (hbc.le.trans hcd.le))
  have hsR : (cofactor t : ℝ)*(d : ℝ) ≤ N := by exact_mod_cast hs.le
  have hmul := (mul_le_mul_of_nonneg_left (hza.trans had) hmR).trans hsR
  rw [rpow_sub hNR, rpow_one]
  exact (le_div_iff₀ (rpow_pos_of_pos hNR _)).mpr hmul

theorem label_le_N {N : ℕ} {e : Bool} {t : Index} (ht : t ∈ labels N e) :
    cofactor t ≤ N := by
  obtain ⟨_,h2,hlu,hmu⟩ := label_geometry ht
  have hm1 : (cofactor t : ℝ) ≤ (cofactor t : ℝ)*upper N e t :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  exact_mod_cast hm1.trans hmu

noncomputable def family (N : ℕ) (e : Bool) : LabelledPhysical.Family Index N where
  labels := labels N e
  weight := fun _ => 1
  cofactor := cofactor
  lower := lower N e
  upper := upper N e
  weight_nonneg := by intro t _; norm_num
  geometry := fun _ ht => label_geometry ht

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughMassBudget

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Finset Set Real LiLiuPrereqBuchstab TruncatedFourPhysical

open scoped Classical

noncomputable section

def window (N : ℕ) : Finset ℕ := primesIcc ((N : ℝ)^(1/15 : ℝ)) ((N : ℝ)^(1/3 : ℝ))

def box (N : ℕ) : Finset Quad := window N ×ˢ window N ×ˢ window N ×ˢ window N

def windowMass (N : ℕ) : ℝ := ∑ p ∈ window N, 1/(p : ℝ)

theorem mem_window_of_coord {N p : ℕ} (hN : 1 < N) (hp : p.Prime)
    (ht : coord N p ∈ Icc (1/15 : ℝ) (1/3)) : p ∈ window N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  apply (mem_primesIcc (rpow_nonneg hN0.le _)).mpr
  refine ⟨hp, ?_, ?_⟩
  · apply (log_le_log_iff (rpow_pos_of_pos hN0 _) hp0).mp
    rw [log_rpow hN0]
    exact (le_div_iff₀ hlog).mp ht.1
  · apply (log_le_log_iff hp0 (rpow_pos_of_pos hN0 _)).mp
    rw [log_rpow hN0]
    exact (div_le_iff₀ hlog).mp ht.2

theorem actual_subset_box {N : ℕ} (hN : 1 < N) : labels10 N ∪ labels11 N ⊆ box N := by
  rintro ⟨a,b,c,d⟩ hq
  obtain ⟨ha,hb,hc,hd,_⟩ := actual_primes_lower hq
  obtain ⟨hca,hcb,hcc,hcd⟩ := actual_low_window hN hq
  exact mem_product.mpr ⟨mem_window_of_coord hN ha hca,
    mem_product.mpr ⟨mem_window_of_coord hN hb hcb,
    mem_product.mpr ⟨mem_window_of_coord hN hc hcc, mem_window_of_coord hN hd hcd⟩⟩⟩

theorem box_reciprocal (N : ℕ) : reciprocalMass (box N) = windowMass N ^ 4 := by
  simp only [reciprocalMass, box, sum_product, fourModulusProduct, Nat.cast_mul,
    one_div, mul_inv_rev]
  simp only [← sum_mul, ← mul_sum, windowMass, one_div]
  ring

theorem window_integral_bound : |∫ t in (1/15 : ℝ)..(1/3), (1 : ℝ)/t| ≤ 4 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (15 : ℝ))
    (a := (1/15 : ℝ)) (b := (1/3 : ℝ)) (f := fun t : ℝ => 1/t) (by
      intro t ht
      rw [uIoc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht0)]
      apply (div_le_iff₀ ht0).mpr
      linarith [ht.1])
  simpa only [Real.norm_eq_abs, show (15 : ℝ)*|1/3-1/15| = 4 by norm_num] using h

theorem windowMass_uniform : ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → windowMass N ≤ 5 := by
  obtain ⟨T,hT,hbound⟩ := SeventhEighth.classical_low_weighted_uniform 1 0 1
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T,hT,?_⟩
  intro N hN
  have he := hbound N hN (fun _ => 1) (1/15) (1/3)
    continuousOn_const (by intros; norm_num) (by intros; simp)
    (by norm_num) (by norm_num) (by norm_num)
  change |windowMass N - ∫ t in (1/15 : ℝ)..(1/3), (1 : ℝ)/t| < 1 at he
  have hi := window_integral_bound
  have h1 := le_abs_self (windowMass N - ∫ t in (1/15 : ℝ)..(1/3), (1 : ℝ)/t)
  have h2 := le_abs_self (∫ t in (1/15 : ℝ)..(1/3), (1 : ℝ)/t)
  linarith

theorem actual_reciprocal_uniform :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
    reciprocalMass (labels10 N) ≤ 625 ∧ reciprocalMass (labels11 N) ≤ 625 := by
  obtain ⟨T,hT,hbound⟩ := windowMass_uniform
  refine ⟨T,hT,?_⟩
  intro N hN
  have hN1 : 1 < N := by omega
  have hs (S : Finset Quad) (hS : S ⊆ labels10 N ∪ labels11 N) : reciprocalMass S ≤ 625 := by
    calc
      _ ≤ reciprocalMass (box N) := sum_le_sum_of_subset_of_nonneg
        (hS.trans (actual_subset_box hN1)) (by intros; positivity)
      _ = windowMass N ^ 4 := box_reciprocal N
      _ ≤ (5 : ℝ)^4 := pow_le_pow_left₀ (sum_nonneg (by intros; positivity)) (hbound N hN) 4
      _ = 625 := by norm_num
  exact ⟨hs _ subset_union_left, hs _ subset_union_right⟩

theorem rawMass_main_epsilon {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
    rawMass10 N ≤ (mainMass N (labels10 N)+epsilon)*((N : ℝ)/log N) ∧
    rawMass11 N ≤ (mainMass N (labels11 N)+epsilon)*((N : ℝ)/log N) := by
  let tau := epsilon*alpha/625
  have htau : 0 < tau := div_pos (mul_pos he fixed_geometry.2.1) (by norm_num)
  obtain ⟨T1,hT1,hupper⟩ := actual_main_upper htau
  obtain ⟨T2,hT2,hmass⟩ := actual_reciprocal_uniform
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN
  have h1 := hupper N ((le_max_left _ _).trans hN)
  have h2 := hmass N ((le_max_right _ _).trans hN)
  have hN1 : 1 < N := by have := (le_max_left T1 T2).trans hN; omega
  have hscale : 0 ≤ (N : ℝ)/log N := div_nonneg (Nat.cast_nonneg N)
    (log_pos (by exact_mod_cast hN1)).le
  have hpay (m : ℝ) (hm : m ≤ 625) : tau/alpha*m ≤ epsilon := by
    calc
      _ ≤ tau/alpha*625 := mul_le_mul_of_nonneg_left hm (div_nonneg htau.le fixed_geometry.2.1.le)
      _ = epsilon := by dsimp [tau]; field_simp [fixed_geometry.2.1.ne']
  constructor
  · apply h1.1.trans
    nlinarith [mul_nonneg hscale (sub_nonneg.mpr (hpay _ h2.1))]
  · apply h1.2.trans
    nlinarith [mul_nonneg hscale (sub_nonneg.mpr (hpay _ h2.2))]

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughIntegral

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Set Real MeasureTheory LiLiuPrereqBuchstab

noncomputable section

def I10 : ℝ := ∫ x in alpha..beta, ∫ y in x..beta, ∫ z in y..beta,
  ∫ t in z..beta, kernel x y z t

def I11 : ℝ := ∫ x in alpha..beta, ∫ y in x..beta, ∫ z in y..beta,
  ∫ t in beta..lam-z, kernel x y z t

def clip (x : ℝ) : ℝ := max alpha x

def regularKernel (x y z t : ℝ) : ℝ :=
  buchstab (max 2 (parameter (clip x) (clip y) (clip z) (clip t))) /
    (clip x * clip y ^ 2 * clip z * clip t)

theorem clip_pos (x : ℝ) : 0 < clip x := fixed_geometry.2.1.trans_le (le_max_left _ _)

theorem regularKernel_continuous :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ => regularKernel q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hclip : Continuous clip := continuous_const.max continuous_id
  have hp : Continuous (fun q : ℝ × ℝ × ℝ × ℝ =>
      parameter (clip q.1) (clip q.2.1) (clip q.2.2.1) (clip q.2.2.2)) := by
    unfold parameter
    have hnum : Continuous (fun q : ℝ × ℝ × ℝ × ℝ =>
        1-clip q.1-clip q.2.1-clip q.2.2.1-clip q.2.2.2) := by fun_prop
    exact hnum.div (hclip.comp (by fun_prop)) (fun q => (clip_pos q.2.1).ne')
  have harg := (continuous_const (y := (2 : ℝ))).max hp
  have hb := continuousOn_buchstab.comp_continuous harg
    (fun q => show (1 : ℝ) ≤ max 2 (parameter (clip q.1) (clip q.2.1) (clip q.2.2.1) (clip q.2.2.2)) from
      le_trans (by norm_num) (le_max_left _ _))
  unfold regularKernel
  apply hb.div
  · fun_prop
  · intro q
    exact (mul_pos (mul_pos (mul_pos (clip_pos _) (sq_pos_of_pos (clip_pos _)))
      (clip_pos _)) (clip_pos _)).ne'

theorem regularKernel_eq_ten {x y z t : ℝ}
    (hx : alpha ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzt : z ≤ t) (ht : t ≤ beta) :
    regularKernel x y z t = kernel x y z t := by
  simp only [regularKernel, clip, max_eq_right hx, max_eq_right (hx.trans hxy),
    max_eq_right (hx.trans (hxy.trans hyz)), max_eq_right (hx.trans (hxy.trans (hyz.trans hzt))),
    max_eq_right (ten_parameter hx hxy hyz hzt ht), kernel]

theorem regularKernel_eq_eleven {x y z t : ℝ}
    (hx : alpha ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ beta)
    (hbt : beta ≤ t) (ht : t ≤ lam-z) : regularKernel x y z t = kernel x y z t := by
  simp only [regularKernel, clip, max_eq_right hx, max_eq_right (hx.trans hxy),
    max_eq_right (hx.trans (hxy.trans hyz)),
    max_eq_right (hx.trans (hxy.trans (hyz.trans (hz.trans hbt)))),
    max_eq_right (eleven_parameter hx hxy hyz hz ht), kernel]

def regularInner10 (x y z : ℝ) : ℝ := ∫ t in z..beta, regularKernel x y z t

def regularInner11 (x y z : ℝ) : ℝ := ∫ t in beta..lam-z, regularKernel x y z t

def regularMiddle10 (x y : ℝ) : ℝ := ∫ z in y..beta, regularInner10 x y z

def regularMiddle11 (x y : ℝ) : ℝ := ∫ z in y..beta, regularInner11 x y z

def regularOuter10 (x : ℝ) : ℝ := ∫ y in x..beta, regularMiddle10 x y

def regularOuter11 (x : ℝ) : ℝ := ∫ y in x..beta, regularMiddle11 x y

theorem regularInner10_continuous : Continuous (fun q : ℝ × ℝ × ℝ => regularInner10 q.1 q.2.1 q.2.2) := by
  unfold regularInner10
  apply gamma5Gain_moving_integral
    (f := fun (q : ℝ × ℝ × ℝ) t => regularKernel q.1 q.2.1 q.2.2 t)
  · have h := regularKernel_continuous.comp
      (show Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1,q.1.2.1,q.1.2.2,q.2)) by fun_prop)
    exact h
  · fun_prop
  · fun_prop

theorem regularInner11_continuous : Continuous (fun q : ℝ × ℝ × ℝ => regularInner11 q.1 q.2.1 q.2.2) := by
  unfold regularInner11
  apply gamma5Gain_moving_integral
    (f := fun (q : ℝ × ℝ × ℝ) t => regularKernel q.1 q.2.1 q.2.2 t)
  · have h := regularKernel_continuous.comp
      (show Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1,q.1.2.1,q.1.2.2,q.2)) by fun_prop)
    exact h
  · fun_prop
  · fun_prop

theorem regularMiddle10_continuous : Continuous (fun q : ℝ × ℝ => regularMiddle10 q.1 q.2) := by
  unfold regularMiddle10
  apply gamma5Gain_moving_integral
    (f := fun (q : ℝ × ℝ) z => regularInner10 q.1 q.2 z)
  · have h := regularInner10_continuous.comp
      (show Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2,q.2)) by fun_prop)
    exact h
  · fun_prop
  · fun_prop

theorem regularMiddle11_continuous : Continuous (fun q : ℝ × ℝ => regularMiddle11 q.1 q.2) := by
  unfold regularMiddle11
  apply gamma5Gain_moving_integral
    (f := fun (q : ℝ × ℝ) z => regularInner11 q.1 q.2 z)
  · have h := regularInner11_continuous.comp
      (show Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2,q.2)) by fun_prop)
    exact h
  · fun_prop
  · fun_prop

theorem regularOuter10_continuous : Continuous regularOuter10 := by
  apply gamma5Gain_moving_integral
  · exact regularMiddle10_continuous
  · fun_prop
  · fun_prop

theorem regularOuter11_continuous : Continuous regularOuter11 := by
  apply gamma5Gain_moving_integral
  · exact regularMiddle11_continuous
  · fun_prop
  · fun_prop

theorem inner10_eq {x y z : ℝ} (hx : alpha ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hz : z ≤ beta) :
    regularInner10 x y z = ∫ t in z..beta, kernel x y z t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz] at ht
  exact regularKernel_eq_ten hx hxy hyz ht.1 ht.2

theorem inner11_eq {x y z : ℝ} (hx : alpha ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hz : z ≤ beta) :
    regularInner11 x y z = ∫ t in beta..lam-z, kernel x y z t := by
  have horder : beta ≤ lam-z := by linarith [fixed_geometry.2.2.2.2.2.2.1]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le horder] at ht
  exact regularKernel_eq_eleven hx hxy hyz hz ht.1 ht.2

theorem middle10_eq {x y : ℝ} (hx : alpha ≤ x) (hxy : x ≤ y) (hy : y ≤ beta) :
    regularMiddle10 x y = ∫ z in y..beta, ∫ t in z..beta, kernel x y z t := by
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hy] at hz
  exact inner10_eq hx hxy hz.1 hz.2

theorem middle11_eq {x y : ℝ} (hx : alpha ≤ x) (hxy : x ≤ y) (hy : y ≤ beta) :
    regularMiddle11 x y = ∫ z in y..beta, ∫ t in beta..lam-z, kernel x y z t := by
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hy] at hz
  exact inner11_eq hx hxy hz.1 hz.2

theorem outer10_eq {x : ℝ} (hx : x ∈ Icc alpha beta) :
    regularOuter10 x = ∫ y in x..beta, ∫ z in y..beta, ∫ t in z..beta, kernel x y z t := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.2] at hy
  exact middle10_eq hx.1 hy.1 hy.2

theorem outer11_eq {x : ℝ} (hx : x ∈ Icc alpha beta) :
    regularOuter11 x = ∫ y in x..beta, ∫ z in y..beta, ∫ t in beta..lam-z, kernel x y z t := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.2] at hy
  exact middle11_eq hx.1 hy.1 hy.2

theorem I10_eq_regular : I10 = ∫ x in alpha..beta, regularOuter10 x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le fixed_geometry.2.2.1] at hx
  exact (outer10_eq hx).symm

theorem I11_eq_regular : I11 = ∫ x in alpha..beta, regularOuter11 x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le fixed_geometry.2.2.1] at hx
  exact (outer11_eq hx).symm

theorem regularKernel_nonneg (x y z t : ℝ) : 0 ≤ regularKernel x y z t :=
  div_nonneg (buchstab_nonneg (le_trans (by norm_num) (le_max_left _ _)))
    (mul_nonneg (mul_nonneg (mul_nonneg (clip_pos _).le (sq_nonneg _)) (clip_pos _).le) (clip_pos _).le)

theorem integrals_nonneg : 0 ≤ I10 ∧ 0 ≤ I11 := by
  rw [I10_eq_regular, I11_eq_regular]
  constructor
  · apply intervalIntegral.integral_nonneg fixed_geometry.2.2.1
    intro x hx
    apply intervalIntegral.integral_nonneg hx.2
    intro y hy
    apply intervalIntegral.integral_nonneg hy.2
    intro z hz
    exact intervalIntegral.integral_nonneg_of_forall hz.2 (regularKernel_nonneg x y z)
  · apply intervalIntegral.integral_nonneg fixed_geometry.2.2.1
    intro x hx
    apply intervalIntegral.integral_nonneg hx.2
    intro y hy
    apply intervalIntegral.integral_nonneg hy.2
    intro z hz
    apply intervalIntegral.integral_nonneg_of_forall
      (by linarith [hz.2, fixed_geometry.2.2.2.2.2.2.1])
    exact regularKernel_nonneg x y z

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourPhysicalMap

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real

open scoped Classical

noncomputable def original (N : ℕ) (e : Bool) : Finset TruncatedFourPhysical.Label :=
  if e then TruncatedFourPhysical.Physical11 N else TruncatedFourPhysical.Physical10 N

def switch (x : TruncatedFourPhysical.Label) : Σ _ : Index, ℕ :=
  ⟨(x.1.1, x.1.2.1, x.1.2.2.1, x.2), x.1.2.2.2⟩

noncomputable def outputProfiles (N : ℕ) (e : Bool) : Finset (Σ _ : Index, ℕ) :=
  (labels N e).sigma fun t =>
    (omega3ProfilePrimes N (lower N e t) (upper N e t)).filter
      fun d => (N-cofactor t*d).Prime

theorem original_data {N a b c d n : ℕ} {e : Bool}
    (hx : (⟨(a,b,c,d),n⟩ : TruncatedFourPhysical.Label) ∈ original N e) :
    a.Prime ∧ a.Coprime N ∧ z N ≤ a ∧ b.Prime ∧ b.Coprime N ∧
      c.Prime ∧ c.Coprime N ∧ a < b ∧ b < c ∧ (c : ℝ) < w N ∧
      1 < n ∧ LiLiuPrereqBuchstab.Rough (b : ℝ) n ∧
      d.Prime ∧ d.Coprime N ∧ c < d ∧ (e = true → w N ≤ d) ∧
      (d : ℝ) < cap N e (a,b,c,n) ∧
      cofactor (a,b,c,n)*d < N ∧ (N-cofactor (a,b,c,n)*d).Prime := by
  have hid : fourModulusProduct (a,b,c,d)*n = cofactor (a,b,c,n)*d := by
    simp only [fourModulusProduct, cofactor]; ring
  cases e
  · obtain ⟨ht,hn,hr,hlt,hp⟩ :=
      (TruncatedFourPhysical.Physical10_mem N (a,b,c,d) n).mp hx
    obtain ⟨ha,haN,hza,hb,hbN,hc,hcN,hd,hdN,hdw,hab,hbc,hcd⟩ :=
      mem_s3_first_quadruples.mp ht
    have hcw : (c : ℝ) < w N := (show (c : ℝ) < d by exact_mod_cast hcd).trans hdw
    exact ⟨ha,haN,hza,hb,hbN,hc,hcN,hab,hbc,hcw,hn,hr,hd,hdN,hcd,
      by simp,hdw,hid ▸ hlt,hid ▸ hp⟩
  · obtain ⟨ht,hn,hr,hlt,hp⟩ :=
      (TruncatedFourPhysical.Physical11_mem N (a,b,c,d) n).mp hx
    obtain ⟨ha,haN,hza,hb,hbN,hc,hcN,hd,hdN,hab,hbc,hcw,hwd,hdv⟩ :=
      mem_s3Upsilon11Range.mp ht
    have hcd : c < d := by exact_mod_cast hcw.trans_le hwd
    exact ⟨ha,haN,hza,hb,hbN,hc,hcN,hab,hbc,hcw,hn,hr,hd,hdN,hcd,
      fun _ => hwd,hdv,hid ▸ hlt,hid ▸ hp⟩

theorem switch_injective : Function.Injective switch := by
  rintro ⟨⟨a,b,c,d⟩,n⟩ ⟨⟨a',b',c',d'⟩,n'⟩ h
  have ht := congrArg Sigma.fst h
  have hd : d = d' := by simpa only [switch, Sigma.mk.inj_iff, heq_eq_eq] using
    (show (switch ⟨(a,b,c,d),n⟩).2 = (switch ⟨(a',b',c',d'),n'⟩).2 from
      congrArg (fun x : Σ _ : Index, ℕ => x.2) h)
  have ha := congrArg Prod.fst ht
  have hb := congrArg (fun t : Index => t.2.1) ht
  have hc := congrArg (fun t : Index => t.2.2.1) ht
  have hn := congrArg (fun t : Index => t.2.2.2) ht
  dsimp only [switch] at ha hb hc hn
  subst a'; subst b'; subst c'; subst d'; subst n'
  rfl

theorem original_maps {N : ℕ} {e : Bool} :
    Set.MapsTo switch (original N e) (outputProfiles N e) := by
  rintro ⟨⟨a,b,c,d⟩,n⟩ hx
  obtain ⟨ha,haN,hza,hb,hbN,hc,hcN,hab,hbc,hcw,hn,hr,hd,_,hcd,hwd,hcap,hs,hout⟩ :=
    original_data hx
  have hm : 0 < cofactor (a,b,c,n) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) (show 0 < n by omega)
  have hdN : d ≤ N := (Nat.le_mul_of_pos_left d hm).trans hs.le
  have hnN : n ≤ N := by
    have hh : n ≤ cofactor (a,b,c,n) :=
      Nat.le_mul_of_pos_left n (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos)
    exact hh.trans ((Nat.le_mul_of_pos_right _ hd.pos).trans hs.le)
  have ht : (a,b,c,n) ∈ base N := by
    apply mem_filter.mpr
    refine ⟨?_,ha,haN,hza,hb,hbN,hc,hcN,hab,hbc,hcw,hn,hr⟩
    simp only [mem_product, mem_range]
    omega
  have hp : d ∈ omega3ProfilePrimes N (lower N e (a,b,c,n)) (upper N e (a,b,c,n)) := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),hd,(lower_iff N d e _).mpr ⟨hcd,hwd⟩,
      (upper_iff (by omega) e _ hm d).mpr ⟨hcap,hs⟩⟩
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨ht,⟨d,hp⟩⟩,mem_filter.mpr ⟨hp,hout⟩⟩

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourMultiplicity

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real

open scoped Classical

def triple (t : Index) : Fin 3 → ℕ := ![t.1,t.2.1,t.2.2.1]

noncomputable def layerBound : ℕ := ⌈(1 / truncatedSixthLowerAlpha)^ (3 : ℕ)⌉₊

theorem triple_fibre_injective {N : ℕ} {e : Bool} (m : ℕ) :
    Set.InjOn triple ((family N e).layerFibre m) := by
  rintro ⟨a,b,c,n⟩ hx ⟨a',b',c',n'⟩ hy ht
  obtain ⟨hx,hmx⟩ := mem_filter.mp hx
  obtain ⟨hy,hmy⟩ := mem_filter.mp hy
  have ha : a = a' := congrFun ht 0
  have hb : b = b' := congrFun ht 1
  have hc : c = c' := congrFun ht 2
  subst a'; subst b'; subst c'
  obtain ⟨hpa,_,_,hpb,_,hpc,_⟩ := base_data (labels_base hx)
  have hn : n = n' := Nat.mul_left_cancel
    (Nat.mul_pos (Nat.mul_pos hpa.pos hpb.pos) hpc.pos) (hmx.trans hmy.symm)
  subst n'
  rfl

theorem triple_large_divisors {N : ℕ} {e : Bool} {t : Index}
    (ht : t ∈ labels N e) : ∀ j : Fin 3,
    (triple t j).Prime ∧ triple t j ∣ cofactor t ∧
      (N : ℝ)^truncatedSixthLowerAlpha ≤ triple t j := by
  obtain ⟨ha,_,hza,hb,_,hc,_,hab,hbc,_⟩ := base_data (labels_base ht)
  have hzb : (N : ℝ)^truncatedSixthLowerAlpha ≤ t.2.1 :=
    hza.trans (by exact_mod_cast hab.le)
  have hzc : (N : ℝ)^truncatedSixthLowerAlpha ≤ t.2.2.1 :=
    hzb.trans (by exact_mod_cast hbc.le)
  have hda : t.1 ∣ cofactor t := by
    exact (dvd_mul_right t.1 t.2.1).trans
      ((dvd_mul_right _ t.2.2.1).trans (dvd_mul_right _ t.2.2.2))
  have hdb : t.2.1 ∣ cofactor t := by
    exact (dvd_mul_left t.2.1 t.1).trans
      ((dvd_mul_right _ t.2.2.1).trans (dvd_mul_right _ t.2.2.2))
  have hdc : t.2.2.1 ∣ cofactor t :=
    (dvd_mul_left t.2.2.1 (t.1*t.2.1)).trans (dvd_mul_right _ t.2.2.2)
  simp only [triple, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.forall_fin_zero, and_true]
  exact ⟨⟨ha,hda,hza⟩,⟨hb,hdb,hzb⟩,hc,hdc,hzc⟩

theorem fibre_card_le {N : ℕ} (hN : 1 < N) (e : Bool) (m : ℕ) :
    ((family N e).layerFibre m).card ≤ layerBound := by
  by_cases hh : ((family N e).layerFibre m).Nonempty
  · obtain ⟨t,ht⟩ := hh
    obtain ⟨ht,hmt⟩ := mem_filter.mp ht
    have hpos : 0 < m := hmt ▸ (label_geometry ht).1
    have hle : m ≤ N := hmt ▸ label_le_N ht
    have hc := omega3_prime_labels_card_le ((family N e).layerFibre m) triple
      (triple_fibre_injective m) hN hpos hle
      (by norm_num [truncatedSixthLowerAlpha] : 0 < truncatedSixthLowerAlpha)
      (by
        intro t ht j
        obtain ⟨ht,hmt⟩ := mem_filter.mp ht
        change cofactor t = m at hmt
        simpa only [← hmt] using triple_large_divisors ht j)
    exact_mod_cast hc.trans (Nat.le_ceil ((1/truncatedSixthLowerAlpha)^(3 : ℕ)))
  · rw [not_nonempty_iff_eq_empty.mp hh, card_empty]
    exact Nat.zero_le _

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourDistribution

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real

open scoped Classical

noncomputable def signedR1 (N : ℕ) (e : Bool) (D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ)^q.primeFactors.card *
    |∑ t ∈ (labels N e).filter (fun t => (cofactor t).Coprime q),
      omega3ProfileError N q (cofactor t) (lower N e t) (upper N e t)|

theorem signedR1_eq (N : ℕ) (e : Bool) (D : ℕ) (Z : ℝ) :
    signedR1 N e D Z = (family N e).R1 D Z := by
  change _ = ∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ)^q.primeFactors.card *
    |∑ t ∈ (labels N e).filter (fun t => (cofactor t).Coprime q),
      1 * omega3ProfileError N q (cofactor t) (lower N e t) (upper N e t)|
  simp only [one_mul, signedR1]

theorem actual_layers_distribution (A : ℝ) {δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ e : Bool, ∀ j : ℕ, ∀ Z : ℝ,
      (family N e).layerR1 (0,0,0,0) j (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z ≤
        C*N / log (N : ℝ)^A := by
  obtain ⟨C,hC,T,hT,hd⟩ := omega3_balanced_interval_distribution A
    truncatedSixthLowerAlpha 1 hA (by norm_num [truncatedSixthLowerAlpha])
    (by norm_num) hδ
  refine ⟨C,hC,T,hT,?_⟩
  intro N hN e j Z
  let L := family N e
  apply hd N hN (L.layerSupport j)
    (fun m => L.weight (L.layerLabel (0,0,0,0) j m))
    (fun m => L.lower (L.layerLabel (0,0,0,0) j m))
    (fun m => L.upper (L.layerLabel (0,0,0,0) j m))
  · intro m hm
    have ht := L.layerLabel_mem (0,0,0,0) hm
    have hg := label_balanced (by omega : 1 < N) ht.1
    change (N : ℝ)^truncatedSixthLowerAlpha ≤ L.cofactor _ ∧
      (L.cofactor _ : ℝ) ≤ (N : ℝ)^(1-truncatedSixthLowerAlpha) at hg
    simpa only [ht.2] using hg
  · intro m _
    norm_num [L, family]
  · intro m hm
    have ht := L.layerLabel_mem (0,0,0,0) hm
    have hg := (L.geometry _ ht.1).2
    simpa only [ht.2] using hg

theorem both_signed_aggregate_distribution (A : ℝ) {δ : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ e : Bool, ∀ Z : ℝ,
      signedR1 N e (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z ≤
        (((layerBound : ℝ)+1)*C₀)*N / log (N : ℝ)^A := by
  obtain ⟨C,hC,T,hT,hd⟩ := actual_layers_distribution A hA hδ
  refine ⟨C,hC,T,hT,?_⟩
  intro N hN e Z
  rw [signedR1_eq]
  have hs := ((family N e).R1_le_layers (0,0,0,0) layerBound
    (fibre_card_le (by omega) e) _ Z).trans
      (sum_le_sum (fun j _ => hd N hN e j Z))
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    _ ≤ (layerBound : ℝ)*(C*N/log (N : ℝ)^A) := hs
    _ ≤ ((layerBound : ℝ)+1)*(C*N/log (N : ℝ)^A) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughLowCalculus

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Set Real MeasureTheory

noncomputable section

abbrev low : Set ℝ := Icc (1/15 : ℝ) (1/3)

def bounded (M : ℝ) (f : ℝ → ℝ) : Prop := ∀ t ∈ low, |f t| ≤ M

def lip (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ low, ∀ y ∈ low, |f x-f y| ≤ K*|x-y|

theorem low_continuous {f : ℝ → ℝ} {K : ℝ} (h : lip K f) : ContinuousOn f low :=
  (LipschitzOnWith.of_dist_le' (by simpa only [Real.dist_eq, lip] using h)).continuousOn

theorem low_segment {a b : ℝ} (ha : a ∈ low) (hb : b ∈ low) : uIcc a b ⊆ low :=
  uIcc_subset_Icc ha hb

theorem low_integrable {f : ℝ → ℝ} (hf : ContinuousOn f low)
    {a b : ℝ} (ha : a ∈ low) (hb : b ∈ low) :
    IntervalIntegrable (fun t => f t/t) volume a b :=
  ((hf.mono (low_segment ha hb)).div continuousOn_id (fun t ht =>
    ne_of_gt (by have := (low_segment ha hb ht).1; change 0 < t; linarith))).intervalIntegrable

theorem low_integral_bound {f : ℝ → ℝ} {M a b : ℝ}
    (ha : a ∈ low) (hb : b ∈ low) (hf : bounded M f) :
    |∫ t in a..b, f t/t| ≤ 15*M*|b-a| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' := low_segment ha hb (uIoc_subset_uIcc ht)
  have ht0 : 0 < t := by linarith [ht'.1]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
  apply (div_le_div_of_nonneg_right (hf t ht') ht0.le).trans
  apply (div_le_iff₀ ht0).mpr
  have hM := (abs_nonneg _).trans (hf t ht')
  nlinarith [ht'.1]

theorem low_integral_bound_four {f : ℝ → ℝ} {M a b : ℝ}
    (ha : a ∈ low) (hb : b ∈ low) (hM : 0 ≤ M) (hf : bounded M f) :
    |∫ t in a..b, f t/t| ≤ 4*M := by
  have h := low_integral_bound ha hb hf
  have hd : |b-a| ≤ 4/15 := by
    rw [abs_le]; constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 15*M by positivity)]

theorem low_integral_sub {f g : ℝ → ℝ} {e a b : ℝ}
    (hf : ContinuousOn f low) (hg : ContinuousOn g low)
    (ha : a ∈ low) (hb : b ∈ low) (he : 0 ≤ e)
    (hd : ∀ t ∈ low, |f t-g t| ≤ e) :
    |(∫ t in a..b, f t/t)-(∫ t in a..b, g t/t)| ≤ 4*e := by
  rw [← intervalIntegral.integral_sub (low_integrable hf ha hb) (low_integrable hg ha hb)]
  simpa only [sub_div] using low_integral_bound_four ha hb he hd

theorem low_moving_lip {H : ℝ → ℝ → ℝ} {l u : ℝ → ℝ} {M K L U : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hc : ∀ x ∈ low, ContinuousOn (H x) low)
    (hb : ∀ x ∈ low, bounded M (H x))
    (hl : ∀ x ∈ low, ∀ y ∈ low, ∀ t ∈ low, |H x t-H y t| ≤ K*|x-y|)
    (hlow : ∀ x ∈ low, l x ∈ low) (hupp : ∀ x ∈ low, u x ∈ low)
    (hll : lip L l) (hul : lip U u) :
    bounded (4*M) (fun x => ∫ t in l x..u x, H x t/t) ∧
    lip (4*K+15*M*(L+U)) (fun x => ∫ t in l x..u x, H x t/t) := by
  constructor
  · intro x hx
    exact low_integral_bound_four (hlow x hx) (hupp x hx) hM (hb x hx)
  · intro x hx y hy
    have h1 := low_integral_sub (hc x hx) (hc y hy) (hlow x hx) (hupp x hx)
      (mul_nonneg hK (abs_nonneg _)) (hl x hx y hy)
    have h2 := low_integral_bound (hlow x hx) (hlow y hy) (hb y hy)
    have h3 := low_integral_bound (hupp y hy) (hupp x hx) (hb y hy)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (low_integrable (hc y hy) (hlow x hx) (hlow y hy))
      (low_integrable (hc y hy) (hlow y hy) (hupp y hy))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (low_integrable (hc y hy) (hlow x hx) (hupp y hy))
      (low_integrable (hc y hy) (hupp y hy) (hupp x hx))
    have he : (∫ t in l x..u x, H y t/t)-(∫ t in l y..u y, H y t/t) =
        (∫ t in l x..l y, H y t/t)+(∫ t in u y..u x, H y t/t) := by
      linarith only [hadd1,hadd2]
    have htri := abs_sub_le (∫ t in l x..u x, H x t/t)
      (∫ t in l x..u x, H y t/t) (∫ t in l y..u y, H y t/t)
    rw [he] at htri
    have hsum := abs_add_le (∫ t in l x..l y, H y t/t) (∫ t in u y..u x, H y t/t)
    rw [abs_sub_comm (l y) (l x)] at h2
    have hlb := mul_le_mul_of_nonneg_left (hll x hx y hy) (show 0 ≤ 15*M by positivity)
    have hub := mul_le_mul_of_nonneg_left (hul x hx y hy) (show 0 ≤ 15*M by positivity)
    nlinarith only [h1,h2,h3,htri,hsum,hlb,hub]

def cap (x : ℝ) : ℝ := min beta (max alpha x)

theorem cap_mem (x : ℝ) : cap x ∈ Icc alpha beta := by
  exact ⟨le_min fixed_geometry.2.2.1 (le_max_left _ _), min_le_left _ _⟩

theorem cap_low (x : ℝ) : cap x ∈ low :=
  ⟨fixed_geometry.1.trans (cap_mem x).1, (cap_mem x).2.trans fixed_geometry.2.2.2.1⟩

theorem cap_eq {x : ℝ} (hx : x ∈ Icc alpha beta) : cap x = x := by
  simp only [cap, max_eq_right hx.1, min_eq_right hx.2]

theorem cap_lip : lip 1 cap := by
  intro x _ y _
  have hm : |min beta (max alpha x)-min beta (max alpha y)| ≤
      |max alpha x-max alpha y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max alpha x-max alpha y))] using
      abs_min_sub_min_le_max beta (max alpha x) beta (max alpha y)
  have hM : |max alpha x-max alpha y| ≤ |x-y| := by
    simpa only [max_comm alpha] using abs_max_sub_max_le_abs x y alpha
  simpa only [cap, min_comm beta, one_mul] using hm.trans hM

theorem beta_low : beta ∈ low := ⟨fixed_geometry.1.trans fixed_geometry.2.2.1, fixed_geometry.2.2.2.1⟩

theorem alpha_low : alpha ∈ low := ⟨fixed_geometry.1, fixed_geometry.2.2.1.trans beta_low.2⟩

theorem top_low (x : ℝ) : lam-cap x ∈ low := by
  have hg := fixed_geometry
  have hx := cap_mem x
  constructor <;> linarith [hg.1,hg.2.2.1,hg.2.2.2.2.2.2.1,hg.2.2.2.2.2.2.2,hx.1,hx.2]

theorem top_lip : lip 1 (fun x => lam-cap x) := by
  intro x hx y hy
  convert cap_lip x hx y hy using 1
  rw [show lam-cap x-(lam-cap y) = -(cap x-cap y) by ring, abs_neg]

theorem quotient_low {x y b d T : ℝ} (hb : 1/15 ≤ b) (hd : 1/15 ≤ d)
    (hy : |y| ≤ T) : |x/b-y/d| ≤ 15*|x-y|+225*T*|b-d| := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by linarith
  have hT : 0 ≤ T := (abs_nonneg y).trans hy
  have he : x/b-y/d = (x-y)/b+y*(d-b)/(b*d) := by field_simp; ring
  rw [he]
  have h1 : |x-y|/b ≤ 15*|x-y| := by
    apply (div_le_iff₀ hb0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (x-y))]
  have hprod : 1/225 ≤ b*d := by nlinarith
  have h2 : |y| * |d-b|/(b*d) ≤ 225*T*|b-d| := by
    rw [abs_sub_comm d b]
    apply (div_le_iff₀ (mul_pos hb0 hd0)).mpr
    have hyy := mul_le_mul_of_nonneg_right hy (abs_nonneg (b-d))
    have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 225*T*|b-d| by positivity)
    nlinarith
  have hh := abs_add_le ((x-y)/b) (y*(d-b)/(b*d))
  rw [abs_div, abs_of_pos hb0, abs_div, abs_mul, abs_of_pos (mul_pos hb0 hd0)] at hh
  linarith only [h1,h2,hh]

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourSieveCore

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.LinearSieve

noncomputable def fourMass (N : ℕ) (e : Bool) : ℝ :=
  ∑ p ∈ labels N e, ((omega3ProfilePrimes N (lower N e p) (upper N e p)).card : ℝ)

noncomputable def fourOutputWeight (N : ℕ) (e : Bool) (b : ℕ) : ℝ :=
  ∑ p ∈ labels N e, (((omega3ProfilePrimes N (lower N e p) (upper N e p)).filter
    (fun r => N - cofactor p * r = b)).card : ℝ)

noncomputable def fourDivisible (N : ℕ) (e : Bool) (q : ℕ) : ℝ :=
  ∑ p ∈ labels N e, (((omega3ProfilePrimes N (lower N e p) (upper N e p)).filter
    (fun r => q ∣ N - cofactor p * r)).card : ℝ)

noncomputable def fourResidual (N : ℕ) (e : Bool) (q : ℕ) : ℝ :=
  ∑ p ∈ (labels N e).filter (fun p => (cofactor p).Coprime q),
    omega3ProfileError N q (cofactor p) (lower N e p) (upper N e p)

noncomputable def fourMissingMass (N : ℕ) (e : Bool) (q : ℕ) : ℝ :=
  ∑ p ∈ (labels N e).filter (fun p => ¬(cofactor p).Coprime q),
    ((omega3ProfilePrimes N (lower N e p) (upper N e p)).card : ℝ)

noncomputable def fourR2 (N : ℕ) (e : Bool) (D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    ((3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) * fourMissingMass N e q

noncomputable def fourSifted (N : ℕ) (e : Bool) (Z : ℝ) : ℝ :=
  ∑ p ∈ labels N e, (((omega3ProfilePrimes N (lower N e p) (upper N e p)).filter
    (fun r => Sifted N (N - cofactor p * r) Z)).card : ℝ)

noncomputable def fourBoundingSieve (N : ℕ) (e : Bool)
    (he : Even N) (Z : ℝ) : BoundingSieve where
  support := range (N + 1)
  prodPrimes := ordinarySievePrimeProduct N Z
  prodPrimes_squarefree := ordinarySievePrimeProduct_squarefree _ _
  weights := fourOutputWeight N e
  weights_nonneg := fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  totalMass := ∑ b ∈ range (N + 1), fourOutputWeight N e b
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ hp _ => goldbachNu_pos_of_prime hp
  nu_lt_one_of_prime := fun _ hp hd => goldbachNu_lt_one_of_prime hp
    (ordinarySievePrimeProduct_prime_gt_two he Z hp hd)

theorem fourMass_nonneg (N : ℕ) (e : Bool) :
    0 ≤ fourMass N e := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem fourMissingMass_nonneg (N : ℕ) (e : Bool) (q : ℕ) :
    0 ≤ fourMissingMass N e q := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem fourProfile_size {N : ℕ} {e : Bool} {p : Index}
    (hp : p ∈ labels N e) {r : ℕ}
    (hr : r ∈ omega3ProfilePrimes N (lower N e p) (upper N e p)) :
    cofactor p * r < N := by
  have hN : 0 < N := lt_of_lt_of_le (label_geometry hp).1 (label_le_N hp)
  exact ((upper_iff hN e p (label_geometry hp).1 r).mp (mem_filter.mp hr).2.2.2).2

theorem fourProfile_AP {N : ℕ} {e : Bool}
    {p : Index} (hp : p ∈ labels N e) (q : ℕ) :
    (omega3ProfilePrimes N (lower N e p) (upper N e p)).filter (fun r => Nat.ModEq q (cofactor p * r) N) =
    (omega3ProfilePrimes N (lower N e p) (upper N e p)).filter (fun r => q ∣ N - cofactor p * r) := by
  apply filter_congr
  intro r hr
  exact Nat.modEq_iff_dvd' (fourProfile_size hp hr).le

theorem fourProfile_AP_empty {N q : ℕ} {e : Bool}
    {p : Index} (hp : p ∈ labels N e)
    (hq : q.Coprime N) (hmq : ¬(cofactor p).Coprime q) :
    (omega3ProfilePrimes N (lower N e p) (upper N e p)).filter (fun r => Nat.ModEq q (cofactor p * r) N) = ∅ := by
  rw [fourProfile_AP hp q]
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hr, hd⟩ := mem_filter.mp hr
  have hgN : Nat.gcd (cofactor p) q ∣ N := by
    have hsub := (Nat.gcd_dvd_right (cofactor p) q).trans hd
    have hmul := (Nat.gcd_dvd_left (cofactor p) q).trans (dvd_mul_right _ r)
    simpa only [Nat.sub_add_cancel (fourProfile_size hp hr).le] using dvd_add hsub hmul
  have hg1 := Nat.dvd_gcd (Nat.gcd_dvd_right (cofactor p) q) hgN
  rw [hq.gcd_eq_one] at hg1
  exact hmq (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg1))

theorem four_remainder_identity {N q : ℕ} {e : Bool}
    (hq : q.Coprime N) :
    fourDivisible N e q - fourMass N e / (Nat.totient q : ℝ) =
      fourResidual N e q - fourMissingMass N e q / (Nat.totient q : ℝ) := by
  unfold fourDivisible fourMass fourResidual fourMissingMass
  simp only [sum_filter, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← fourProfile_AP hp q]
  by_cases hmq : (cofactor p).Coprime q
  · simp only [ite_eq_left hmq, ite_eq_right (not_not.mpr hmq), zero_div, sub_zero]
    rfl
  · rw [fourProfile_AP_empty hp hq hmq]
    simp [hmq]

theorem fourOutputWeight_test (N : ℕ) (e : Bool) (f : ℕ → ℝ) :
    (∑ b ∈ range (N + 1), fourOutputWeight N e b * f b) =
      ∑ p ∈ labels N e, ∑ r ∈ omega3ProfilePrimes N (lower N e p) (upper N e p), f (N - cofactor p * r) := by
  unfold fourOutputWeight
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  have hb : N - cofactor p * r ∈ range (N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [sum_eq_single (N - cofactor p * r)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · exact fun hn => (hn hb).elim

theorem fourBoundingSieve_mass (N : ℕ) (e : Bool) (he : Even N) (Z : ℝ) :
    (∑ b ∈ (fourBoundingSieve N e he Z).support,
      (fourBoundingSieve N e he Z).weights b) = fourMass N e := by
  simpa only [fourBoundingSieve, fourMass, mul_one, sum_const, nsmul_eq_mul] using
    fourOutputWeight_test N e (fun _ => 1)

theorem fourBoundingSieve_totalMass (N : ℕ) (e : Bool) (he : Even N) (Z : ℝ) :
    (fourBoundingSieve N e he Z).totalMass = fourMass N e :=
  fourBoundingSieve_mass N e he Z

theorem fourBoundingSieve_multSum (N : ℕ) (e : Bool)
    (he : Even N) (Z : ℝ) (q : ℕ) :
    (fourBoundingSieve N e he Z).multSum q = fourDivisible N e q := by
  simpa only [BoundingSieve.multSum, fourBoundingSieve, fourDivisible,
    card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero] using
    fourOutputWeight_test N e (fun b => if q ∣ b then 1 else 0)

theorem fourBoundingSieve_siftedSum (N : ℕ) (e : Bool) (he : Even N) (Z : ℝ) :
    (fourBoundingSieve N e he Z).siftedSum = fourSifted N e Z := by
  have h := fourOutputWeight_test N e
    (fun b => if (ordinarySievePrimeProduct N Z).Coprime b then 1 else 0)
  simp only [BoundingSieve.siftedSum, fourBoundingSieve, fourSifted,
    sifted_iff_product_coprime, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  convert h using 1
  apply sum_congr rfl
  intro b _
  by_cases hb : (ordinarySievePrimeProduct N Z).Coprime b
  · simp only [ite_eq_left hb, mul_one]; exact ite_eq_left hb
  · simp only [ite_eq_right hb, mul_zero]; exact ite_eq_right hb

theorem fourBoundingSieve_rem {N q : ℕ} {e : Bool}
    (he : Even N) (Z : ℝ)
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (fourBoundingSieve N e he Z).rem q =
      fourResidual N e q - fourMissingMass N e q / (Nat.totient q : ℝ) := by
  rw [BoundingSieve.rem, fourBoundingSieve_multSum]
  have hnu : (fourBoundingSieve N e he Z).nu q = 1 / (Nat.totient q : ℝ) :=
    goldbachNu_squarefree_eq_inv_totient
      ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd hq)
  rw [hnu, fourBoundingSieve_totalMass]
  change fourDivisible N e q - (1 / (Nat.totient q : ℝ)) * fourMass N e = _
  rw [one_div_mul_eq_div]
  exact four_remainder_identity ((ordinarySievePrimeProduct_coprime N Z).of_dvd_left hq)

theorem fourBoundingSieve_mainSum (N D : ℕ) (e : Bool) (he : Even N) (Z : ℝ) :
    (fourBoundingSieve N e he Z).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) =
        ordinaryRosserMainSum true N 1 D Z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  simp only [fourBoundingSieve, one_mul]
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, ite_true, one_mul, div_eq_mul_inv]

theorem fourBoundingSieve_error {N D : ℕ} {e : Bool}
    (he : Even N) (Z : ℝ) :
    upperErrSum (fourBoundingSieve N e he Z) D
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) ≤
        signedR1 N e D Z + fourR2 N e D Z := by
  unfold upperErrSum signedR1 fourR2
  change (∑ q ∈ omega3SieveModuli N D Z, _) ≤ _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hd := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
  rw [fourBoundingSieve_rem he Z hd]
  have hmissing : 0 ≤ fourMissingMass N e q / (Nat.totient q : ℝ) :=
    div_nonneg (fourMissingMass_nonneg N e q) (Nat.cast_nonneg _)
  have habs := abs_sub (fourResidual N e q)
    (fourMissingMass N e q / (Nat.totient q : ℝ))
  rw [abs_of_nonneg hmissing] at habs
  have hw : |upperRosserWeight (ordinarySievePrimeProduct N Z) D q| ≤
      (3 : ℝ) ^ q.primeFactors.card :=
    (abs_upperRosserWeight_le_one _ _ _).trans (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (3 : ℝ) ^ q.primeFactors.card *
        (|fourResidual N e q| + fourMissingMass N e q / (Nat.totient q : ℝ)) :=
      mul_le_mul hw habs (abs_nonneg _) (by positivity)
    _ = _ := by unfold fourResidual; ring

theorem four_sifted_upper_finite {N D : ℕ} {e : Bool}
    (he : Even N) (Z : ℝ)
    (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    fourSifted N e Z ≤ fourMass N e * ordinaryRosserMainSum true N 1 D Z +
      signedR1 N e D Z + fourR2 N e D Z := by
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct N Z).primeFactors, p < D := by
    rw [ordinarySievePrimeProduct_primeFactors]
    intro p hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hZ
  have hcert := upperRosserWeight_certificate (ordinarySievePrimeProduct_squarefree N Z)
    (ordinarySievePrimeProduct_pos N Z).ne' hD hprime
  have hf := siftedSum_le_mainSum_add_upperErrSum_upperRosser
    (S := fourBoundingSieve N e he Z) D hcert
  rw [fourBoundingSieve_siftedSum, fourBoundingSieve_totalMass] at hf
  change fourSifted N e Z ≤ fourMass N e *
    (fourBoundingSieve N e he Z).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) +
        upperErrSum (fourBoundingSieve N e he Z) D
          (upperRosserWeight (ordinarySievePrimeProduct N Z) D) at hf
  rw [fourBoundingSieve_mainSum] at hf
  have herr := fourBoundingSieve_error (e := e) he (D := D) Z
  linarith

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourRawMassBridge

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

noncomputable def fourFullProfiles (N : ℕ) (e : Bool) : Finset (Σ _ : Index, ℕ) :=
  (labels N e).sigma fun t => omega3ProfilePrimes N (lower N e t) (upper N e t)

noncomputable def fourClosedLabels (N : ℕ) (e : Bool) : Finset TruncatedFourPhysical.Quad :=
  if e then FourRoughClosedMass.labels11 N else FourRoughClosedMass.labels10 N

noncomputable def fourRawMass (N : ℕ) (e : Bool) : ℝ :=
  if e then FourRoughClosedMass.rawMass11 N else FourRoughClosedMass.rawMass10 N

def unswitch (x : Σ _ : Index, ℕ) : TruncatedFourPhysical.Label :=
  ⟨(x.1.1,x.1.2.1,x.1.2.2.1,x.2),x.1.2.2.2⟩

theorem unswitch_injective : Function.Injective unswitch := by
  intro x y h
  have hs := congrArg switch h
  simpa only [switch, unswitch] using hs

theorem fourFullProfiles_mass (N : ℕ) (e : Bool) :
    ((fourFullProfiles N e).card : ℝ) = fourMass N e := by
  simp only [fourFullProfiles, card_sigma, Nat.cast_sum, fourMass]

theorem fourFullProfiles_maps {N : ℕ} {e : Bool} :
    Set.MapsTo unswitch (fourFullProfiles N e)
      ((fourClosedLabels N e).sigma fun q => FourRoughClosedMass.cofactor N q) := by
  rintro ⟨⟨a,b,c,n⟩,d⟩ hx
  obtain ⟨ht,hd⟩ := mem_sigma.mp hx
  obtain ⟨ha,_,hza,hb,_,hc,_,hab,hbc,hcw,hn,hr⟩ := base_data (labels_base ht)
  obtain ⟨_,hdP,hlo,hup⟩ := mem_filter.mp hd
  obtain ⟨hcd,hwd⟩ := (lower_iff N d e (a,b,c,n)).mp hlo
  have hN : 0 < N := lt_of_lt_of_le (label_geometry ht).1 (label_le_N ht)
  obtain ⟨hcap,hs⟩ := (upper_iff hN e _ (label_geometry ht).1 d).mp hup
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hbcR : (b : ℝ) ≤ c := by exact_mod_cast hbc.le
  have hcdR : (c : ℝ) ≤ d := by exact_mod_cast hcd.le
  have hw : 0 ≤ (N : ℝ)^FourRoughClosedMass.beta := rpow_nonneg (Nat.cast_nonneg _) _
  have hlabels : (a,b,c,d) ∈ fourClosedLabels N e := by
    cases e
    · apply FourRoughClosedMass.mem_labels.mpr
      exact ⟨(mem_primesIcc hw).mpr ⟨ha,hza,habR.trans (hbcR.trans hcw.le)⟩,
        (mem_primesIcc hw).mpr ⟨hb,habR,hbcR.trans hcw.le⟩,
        (mem_primesIcc hw).mpr ⟨hc,hbcR,hcw.le⟩,
        (mem_primesIcc hw).mpr ⟨hdP,hcdR,hcap.le⟩⟩
    · apply FourRoughClosedMass.mem_labels.mpr
      have hv : 0 ≤ (N : ℝ)^FourRoughClosedMass.lam / c := by positivity
      exact ⟨(mem_primesIcc hw).mpr ⟨ha,hza,habR.trans (hbcR.trans hcw.le)⟩,
        (mem_primesIcc hw).mpr ⟨hb,habR,hbcR.trans hcw.le⟩,
        (mem_primesIcc hw).mpr ⟨hc,hbcR,hcw.le⟩,
        (mem_primesIcc hv).mpr ⟨hdP,hwd rfl,hcap.le⟩⟩
  have hD : 0 < fourModulusProduct (a,b,c,d) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hdP.pos
  have hid : fourModulusProduct (a,b,c,d)*n = cofactor (a,b,c,n)*d := by
    simp only [fourModulusProduct, cofactor]; ring
  have hprod : fourModulusProduct (a,b,c,d)*n < N := hid.symm ▸ hs
  have hnN : n ≤ N := (Nat.le_mul_of_pos_left n hD).trans hprod.le
  have hf : n ∈ FourRoughClosedMass.strictFibre N (a,b,c,d) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),hn,hr,hprod⟩
  exact mem_sigma.mpr ⟨hlabels,FourRoughClosedMass.strictFibre_subset hD hf⟩

theorem fourMass_le_rawMass (N : ℕ) (e : Bool) : fourMass N e ≤ fourRawMass N e := by
  have hc := card_le_card_of_injOn unswitch (fourFullProfiles_maps (N := N) (e := e))
    unswitch_injective.injOn
  rw [← fourFullProfiles_mass]
  have hm : (((fourClosedLabels N e).sigma fun q =>
      FourRoughClosedMass.cofactor N q).card : ℝ) = fourRawMass N e := by
    cases e <;> simp only [fourClosedLabels, fourRawMass, Bool.false_eq_true, ite_false,
      ite_true, FourRoughClosedMass.rawMass10, FourRoughClosedMass.rawMass11,
      FourRoughClosedMass.mass, card_sigma, Nat.cast_sum]
  exact (show (_ : ℝ) ≤ _ by exact_mod_cast hc).trans_eq hm

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenPhysicalLower

namespace Wu2008DoubleSieve.TruncatedElevenPhysicalLower

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open scoped Classical

theorem truncated_fixed_physical_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    TruncatedElevenSignedLower.truncated_fixed_actual_lower (half_pos hε)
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

end Wu2008DoubleSieve.TruncatedElevenPhysicalLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenAllPhysicalLower

namespace Wu2008DoubleSieve.TruncatedElevenAllPhysicalLower

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open scoped Classical

theorem truncated_fixed_all_physical_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    TruncatedElevenPhysicalLower.truncated_fixed_physical_lower (half_pos hε)
  obtain ⟨T2, _, h2⟩ := TruncatedFourPhysical.original_sums_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  dsimp only at ha hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

end Wu2008DoubleSieve.TruncatedElevenAllPhysicalLower

end
