import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart048
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart049

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSW

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

def primeSWBeta (n : ℕ) : ℝ := if n.Prime then 1 else 0

def primeSWInterval (u v : ℝ) : Finset ℕ := Ioc ⌊u⌋₊ ⌊v⌋₊

theorem primeSW_deleted_subset (N : Finset ℕ) {h : ℕ} (hh : h ≠ 0) :
    N.filter (fun n => n.Prime ∧ ¬n.Coprime h) ⊆ h.primeFactors := by
  intro p hp
  obtain ⟨_, hp, hcop⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_iff_not_coprime.mpr hcop, hh⟩

theorem primeSW_deleted_card_le (N : Finset ℕ) {h : ℕ} (hh : h ≠ 0) :
    (N.filter (fun n => n.Prime ∧ ¬n.Coprime h)).card ≤ h.primeFactors.card :=
  card_le_card (primeSW_deleted_subset N hh)

theorem primeSW_primeFactors_le_tau (h : ℕ) : h.primeFactors.card ≤ fouvryTau 2 h := by
  rw [fouvryTau_two]
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,
    (Nat.mem_primeFactors.mp hp).2.2⟩

def primeSWSum (N : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ n ∈ N, if P n then primeSWBeta n else 0

theorem primeSWSum_eq_card (N : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    primeSWSum N P = ((N.filter (fun n => n.Prime ∧ P n)).card : ℝ) := by
  simp only [primeSWSum, primeSWBeta, ← sum_boole]
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp_all

theorem primeSWSum_nonneg (N : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ primeSWSum N P := by rw [primeSWSum_eq_card]; positivity

theorem primeSWSum_sieve_sub (N : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ℕ) :
    primeSWSum N (fun n => P n ∧ n.Coprime h) - primeSWSum N P =
      -primeSWSum N (fun n => P n ∧ ¬n.Coprime h) := by
  unfold primeSWSum
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : P n
  · simp only [hp, true_and, ite_true]
    by_cases hc : n.Coprime h
    · rw [ite_eq_left hc, ite_eq_right (not_not.mpr hc)]
      ring
    · rw [ite_eq_right hc, ite_eq_left hc]
      ring
  · simp only [hp, false_and, ite_false, sub_self, neg_zero]

theorem primeSWSum_sieve_abs_sub_le (N : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] {h : ℕ} (hh : h ≠ 0) :
    |primeSWSum N (fun n => P n ∧ n.Coprime h) - primeSWSum N P| ≤
      (fouvryTau 2 h : ℝ) := by
  rw [primeSWSum_sieve_sub, abs_neg, abs_of_nonneg (primeSWSum_nonneg _ _),
    primeSWSum_eq_card]
  exact_mod_cast (card_le_card (show
    N.filter (fun n => n.Prime ∧ (P n ∧ ¬n.Coprime h)) ⊆
      N.filter (fun n => n.Prime ∧ ¬n.Coprime h) from by
    intro n hn
    obtain ⟨hn, hp, _, hc⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, hp, hc⟩)).trans
      ((primeSW_deleted_card_le N hh).trans (primeSW_primeFactors_le_tau h))

theorem primeSW_sieve_discrepancy_sub_le (N : Finset ℕ) {d h : ℕ}
    (hd : 0 < d) (hh : 0 < h) (b : ℕ) :
    |betaCoprimeAPDiscrepancy N primeSWBeta d h b -
      betaCoprimeAPDiscrepancy N primeSWBeta d 1 b| ≤
        2 * (fouvryTau 2 h : ℝ) := by
  have hφ : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφ0 : (0 : ℝ) < d.totient := lt_of_lt_of_le zero_lt_one hφ
  have hAP := primeSWSum_sieve_abs_sub_le N (fun n => Nat.ModEq d n b) hh.ne'
  have hmass := primeSWSum_sieve_abs_sub_le N (fun n => n.Coprime d) hh.ne'
  have he : betaCoprimeAPDiscrepancy N primeSWBeta d h b -
      betaCoprimeAPDiscrepancy N primeSWBeta d 1 b =
      (primeSWSum N (fun n => Nat.ModEq d n b ∧ n.Coprime h) -
        primeSWSum N (fun n => Nat.ModEq d n b)) -
      (primeSWSum N (fun n => n.Coprime d ∧ n.Coprime h) -
        primeSWSum N (fun n => n.Coprime d)) / d.totient := by
    simp only [betaCoprimeAPDiscrepancy, coprimeMass, primeSWSum,
      Nat.coprime_mul_iff_right, mul_one, and_comm]
    simp only [Nat.coprime_one_right_eq_true, and_true]
    ring
  rw [he]
  calc
    _ ≤ |primeSWSum N (fun n => Nat.ModEq d n b ∧ n.Coprime h) -
        primeSWSum N (fun n => Nat.ModEq d n b)| +
      |primeSWSum N (fun n => n.Coprime d ∧ n.Coprime h) -
        primeSWSum N (fun n => n.Coprime d)| / d.totient := by
      calc
        _ ≤ |primeSWSum N (fun n => Nat.ModEq d n b ∧ n.Coprime h) -
            primeSWSum N (fun n => Nat.ModEq d n b)| +
          |(primeSWSum N (fun n => n.Coprime d ∧ n.Coprime h) -
            primeSWSum N (fun n => n.Coprime d)) / d.totient| := abs_sub _ _
        _ = _ := by rw [abs_div, Nat.abs_cast]
    _ ≤ (fouvryTau 2 h : ℝ) + (fouvryTau 2 h : ℝ) / d.totient := by
      exact add_le_add hAP (div_le_div_of_nonneg_right hmass hφ0.le)
    _ ≤ _ := by have := div_le_self (Nat.cast_nonneg (fouvryTau 2 h)) hφ; linarith

theorem primeSWSum_mono (N M : Finset ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hNM : N ⊆ M)
    (hPQ : ∀ n ∈ N, P n → Q n) : primeSWSum N P ≤ primeSWSum M Q := by
  rw [primeSWSum_eq_card, primeSWSum_eq_card]
  exact_mod_cast card_le_card (show N.filter (fun n => n.Prime ∧ P n) ⊆
    M.filter (fun n => n.Prime ∧ Q n) from by
    intro n hn
    obtain ⟨hn, hp, hP⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hNM hn, hp, hPQ n hn hP⟩)

theorem primeSW_discrepancy_eq (N : Finset ℕ) (d h b : ℕ) :
    betaCoprimeAPDiscrepancy N primeSWBeta d h b =
      primeSWSum N (fun n => n.Coprime h ∧ Nat.ModEq d n b) -
        primeSWSum N (fun n => n.Coprime (d * h)) / d.totient := rfl

theorem primeSWSum_le_card (N : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    primeSWSum N P ≤ (N.card : ℝ) := by
  rw [primeSWSum_eq_card]
  exact_mod_cast card_le_card (filter_subset _ _)

theorem primeSW_discrepancy_le_card (N : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (h b : ℕ) : |betaCoprimeAPDiscrepancy N primeSWBeta d h b| ≤ 2 * N.card := by
  rw [primeSW_discrepancy_eq]
  have hφ : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφ0 : (0 : ℝ) ≤ d.totient := Nat.cast_nonneg _
  calc
    _ ≤ primeSWSum N (fun n => n.Coprime h ∧ Nat.ModEq d n b) +
        primeSWSum N (fun n => n.Coprime (d * h)) / d.totient := by
      simpa only [abs_of_nonneg (primeSWSum_nonneg _ _),
        abs_of_nonneg (div_nonneg (primeSWSum_nonneg _ _) hφ0)] using
        abs_sub (primeSWSum N (fun n => n.Coprime h ∧ Nat.ModEq d n b))
          (primeSWSum N (fun n => n.Coprime (d * h)) / d.totient)
    _ ≤ (N.card : ℝ) + (N.card : ℝ) / d.totient := by
      exact add_le_add (primeSWSum_le_card _ _)
        (div_le_div_of_nonneg_right (primeSWSum_le_card _ _) hφ0)
    _ ≤ _ := by have := div_le_self (Nat.cast_nonneg N.card) hφ; linarith

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIISourceLargeLogMoving

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 5000000 in

private theorem wu409_caseII_raw_cubic_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  exact MathlibNt.SieveTheory.caseII_cubic_carrier_quotient_scale
    (D := D) (Dmin := Dmin) (d := d) S hDmin hD

set_option maxHeartbeats 5000000 in

theorem caseII_sameCAt_to_literal_moving
    (S : BoundingSieve) (H : Section13HatLayers)
    {M D : ℕ} {d Δ C K s : ℝ}
    (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  dsimp [Lemma144CaseIISameCAt] at h
  rw [suzukiActualT_eq_parity_sum, ← sourceParityIndices_eq_actualParityCarrier]
  exact h

set_option maxHeartbeats 5000000 in

theorem exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hDmin : 2 ≤ Dmin) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (N D : ℕ) (s : ℝ),
        C1min ≤ C1 → 3 ≤ C → 2 ≤ K → 2 ≤ D →
        HasDimensionOneLocalProductBound S K →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Odd N → 3 ≤ N → 1 < s → s ≤ 3 →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin →
        Lemma144CaseIISameCAt S H N D d Δ C K s := by
  have hbeta : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
  have hd7 : 7 < d := by
    have hfrac : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hbeta]
      nlinarith [hsrc.hDelta_pos]
    exact hfrac.trans_lt hsrc.h14_1
  have hd1 : 1 < d := by linarith
  obtain ⟨Dg, _hDg, hg⟩ :=
    exists_sourceSigma_doubleRounded_geometry_threshold d hd1
  obtain ⟨Derr, herrorAt⟩ := eventually_atTop.1
    (eventually_caseII_errorEnvelope_transport_uniform_in_S H hH hd1)
  obtain ⟨Dcoord, hcoordinateAt⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨D146, _hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Cgap, hCgap1, hgap⟩ :=
    exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform hH hsrc
  obtain ⟨Ccase, CB, hCcase0, hCB0, hCaseBAll⟩ :=
    claim145_caseB_uniform_in_S H hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
      hsrc.one_le_theta hH
  obtain ⟨Dconst, _hDconst, hconst3⟩ :=
    exists_claim145_gap_constant_threshold (C := (3 : ℝ)) (C145 := CB)
      (by norm_num) hsrc.hDelta_lt
  let A : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let Dlarge : ℝ := Real.exp (max 1 (3 * A))
  let C1min : ℝ :=
    3 + max 0 Cgap + max 0 Ccase + max 0 Dg +
      (Derr : ℝ) + (Dcoord : ℝ) + max 0 D146 + max 0 Dconst +
      max 0 Dlarge + (Dmin ^ 2 : ℝ)
  have hmGap : 0 ≤ max (0 : ℝ) Cgap := le_max_left _ _
  have hmCase : 0 ≤ max (0 : ℝ) Ccase := le_max_left _ _
  have hmDg : 0 ≤ max (0 : ℝ) Dg := le_max_left _ _
  have hm146 : 0 ≤ max (0 : ℝ) D146 := le_max_left _ _
  have hmConst : 0 ≤ max (0 : ℝ) Dconst := le_max_left _ _
  have hmLarge : 0 ≤ max (0 : ℝ) Dlarge := le_max_left _ _
  have hCmin1 : 1 ≤ C1min := by
    dsimp [C1min]
    nlinarith [hmGap, hmCase, hmDg, hm146, hmConst, hmLarge]
  refine ⟨C1min, hCmin1, ?_⟩
  intro S C1 C K N D s hCmin hC3 hK hD2 hlocal hlarge hN hN3 hs1 hs3 hglobal
  have hCaseB := hCaseBAll S
  have hC10 : 0 ≤ C1 := hCmin1.trans hCmin |>.trans' zero_le_one
  have hK1 : 1 ≤ K := by linarith
  have hKpow : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hsrc.hTheta_pos.le
  have hC1log : C1 < Real.log (D : ℝ) := by
    calc
      C1 = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log (D : ℝ) := hlarge
  have hCminlog : C1min < Real.log (D : ℝ) := hCmin.trans_lt hC1log
  have hDnat1 : 1 < D := by omega
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
  have hD0 : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans hDreal1
  have hlogDlt : Real.log (D : ℝ) < (D : ℝ) := by
    exact (Real.log_le_sub_one_of_pos hD0).trans_lt
      (sub_lt_self _ zero_lt_one)
  have hCminD : C1min < (D : ℝ) := hCminlog.trans hlogDlt
  have hcuts : Cgap ≤ C1min ∧ Ccase ≤ C1min ∧ Dg ≤ C1min ∧
      (Derr : ℝ) ≤ C1min ∧ (Dcoord : ℝ) ≤ C1min ∧ D146 ≤ C1min ∧
      Dconst ≤ C1min ∧ Dlarge ≤ C1min ∧ (Dmin ^ 2 : ℝ) ≤ C1min := by
    dsimp [C1min]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_right (0 : ℝ) Cgap, le_max_right (0 : ℝ) Ccase,
        le_max_right (0 : ℝ) Dg, le_max_right (0 : ℝ) D146,
        le_max_right (0 : ℝ) Dconst, le_max_right (0 : ℝ) Dlarge,
        Nat.cast_nonneg (α := ℝ) Derr, Nat.cast_nonneg (α := ℝ) Dcoord,
        sq_nonneg (Dmin : ℝ)]
  obtain ⟨hCgap, hCcase, hDg, hDerrR, hDcoordR, hD146, hDconst, hDlarge, hDsqR⟩ := hcuts
  have hDg := hDg.trans hCminD.le
  have hDerrR := hDerrR.trans hCminD.le
  have hDcoordR := hDcoordR.trans hCminD.le
  have hD146 := hD146.trans hCminD.le
  have hDconst := hDconst.trans hCminD.le
  have hDlarge := hDlarge.trans hCminD.le
  have hDsq : Dmin ^ 2 ≤ D := by exact_mod_cast hDsqR.trans hCminD.le
  have herrorD := herrorAt D (by exact_mod_cast hDerrR) S
  have hcoordinateD := hcoordinateAt D (by exact_mod_cast hDcoordR) S
  have hCgap := hCgap.trans hCmin
  have hCcase := hCcase.trans hCmin
  have hD4 : 4 ≤ D := by
    have : 4 ≤ Dmin ^ 2 := by nlinarith
    exact this.trans hDsq
  have hDnat1 : 1 < D := by omega
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
  let y : ℕ := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let σ : ℝ := sourceSigma (D : ℝ) d
  have g := hg S D hDg s hs1 hs3
  have hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S y) D Dmin σ 3 := by
    simpa [y, σ] using wu409_caseII_raw_cubic_scale (d := d) S hDmin hDsq
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp _hpl hpu
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hrootle : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (y : ℝ) := by
      simpa [y] using Nat.le_ceil ((D : ℝ) ^ (1 / (3 : ℝ)))
    have hpD : (2 : ℝ) * p ≤ (D : ℝ) := by
      have hpyle : (p : ℝ) ≤ (y : ℝ) := hpu.le.trans hrootle
      linarith [g.hyDhalf]
    exact ⟨hp2, by exact_mod_cast hpD⟩
  have hdomains : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
    intro p hpCarrier
    have hp' := hpCarrier
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    have hpFull : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hp'.1).1
    obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
    have hinherited2 : 2 ≤ inheritedCoordinate D p :=
      (caseII_raw_inherited_gt_two hp2 (by omega) (by simpa [y] using hp'.2.2)).le
    have hrec2 : 2 ≤ recursiveCoordinate D p :=
      hinherited2.trans (coordinate_bounds hp2 h2p).1
    have hNm : (N - 1) % 2 = 0 := by
      have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
      omega
    constructor <;> simp [KappaOneModel.parityDomain, *]
  have herror : CaseIIErrorEnvelopeTransport S H N D d :=
    herrorD N s hN hs1 hs3 (by simpa [y, σ] using hdomains)
  have hsource : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
    intro p hpCarrier
    have hp' := hpCarrier
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    have hpFull : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hp'.1).1
    obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
    exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
      hp2 h2p (hdomains p hpCarrier).1 (hdomains p hpCarrier).2
  have hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3 := by
    intro p hpCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S y :=
      (Finset.mem_filter.mp hpCarrier).1
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpSupport).1
    have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
    change (∑ m ∈ sourceParityIndices (N - 1),
      suzukiSourceV S m (D ⌈/⌉ p) p) ≤ _
    rw [sourceParityIndices_eq_actualParityCarrier,
      ← suzukiActualT_eq_parity_sum]
    have hpCarrierFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 3 := by
      exact Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp hpSupport).1, (Finset.mem_filter.mp hpCarrier).2⟩
    exact hglobal (D ⌈/⌉ p) p hqmin hq2 hpPrime.two_le
      (recursiveCoordinate D p) (hdomains p hpCarrier).2
      (by simpa [σ] using hcoordinateD 3 (by norm_num) p hpCarrierFull)
      (recursiveCoordinate_power_identity hpPrime.two_le hq2)
  have hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C K σ σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤
        caseIIOddClaim145Endpoint S d N D := by
    intro _
    have hrec := suzukiActualT_caseI_recurrence_natCeil
      (S := S) (N := N) (D := D) (s := σ)
      (by omega) (by omega) (by simpa [σ] using g.h3σ) rfl
    rw [caseIIOddClaim145Endpoint]
    simp_rw [sourceParityIndices_eq_actualParityCarrier,
      ← suzukiActualT_eq_parity_sum]
    simpa [σ] using le_of_eq hrec.symm
  have hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p := by
    intro p hp
    have hpf : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact (S.nu_pos_of_prime p (Nat.mem_primeFactors.mp hpf).1
      (Nat.mem_primeFactors.mp hpf).2.1).le
  have hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    intro p hp
    have hps : p ∈ suzukiSupportedBelow S y := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hps).1
    have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ D ⌈/⌉ p by omega))
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
    intro p hp _hpl hpu
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact (hH.positive _ _ (by
      have := caseII_raw_inherited_gt_two hp2 hDnat1 hpu
      linarith)).le
  have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
    intro p hp hpl hpu
    obtain ⟨hp2, h2p⟩ := hceil p hp (by simpa [σ] using hpl) hpu
    exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hsrc.hDelta_pos
      (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
  obtain ⟨hi, hii, hiiiAll⟩ := h146 (D : ℝ) hD146
  have hsign3 : 2 + (ErrorSign.ofDepth N).epsilon ≤ (3 : ℝ) := by
    rw [ErrorSign.ofDepth_of_odd hN]
    norm_num [ErrorSign.epsilon]
  have hiii := (hiiiAll (ErrorSign.ofDepth N) 3 hsign3 g.h3σ).le
  have hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ) := by
    apply Real.rpow_nonneg
    have hσ0 : 0 < σ := by dsimp [σ]; linarith [g.h3σ]
    have : 1 / σ ≤ 1 := (div_le_one hσ0).2 (by linarith [g.h3σ])
    linarith
  have hLambda := lambda_three_le_perturb_three_mul_lambda_caseII
    hH.toSection13HatContract hDreal1 (by linarith : 0 ≤ d)
    (zero_lt_one.trans hs1) hs3
  have hE := one_third_le_errorEnvelope_caseII
    (d := d) hH.toSection13HatContract hN hDreal1 hs1 hs3
  have hP : 3 ≤ C * Real.exp (Real.sqrt K) := by
    have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
    calc
      3 ≤ C := hC3
      _ = C * 1 := by ring
      _ ≤ C * Real.exp (Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
  have hPE : 1 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s := by
    nlinarith [mul_le_mul hP hE (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by positivity : 0 ≤ C * Real.exp (Real.sqrt K))]


  have hrelative :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
        caseIIOddClaim145Endpoint S d N D + suzukiVProduct S (z : ℝ) *
          (finiteSourceLayer 1 2 N s +
            (C * Real.exp (Real.sqrt K)) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ) *
              caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ
                (sourceSigma (D : ℝ) d) K) := by
    exact caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
      (σ := σ) (C := C) (C1 := C) (K := K) (ΘK := σ)
      (Δ := Δ) (d := d) (B0 := caseIIOddClaim145Endpoint S d N D) (s := s)
      hH.toSection13HatContract hN (by omega) g.hycube g.hyceil g.hyDhalf
      g.h3σ g.hD g.hDlarge g.hwy g.hy2 g.hyr2 g.hw2 hEndpoint hnu
      (by linarith) hlog hdomains herror hIH
      (by
        rw [hH.toSection13HatContract.betaHat_eq, ErrorSign.ofDepth_of_odd hN]
        norm_num [ErrorSign.epsilon])
      hK hlocal (by simpa [σ] using hii) hsrc.hDelta_pos hsrc.hDelta_lt
      (by simpa [σ] using hceil) hT h1413 hs1 hs3 g.hyrzr g.hyz
      g.hyLower g.hyUpper g.hzceil g.hzr2 g.h3dlog hE hcut hiii
      (by rw [ErrorSign.ofDepth_of_odd hN]; exact hLambda) hP hPE
  have hB := hCaseB C1 K N D (sourceSigma (D : ℝ) d)
    hCcase hK hlocal hD2 (by linarith [g.h3σ]) hlarge le_rfl
  have hendpointClaim : caseIIOddClaim145Endpoint S d N D ≤
      CB * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := by
    simpa [ActualClaim145BoundAt, caseIIOddClaim145Endpoint] using hB
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hlogLarge : 3 * A ≤ Real.log (D : ℝ) := by
    have hmax : max 1 (3 * A) ≤ Real.log (D : ℝ) := by
      apply (Real.le_log_iff_exp_le hD0).2
      exact hDlarge
    exact (le_max_right 1 (3 * A)).trans hmax
  have hcoordLarge : A ≤ (1 / 3 : ℝ) * Real.log (D : ℝ) := by linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    have hexp : 1 / s ≤ (1 : ℝ) := by rw [div_le_one hs0]; exact hs1.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hDreal1.le hexp
  have hzDnat : z ≤ D := by dsimp [z]; exact Nat.ceil_le.mpr hrootD
  have hzD : (z : ℝ) ≤ (D : ℝ) := by exact_mod_cast hzDnat
  have hV := suzukiVProduct_mono_antitone S hzD
  have hsdomain : s ∈ KappaOneModel.parityDomain 2 N := by
    rw [KappaOneModel.parityDomain, Nat.odd_iff.mp hN]
    norm_num
    exact hs1
  have hEtransport := errorEnvelope_coordinate_transport_full
    hH.toSection13HatContract
    (N := N) (D := (D : ℝ)) (d := d) (σ := sourceSigma (D : ℝ) d)
    (x := s) (y := sourceSigma (D : ℝ) d)
    (by linarith) hDreal1 (by simpa [A] using hcoordLarge) hi hsdomain
    (hs3.trans g.h3σ) le_rfl
  have hEσ0 : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) :=
    errorEnvelope_nonneg H N hDreal1 (by linarith [g.h3σ])
      (hH.positive (ErrorSign.ofDepth N) _ (by linarith [g.h3σ])).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) :=
    Real.rpow_nonneg (Real.log_pos hDreal1).le _
  have hVD : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz : claim14_5VProduct S (D : ℝ) ≤ suzukiVProduct S (z : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using hV
  have hconstBase := hconst3 (D : ℝ) hDconst
  have hconstant : CB ≤ 27 * C * (1 - Δ) * Real.log (D : ℝ) / 32 := by
    calc
      CB ≤ 27 * 3 * (1 - Δ) * Real.log (D : ℝ) / 32 := hconstBase
      _ ≤ 27 * C * (1 - Δ) * Real.log (D : ℝ) / 32 := by
        gcongr
  have hgapD := hgap C1 K N D hCgap hK hD2 hlarge hN hN3
  have hscale :
      CB * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
        suzukiVProduct S (z : ℝ) *
          ((C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) *
            (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
              d Δ (sourceSigma (D : ℝ) d) K)) := by
    unfold claim14_5Scale
    simpa [z, mul_assoc] using claim145_endpoint_absorbed_by_caseII_gap
      hVD hVz (Real.exp_pos (Real.sqrt K)).le hEσ0 hEtransport hL
      (Real.log_pos hDreal1) (by linarith [g.h3σ]) hsrc.hDelta_lt.le
      hCB0.le (by linarith : 0 ≤ C) hgapD hconstant
  have hendpoint : caseIIOddClaim145Endpoint S d N D ≤
      suzukiVProduct S (z : ℝ) *
        ((C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) *
          (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
            d Δ (sourceSigma (D : ℝ) d) K)) := hendpointClaim.trans hscale
  dsimp [Lemma144CaseIISameCAt]
  simpa [sourceParityIndices, z] using
    (caseII_sameC_of_relative_and_endpoint_gap
      (scale := C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
        (Real.log (D : ℝ)) ^ (-Δ))
      (bracket := caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
        d Δ (sourceSigma (D : ℝ) d) K)
      hendpoint hrelative)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144NoDminAllDepthGlue

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem lemma14_4_base_one_full_global_allD
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2 := by
  intro D _hcut hD s hs hsSigma hz2
  by_cases hs3 : s ≤ 3
  · exact lemma14_4_base_one_lowStrip_global_allD hH hΔ1 hCbase hK hlocal
      D s hD hs hs3 hz2
  · have hs3' : 3 < s := lt_of_not_ge hs3
    rw [suzukiActualT_one_natCeil_eq_zero_of_three_lt S (by omega) hs3']
    rw [finiteSourceLayer_one_eq_zero_of_three_le hs3'.le, zero_add]
    have hs1 : 1 < s := by
      norm_num [KappaOneModel.parityDomain] at hs ⊢
      exact hs
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
      errorEnvelope_nonneg H 1 hD1 (by linarith) (hH.positive _ s (by linarith)).le
    have hC0 : 0 ≤ C :=
      (by unfold lemma144BaseOneGlobalConstant; positivity :
        0 ≤ lemma144BaseOneGlobalConstant Δ) |>.trans hCbase
    exact mul_nonneg (suzukiVProduct_nonneg S _) (by positivity)

set_option maxHeartbeats 1200000 in

theorem lemma144_caseI_additive_to_moving
    (S : BoundingSieve) (H : Section13HatLayers)
    {C K d Δ s : ℝ} {M D : ℕ}
    (h : suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
        sigma12InheritedBudget S H M D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply h.trans_eq
  unfold sigma12InheritedBudget
  ring

set_option maxHeartbeats 1200000 in

theorem lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hΔ1 : Δ < 1)
    (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hclaim : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145)
    (hstrict : ∀ (M D : ℕ) (s : ℝ),
      2 ≤ M → s ∈ KappaOneModel.parityDomain 2 M →
      s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
      2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
      C1 * K ^ Θ < Real.log (D : ℝ) →
      s ≤ sourceSigma (D : ℝ) d →
      H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
      suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
    (heven : ∀ (M D : ℕ),
      Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
      C1 * K ^ Θ < Real.log (D : ℝ) →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
      suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
        suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
          finiteSourceLayer 1 2 M 2 +
        sigma12InheritedBudget S H M D
          ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2)
    (hcaseII : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  apply lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases S H
    hC145 hd hCnorm hH hK hlocal
    (lemma14_4_base_one_full_global_allD hH.toSection13HatContract hΔ1 hCbase hK hlocal)
    hclaim
  · intro N D s hN hD hs hsSigma hz hregime hnotII hglobal
    have hlarge : C1 * K ^ Θ < Real.log (D : ℝ) :=
      lt_of_not_ge (fun hsmall => hregime (Or.inl hsmall))
    let M := N + 1
    have hM2 : 2 ≤ M := by dsimp [M]; omega
    by_cases hMeven : Even M
    · by_cases hsEq : s = 2
      · subst s
        exact lemma144_caseI_additive_to_moving S H
          (heven M D hMeven hM2 hsSigma hlarge (by simpa [M] using hglobal))
      · have hs2lt : (2 : ℝ) < s := lt_of_le_of_ne (by
          simpa [M, KappaOneModel.parityDomain, Nat.even_iff.mp hMeven] using hs) (Ne.symm hsEq)
        have hpredMod : (M - 1) % 2 = 1 := by
          have hm := Nat.even_iff.mp hMeven
          omega
        have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
          simp [KappaOneModel.parityDomain, hpredMod]
          linarith
        have hnotOdd : ¬ Odd M := Nat.not_odd_iff_even.mpr hMeven
        have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
          simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
          exact hs2lt.le
        have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
          rw [hH.betaHat_eq]
          simpa [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon] using hs2lt
        exact lemma144_caseI_additive_to_moving S H
          (hstrict M D s hM2 (by simpa [M] using hs) hspred hs2lt.le hlower
            hlarge hsSigma hthreshold (by simpa [M] using hglobal))
    · have hModd : Odd M := Nat.not_even_iff_odd.mp hMeven
      have hs3 : (3 : ℝ) < s := by
        apply lt_of_not_ge
        intro hsle
        exact hnotII ⟨by simpa [M] using hModd, hsle⟩
      have hpredMod : (M - 1) % 2 = 0 := by
        have hm := Nat.odd_iff.mp hModd
        omega
      have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
        simp [KappaOneModel.parityDomain, hpredMod]
        linarith
      have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
        rw [ErrorSign.ofDepth_of_odd hModd]
        norm_num [ErrorSign.epsilon]
        exact hs3.le
      have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
        rw [hH.betaHat_eq, ErrorSign.ofDepth_of_odd hModd]
        norm_num [ErrorSign.epsilon]
        exact hs3
      exact lemma144_caseI_additive_to_moving S H
        (hstrict M D s hM2 (by simpa [M] using hs) hspred (by linarith) hlower
          hlarge hsSigma hthreshold (by simpa [M] using hglobal))
  · exact hcaseII

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLiteralAllDepthLowerRosserExact

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    (S : BoundingSieve) {D z : ℕ} (hD1 : 1 < D) (hzD : z ≤ D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z := by
  let qs := suzukiSupportedBelowList S z
  have hcarrier : qs.toFinset = suzukiSupportedBelow S z := by
    exact suzukiSupportedBelowList_toFinset S z
  have hprime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1
  have hqD : ∀ q ∈ qs, q < D := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact (Finset.mem_filter.mp hq').2.trans_le hzD
  have hordered : qs.Pairwise (· < ·) := by
    exact (Finset.sortedLT_sort (suzukiSupportedBelow S z)).pairwise
  rw [lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum S qs hcarrier
    hprime hqD hordered hD1]
  rw [← suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    S D z hzD]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147LowerFiniteFactor

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiFiniteLowerFactor (N : ℕ) (s : ℝ) : ℝ :=
  1 - finiteSourceLayer 1 2 N s

theorem finiteSourceLayer_two_mul_eq_sum_evenLayers (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m) s =
      ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * (k + 1)) s := by
  classical
  have hcarrier :
      (Finset.Icc 1 (2 * m)).filter (fun n => n % 2 = 0) =
        (Finset.range m).image (fun k => 2 * (k + 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hnEven⟩
      refine ⟨n / 2 - 1, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      constructor <;> omega
  unfold finiteSourceLayer
  rw [Nat.even_iff.mp (even_two_mul m)]
  rw [← Finset.sum_filter]
  rw [hcarrier, Finset.sum_image]
  intro a ha b hb hab
  change 2 * (a + 1) = 2 * (b + 1) at hab
  omega

theorem sourceDiscreteEuler_eq_suzukiVProduct_nat
    (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z = suzukiVProduct S (z : ℝ) := by
  unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
  congr 1
  ext p
  simp

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerEvenLimit

open scoped Classical BigOperators ENNReal

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

noncomputable def suzukiEvenSourceLowerPartialSum (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * (k + 1)) s

theorem suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer (m : ℕ) (s : ℝ) :
    suzukiEvenSourceLowerPartialSum m s = finiteSourceLayer 1 2 (2 * m) s := by
  exact (finiteSourceLayer_two_mul_eq_sum_evenLayers m s).symm

theorem suzukiLayer_one_two_even_nonneg {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * (k + 1)) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne,
    SuzukiFiniteContinuousLayers.KappaOneModel.parityDomain, hs]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorFirstInterval

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MeasureTheory intervalIntegral

open scoped Interval

noncomputable section

noncomputable def suzukiLowerSieveAmplitude : ℝ :=
  3 * (1 + ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3)

noncomputable def suzukiLowerSieveFactorFirstInterval (s : ℝ) : ℝ :=
  suzukiLowerSieveAmplitude / s * ∫ t in (2 : ℝ)..s, (t - 1)⁻¹

theorem suzuki_oddLayer_at_three_nonneg (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * k + 1) 3 := by
  apply suzukiLayer_one_nonneg_on_parityDomain (β := (2 : ℝ)) (by norm_num)
  simp only [suzukiParityDomainOne, KappaOneModel.parityDomain]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  rw [hodd]
  norm_num

theorem suzukiLayer_one_one_two {s : ℝ} (hs₀ : 0 < s) (hs₃ : s ≤ 3) :
    suzukiLayer 1 2 1 s = (3 - s) / s := by
  rw [suzukiLayer_one]
  have hmin : baseLower 2 s = s := by
    unfold baseLower
    apply min_eq_left
    norm_num at hs₃ ⊢
    exact hs₃
  rw [hmin]
  norm_num [dPowDensity, intervalIntegral.integral_const, div_eq_mul_inv]
  field_simp

@[simp] theorem suzukiLayer_one_one_two_eq_zero_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    suzukiLayer 1 2 1 s = 0 := by
  exact suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num at hs ⊢; exact hs)

theorem integral_inv_sub_one_two {s : ℝ} (hs : 2 ≤ s) :
    (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) = Real.log (s - 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) s,
      HasDerivAt (fun y : ℝ => Real.log (y - 1)) ((x - 1)⁻¹) x := by
    intro x hx
    have hx2 : 2 ≤ x := by
      rw [Set.uIcc_of_le hs] at hx
      exact hx.1
    simpa [one_div] using
      ((hasDerivAt_id x).sub_const 1).log (by linarith : x - 1 ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · norm_num
  · exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun x hx => by
        rw [Set.uIcc_of_le hs] at hx
        change x - 1 ≠ 0
        exact ne_of_gt (by linarith [hx.1]))).intervalIntegrable

theorem suzukiLowerSieveFactorFirstInterval_eq_log {s : ℝ}
    (hs₂ : 2 ≤ s) (_hs₄ : s ≤ 4) :
    suzukiLowerSieveFactorFirstInterval s =
      suzukiLowerSieveAmplitude * Real.log (s - 1) / s := by
  rw [suzukiLowerSieveFactorFirstInterval, integral_inv_sub_one_two hs₂]
  ring

end

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorEvenLimitBridge

open scoped Classical BigOperators Interval

open Finset MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

noncomputable def suzukiOddSourceUpperPartialSum (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * k + 1) s

noncomputable def suzukiFiniteLowerAmplitude (m : ℕ) : ℝ :=
  3 * (1 + suzukiOddSourceUpperPartialSum m 3)

noncomputable def suzukiFiniteLowerBoundary (m : ℕ) : ℝ :=
  2 * (1 - suzukiEvenSourceLowerPartialSum m 2)

theorem mul_suzukiLayer_one_two_odd_eq_three_mul_at_three
    {n : ℕ} (hn : n % 2 = 1) (hn3 : 3 ≤ n) {u : ℝ}
    (hu1 : 1 ≤ u) (hu3 : u ≤ 3) :
    u * suzukiLayer 1 2 n u = 3 * suzukiLayer 1 2 n 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := by
    exact ⟨n - 2, (Nat.sub_add_cancel (by omega)).symm⟩
  have heps : sourceEpsilon (j + 2) = 1 := by
    unfold sourceEpsilon
    omega
  have hlower_u : recursionLower 2 u (j + 2) = 3 := by
    unfold recursionLower
    rw [heps]
    norm_num
    rw [max_eq_right hu3]
    apply min_eq_left
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hlower_three : recursionLower 2 3 (j + 2) = 3 := by
    unfold recursionLower
    rw [heps]
    norm_num
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [suzukiLayer_succ_succ, suzukiLayer_succ_succ, hlower_u, hlower_three]
  have hu0 : u ≠ 0 := ne_of_gt (by linarith)
  norm_num [Real.rpow_one, hu0]
  ring_nf

theorem mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu1 : 1 ≤ u) (hu3 : u ≤ 3) :
    u * suzukiOddSourceUpperPartialSum m u =
      suzukiFiniteLowerAmplitude m - u := by
  rw [suzukiOddSourceUpperPartialSum, mul_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
      u * suzukiLayer 1 2 (2 * k + 1) u =
        3 * suzukiLayer 1 2 (2 * k + 1) 3 +
          (if k = 0 then 3 - u else 0) := by
    by_cases hk0 : k = 0
    · subst k
      simp only [mul_zero, zero_add]
      rw [SuzukiFiniteContinuousLayers.suzukiLayer_one_one_two
        (by linarith) hu3,
        SuzukiFiniteContinuousLayers.suzukiLayer_one_one_two_eq_zero_of_three_le
          (by norm_num : (3 : ℝ) ≤ 3)]
      simp only [mul_zero, zero_add, ite_eq_left]
      field_simp
    · rw [ite_eq_right hk0, add_zero]
      apply mul_suzukiLayer_one_two_odd_eq_three_mul_at_three
      · omega
      · omega
      · exact hu1
      · exact hu3
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hzero : 0 ∈ Finset.range m := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_ite_eq', ite_eq_left hzero]
  unfold suzukiFiniteLowerAmplitude suzukiOddSourceUpperPartialSum
  rw [← Finset.mul_sum]
  ring

theorem suzukiOddSourceUpperPartialSum_sub_one
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht2 : 2 ≤ t) (ht4 : t ≤ 4) :
    suzukiOddSourceUpperPartialSum m (t - 1) =
      suzukiFiniteLowerAmplitude m / (t - 1) - 1 := by
  have hweighted := mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub
    hm (u := t - 1) (by linarith) (by linarith)
  have ht0 : t - 1 ≠ 0 := ne_of_gt (by linarith)
  apply (mul_left_cancel₀ ht0)
  field_simp
  nlinarith

theorem mul_suzukiLayer_one_two_even_eq_integral
    (k : ℕ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * suzukiLayer 1 2 (2 * (k + 1)) s =
      ∫ t in s..(2 + (2 * (k + 1) : ℕ)),
        suzukiLayer 1 2 (2 * k + 1) (t - 1) := by
  rw [show 2 * (k + 1) = (2 * k) + 2 by omega,
    suzukiLayer_succ_succ]
  have heps : sourceEpsilon (2 * k + 2) = 0 := by
    unfold sourceEpsilon
    omega
  have hlower : recursionLower 2 s (2 * k + 2) = s := by
    unfold recursionLower
    rw [heps]
    norm_num
    rw [max_eq_left hs2]
    apply min_eq_left
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  rw [hlower]
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  norm_num [dPowDensity, Real.rpow_one, hs0]

private theorem wu420_shifted_odd_layer_continuousOn_Icc (k : ℕ) (b : ℝ) :
    ContinuousOn (fun t : ℝ => suzukiLayer 1 2 (2 * k + 1) (t - 1))
      (Set.Icc (2 : ℝ) b) := by
  have hc : ContinuousOn (suzukiLayer 1 2 (2 * k + 1))
      (SuzukiFiniteContinuousLayers.KappaOneModel.closedDomain 2 (2 * k + 1)) := by
    exact (SuzukiFiniteContinuousLayers.KappaOneModel.regular
        (β := (2 : ℝ)) (by norm_num) (2 * k + 1)).continuous.congr
      (fun u _ =>
        (SuzukiFiniteContinuousLayers.KappaOneModel.layer_eq_suzukiLayer
          2 (2 * k + 1) u).symm)
  change ContinuousOn
    ((fun u => suzukiLayer 1 2 (2 * k + 1) u) ∘ fun t => t - 1)
    (Set.Icc (2 : ℝ) b)
  apply hc.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  unfold SuzukiFiniteContinuousLayers.KappaOneModel.closedDomain
  simp only [Set.mem_Ici, SuzukiFiniteContinuousLayers.KappaOneModel.eps]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  rw [hodd]
  norm_num
  linarith [ht.1]

theorem mul_suzukiLayer_one_two_even_eq_at_two_sub_integral
    (k : ℕ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * suzukiLayer 1 2 (2 * (k + 1)) s =
      2 * suzukiLayer 1 2 (2 * (k + 1)) 2 -
        ∫ t in (2 : ℝ)..s, suzukiLayer 1 2 (2 * k + 1) (t - 1) := by
  let f : ℝ → ℝ := fun t => suzukiLayer 1 2 (2 * k + 1) (t - 1)
  let b : ℝ := 2 + (2 * (k + 1) : ℕ)
  have hsb : s ≤ b := by
    dsimp [b]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    norm_num [Nat.cast_add, Nat.cast_mul]
    linarith
  have hcont : ContinuousOn f (Set.Icc (2 : ℝ) b) :=
    wu420_shifted_odd_layer_continuousOn_Icc k b
  have hInt2b : IntervalIntegrable f MeasureTheory.volume 2 b :=
    by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ b)]
  have hInt2s : IntervalIntegrable f MeasureTheory.volume 2 s :=
    hInt2b.mono_set (by
      rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ b), Set.uIcc_of_le hs2]
      exact Set.Icc_subset_Icc_right hsb)
  have hIntsb : IntervalIntegrable f MeasureTheory.volume s b :=
    hInt2b.mono_set (by
      rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ b), Set.uIcc_of_le hsb]
      exact Set.Icc_subset_Icc_left hs2)
  rw [mul_suzukiLayer_one_two_even_eq_integral k hs2 hs4,
    mul_suzukiLayer_one_two_even_eq_integral k (by norm_num) (by norm_num)]
  change (∫ t in s..b, f t) = (∫ t in (2 : ℝ)..b, f t) - ∫ t in (2 : ℝ)..s, f t
  rw [eq_sub_iff_add_eq]
  simpa [add_comm] using intervalIntegral.integral_add_adjacent_intervals hInt2s hIntsb

theorem suzuki_even_partial_finite_conservation
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * suzukiEvenSourceLowerPartialSum m s =
      -suzukiFiniteLowerBoundary m + s -
        suzukiFiniteLowerAmplitude m *
          (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) := by
  rw [suzukiEvenSourceLowerPartialSum, mul_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :=
    mul_suzukiLayer_one_two_even_eq_at_two_sub_integral k hs2 hs4
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hInts : ∀ k ∈ Finset.range m,
      IntervalIntegrable (fun t : ℝ => suzukiLayer 1 2 (2 * k + 1) (t - 1))
        MeasureTheory.volume 2 s := by
    intro k _hk
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs2]
    exact wu420_shifted_odd_layer_continuousOn_Icc k s
  rw [← intervalIntegral.integral_finsetSum hInts]
  have hsumfun : (fun t : ℝ => ∑ k ∈ Finset.range m,
      suzukiLayer 1 2 (2 * k + 1) (t - 1)) =
      fun t => suzukiOddSourceUpperPartialSum m (t - 1) := by
    funext t
    rfl
  rw [hsumfun]
  have hcongr :
      (∫ t in (2 : ℝ)..s, suzukiOddSourceUpperPartialSum m (t - 1)) =
        ∫ t in (2 : ℝ)..s,
          suzukiFiniteLowerAmplitude m * (t - 1)⁻¹ - 1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (2 : ℝ) s := by
      simpa [Set.uIcc_of_le hs2] using ht
    change suzukiOddSourceUpperPartialSum m (t - 1) =
      suzukiFiniteLowerAmplitude m * (t - 1)⁻¹ - 1
    rw [suzukiOddSourceUpperPartialSum_sub_one hm ht'.1 (ht'.2.trans hs4)]
    ring
  rw [hcongr]
  have hInvInt : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹)
      MeasureTheory.volume 2 s := by
    exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun t ht => by
        rw [Set.uIcc_of_le hs2] at ht
        change t - 1 ≠ 0
        exact ne_of_gt (by linarith [ht.1]))).intervalIntegrable
  rw [intervalIntegral.integral_sub
      (hInvInt.const_mul (suzukiFiniteLowerAmplitude m))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  unfold suzukiFiniteLowerBoundary suzukiEvenSourceLowerPartialSum
  simp only [smul_eq_mul, mul_one]
  rw [← Finset.mul_sum]
  ring

theorem one_sub_evenPartialSum_eq_firstInterval_add_residuals
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    1 - suzukiEvenSourceLowerPartialSum m s =
      SuzukiFiniteContinuousLayers.suzukiLowerSieveFactorFirstInterval s +
        suzukiFiniteLowerBoundary m / s +
        (suzukiFiniteLowerAmplitude m -
            SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) / s *
          (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) := by
  have hcon := suzuki_even_partial_finite_conservation hm hs2 hs4
  rw [SuzukiFiniteContinuousLayers.suzukiLowerSieveFactorFirstInterval]
  change 1 - suzukiEvenSourceLowerPartialSum m s =
    SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / s *
        (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) +
      suzukiFiniteLowerBoundary m / s +
      (suzukiFiniteLowerAmplitude m -
          SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) / s *
        (∫ t in (2 : ℝ)..s, (t - 1)⁻¹)
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  simp only [inv_eq_one_div] at hcon
  field_simp
  linear_combination -hcon

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEvenSourceLayerRealLimit

open scoped Classical BigOperators ENNReal

open Finset Filter Topology Set

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiEvenSourceLowerPartialSum_bounded_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiEvenSourceLowerPartialSum m s ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * s * H.T .minus s, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiEvenSourceLowerPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (le_trans (by norm_num) hs))
        (le_of_lt (hH.positive .minus s (by linarith)))
  | succ m =>
      have hEven : Even (2 * (m + 1)) := even_two_mul (m + 1)
      have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * (m + 1)) := by
        simp [KappaOneModel.parityDomain, Nat.even_iff.mp hEven, hs]
      have hbound := hall (2 * (m + 1)) s (by omega) hdom
      rw [ErrorSign.ofDepth_of_even hEven] at hbound
      rw [suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer]
      have hspos : 0 < s := by linarith
      apply le_of_mul_le_mul_left _ hspos
      calc
        s * finiteSourceLayer 1 2 (2 * (m + 1)) s ≤
            C * s ^ 2 * H.T .minus s := hbound
        _ = s * (C * s * H.T .minus s) := by ring

theorem summable_suzukiLayer_one_two_even_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * (k + 1)) s) := by
  obtain ⟨B, hB⟩ :=
    suzukiEvenSourceLowerPartialSum_bounded_of_sourceContract hH hs
  apply summable_of_sum_range_le (fun k => suzukiLayer_one_two_even_nonneg hs k)
  intro m
  simpa [suzukiEvenSourceLowerPartialSum] using hB m

noncomputable def suzukiEvenSourceLowerLayerLimit (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1)) s

theorem tendsto_suzukiEvenSourceLowerPartialSum_real
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Tendsto (fun m => suzukiEvenSourceLowerPartialSum m s) atTop
      (𝓝 (suzukiEvenSourceLowerLayerLimit s)) := by
  exact (summable_suzukiLayer_one_two_even_of_sourceContract hH hs).hasSum.tendsto_sum_nat

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveAmplitudeLimit

open scoped Classical BigOperators

open Finset Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiOddSourceUpperPartialSum_succ (m : ℕ) (s : ℝ) :
    suzukiOddSourceUpperPartialSum (m + 1) s =
      suzukiOddSourceUpperPartialSum m s + suzukiLayer 1 2 (2 * m + 1) s := by
  unfold suzukiOddSourceUpperPartialSum
  rw [Finset.sum_range_succ]

theorem finiteSourceLayer_two_mul_add_one_eq_oddPartialSum
    (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m + 1) s =
      suzukiOddSourceUpperPartialSum (m + 1) s := by
  induction m with
  | zero =>
      simp [finiteSourceLayer, suzukiOddSourceUpperPartialSum]
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        finiteSourceLayer_add_two, ih]
      rw [suzukiOddSourceUpperPartialSum_succ (m + 1)]
      congr 1

theorem suzukiOddSourceUpperPartialSum_bounded_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiOddSourceUpperPartialSum m 3 ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * 3 * H.T .plus 3, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiOddSourceUpperPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (by norm_num))
        (le_of_lt (hH.positive .plus 3 (by norm_num)))
  | succ m =>
      have hOdd : Odd (2 * m + 1) :=
        Nat.odd_iff.mpr (by omega)
      have hdom : (3 : ℝ) ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
        simp [KappaOneModel.parityDomain]
        norm_num
      have hbound := hall (2 * m + 1) 3 (by omega) hdom
      rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
      rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
      calc
        3 * finiteSourceLayer 1 2 (2 * m + 1) 3 ≤
            C * 3 ^ 2 * H.T .plus 3 := hbound
        _ = 3 * (C * 3 * H.T .plus 3) := by ring

theorem summable_suzukiLayer_one_two_odd_at_three_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * k + 1) 3) := by
  obtain ⟨B, hB⟩ :=
    suzukiOddSourceUpperPartialSum_bounded_of_sourceContract hH
  apply summable_of_sum_range_le
    SuzukiFiniteContinuousLayers.suzuki_oddLayer_at_three_nonneg
  intro m
  simpa [suzukiOddSourceUpperPartialSum] using hB m

theorem tendsto_suzukiOddSourceUpperPartialSum
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun m => suzukiOddSourceUpperPartialSum m 3) atTop
      (𝓝 (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3)) := by
  exact
    (summable_suzukiLayer_one_two_odd_at_three_of_sourceContract hH).hasSum.tendsto_sum_nat

theorem tendsto_suzukiFiniteLowerAmplitude
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiFiniteLowerAmplitude atTop
      (𝓝 SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) := by
  have hsum := tendsto_suzukiOddSourceUpperPartialSum hH
  change Tendsto
    (fun m => 3 * (1 + suzukiOddSourceUpperPartialSum m 3)) atTop
    (𝓝 (3 * (1 + ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3)))
  exact (tendsto_const_nhds.add hsum).const_mul 3

theorem tendsto_suzukiFiniteLowerAmplitude_residual_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) (s : ℝ) :
    Tendsto
      (fun m =>
        (suzukiFiniteLowerAmplitude m -
            SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) / s *
          (∫ t in (2 : ℝ)..s, (t - 1)⁻¹))
      atTop (𝓝 0) := by
  have hsub : Tendsto
      (fun m => suzukiFiniteLowerAmplitude m -
        SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude)
      atTop
      (𝓝 (SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude -
        SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude)) :=
    (tendsto_suzukiFiniteLowerAmplitude hH).sub tendsto_const_nhds
  simpa using (hsub.div_const s).mul_const
    (∫ t in (2 : ℝ)..s, (t - 1)⁻¹)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteLowerBoundaryLimit

open scoped Classical BigOperators

open Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiLowerBoundaryLimit : ℝ :=
  2 * (1 - suzukiEvenSourceLowerLayerLimit 2)

theorem tendsto_suzukiFiniteLowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiFiniteLowerBoundary atTop (𝓝 suzukiLowerBoundaryLimit) := by
  have hmass := tendsto_suzukiEvenSourceLowerPartialSum_real hH
    (s := (2 : ℝ)) (by norm_num)
  unfold suzukiFiniteLowerBoundary suzukiLowerBoundaryLimit
  simpa only [] using ((tendsto_const_nhds.sub hmass).const_mul (2 : ℝ))

theorem suzukiLowerBoundaryLimit_eq_zero_iff :
    suzukiLowerBoundaryLimit = 0 ↔ suzukiEvenSourceLowerLayerLimit 2 = 1 := by
  unfold suzukiLowerBoundaryLimit
  constructor <;> intro h <;> linarith

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118KappaOneBoundaryAdjoint

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

def suzukiProposition118KappaOneSourceAdjoint (s : ℝ) : ℝ := s - 1

def suzukiProposition118KappaOneRho : ℝ := 1

def suzukiProposition118KappaOneBeta : ℝ :=
  suzukiProposition118KappaOneRho + 1

noncomputable def suzukiProposition118LowerBoundaryPairingScalar (A : ℝ) : ℝ :=
  -suzukiProposition118KappaOneSourceAdjoint
      suzukiProposition118KappaOneBeta * suzukiLowerBoundaryLimit +
    A * suzukiProposition118KappaOneSourceAdjoint
      (suzukiProposition118KappaOneBeta - 1)

theorem suzukiProposition118LowerBoundaryPairingScalar_eq_neg (A : ℝ) :
    suzukiProposition118LowerBoundaryPairingScalar A =
      -suzukiLowerBoundaryLimit := by
  simp [suzukiProposition118LowerBoundaryPairingScalar,
    suzukiProposition118KappaOneSourceAdjoint,
    suzukiProposition118KappaOneBeta,
    suzukiProposition118KappaOneRho]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceSeriesPairing

open scoped Classical BigOperators Interval

open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiProposition118SourceTPlus (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) s

noncomputable def suzukiProposition118SourceTMinus (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1)) s

@[simp] theorem suzukiProposition118SourceTMinus_eq (s : ℝ) :
    suzukiProposition118SourceTMinus s = suzukiEvenSourceLowerLayerLimit s := rfl

theorem suzukiLayer_one_two_odd_nonneg {s : ℝ} (hs : 1 < s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * k + 1) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain]
  linarith

theorem suzukiOddSourceUpperPartialSum_bounded_of_sourceContract_at
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiOddSourceUpperPartialSum m s ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * s * H.T .plus s, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiOddSourceUpperPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (le_of_lt (by linarith : 0 < s)))
        (le_of_lt (hH.positive .plus s (by linarith)))
  | succ m =>
      have hOdd : Odd (2 * m + 1) := Nat.odd_iff.mpr (by omega)
      have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
        simp [KappaOneModel.parityDomain]
        linarith
      have hbound := hall (2 * m + 1) s (by omega) hdom
      rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
      apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
      rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
      calc
        s * finiteSourceLayer 1 2 (2 * m + 1) s ≤
            C * s ^ 2 * H.T .plus s := hbound
        _ = s * (C * s * H.T .plus s) := by ring

theorem summable_suzukiProposition118SourceTPlus_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * k + 1) s) := by
  obtain ⟨B, hB⟩ :=
    suzukiOddSourceUpperPartialSum_bounded_of_sourceContract_at hH hs
  apply summable_of_sum_range_le (fun k => suzukiLayer_one_two_odd_nonneg hs k)
  intro m
  simpa [suzukiOddSourceUpperPartialSum] using hB m

theorem summable_suzukiProposition118SourceTMinus_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * (k + 1)) s) :=
  summable_suzukiLayer_one_two_even_of_sourceContract hH hs

theorem mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * suzukiProposition118SourceTPlus s =
      SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude - s := by
  have hsSum :=
    (summable_suzukiProposition118SourceTPlus_of_sourceContract hH hs1).hasSum.tendsto_sum_nat
  have hAmp := tendsto_suzukiFiniteLowerAmplitude hH
  have hfinite : ∀ m : ℕ, 1 ≤ m →
      s * suzukiOddSourceUpperPartialSum m s = suzukiFiniteLowerAmplitude m - s := by
    intro m hm
    exact mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub hm hs1.le hs3
  have hevent : ∀ᶠ m in atTop,
      s * suzukiOddSourceUpperPartialSum m s = suzukiFiniteLowerAmplitude m - s := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact hfinite m hm
  have hleft : Tendsto (fun m => s * suzukiOddSourceUpperPartialSum m s) atTop
      (𝓝 (s * suzukiProposition118SourceTPlus s)) :=
    tendsto_const_nhds.mul hsSum
  have hright : Tendsto (fun m => suzukiFiniteLowerAmplitude m - s) atTop
      (𝓝 (SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude - s)) :=
    hAmp.sub tendsto_const_nhds
  have hevent' : ∀ᶠ m in atTop,
      suzukiFiniteLowerAmplitude m - s =
        s * suzukiOddSourceUpperPartialSum m s :=
    hevent.mono (fun _ h => h.symm)
  exact tendsto_nhds_unique hleft (hright.congr' hevent')

noncomputable def suzukiProposition118SourceQ (s : ℝ) : ℝ :=
  if s < 2 then SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / s
  else suzukiProposition118SourceTPlus s + suzukiProposition118SourceTMinus s

theorem suzukiProposition118SourceQ_at_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceQ 2 =
      (SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude -
        suzukiLowerBoundaryLimit) / 2 := by
  rw [suzukiProposition118SourceQ, ite_eq_right (by norm_num : ¬ (2 : ℝ) < 2)]
  have hplus := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
    (s := (2 : ℝ)) (by norm_num) (by norm_num)
  simp only [suzukiProposition118SourceTMinus_eq]
  unfold suzukiLowerBoundaryLimit at ⊢
  linarith

noncomputable def suzukiProposition118SourceQPairing (s : ℝ) : ℝ :=
  section10SignedPairing 1 suzukiProposition118SourceQ
    suzukiProposition118KappaOneSourceAdjoint s

theorem suzukiProposition118SourceQ_initialWindowIntegral :
    (∫ t in (1 : ℝ)..2,
      suzukiProposition118KappaOneSourceAdjoint (t + 1) *
        suzukiProposition118SourceQ t) =
      SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude := by
  let A : ℝ := SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude
  have hcongr :
      (∫ t in (1 : ℝ)..2,
        suzukiProposition118KappaOneSourceAdjoint (t + 1) *
          suzukiProposition118SourceQ t) = ∫ _t in (1 : ℝ)..2, A := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne] with t ht2
    intro ht
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    have htlt : t < 2 := lt_of_le_of_ne ht.2 (fun h => ht2 h)
    rw [suzukiProposition118SourceQ, ite_eq_left htlt]
    dsimp [suzukiProposition118KappaOneSourceAdjoint, A]
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_const]
  norm_num [A]

theorem suzukiProposition118SourceQPairing_at_lowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceQPairing 2 =
      suzukiProposition118LowerBoundaryPairingScalar
        SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude := by
  rw [suzukiProposition118SourceQPairing, section10SignedPairing,
    show (2 : ℝ) - 1 = 1 by norm_num,
    suzukiProposition118SourceQ_initialWindowIntegral,
    suzukiProposition118SourceQ_at_two hH,
    suzukiProposition118LowerBoundaryPairingScalar_eq_neg]
  norm_num [suzukiProposition118KappaOneSourceAdjoint]
  ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceTailPairingZero

open scoped Classical BigOperators Interval

open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceParitySeries_le_hat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
      suzukiProposition118SourceTPlus s ≤ C * s * H.T .plus s ∧
      suzukiProposition118SourceTMinus s ≤ C * s * H.T .minus s := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C, le_trans (by norm_num) hC, ?_⟩
  intro s hs
  have hspos : 0 < s := by linarith
  constructor
  · have hpartial : ∀ m : ℕ,
        suzukiOddSourceUpperPartialSum m s ≤ C * s * H.T .plus s := by
      intro m
      cases m with
      | zero =>
          simp [suzukiOddSourceUpperPartialSum]
          exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hspos.le)
            (hH.positive .plus s hspos).le
      | succ m =>
          have hOdd : Odd (2 * m + 1) := Nat.odd_iff.mpr (by omega)
          have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
            simp [KappaOneModel.parityDomain]
            linarith
          have hbound := hall (2 * m + 1) s (by omega) hdom
          rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
          apply le_of_mul_le_mul_left _ hspos
          rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
          calc
            s * finiteSourceLayer 1 2 (2 * m + 1) s ≤
                C * s ^ 2 * H.T .plus s := hbound
            _ = s * (C * s * H.T .plus s) := by ring
    have hlim :=
      (summable_suzukiProposition118SourceTPlus_of_sourceContract hH
        (by linarith : 1 < s)).hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim (by
      intro m
      simpa [suzukiProposition118SourceTPlus, suzukiOddSourceUpperPartialSum] using
        hpartial m)
  · have hpartial : ∀ m : ℕ,
        suzukiEvenSourceLowerPartialSum m s ≤ C * s * H.T .minus s := by
      intro m
      cases m with
      | zero =>
          simp [suzukiEvenSourceLowerPartialSum]
          exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hspos.le)
            (hH.positive .minus s hspos).le
      | succ m =>
          have hEven : Even (2 * (m + 1)) := even_two_mul (m + 1)
          have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * (m + 1)) := by
            simp [KappaOneModel.parityDomain, Nat.even_iff.mp hEven, hs]
          have hbound := hall (2 * (m + 1)) s (by omega) hdom
          rw [ErrorSign.ofDepth_of_even hEven] at hbound
          rw [suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer]
          apply le_of_mul_le_mul_left _ hspos
          calc
            s * finiteSourceLayer 1 2 (2 * (m + 1)) s ≤
                C * s ^ 2 * H.T .minus s := hbound
            _ = s * (C * s * H.T .minus s) := by ring
    have hlim :=
      (summable_suzukiProposition118SourceTMinus_of_sourceContract hH hs).hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim (by
      intro m
      simpa [suzukiProposition118SourceTMinus, suzukiEvenSourceLowerPartialSum] using
        hpartial m)

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceQ_nonneg_and_le_hat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
      0 ≤ suzukiProposition118SourceQ s ∧
      suzukiProposition118SourceQ s ≤ C * s * (H.T .plus s + H.T .minus s) := by
  obtain ⟨C, hC, hseries⟩ := suzukiProposition118SourceParitySeries_le_hat hH
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hs1 : 1 < s := by linarith
  have hplus0 : 0 ≤ suzukiProposition118SourceTPlus s :=
    tsum_nonneg (suzukiLayer_one_two_odd_nonneg hs1)
  have hminus0 : 0 ≤ suzukiProposition118SourceTMinus s :=
    tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)
  rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr hs)]
  refine ⟨add_nonneg hplus0 hminus0, ?_⟩
  rcases hseries s hs with ⟨hp, hm⟩
  calc
    suzukiProposition118SourceTPlus s + suzukiProposition118SourceTMinus s ≤
        C * s * H.T .plus s + C * s * H.T .minus s := add_le_add hp hm
    _ = C * s * (H.T .plus s + H.T .minus s) := by ring

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceQ_eventually_le_mul_exp
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceQ s ∧
      suzukiProposition118SourceQ s ≤ D * s * Real.exp (-s) := by
  obtain ⟨C, hC, hQ⟩ := suzukiProposition118SourceQ_nonneg_and_le_hat hH
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨C * (Cp + Cm), mul_nonneg hC (add_nonneg hCp hCm), ?_⟩
  filter_upwards [hp, hm, eventually_ge_atTop (2 : ℝ)] with s hps hms hs
  have hs0 : 0 ≤ s := by linarith
  have hTp0 := (hH.positive .plus s (by linarith : 0 < s)).le
  have hTm0 := (hH.positive .minus s (by linarith : 0 < s)).le
  have hsum : H.T .plus s + H.T .minus s ≤ (Cp + Cm) * Real.exp (-s) := by
    rw [← abs_of_nonneg hTp0, ← abs_of_nonneg hTm0]
    linarith
  rcases hQ s hs with ⟨hQ0, hQle⟩
  refine ⟨hQ0, hQle.trans ?_⟩
  calc
    C * s * (H.T .plus s + H.T .minus s) ≤
        C * s * ((Cp + Cm) * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hs0)
    _ = (C * (Cp + Cm)) * s * Real.exp (-s) := by ring

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceQ_weighted_eventual_bound
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ s ^ 2 * suzukiProposition118SourceQ s ∧
      s ^ 2 * suzukiProposition118SourceQ s ≤
        D * (s ^ 3 * Real.exp (-s)) := by
  obtain ⟨D, hD, hQ⟩ := suzukiProposition118SourceQ_eventually_le_mul_exp hH
  refine ⟨D, hD, ?_⟩
  filter_upwards [hQ, eventually_ge_atTop (0 : ℝ)] with s hQp hs
  rcases hQp with ⟨hQ0, hQle⟩
  refine ⟨mul_nonneg (sq_nonneg s) hQ0, ?_⟩
  calc
    s ^ 2 * suzukiProposition118SourceQ s ≤ s ^ 2 * (D * s * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left hQle (sq_nonneg s)
    _ = D * (s ^ 3 * Real.exp (-s)) := by ring

set_option maxHeartbeats 800000 in

theorem tendsto_suzukiProposition118SourceQ_weighted_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun s : ℝ => s ^ 2 * suzukiProposition118SourceQ s) atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ := suzukiProposition118SourceQ_weighted_eventual_bound hH
  apply squeeze_zero' (hbound.mono fun _ hs => hs.1)
    (hbound.mono fun _ hs => hs.2)
  simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul D

set_option maxHeartbeats 800000 in

theorem tendsto_suzukiProposition118SourceQ_pairing_integral_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun s : ℝ => ∫ t in s - 1..s,
      suzukiProposition118KappaOneSourceAdjoint (t + 1) *
        suzukiProposition118SourceQ t) atTop (𝓝 0) := by
  obtain ⟨D, hD, hQ⟩ := suzukiProposition118SourceQ_eventually_le_mul_exp hH
  rcases eventually_atTop.1 hQ with ⟨A, hA⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun s : ℝ => (D * Real.exp 1) *
        (s ^ 2 * Real.exp (-s))) atTop (𝓝 0) by
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2))
  filter_upwards [eventually_ge_atTop (max 3 (A + 1))] with s hs
  have hs3 : 3 ≤ s := le_trans (le_max_left _ _) hs
  have hAs : A + 1 ≤ s := le_trans (le_max_right _ _) hs
  have hab : s - 1 ≤ s := by linarith
  have hint :
      ‖∫ t in s - 1..s,
        suzukiProposition118KappaOneSourceAdjoint (t + 1) *
          suzukiProposition118SourceQ t‖ ≤
        (D * Real.exp 1 * s ^ 2 * Real.exp (-s)) * |s - (s - 1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc (s - 1) s := by simpa [uIoc_of_le hab] using ht
    have htA : A ≤ t := by linarith [ht'.1, hAs]
    rcases hA t htA with ⟨hQt0, hQt⟩
    have ht0 : 0 ≤ t := by linarith [ht'.1, hs3]
    have hts : t ≤ s := ht'.2
    rw [suzukiProposition118KappaOneSourceAdjoint]
    norm_num only [add_sub_cancel_right]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hQt0)]
    calc
      t * suzukiProposition118SourceQ t ≤ t * (D * t * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hQt ht0
      _ ≤ D * s ^ 2 * Real.exp (-t) := by
        have htt : t * t ≤ s * s := mul_self_le_mul_self ht0 hts
        calc
          t * (D * t * Real.exp (-t)) =
              (D * Real.exp (-t)) * (t * t) := by ring
          _ ≤ (D * Real.exp (-t)) * (s * s) :=
            mul_le_mul_of_nonneg_left htt (mul_nonneg hD (Real.exp_pos (-t)).le)
          _ = D * s ^ 2 * Real.exp (-t) := by ring
      _ ≤ D * s ^ 2 * (Real.exp 1 * Real.exp (-s)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD (sq_nonneg s))
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [ht'.1])
      _ = D * Real.exp 1 * s ^ 2 * Real.exp (-s) := by ring
  rw [show |s - (s - 1)| = 1 by rw [abs_eq_self.mpr] <;> linarith, mul_one] at hint
  simpa [mul_assoc, mul_left_comm, mul_comm] using hint

set_option maxHeartbeats 800000 in

theorem tendsto_suzukiProposition118SourceQ_pairing_point_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun s : ℝ => s * suzukiProposition118KappaOneSourceAdjoint s *
      suzukiProposition118SourceQ s) atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ := suzukiProposition118SourceQ_weighted_eventual_bound hH
  have hpoint : ∀ᶠ s : ℝ in atTop,
      0 ≤ s * suzukiProposition118KappaOneSourceAdjoint s *
        suzukiProposition118SourceQ s ∧
      s * suzukiProposition118KappaOneSourceAdjoint s *
        suzukiProposition118SourceQ s ≤ s ^ 2 * suzukiProposition118SourceQ s := by
    filter_upwards [hbound, eventually_ge_atTop (2 : ℝ)] with s hbound_s hs
    have hs0 : 0 < s := by linarith
    have hQ0 : 0 ≤ suzukiProposition118SourceQ s :=
      nonneg_of_mul_nonneg_right hbound_s.1 (sq_pos_of_pos hs0)
    rw [suzukiProposition118KappaOneSourceAdjoint]
    constructor
    · exact mul_nonneg (mul_nonneg hs0.le (by linarith)) hQ0
    · exact mul_le_mul_of_nonneg_right (by nlinarith : s * (s - 1) ≤ s ^ 2) hQ0
  exact squeeze_zero' (hpoint.mono fun _ hs => hs.1)
    (hpoint.mono fun _ hs => hs.2)
    (tendsto_suzukiProposition118SourceQ_weighted_zero hH)

set_option maxHeartbeats 800000 in

theorem tendsto_suzukiProposition118SourceQPairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceQPairing atTop (𝓝 0) := by
  have hp := tendsto_suzukiProposition118SourceQ_pairing_point_zero hH
  have hi := tendsto_suzukiProposition118SourceQ_pairing_integral_zero hH
  change Tendsto
    (section10SignedPairing 1 suzukiProposition118SourceQ
      suzukiProposition118KappaOneSourceAdjoint) atTop (𝓝 0)
  rw [show section10SignedPairing 1 suzukiProposition118SourceQ
      suzukiProposition118KappaOneSourceAdjoint =
      (fun s : ℝ => s * suzukiProposition118KappaOneSourceAdjoint s *
        suzukiProposition118SourceQ s -
        ∫ t in s - 1..s,
          suzukiProposition118KappaOneSourceAdjoint (t + 1) *
            suzukiProposition118SourceQ t) by
    funext s
    simp [section10SignedPairing]
  ]
  simpa using hp.sub hi

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118FinitePrefixPairing

open scoped Classical BigOperators Interval

open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem suzukiLayer_weighted_eq_integral_to_upper
    {β s : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hs : β + sourceEpsilon n ≤ s) :
    s * suzukiLayer 1 β n s =
      ∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1) := by
  have hs0 : 0 < s := by
    have heps : (0 : ℝ) ≤ sourceEpsilon n := Nat.cast_nonneg _
    linarith
  rw [show s * suzukiLayer 1 β n s = suzukiLayerNumerator 1 β n s by
    simpa using rpow_mul_suzukiLayer 1 β n hs0]
  rw [SwitchingPrinciple.suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s hn]
  have hlower : recursionLower β s n = min s (β + n) := by
    unfold recursionLower
    rw [max_eq_left (by simpa [sourceEpsilon] using hs)]
  rw [hlower]
  by_cases hsb : s ≤ β + n
  · rw [min_eq_left hsb]
  · have hbs : β + n ≤ s := le_of_not_ge hsb
    rw [min_eq_right hbs, intervalIntegral.integral_same]
    symm
    calc
      (∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1)) =
          ∫ _t in s..(β + n), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hbs] at ht
        apply suzukiLayer_eq_zero_of_le
        have hnsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
        linarith [ht.1, hnsub]
      _ = 0 := intervalIntegral.integral_zero

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceIntegralDDE

open scoped Classical BigOperators Interval ENNReal

open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

private theorem wu427_weighted_suzukiLayer_eq_integral_to_upper
    {β s : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hs : β + sourceEpsilon n ≤ s) :
    s * suzukiLayer 1 β n s =
      ∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1) := by
  exact suzukiLayer_weighted_eq_integral_to_upper hβ hn hs

set_option maxHeartbeats 800000 in

private theorem wu427_weighted_suzukiLayer_sub
    {β x y : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hx : β + sourceEpsilon n ≤ x) (hxy : x ≤ y) :
    y * suzukiLayer 1 β n y - x * suzukiLayer 1 β n x =
      -(∫ t in x..y, suzukiLayer 1 β (n - 1) (t - 1)) := by
  have hy : β + sourceEpsilon n ≤ y := hx.trans hxy
  rw [wu427_weighted_suzukiLayer_eq_integral_to_upper hβ hn hy,
    wu427_weighted_suzukiLayer_eq_integral_to_upper hβ hn hx]
  have intervalIntegrable_of_threshold : ∀ {a b : ℝ},
      β + sourceEpsilon n ≤ a → β + sourceEpsilon n ≤ b →
      IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
        volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer β (n - 1) (t - 1)) (Set.uIcc a b) := by
      apply (KappaOneModel.regular hβ (n - 1)).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      have hpar : n % 2 + (n - 1) % 2 = 1 := by omega
      have hparR : ((n % 2 : ℕ) : ℝ) + ((n - 1) % 2 : ℕ) = 1 := by
        exact_mod_cast hpar
      have ha' : β + (n % 2 : ℕ) ≤ a := by simpa [sourceEpsilon] using ha
      have hb' : β + (n % 2 : ℕ) ≤ b := by simpa [sourceEpsilon] using hb
      have htLower : β + (n % 2 : ℕ) ≤ t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht
        · exact ha'.trans ht.1
        · exact hb'.trans ht.1
      dsimp
      linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer β (n - 1) (t - 1)).symm
  have hb : β + sourceEpsilon n ≤ β + n := by
    have heps : sourceEpsilon n ≤ n := by unfold sourceEpsilon; omega
    have hepsR : (sourceEpsilon n : ℝ) ≤ (n : ℝ) := by exact_mod_cast heps
    linarith
  have hxi := intervalIntegrable_of_threshold hx hb
  have hyi := intervalIntegrable_of_threshold hy hb
  have hxyi := intervalIntegrable_of_threshold hx hy
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxyi hyi
  linarith

set_option maxHeartbeats 800000 in

private theorem wu427_intervalIntegral_tsum_of_nonneg
    {f : ℕ → ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hint : ∀ k, IntervalIntegrable (f k) volume x y)
    (hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t)
    (hsum : Summable (fun k => ∫ t in x..y, f k t)) :
    (∫ t in x..y, ∑' k, f k t) = ∑' k, ∫ t in x..y, f k t := by
  let g : ℕ → ℝ → ℝ := fun k => (Set.Ioc x y).indicator (f k)
  have hgint : ∀ k, Integrable (g k) volume := by
    intro k
    simpa [g] using (hint k).1.integrable_indicator measurableSet_Ioc
  have hgmeas : ∀ k, AEStronglyMeasurable (g k) volume :=
    fun k => (hgint k).aestronglyMeasurable
  have hg0 : ∀ k, 0 ≤ᵐ[volume] g k := by
    intro k
    filter_upwards [] with t
    by_cases ht : t ∈ Set.Ioc x y
    · simp [g, ht, hnonneg k t ⟨ht.1.le, ht.2⟩]
    · simp [g, ht]
  have hint0 : ∀ k, 0 ≤ ∫ t in x..y, f k t := by
    intro k
    exact intervalIntegral.integral_nonneg hxy (hnonneg k)
  have hlin : ∀ k, (∫⁻ t, ‖g k t‖ₑ ∂volume) =
      ENNReal.ofReal (∫ t in x..y, f k t) := by
    intro k
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hgint k) (hg0 k)
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hxy] at hof
    calc
      (∫⁻ t, ‖g k t‖ₑ ∂volume) = ∫⁻ t, ENNReal.ofReal (g k t) ∂volume := by
        apply lintegral_congr
        intro t
        have ht0 : 0 ≤ g k t := by
          by_cases ht : t ∈ Set.Ioc x y
          · simp [g, ht, hnonneg k t ⟨ht.1.le, ht.2⟩]
          · simp [g, ht]
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht0]
      _ = ENNReal.ofReal (∫ t in x..y, f k t) := hof.symm
  have hlinTop : ∑' k, ∫⁻ t, ‖g k t‖ₑ ∂volume ≠ ∞ := by
    rw [show (∑' k, ∫⁻ t, ‖g k t‖ₑ ∂volume) =
        ∑' k, ENNReal.ofReal (∫ t in x..y, f k t) by
      congr 1
      funext k
      exact hlin k]
    rw [← ENNReal.ofReal_tsum_of_nonneg hint0 hsum]
    exact ENNReal.ofReal_ne_top
  have htonelli := MeasureTheory.integral_tsum hgmeas hlinTop
  rw [intervalIntegral.integral_of_le hxy]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  calc
    (∫ t, (Set.Ioc x y).indicator (fun t => ∑' k, f k t) t ∂volume) =
        ∫ t, ∑' k, g k t ∂volume := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      by_cases ht : t ∈ Set.Ioc x y
      · simp [g, ht]
      · simp [g, ht]
    _ = ∑' k, ∫ t, g k t ∂volume := htonelli
    _ = ∑' k, ∫ t in x..y, f k t := by
      congr 1
      funext k
      rw [show g k = (Set.Ioc x y).indicator (f k) by rfl,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hxy]

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceTMinus_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceTMinus y -
        x * suzukiProposition118SourceTMinus x =
      -(∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) := by
  have hy : 2 ≤ y := hx.trans hxy
  have hxsum := summable_suzukiProposition118SourceTMinus_of_sourceContract hH hx
  have hysum := summable_suzukiProposition118SourceTMinus_of_sourceContract hH hy
  let f : ℕ → ℝ → ℝ := fun k t => suzukiLayer 1 2 (2 * k + 1) (t - 1)
  have hterm : ∀ k,
      y * suzukiLayer 1 2 (2 * (k + 1)) y -
          x * suzukiLayer 1 2 (2 * (k + 1)) x =
        -(∫ t in x..y, f k t) := by
    intro k
    have h :=
      wu427_weighted_suzukiLayer_sub (β := (2 : ℝ)) (n := 2 * (k + 1))
        (by norm_num) (by omega) (by norm_num; exact hx) hxy
    change y * suzukiLayer 1 2 (2 * (k + 1)) y -
        x * suzukiLayer 1 2 (2 * (k + 1)) x =
      -(∫ t in x..y, suzukiLayer 1 2 (2 * k + 1) (t - 1))
    have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    simpa only [hk] using h
  have hint : ∀ k, IntervalIntegrable (f k) volume x y := by
    intro k
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer 2 (2 * k + 1) (t - 1)) (Set.uIcc x y) := by
      apply (KappaOneModel.regular (by norm_num) (2 * k + 1)).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> norm_num at * <;> linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 (2 * k + 1) (t - 1)).symm
  have hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t := by
    intro k t ht
    rw [show f k t = KappaOneModel.layer 2 (2 * k + 1) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer 2 (2 * k + 1) (t - 1)).symm]
    apply (KappaOneModel.regular (by norm_num) (2 * k + 1)).nonneg
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    norm_num
    linarith [ht.1]
  have hsumInt : Summable (fun k => ∫ t in x..y, f k t) := by
    have hd := (Summable.mul_left y hysum).sub (Summable.mul_left x hxsum)
    have hn := hd.neg
    exact hn.congr fun k => by rw [hterm k]; simp
  have hswap := wu427_intervalIntegral_tsum_of_nonneg hxy hint hnonneg hsumInt
  calc
    y * suzukiProposition118SourceTMinus y -
        x * suzukiProposition118SourceTMinus x =
        ∑' k, (y * suzukiLayer 1 2 (2 * (k + 1)) y -
          x * suzukiLayer 1 2 (2 * (k + 1)) x) := by
      rw [suzukiProposition118SourceTMinus, suzukiProposition118SourceTMinus,
        ← tsum_mul_left, ← tsum_mul_left,
        ← (Summable.mul_left y hysum).tsum_sub (Summable.mul_left x hxsum)]
    _ = ∑' k, -(∫ t in x..y, f k t) := tsum_congr hterm
    _ = -(∑' k, ∫ t in x..y, f k t) := tsum_neg
    _ = -(∫ t in x..y, ∑' k, f k t) := by rw [hswap]
    _ = -(∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) := by
      simp [f, suzukiProposition118SourceTPlus]

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceTPlus_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceTPlus y -
        x * suzukiProposition118SourceTPlus x =
      -(∫ t in x..y, suzukiProposition118SourceTMinus (t - 1)) := by
  have hy : 3 ≤ y := hx.trans hxy
  have hxsum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH
    (by linarith : 1 < x)
  have hysum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH
    (by linarith : 1 < y)
  have htailx : Summable (fun k => suzukiLayer 1 2 (2 * (k + 1) + 1) x) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hxsum.comp_injective (i := fun k : ℕ => k + 1)
        (by intro a b hab; exact Nat.add_right_cancel hab)
  have htaily : Summable (fun k => suzukiLayer 1 2 (2 * (k + 1) + 1) y) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hysum.comp_injective (i := fun k : ℕ => k + 1)
        (by intro a b hab; exact Nat.add_right_cancel hab)
  let f : ℕ → ℝ → ℝ := fun k t => suzukiLayer 1 2 (2 * (k + 1)) (t - 1)
  have hterm : ∀ k,
      y * suzukiLayer 1 2 (2 * k + 3) y -
          x * suzukiLayer 1 2 (2 * k + 3) x =
        -(∫ t in x..y, f k t) := by
    intro k
    have h :=
      wu427_weighted_suzukiLayer_sub (β := (2 : ℝ)) (n := 2 * k + 3)
        (by norm_num) (by omega) (by
          have heps : sourceEpsilon (2 * k + 3) = 1 := by
            unfold sourceEpsilon
            omega
          rw [heps]
          norm_num
          exact hx) hxy
    change y * suzukiLayer 1 2 (2 * k + 3) y -
        x * suzukiLayer 1 2 (2 * k + 3) x =
      -(∫ t in x..y, suzukiLayer 1 2 (2 * (k + 1)) (t - 1))
    have hk : 2 * k + 3 - 1 = 2 * (k + 1) := by omega
    simpa only [hk] using h
  have hint : ∀ k, IntervalIntegrable (f k) volume x y := by
    intro k
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer 2 (2 * (k + 1)) (t - 1)) (Set.uIcc x y) := by
      apply (KappaOneModel.regular (by norm_num) (2 * (k + 1))).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> norm_num at * <;> linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 (2 * (k + 1)) (t - 1)).symm
  have hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t := by
    intro k t ht
    rw [show f k t = KappaOneModel.layer 2 (2 * (k + 1)) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer 2 (2 * (k + 1)) (t - 1)).symm]
    apply (KappaOneModel.regular (by norm_num) (2 * (k + 1))).nonneg
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    norm_num
    linarith [ht.1]
  have hsumInt : Summable (fun k => ∫ t in x..y, f k t) := by
    have hd := (Summable.mul_left y htaily).sub (Summable.mul_left x htailx)
    have hn := hd.neg
    exact hn.congr fun k => by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hterm k]
      simp
  have hswap := wu427_intervalIntegral_tsum_of_nonneg hxy hint hnonneg hsumInt
  have hxbase : suzukiLayer 1 2 1 x = 0 :=
    suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num; exact hx)
  have hybase : suzukiLayer 1 2 1 y = 0 :=
    suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num; exact hy)
  have hxtail :
      (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) x) =
        ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1) + 1) x := by
    have h := hxsum.sum_add_tsum_nat_add 1
    simpa [hxbase, Nat.add_comm] using h.symm
  have hytail :
      (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) y) =
        ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1) + 1) y := by
    have h := hysum.sum_add_tsum_nat_add 1
    simpa [hybase, Nat.add_comm] using h.symm
  calc
    y * suzukiProposition118SourceTPlus y -
        x * suzukiProposition118SourceTPlus x =
        ∑' k, (y * suzukiLayer 1 2 (2 * (k + 1) + 1) y -
          x * suzukiLayer 1 2 (2 * (k + 1) + 1) x) := by
      rw [suzukiProposition118SourceTPlus, suzukiProposition118SourceTPlus]
      rw [hytail, hxtail]
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (Summable.mul_left y htaily).tsum_sub (Summable.mul_left x htailx)]
    _ = ∑' k, -(∫ t in x..y, f k t) := by
      apply tsum_congr
      intro k
      simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using hterm k
    _ = -(∑' k, ∫ t in x..y, f k t) := tsum_neg
    _ = -(∫ t in x..y, ∑' k, f k t) := by rw [hswap]
    _ = -(∫ t in x..y, suzukiProposition118SourceTMinus (t - 1)) := by
      simp [f, suzukiProposition118SourceTMinus]

set_option maxHeartbeats 800000 in

private theorem wu427_suzukiProposition118SourceQ_weighted_sub_of_le_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    y * suzukiProposition118SourceQ y - x * suzukiProposition118SourceQ x =
      -(∫ t in x..y, suzukiProposition118SourceQ (t - 1)) := by
  let A : ℝ := SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude
  let g : ℝ → ℝ := fun t => A / (t - 1)
  have hplusx := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
    (s := x) (by linarith : 1 < x) (hxy.trans hy)
  have hplusy := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
    (s := y) (by linarith : 1 < y) hy
  have hminus := suzukiProposition118SourceTMinus_weighted_sub hH hx hxy
  have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (2 : ℝ))
  have hne3 : ∀ᵐ t : ℝ ∂volume, t ≠ 3 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (3 : ℝ))
  have hQae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι x y →
      suzukiProposition118SourceQ (t - 1) = g t := by
    filter_upwards [hne2, hne3] with t ht2 ht3
    intro ht
    rw [uIoc_of_le hxy] at ht
    have hu1 : 1 < t - 1 := by
      have hxt : x < t := ht.1
      exact lt_of_le_of_ne (by linarith : 1 ≤ t - 1)
        (fun heq => ht2 (by linarith))
    have hu2 : t - 1 < 2 := by
      have hty : t ≤ y := ht.2
      exact lt_of_le_of_ne (by linarith : t - 1 ≤ 2)
        (fun heq => ht3 (by linarith))
    rw [suzukiProposition118SourceQ, ite_eq_left hu2]
  have hPlusAe : ∀ᵐ t : ℝ ∂volume, t ∈ Ι x y →
      suzukiProposition118SourceTPlus (t - 1) = g t - 1 := by
    filter_upwards [hne2, hne3] with t ht2 ht3
    intro ht
    rw [uIoc_of_le hxy] at ht
    have hu1 : 1 < t - 1 := by
      exact lt_of_le_of_ne (by linarith [ht.1] : 1 ≤ t - 1)
        (fun heq => ht2 (by linarith))
    have hu2 : t - 1 < 2 := by
      exact lt_of_le_of_ne (by linarith [ht.2] : t - 1 ≤ 2)
        (fun heq => ht3 (by linarith))
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := t - 1) hu1 (by linarith : t - 1 ≤ 3)
    dsimp [g, A]
    field_simp [ne_of_gt (by linarith : 0 < t - 1)]
    linarith
  have hgcont : ContinuousOn g (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have htx : x ≤ t := ht.1
    change t - 1 ≠ 0
    exact ne_of_gt (by linarith)
  have hgint : IntervalIntegrable g volume x y := hgcont.intervalIntegrable
  have hgsubint : IntervalIntegrable (fun t => g t - 1) volume x y :=
    hgint.sub intervalIntegrable_const
  have hPlusInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    apply hgsubint.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    exact hPlusAe.mono fun t ht hmem => (ht hmem).symm
  have hQIntegral :
      (∫ t in x..y, suzukiProposition118SourceQ (t - 1)) =
        (y - x) + ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    rw [intervalIntegral.integral_congr_ae hQae]
    have hadd := intervalIntegral.integral_add
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => suzukiProposition118SourceTPlus (t - 1))
      intervalIntegrable_const hPlusInt
    have hsum :
        (∫ t in x..y, (1 : ℝ) + suzukiProposition118SourceTPlus (t - 1)) =
          ∫ t in x..y, g t := by
      apply intervalIntegral.integral_congr_ae
      exact hPlusAe.mono fun t ht hmem => by rw [ht hmem]; ring
    rw [hsum] at hadd
    simpa using hadd
  have hQx : suzukiProposition118SourceQ x =
      suzukiProposition118SourceTPlus x + suzukiProposition118SourceTMinus x := by
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr hx)]
  have hQy : suzukiProposition118SourceQ y =
      suzukiProposition118SourceTPlus y + suzukiProposition118SourceTMinus y := by
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr (hx.trans hxy))]
  rw [hQx, hQy, hQIntegral]
  linarith

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceQ_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable suzukiProposition118SourceQ volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
  obtain ⟨C, hC, hQ⟩ := suzukiProposition118SourceQ_nonneg_and_le_hat hH
  let G : ℝ → ℝ := fun s => C * s * (H.T .plus s + H.T .minus s)
  have hpos : Icc x y ⊆ Ioi (0 : ℝ) := by
    intro s hs
    simp only [Set.mem_Icc, Set.mem_Ioi] at hs ⊢
    linarith [hs.1]
  have hGcont : ContinuousOn G (Icc x y) := by
    dsimp [G]
    have hp := (hH.toSection13HatContract.continuous .plus).mono hpos
    have hm := (hH.toSection13HatContract.continuous .minus).mono hpos
    fun_prop
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable (suzukiLayer 1 2 n)
      (volume.restrict (Icc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
    have hreg := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    have hsub : Icc x y ⊆ KappaOneModel.closedDomain 2 n := by
      intro s hs
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici, Set.mem_Icc] at hs ⊢
      have heps : KappaOneModel.eps n ≤ 1 := by
        unfold KappaOneModel.eps
        omega
      have : (2 : ℝ) - KappaOneModel.eps n ≤ 2 :=
        sub_le_self 2 (Nat.cast_nonneg _)
      linarith [hs.1]
    exact (hreg.mono hsub).congr fun s _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 n s).symm
  have hmeasSeries : AEStronglyMeasurable
      (fun s => suzukiProposition118SourceTPlus s +
        suzukiProposition118SourceTMinus s)
      (volume.restrict (Icc x y)) := by
    apply AEStronglyMeasurable.add
    · exact AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
    · exact AEStronglyMeasurable.tsum (fun k => hlayer (2 * (k + 1)))
  have hmeasQ : AEStronglyMeasurable suzukiProposition118SourceQ
      (volume.restrict (Icc x y)) := by
    apply hmeasSeries.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr (hx.trans hs.1))]
  apply Integrable.mono' hGcont.integrableOn_Icc hmeasQ
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rcases hQ s (hx.trans hs.1) with ⟨hQ0, hQle⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hQ0]
  exact hQle

set_option maxHeartbeats 800000 in

private theorem wu427_suzukiProposition118SourceQ_weighted_sub_of_three_le
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceQ y - x * suzukiProposition118SourceQ x =
      -(∫ t in x..y, suzukiProposition118SourceQ (t - 1)) := by
  have hm := suzukiProposition118SourceTMinus_weighted_sub hH (by linarith : 2 ≤ x) hxy
  have hp := suzukiProposition118SourceTPlus_weighted_sub hH hx hxy
  have hmi := suzukiProposition118SourceQ_intervalIntegrable hH
    (x := x - 1) (y := y - 1) (by linarith) (by linarith)
  have hQi : IntervalIntegrable (fun t => suzukiProposition118SourceQ (t - 1)) volume x y := by
    convert hmi.comp_sub_right 1 using 1 <;> ring
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => suzukiLayer 1 2 n (t - 1)) (volume.restrict (Set.uIoc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    have hreg := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    have hshiftcont : Continuous (fun t : ℝ => t - 1) :=
      continuous_id.sub continuous_const
    have hmodel : ContinuousOn
        (fun t => KappaOneModel.layer 2 n (t - 1)) (Set.uIoc x y) := by
      apply hreg.comp hshiftcont.continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIoc] at ht
      rcases ht with ht | ht <;> linarith
    exact hmodel.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 n (t - 1)).symm
  have hpmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTPlus (t - 1))
      (volume.restrict (Set.uIoc x y)) := by
    exact AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
  have hpint : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    apply hQi.mono_fun hpmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) := by
      rw [suzukiProposition118SourceTPlus]
      exact tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith : 1 < t - 1))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) := by
      rw [suzukiProposition118SourceTMinus]
      exact tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0]
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2), abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
  have hmint : IntervalIntegrable
      (fun t => suzukiProposition118SourceTMinus (t - 1)) volume x y := by
    apply (hQi.sub hpint).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    change suzukiProposition118SourceQ (t - 1) -
      suzukiProposition118SourceTPlus (t - 1) = suzukiProposition118SourceTMinus (t - 1)
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2), add_sub_cancel_left]
  have hQeq : ∀ t ∈ Set.uIcc x y,
      suzukiProposition118SourceQ (t - 1) =
        suzukiProposition118SourceTPlus (t - 1) +
          suzukiProposition118SourceTMinus (t - 1) := by
    intro t ht
    rw [suzukiProposition118SourceQ, ite_eq_right]
    rw [Set.mem_uIcc] at ht
    rcases ht with ht | ht <;> linarith
  rw [show suzukiProposition118SourceQ x =
      suzukiProposition118SourceTPlus x + suzukiProposition118SourceTMinus x by
        rw [suzukiProposition118SourceQ, ite_eq_right (by linarith)],
    show suzukiProposition118SourceQ y =
      suzukiProposition118SourceTPlus y + suzukiProposition118SourceTMinus y by
        rw [suzukiProposition118SourceQ, ite_eq_right (by linarith)],
    intervalIntegral.integral_congr hQeq,
    intervalIntegral.integral_add hpint hmint]
  linarith

set_option maxHeartbeats 800000 in

private theorem wu427_suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    IntervalIntegrable (fun t => suzukiProposition118SourceQ (t - 1)) volume x y := by
  let A : ℝ := SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude
  let g : ℝ → ℝ := fun t => A / (t - 1)
  have hgcont : ContinuousOn g (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    change t - 1 ≠ 0
    exact ne_of_gt (by linarith [ht.1])
  apply hgcont.intervalIntegrable.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).2
  have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (2 : ℝ))
  have hne3 : ∀ᵐ t : ℝ ∂volume, t ≠ 3 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (3 : ℝ))
  filter_upwards [hne2, hne3] with t ht2 ht3
  intro ht
  rw [uIoc_of_le hxy] at ht
  have hu1 : 1 < t - 1 :=
    lt_of_le_of_ne (by linarith [ht.1] : 1 ≤ t - 1) (fun heq => ht2 (by linarith))
  have hu2 : t - 1 < 2 :=
    lt_of_le_of_ne (by linarith [ht.2] : t - 1 ≤ 2) (fun heq => ht3 (by linarith))
  rw [suzukiProposition118SourceQ, ite_eq_left hu2]

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceQ_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceQ y - x * suzukiProposition118SourceQ x =
      -(∫ t in x..y, suzukiProposition118SourceQ (t - 1)) := by
  by_cases hy : y ≤ 3
  · exact wu427_suzukiProposition118SourceQ_weighted_sub_of_le_three hH hx hxy hy
  by_cases hx3 : 3 ≤ x
  · exact wu427_suzukiProposition118SourceQ_weighted_sub_of_three_le hH hx3 hxy
  have hxle3 : x ≤ 3 := le_of_not_ge hx3
  have h3y : 3 ≤ y := le_of_not_ge hy
  have hlo := wu427_suzukiProposition118SourceQ_weighted_sub_of_le_three hH hx hxle3 le_rfl
  have hhi := wu427_suzukiProposition118SourceQ_weighted_sub_of_three_le hH le_rfl h3y
  have hlowInt := wu427_suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three
    hx hxle3 le_rfl
  have hhighBase := suzukiProposition118SourceQ_intervalIntegrable hH
    (x := (2 : ℝ)) (y := y - 1) (by norm_num) (by linarith)
  have hhighInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceQ (t - 1)) volume 3 y := by
    convert hhighBase.comp_sub_right 1 using 1 <;> ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals hlowInt hhighInt
  linarith

set_option maxHeartbeats 800000 in

theorem suzukiProposition118SourceQ_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiProposition118SourceQ (t - 1)) volume x y := by
  by_cases hy : y ≤ 3
  · exact wu427_suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three hx hxy hy
  by_cases hx3 : 3 ≤ x
  · have hbase := suzukiProposition118SourceQ_intervalIntegrable hH
      (x := x - 1) (y := y - 1) (by linarith) (by linarith)
    convert hbase.comp_sub_right 1 using 1 <;> ring
  · have hxle3 : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    exact (wu427_suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three
      hx hxle3 le_rfl).trans
      (by
        have hbase := suzukiProposition118SourceQ_intervalIntegrable hH
          (x := (2 : ℝ)) (y := y - 1) (by norm_num) (by linarith)
        convert hbase.comp_sub_right 1 using 1 <;> ring)

set_option maxHeartbeats 800000 in

theorem continuousOn_weighted_suzukiProposition118SourceQ
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn (fun s => s * suzukiProposition118SourceQ s) (Icc 2 M) := by
  let f : ℝ → ℝ := fun t => suzukiProposition118SourceQ (t - 1)
  have hf := suzukiProposition118SourceQ_shift_intervalIntegrable hH
    (x := (2 : ℝ)) (y := M) (by norm_num) hM
  have hfOn : IntegrableOn f (Icc 2 M) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hM).1 hf
  have hprim := intervalIntegral.continuousOn_primitive hfOn
  have hcont : ContinuousOn
      (fun s => 2 * suzukiProposition118SourceQ 2 - ∫ t in Ioc 2 s, f t)
      (Icc 2 M) := continuousOn_const.sub hprim
  apply hcont.congr
  intro s hs
  have h2s : 2 ≤ s := hs.1
  have hdde := suzukiProposition118SourceQ_weighted_sub hH
    (x := (2 : ℝ)) (y := s) (by norm_num) h2s
  rw [intervalIntegral.integral_of_le h2s] at hdde
  dsimp [f]
  linarith

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectNormalizationMonomials

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directLocalScale_key_bounds {Y : ℝ} (hY : 0 ≤ Y)
    {K : WExtractedKey} (hK : K ∈ wExtractedKeyBox Y) :
    (K.D : ℝ) ≤ Y ^ 3 ∧ (K.D' : ℝ) ≤ Y ^ 5 := by
  have hk := mem_wExtractedKeyBox_iff.mp hK
  have hh {n : ℕ} (hn : n ≤ ⌊Y⌋₊) : (n : ℝ) ≤ Y :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le hY)
  have hD : (K.D : ℝ) ≤ Y ^ 3 := by
    unfold WExtractedKey.D
    push_cast
    calc
      _ ≤ Y * Y * Y := by
        exact mul_le_mul (mul_le_mul (hh hk.2.2.1) (hh hk.2.2.2.1)
          (Nat.cast_nonneg _) hY) (hh hk.2.2.2.2.1) (Nat.cast_nonneg _) (mul_nonneg hY hY)
      _ = _ := by ring
  refine ⟨hD, ?_⟩
  unfold WExtractedKey.D'
  push_cast
  calc
    _ ≤ Y * Y * Y ^ 3 := by
      exact mul_le_mul (mul_le_mul (hh hk.1) (hh hk.2.1)
        (Nat.cast_nonneg _) hY) hD (Nat.cast_nonneg _) (mul_nonneg hY hY)
    _ = _ := by ring

theorem directLocalScale_fullLevel_coordinates
    {H : ℕ → ℕ → ℕ} {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {L R S : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hS : 0 ≤ S)
    {a : ℤ} {P : WOriginalTuple → Prop} {ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber H N (Ioc 0 ⌊L⌋₊) a P R S ξ b K) j positive) :
    (2 : ℝ) ^ j 1 ≤ L ∧ (2 : ℝ) ^ j 3 ≤ R ∧ (2 : ℝ) ^ j 4 ≤ S := by
  have hQ : ∀ q ∈ Ioc 0 ⌊L⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hf := (mem_filter.mp ht).1
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp hf).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have hm := mem_wFactorExtractionTuples_iff.mp hz
  have hq := (mem_filter.mp (wExtractedOriginal_reducedModuli hz).1).1
  have hk : (wGCDTuple (wExtractedOriginal t.1)).k₁ ≤ ⌊L⌋₊ :=
    (Nat.le_of_dvd (hQ _ hq) hv.k₁_dvd).trans (mem_Ioc.mp hq).2
  have hb := wAnalyticDyadicBlock_bounds hN hQ ht
  exact ⟨(hb 1).1.trans ((Nat.cast_le.mpr hk).trans (Nat.floor_le hL)),
    (hb 3).1.trans ((Nat.cast_le.mpr (mem_Ioc.mp hm.2.2.1).2).trans (Nat.floor_le hR)),
    (hb 4).1.trans ((Nat.cast_le.mpr (mem_Ioc.mp hm.2.2.2.1).2).trans (Nat.floor_le hS))⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
