import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart052

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144LiteralAllDepthUniformInS

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

def Claim145SourceCompleteUniformInS
    (H : Section13HatLayers) (d Δ Θ : ℝ) : Prop :=
  ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
    ∀ C1 : ℝ, C1min ≤ C1 →
      ∃ C145 : ℝ, 0 < C145 ∧
        ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
          2 ≤ K → HasDimensionOneLocalProductBound S K →
          2 ≤ D → 2 ≤ s →
          (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
            sourceSigma (D : ℝ) d ≤ s) →
          ActualClaim145BoundAt S H N D d Δ K s C145

set_option maxHeartbeats 3000000 in

theorem claim145_odd_lowStrip_smallLog_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ C145 : ℝ, 0 ≤ C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → Odd N → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 1 < s → s ≤ 2 →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  rcases claim145_odd_lowStrip_smallLog_scalarUniform
      hC1 hΘ hd hsource hΔ0 hΔ1 with ⟨A, hA, hscalar⟩
  refine ⟨A, hA, ?_⟩
  intro S K N D s hK hN hlocal hD hs1 hs2 hsmall
  exact claim145_odd_lowStrip_pointwise_of_scalar S H
    hH.toSection13HatContract hN hlocal (by linarith) hA hD hs1 hs2
      (hscalar K D hK hD hsmall)

set_option maxHeartbeats 3000000 in

private theorem wu440_caseII_sameCAt_to_literal_moving_uniform
    (S : BoundingSieve) (H : Section13HatLayers)
    {M D : ℕ} {d Δ C K s : ℝ}
    (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  exact caseII_sameCAt_to_literal_moving S H h

set_option maxHeartbeats 3000000 in

theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hclaimUniform : Claim145SourceCompleteUniformInS H d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  obtain ⟨C1claim, _CBclaim, hC1claim, _hCBclaim, hclaimAll⟩ := hclaimUniform
  obtain ⟨C1strict, CBstrict, hC1strict, hCBstrict, hstrictAll⟩ :=
    exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
      H hH hsrc
  obtain ⟨C1even, CBeven, hC1even, hCBeven, hevenAll⟩ :=
    exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
      H hH hsrc
  obtain ⟨C1caseII, hC1caseII, hcaseIIAll⟩ :=
    exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
      H hH hsrc (show 2 ≤ (2 : ℕ) by omega)
  let C1min : ℝ := max 1 (max C1claim (max C1strict (max C1even C1caseII)))
  have hC1min : 0 < C1min := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  have hparts :
      C1claim ≤ C1 ∧ C1strict ≤ C1 ∧ C1even ≤ C1 ∧ C1caseII ≤ C1 := by
    have hm : max C1claim (max C1strict (max C1even C1caseII)) ≤ C1 :=
      (le_max_right 1 _).trans (show C1min ≤ C1 from hC1)
    simpa only [max_le_iff] using hm
  obtain ⟨C145, hC145, hclaim⟩ := hclaimAll C1 hparts.1
  have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
  obtain ⟨Clow, hClow, hlow⟩ :=
    claim145_odd_lowStrip_smallLog_actual_uniform_in_S H hH hC10
      hsrc.hTheta_pos hsrc.d_pos hsrc.h14_3 hsrc.hDelta_pos.le hsrc.hDelta_lt.le
  let C : ℝ := max 3 (max CBstrict (max CBeven
    (max (lemma144BaseOneGlobalConstant Δ)
      (max (claim145UniformNormalizationConstant C145 d)
        (claim145UniformNormalizationConstant Clow d)))))
  have hC3 : 3 ≤ C := le_max_left _ _
  have hCstrict : max 3 CBstrict ≤ C := by
    apply max_le hC3
    exact (le_max_left CBstrict _).trans (le_max_right 3 _)
  have hCeven : max 3 CBeven ≤ C := by
    apply max_le hC3
    exact (le_max_left CBeven _).trans
      ((le_max_right CBstrict _).trans (le_max_right 3 _))
  have hCbase : lemma144BaseOneGlobalConstant Δ ≤ C := by
    exact (le_max_left (lemma144BaseOneGlobalConstant Δ) _).trans
      ((le_max_right CBeven _).trans
        ((le_max_right CBstrict _).trans (le_max_right 3 _)))
  have hCnorm : claim145UniformNormalizationConstant C145 d ≤ C := by
    exact (le_max_left (claim145UniformNormalizationConstant C145 d) _).trans
      ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
        ((le_max_right CBeven _).trans
          ((le_max_right CBstrict _).trans (le_max_right 3 _))))
  have hClowNorm : claim145UniformNormalizationConstant Clow d ≤ C := by
    exact (le_max_right (claim145UniformNormalizationConstant C145 d) _).trans
      ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
        ((le_max_right CBeven _).trans
          ((le_max_right CBstrict _).trans (le_max_right 3 _))))
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal
  apply lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even S H
    hC145.le hsrc.d_pos hCnorm hH hsrc.hDelta_lt hCbase hK hlocal
  · intro N D s hN hD hs hregime
    exact hclaim S K N D s hK hlocal hD hs hregime
  · intro M D s hM hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
    exact hstrictAll S C1 C K M D s hparts.2.1 hCstrict hK hlocal hM
      hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
  · intro M D hMeven hM hsSigma hlarge hglobal
    exact hevenAll S C1 C K M D hparts.2.2.1 hCeven hK hlocal hMeven hM
      hlarge hglobal
  · intro N D s hN hD hsdom hsSigma hz hside hglobal
    have hodd : Odd (N + 1) := hside.1
    have hM3 : 3 ≤ N + 1 := by
      have hmod : (N + 1) % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have hs1 : 1 < s := by
      have hs1' : (2 : ℝ) - 1 < s := by
        simpa [KappaOneModel.parityDomain, Nat.odd_iff.mp hodd] using hsdom
      norm_num at hs1' ⊢
      exact hs1'
    by_cases hlarge : C1 * K ^ Θ < Real.log (D : ℝ)
    · apply wu440_caseII_sameCAt_to_literal_moving_uniform S H
      exact hcaseIIAll S C1 C K (N + 1) D s hparts.2.2.2 hC3 hK hD
        hlocal hlarge hodd hM3 hs1 hside.2 (by simpa using hglobal)
    · have hsmall : Real.log (D : ℝ) ≤ C1 * K ^ Θ := le_of_not_gt hlarge
      by_cases hs2 : 2 ≤ s
      · exact actualClaim145_to_moving_at_common_constant S H hC145.le
          hsrc.d_pos hCnorm hH hD hsdom
          (hclaim S K (N + 1) D s hK hlocal hD hs2 (Or.inl hsmall))
      · exact actualClaim145_to_moving_at_common_constant S H hClow
          hsrc.d_pos hClowNorm hH hD hsdom
          (hlow S K (N + 1) D s hK hodd hlocal hD hs1
            (le_of_not_ge hs2) hsmall)

set_option maxHeartbeats 3000000 in

theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  have hclaim : Claim145SourceCompleteUniformInS H d Δ Θ := by
    simpa only [Claim145SourceCompleteUniformInS] using
      (exists_claim145_source_complete_uniform_in_S H hsrc.toGeneric
        hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hH)
  exact exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
    H hH hsrc hclaim

set_option maxHeartbeats 3000000 in

theorem exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 :=
  exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
    H hH hsrc

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWBounds

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory

noncomputable section

theorem primeSWSum_Ioc (P : ℕ → Prop) [DecidablePred P] {u v : ℕ} (huv : u ≤ v) :
    primeSWSum (Ioc u v) P = primeSWSum (range (v + 1)) P -
      primeSWSum (range (u + 1)) P := by
  have he : Ioc u v = range (v + 1) \ range (u + 1) := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      obtain ⟨hnu, hnv⟩ := mem_Ioc.mp hn
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega), fun hn => by
        have := mem_range.mp hn
        omega⟩
    · intro hn
      obtain ⟨hnv, hnu⟩ := mem_sdiff.mp hn
      exact mem_Ioc.mpr ⟨by
        have : ¬n < u + 1 := fun h => hnu (mem_range.mpr h)
        omega, by have := mem_range.mp hnv; omega⟩
  unfold primeSWSum
  rw [he]
  exact eq_sub_iff_add_eq.mpr
    (sum_sdiff (f := fun n => if P n then primeSWBeta n else 0)
      (range_mono (by omega : u + 1 ≤ v + 1)))

theorem primeSWInterval_AP_eq_sub {u v : ℝ} (huv : u ≤ v) (d b : ℕ) :
    primeSWSum (primeSWInterval u v) (fun n => Nat.ModEq d n b) =
      (BombieriVinogradov.primesInAP ⌊v⌋₊ d b : ℝ) -
        (BombieriVinogradov.primesInAP ⌊u⌋₊ d b : ℝ) := by
  rw [primeSWInterval, primeSWSum_Ioc _ (Nat.floor_mono huv)]
  simp only [primeSWSum_eq_card, BombieriVinogradov.primesInAP]

theorem primeSW_primesInAP_mod (x d b : ℕ) :
    BombieriVinogradov.primesInAP x d (b % d) =
      BombieriVinogradov.primesInAP x d b := by
  unfold BombieriVinogradov.primesInAP
  simp only [Nat.ModEq, Nat.mod_mod]
  rfl

theorem primeSW_error_le_prefix {N x d b : ℕ} (hx : x ∈ Icc 2 N)
    (hd : 0 < d) (hb : b.Coprime d) :
    |primeAPError x d b| ≤ primeAPPrefixMaxError N d := by
  have hm : b % d ∈ AnalyticNumberTheory.Sieve.unitResidues d := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt b hd), ?_⟩
    change (b % d).gcd d = 1
    rw [(Nat.mod_modEq b d).gcd_eq, hb.gcd_eq_one]
  have he : primeAPError x d (b % d) = primeAPError x d b := by
    rw [primeAPError, primeAPError, primeSW_primesInAP_mod]
  rw [← he]
  exact (abs_primeAPError_le_residueMax hm).trans
    (primeAPResidueMaxError_le_prefixMax hx)

theorem primeSW_interval_li_bound {N : ℕ} {u v : ℝ} (huv : u ≤ v)
    (hu : ⌊u⌋₊ ∈ Icc 2 N) (hv : ⌊v⌋₊ ∈ Icc 2 N)
    {d b : ℕ} (hd : 0 < d) (hb : b.Coprime d) :
    |primeSWSum (primeSWInterval u v) (fun n => Nat.ModEq d n b) -
      (logarithmicIntegral ⌊v⌋₊ - logarithmicIntegral ⌊u⌋₊) / d.totient| ≤
        2 * primeAPPrefixMaxError N d := by
  rw [primeSWInterval_AP_eq_sub huv]
  have he : (BombieriVinogradov.primesInAP ⌊v⌋₊ d b : ℝ) -
      (BombieriVinogradov.primesInAP ⌊u⌋₊ d b : ℝ) -
      (logarithmicIntegral ⌊v⌋₊ - logarithmicIntegral ⌊u⌋₊) / d.totient =
      primeAPError ⌊v⌋₊ d b - primeAPError ⌊u⌋₊ d b := by
    unfold primeAPError
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (primeSW_error_le_prefix hv hd hb)
    (primeSW_error_le_prefix hu hd hb)).trans_eq (by ring))

theorem primeSW_tau_two_le (d : ℕ) : fouvryTau 2 d ≤ d := by
  rw [fouvryTau_two]
  calc
    d.divisors.card ≤ (Icc 1 d).card := card_le_card (by
      intro n hn
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn,
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hn).2)
          (Nat.dvd_of_mem_divisors hn)⟩)
    _ = d := by simp

theorem primeSW_interval_discrepancy_bound {N : ℕ} {u v : ℝ} (huv : u ≤ v)
    (hu : ⌊u⌋₊ ∈ Icc 2 N) (hv : ⌊v⌋₊ ∈ Icc 2 N)
    {d h b : ℕ} (hd : 0 < d) (hh : 0 < h) (hb : b.Coprime d) :
    |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta d h b| ≤
      2 * primeAPPrefixMaxError N d + 2 * primeAPPrefixMaxError N 1 +
        d + 2 * (fouvryTau 2 h : ℝ) := by
  let S := primeSWInterval u v
  let L := logarithmicIntegral ⌊v⌋₊ - logarithmicIntegral ⌊u⌋₊
  have hφ : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφ0 : (0 : ℝ) ≤ d.totient := Nat.cast_nonneg _
  have htot := primeSW_interval_li_bound huv hu hv (d := 1) (b := 0)
    (by omega) (by decide)
  have htrue : primeSWSum S (fun n => Nat.ModEq 1 n 0) = primeSWSum S (fun _ => True) := by
    unfold primeSWSum
    simp only [Nat.ModEq, Nat.mod_one, ite_true]
  rw [show Nat.totient 1 = 1 from rfl, Nat.cast_one, div_one, htrue] at htot
  have hmass : |primeSWSum S (fun n => n.Coprime d) - primeSWSum S (fun _ => True)| ≤
      (d : ℝ) := by
    have hp := primeSWSum_sieve_abs_sub_le S (fun _ => True) hd.ne'
    simp only [true_and] at hp
    exact hp.trans (by exact_mod_cast primeSW_tau_two_le d)
  have hmean : |primeSWSum S (fun n => n.Coprime d) - L| ≤
      (d : ℝ) + 2 * primeAPPrefixMaxError N 1 :=
    (abs_sub_le _ _ _).trans (add_le_add hmass htot)
  have hAP := primeSW_interval_li_bound huv hu hv hd hb
  have he : betaCoprimeAPDiscrepancy S primeSWBeta d 1 b =
      (primeSWSum S (fun n => Nat.ModEq d n b) - L / d.totient) -
        (primeSWSum S (fun n => n.Coprime d) - L) / d.totient := by
    rw [primeSW_discrepancy_eq]
    simp only [Nat.coprime_one_right_eq_true, true_and, mul_one]
    ring
  have hplain : |betaCoprimeAPDiscrepancy S primeSWBeta d 1 b| ≤
      2 * primeAPPrefixMaxError N d + 2 * primeAPPrefixMaxError N 1 + d := by
    rw [he]
    calc
      _ ≤ |primeSWSum S (fun n => Nat.ModEq d n b) - L / d.totient| +
          |(primeSWSum S (fun n => n.Coprime d) - L) / d.totient| := abs_sub _ _
      _ ≤ 2 * primeAPPrefixMaxError N d +
          ((d : ℝ) + 2 * primeAPPrefixMaxError N 1) / d.totient := by
        rw [abs_div, Nat.abs_cast]
        exact add_le_add hAP (div_le_div_of_nonneg_right hmean hφ0)
      _ ≤ _ := by
        have hE := primeAPPrefixMaxError_nonneg N 1
        have := div_le_self (show 0 ≤ (d : ℝ) + 2 * primeAPPrefixMaxError N 1 by
          positivity) hφ
        linarith
  have hp := primeSW_sieve_discrepancy_sub_le S hd hh b
  have ht := abs_add_le
    (betaCoprimeAPDiscrepancy S primeSWBeta d h b -
      betaCoprimeAPDiscrepancy S primeSWBeta d 1 b)
    (betaCoprimeAPDiscrepancy S primeSWBeta d 1 b)
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith)

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWLarge

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.Richert1969

noncomputable section

theorem primeSW_reciprocal_totient {N d : ℕ} (hN : 3 ≤ N) (hd : 0 < d) :
    (1 : ℝ) / d.totient ≤
      richertReciprocalTotientConstant * Real.log N / (min d N : ℕ) := by
  by_cases hdN : d ≤ N
  · rw [min_eq_left hdN]
    exact reciprocal_totient_le_richertConstant_log_div (by omega) hd hdN
  · rw [min_eq_right (by omega : N ≤ d)]
    have hd3 : 3 ≤ d := by omega
    have hNd : (N : ℝ) ≤ d := by exact_mod_cast (by omega : N ≤ d)
    have heN : Real.exp 1 ≤ (N : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast hN)
    have hm := Real.log_div_self_antitoneOn heN (heN.trans hNd) hNd
    have ht := reciprocal_totient_le_richertConstant_log_div
      (N := d) (m := d) (by omega) hd le_rfl
    exact ht.trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm
        richertReciprocalTotientConstant_pos.le)

theorem primeSW_AP_count_le {N d : ℕ} (hd : 0 < d) (b : ℕ)
    (S : Finset ℕ) (hS : S ⊆ range (N + 1)) (h : ℕ) :
    primeSWSum S (fun n => n.Coprime h ∧ Nat.ModEq d n b) ≤
      (N : ℝ) / d + 1 := by
  have hp := primeSWSum_mono S (range (N + 1))
    (fun n => n.Coprime h ∧ Nat.ModEq d n b) (fun n => Nat.ModEq d n b)
    hS (fun _ _ hp => hp.2)
  have he : primeSWSum (range (N + 1)) (fun n => Nat.ModEq d n b) =
      (BombieriVinogradov.primesInAP N d b : ℝ) := primeSWSum_eq_card _ _
  rw [he] at hp
  apply hp.trans
  have hc : (d : ℝ) * BombieriVinogradov.primesInAP N d b ≤ (N : ℝ) + d := by
    exact_mod_cast modulus_mul_primesInAP_le N d b hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : ((N : ℝ) + d) / d = (N : ℝ) / d + 1 := by
    rw [add_div, div_self hdR.ne']
  exact (show (BombieriVinogradov.primesInAP N d b : ℝ) ≤ ((N : ℝ) + d) / d from
    (le_div_iff₀ hdR).mpr (by nlinarith)).trans_eq he

theorem primeSW_large_modulus_envelope {N d : ℕ} (hN : 3 ≤ N) (hd : 0 < d)
    (S : Finset ℕ) (hS : S ⊆ range (N + 1)) (h b : ℕ) :
    |betaCoprimeAPDiscrepancy S primeSWBeta d h b| ≤
      (N : ℝ) / d + 1 + ((N : ℝ) + 1) *
        (richertReciprocalTotientConstant * Real.log N / (min d N : ℕ)) := by
  rw [primeSW_discrepancy_eq]
  have hm : primeSWSum S (fun n => n.Coprime (d * h)) ≤ (N : ℝ) + 1 := by
    apply (primeSWSum_le_card _ _).trans
    have hc := card_le_card hS
    rw [card_range] at hc
    exact_mod_cast hc
  have hφ := primeSW_reciprocal_totient hN hd
  have hmφ : primeSWSum S (fun n => n.Coprime (d * h)) / d.totient ≤
      ((N : ℝ) + 1) *
        (richertReciprocalTotientConstant * Real.log N / (min d N : ℕ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hm hφ (by positivity) (by positivity)
  have h0 := primeSWSum_nonneg S (fun n => n.Coprime h ∧ Nat.ModEq d n b)
  have h1 : 0 ≤ primeSWSum S (fun n => n.Coprime (d * h)) / d.totient := by
    exact div_nonneg (primeSWSum_nonneg _ _) (Nat.cast_nonneg _)
  calc
    _ ≤ primeSWSum S (fun n => n.Coprime h ∧ Nat.ModEq d n b) +
        primeSWSum S (fun n => n.Coprime (d * h)) / d.totient := by
      simpa only [abs_of_nonneg h0, abs_of_nonneg h1] using
        abs_sub (primeSWSum S (fun n => n.Coprime h ∧ Nat.ModEq d n b))
          (primeSWSum S (fun n => n.Coprime (d * h)) / d.totient)
    _ ≤ _ := add_le_add (primeSW_AP_count_le hd b S hS h) hmφ

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWLogSaving

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory MathlibNt.SieveTheory.Richert1969

noncomputable section

theorem primeSW_log_rpow_eventually (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ a ≤ (N : ℝ) ^ s := by
  have hb := (isLittleO_log_rpow_rpow_atTop a hs).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually_ge_atTop 1]
    with N hN hN1
  simpa only [Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hN

theorem primeSW_log_cutoff_eventually (K : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ Real.log N ^ K →
      d ≤ LiuWeight.panModulusCutoff N C := by
  filter_upwards [primeSW_log_rpow_eventually ((K : ℝ) + C)
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 : ℕ)] with N hpow hN
  intro d hd
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hl C)).mpr
  calc
    (d : ℝ) * Real.log N ^ C ≤ Real.log N ^ K * Real.log N ^ C :=
      mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hl.le C)
    _ = Real.log N ^ ((K : ℝ) + C) := by rw [Real.rpow_add hl, Real.rpow_natCast]
    _ ≤ _ := hpow

theorem primeSW_large_log_bound (B : ℕ) {N d : ℕ}
    (hN : 3 ≤ N) (hl : 1 ≤ Real.log (N : ℝ))
    (hpow : Real.log (N : ℝ) ^ (B + 1) ≤ N)
    (hd : 0 < d) (hlarge : Real.log (N : ℝ) ^ (B + 1) ≤ d)
    (S : Finset ℕ) (hS : S ⊆ range (N + 1)) (h b : ℕ) :
    |betaCoprimeAPDiscrepancy S primeSWBeta d h b| ≤
      (2 + 2 * richertReciprocalTotientConstant) * (N : ℝ) / Real.log N ^ B := by
  let L := Real.log (N : ℝ)
  let c := richertReciprocalTotientConstant
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hc : 0 ≤ c := richertReciprocalTotientConstant_pos.le
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hmin : L ^ (B + 1) ≤ (min d N : ℕ) := by
    rw [Nat.cast_min]
    exact le_min hlarge hpow
  have hmin0 : (0 : ℝ) < (min d N : ℕ) := lt_of_lt_of_le (pow_pos hL _) hmin
  have hLB : L ^ B ≤ L ^ (B + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hL.le _) hl
  have hbudget : 1 ≤ (N : ℝ) / L ^ B := (le_div_iff₀ (pow_pos hL _)).mpr (by linarith)
  have hAP : (N : ℝ) / d ≤ (N : ℝ) / L ^ B :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hL _) (hLB.trans hlarge)
  have hphi : c * L / (min d N : ℕ) ≤ c / L ^ B := by
    apply (div_le_div_iff₀ hmin0 (pow_pos hL _)).mpr
    calc
      c * L * L ^ B = c * L ^ (B + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hc
  have hm : ((N : ℝ) + 1) * (c * L / (min d N : ℕ)) ≤
      2 * c * ((N : ℝ) / L ^ B) := by
    calc
      _ ≤ ((N : ℝ) + 1) * (c / L ^ B) := mul_le_mul_of_nonneg_left hphi (by positivity)
      _ ≤ (2 * (N : ℝ)) * (c / L ^ B) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have henv := primeSW_large_modulus_envelope hN hd S hS h b
  change |betaCoprimeAPDiscrepancy S primeSWBeta d h b| ≤
    (2 + 2 * c) * (N : ℝ) / L ^ B
  change |betaCoprimeAPDiscrepancy S primeSWBeta d h b| ≤
    (N : ℝ) / d + 1 + ((N : ℝ) + 1) * (c * L / (min d N : ℕ)) at henv
  calc
    _ ≤ (N : ℝ) / L ^ B + (N : ℝ) / L ^ B + 2 * c * ((N : ℝ) / L ^ B) :=
      henv.trans (add_le_add (add_le_add hAP hbudget) hm)
    _ = _ := by ring

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWUniform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory MathlibNt.SieveTheory.Richert1969

noncomputable section

theorem primeSW_uniform_eventually (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ u v : ℝ, u ≤ v → ⌊u⌋₊ ∈ Icc 2 N → ⌊v⌋₊ ∈ Icc 2 N →
      ∀ d h : ℕ, 0 < d → 0 < h → ∀ b : ℕ, b.Coprime d →
      |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta d h b| ≤
        C * (N : ℝ) * (fouvryTau 2 h : ℝ) / Real.log N ^ B := by
  obtain ⟨c, hc, k, hk, hBV⟩ := richert418 (B + 1 : ℝ) (by positivity)
  have hcR := richertReciprocalTotientConstant_pos
  let C := 4 * k + 5 + 2 * richertReciprocalTotientConstant
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hpay : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (B + 1 + B) ≤ N := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      primeSW_log_rpow_eventually ((B + 1 + B : ℕ) : ℝ) (s := 1) (by norm_num)
  have hpow : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (B + 1) ≤ N := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      primeSW_log_rpow_eventually ((B + 1 : ℕ) : ℝ) (s := 1) (by norm_num)
  filter_upwards [hBV, hpay, hpow, primeSW_log_cutoff_eventually (B + 1) c,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (3 : ℕ)] with N hBV hpay hpow hcut hl hN
  intro u v huv hu hv d h hd hh b hb
  let L := Real.log (N : ℝ)
  let Q := (N : ℝ) / L ^ B
  let t := (fouvryTau 2 h : ℝ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have ht : 1 ≤ t := by
    dsimp [t]
    rw [fouvryTau_two]
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd h, by omega⟩⟩
  have ht0 : 0 ≤ t := by linarith
  have hLB : L ^ B ≤ L ^ (B + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hL.le _) hl
  have hQ : 1 ≤ Q := (le_div_iff₀ (pow_pos hL _)).mpr (by dsimp [L] at *; linarith)
  have hQ0 : 0 ≤ Q := by linarith
  have hQt : Q ≤ Q * t := le_mul_of_one_le_right hQ0 ht
  have htQ : t ≤ Q * t := le_mul_of_one_le_left ht0 hQ
  change |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta d h b| ≤
    C * (N : ℝ) * t / L ^ B
  rw [show C * (N : ℝ) * t / L ^ B = C * (Q * t) by dsimp [Q]; ring]
  by_cases hsmall : (d : ℝ) ≤ L ^ (B + 1)
  · have hcutd := hcut d hsmall
    have hcut1 : 1 ≤ LiuWeight.panModulusCutoff N c := le_trans hd hcutd
    have herr (q : ℕ) (hq : q ∈ Icc 1 (LiuWeight.panModulusCutoff N c)) :
        primeAPPrefixMaxError N q ≤ k * Q := by
      have hp := (single_le_sum (fun q _ => primeAPPrefixMaxError_nonneg N q) hq).trans
        (hBV (by omega))
      have he : Real.log (N : ℝ) ^ (B + 1 : ℝ) = L ^ (B + 1) := by
        rw [show (B + 1 : ℝ) = ((B + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
      rw [he] at hp
      exact hp.trans ((div_le_div_of_nonneg_left (by positivity : 0 ≤ k * (N : ℝ))
        (pow_pos hL _) hLB).trans_eq (by dsimp [Q]; ring))
    have hdQ : (d : ℝ) ≤ Q := by
      apply (le_div_iff₀ (pow_pos hL _)).mpr
      calc
        (d : ℝ) * L ^ B ≤ L ^ (B + 1) * L ^ B :=
          mul_le_mul_of_nonneg_right hsmall (pow_nonneg hL.le _)
        _ = L ^ (B + 1 + B) := (pow_add _ _ _).symm
        _ ≤ _ := hpay
    have hraw := primeSW_interval_discrepancy_bound huv hu hv hd hh hb
    have heD := herr d (mem_Icc.mpr ⟨hd, hcutd⟩)
    have he1 := herr 1 (mem_Icc.mpr ⟨le_rfl, hcut1⟩)
    have hkQ : k * Q ≤ k * (Q * t) := mul_le_mul_of_nonneg_left hQt hk.le
    have hc0 := richertReciprocalTotientConstant_pos
    have hQt0 : 0 ≤ Q * t := mul_nonneg hQ0 ht0
    dsimp [C]
    nlinarith
  · have hS : primeSWInterval u v ⊆ range (N + 1) := by
      intro n hn
      have hn' := (mem_Ioc.mp hn).2
      exact mem_range.mpr (by have := (mem_Icc.mp hv).2; omega)
    have hraw := primeSW_large_log_bound B hN hl hpow hd (le_of_lt (lt_of_not_ge hsmall))
      (primeSWInterval u v) hS h b
    have hc0 := richertReciprocalTotientConstant_pos
    have hcoef : 0 ≤ 2 + 2 * richertReciprocalTotientConstant := by positivity
    have hmul := mul_le_mul_of_nonneg_left hQt hcoef
    have hQt0 : 0 ≤ Q * t := mul_nonneg hQ0 ht0
    have he : (2 + 2 * richertReciprocalTotientConstant) * (N : ℝ) / Real.log N ^ B =
        (2 + 2 * richertReciprocalTotientConstant) * Q := by dsimp [Q, L]; ring
    rw [he] at hraw
    dsimp [C]
    nlinarith

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWFamily

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset Filter

open scoped Topology

noncomputable section

theorem primeSW_floor_log_comparison {x : ℝ} (hx : 3 ≤ x) :
    0 < Real.log (⌊x⌋₊ : ℝ) ∧ Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  have hN : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hNr : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hNr0 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hxN : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have hf := Nat.lt_floor_add_one x
    linarith
  refine ⟨Real.log_pos (by linarith), ?_⟩
  calc
    Real.log x ≤ Real.log (2 * (⌊x⌋₊ : ℝ)) :=
      Real.log_le_log (by linarith) hxN
    _ = Real.log 2 + Real.log (⌊x⌋₊ : ℝ) :=
      Real.log_mul (by norm_num) hNr0.ne'
    _ ≤ _ := by have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr; linarith

theorem primeSW_interval_card_bound {T u v : ℝ} (hT : 1 ≤ T) (hv : v ≤ 2 * T)
    {d : ℕ} (hd : 0 < d) (h b : ℕ) :
    |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta d h b| ≤ 4 * T := by
  have hcard : (primeSWInterval u v).card ≤ ⌊v⌋₊ := by
    apply (card_le_card (show primeSWInterval u v ⊆ Icc 1 ⌊v⌋₊ from by
      intro n hn
      obtain ⟨hn0, hnv⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, hnv⟩)).trans
    simp
  have hfloor : (⌊v⌋₊ : ℝ) ≤ 2 * T := by
    by_cases hv0 : 0 ≤ v
    · exact (Nat.floor_le hv0).trans hv
    · rw [Nat.floor_of_nonpos (le_of_not_ge hv0), Nat.cast_zero]
      linarith
  have hcardR : ((primeSWInterval u v).card : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast hcard
  have hbnd := primeSW_discrepancy_le_card (primeSWInterval u v) hd h b
  linarith

theorem primeSW_uniform_real (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u v : ℝ, 1 ≤ T → T ≤ u → u ≤ v → v ≤ 2 * T →
      ∀ d h : ℕ, 0 < d → 0 < h → ∀ b : ℕ, b.Coprime d →
      |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta d h b| ≤
        C * T * (fouvryTau 2 h : ℝ) / Real.log (2 * T) ^ B := by
  obtain ⟨c, hc, htail⟩ := primeSW_uniform_eventually B
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  let M : ℝ := max (N₀ : ℝ) 3
  let C : ℝ := c * 2 ^ (B + 1) + 4 * Real.log (2 * M) ^ B
  have hM3 : 3 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T u v hT hTu huv hv d h hd hh b hb
  let t : ℝ := fouvryTau 2 h
  have ht : 1 ≤ t := by
    dsimp [t]
    rw [fouvryTau_two]
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd h, by omega⟩⟩
  have ht0 : 0 ≤ t := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  have hCtail : c * 2 ^ (B + 1) ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hCsmall : 4 * Real.log (2 * M) ^ B ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_left (by positivity)
  change |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta d h b| ≤
    C * T * t / Real.log (2 * T) ^ B
  by_cases hlarge : M ≤ T
  · let N : ℕ := ⌊2 * T⌋₊
    have hTN : (N₀ : ℝ) ≤ 2 * T := (le_max_left _ _).trans (by linarith)
    have hN : N₀ ≤ N := Nat.le_floor hTN
    have hu : ⌊u⌋₊ ∈ Icc 2 N := mem_Icc.mpr ⟨Nat.le_floor (by norm_num; linarith),
      Nat.floor_mono (huv.trans hv)⟩
    have hv' : ⌊v⌋₊ ∈ Icc 2 N := mem_Icc.mpr ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_mono hv⟩
    have hraw := hN₀ N hN u v huv hu hv' d h hd hh b hb
    obtain ⟨hLN, hcomp⟩ := primeSW_floor_log_comparison (x := 2 * T) (by linarith)
    have hNreal : (N : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
    have hp : Real.log (2 * T) ^ B ≤ 2 ^ B * Real.log (N : ℝ) ^ B := by
      simpa only [mul_pow] using pow_le_pow_left₀ hlog.le hcomp B
    apply hraw.trans
    apply (div_le_div_iff₀ (pow_pos hLN B) (pow_pos hlog B)).mpr
    calc
      c * (N : ℝ) * t * Real.log (2 * T) ^ B ≤
          c * (2 * T) * t * (2 ^ B * Real.log (N : ℝ) ^ B) := by
        gcongr
      _ = (c * 2 ^ (B + 1)) * T * t * Real.log (N : ℝ) ^ B := by rw [pow_succ]; ring
      _ ≤ C * T * t * Real.log (N : ℝ) ^ B := by gcongr
  · have hTM : T ≤ M := le_of_lt (lt_of_not_ge hlarge)
    have hlogs : Real.log (2 * T) ^ B ≤ Real.log (2 * M) ^ B := by
      apply pow_le_pow_left₀ hlog.le
      exact Real.log_le_log (by positivity) (by linarith)
    apply (primeSW_interval_card_bound hT hv hd h b).trans
    apply (le_div_iff₀ (pow_pos hlog B)).mpr
    have hpay : 4 * Real.log (2 * T) ^ B ≤ C := (by gcongr :
      4 * Real.log (2 * T) ^ B ≤ 4 * Real.log (2 * M) ^ B).trans hCsmall
    calc
      4 * T * Real.log (2 * T) ^ B = (4 * Real.log (2 * T) ^ B) * T := by ring
      _ ≤ C * T := mul_le_mul_of_nonneg_right hpay hT0.le
      _ ≤ C * T * t := le_mul_of_one_le_right (by dsimp [C]; positivity) ht

theorem primeSW_BetaCoprimeSWFamily {ι : Type*} (T u v : ι → ℝ)
    (hT : ∀ i, 1 ≤ T i) (hTu : ∀ i, T i ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 2 * T i) :
    BetaCoprimeSWFamily 2 T (fun i => primeSWInterval (u i) (v i))
      (fun _ => primeSWBeta) := by
  intro B
  obtain ⟨C, hC, hbound⟩ := primeSW_uniform_real B
  exact ⟨C, hC, fun i => hbound (T i) (u i) (v i) (hT i) (hTu i) (huv i) (hv i)⟩

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingConservation

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set

open scoped Interval

noncomputable section

def SuzukiUpperSourcePIntegralDDE : Prop :=
  ContinuousOn suzukiUpperSourceP (Ici (1 : ℝ)) ∧
    ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * suzukiUpperSourceP b - a * suzukiUpperSourceP a =
        ∫ t in a..b, suzukiUpperSourceP (t - 1)

def SuzukiUpperSourcePTail : Prop :=
  Tendsto suzukiUpperSourceP atTop (nhds 2)

def SuzukiStandardUpperAdjointDDE : Prop :=
  ∀ s : ℝ, 2 ≤ s →
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s

def SuzukiUpperSourcePairingWindowTail : Prop :=
  Tendsto (fun s : ℝ =>
    ∫ t in (s - 1)..s,
      suzukiStandardUpperAdjoint (t + 1) * suzukiUpperSourceP t)
    atTop (nhds 0)

noncomputable def upperSourcePairingFor (P p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * P s + ∫ t in (s - 1)..s, p (t + 1) * P t

theorem upperSourcePairing_eq_of_integralDDE
    {P p : ℝ → ℝ}
    (hP : ContinuousOn P (Ici (1 : ℝ)))
    (hDDE : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * P b - a * P a = ∫ t in a..b, P (t - 1))
    (hp : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (-p (s + 1) / s) s)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    upperSourcePairingFor P p y = upperSourcePairingFor P p x := by
  let F : ℝ → ℝ := fun s => s * P s
  let g : ℝ → ℝ := fun t => p (t + 1) * P t
  let G : ℝ → ℝ := fun u => ∫ t in (1 : ℝ)..u, g t
  have hP_Icc (a b : ℝ) (ha : 1 ≤ a) : ContinuousOn P (Icc a b) :=
    hP.mono (fun t ht => ha.trans ht.1)
  have hpOn : ContinuousOn p (Ici (2 : ℝ)) := by
    intro s hs
    exact (hp s hs).continuousAt.continuousWithinAt
  have hgOn : ContinuousOn g (Ici (1 : ℝ)) := by
    apply ContinuousOn.mul
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        simp only [mem_Ici] at ht ⊢
        linarith)
    · exact hP
  have hF_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt F (P (z - 1)) (Ici z) z := by
    have hshift : ContinuousWithinAt (fun t => P (t - 1)) (Ioi z) z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (Ici z) :=
        hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ici] at ht ⊢
          linarith)
      exact (hc z (by simp)).mono Ioi_subset_Ici_self
    have hint : IntervalIntegrable (fun t => P (t - 1)) volume z z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (uIcc z z) := by
        apply hP.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        simp only [uIcc_self, mem_singleton_iff] at ht
        subst t
        simp only [Pi.sub_apply, id_eq, mem_Ici]
        linarith
      exact hc.intervalIntegrable
    have hInt : HasDerivWithinAt
        (fun u => ∫ t in z..u, P (t - 1)) (P (z - 1)) (Ici z) z :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ioi] at ht
          simp only [Pi.sub_apply, id_eq, mem_Ici]
          linarith)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi z)
        hshift
    have hmodel := (hasDerivWithinAt_const (x := z) (c := F z) (s := Ici z)).add hInt
    rw [zero_add] at hmodel
    apply hmodel.congr
    · intro u hu
      have hd := hDDE z u hz hu
      dsimp only [F]
      change u * P u = z * P z + ∫ t in z..u, P (t - 1)
      rw [← hd]
      ring
    · simp
  have hG_right (z : ℝ) (hz : 1 ≤ z) :
      HasDerivWithinAt G (g z) (Ici z) z := by
    have hgz : ContinuousOn g (Ici z) := hgOn.mono (by
      intro t ht
      simp only [mem_Ici] at ht ⊢
      linarith)
    have hint : IntervalIntegrable g volume 1 z :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le hz] at ht
        exact ht.1)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hgz.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi z)
      ((hgz z (by simp)).mono Ioi_subset_Ici_self)
  have hwindow_eq (s : ℝ) (hs2 : 2 ≤ s) :
      G s - G (s - 1) = ∫ t in (s - 1)..s, g t := by
    dsimp only [G]
    have h1 : IntervalIntegrable g volume 1 (s - 1) :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith [hs2] : (1 : ℝ) ≤ s - 1)] at ht
        exact ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable g volume (s - 1) s :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
        exact (show (1 : ℝ) ≤ t by linarith [hs2, ht.1]))).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hpair_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt (upperSourcePairingFor P p) 0 (Ici z) z := by
    have hpz : HasDerivWithinAt p (-p (z + 1) / z) (Ici z) z :=
      (hp z hz).hasDerivWithinAt
    have hfirst := hpz.mul (hF_right z hz)
    have hGz := hG_right z (by linarith)
    have hshift : HasDerivWithinAt (fun s : ℝ => s - 1) 1 (Ici z) z :=
      (hasDerivAt_id z).sub_const 1 |>.hasDerivWithinAt
    have hmaps : Set.MapsTo (fun s : ℝ => s - 1) (Ici z) (Ici (z - 1)) :=
      fun s hs => by
        change z <= s at hs
        change z - 1 <= s - 1
        exact sub_le_sub_right hs 1
    have hGz₁ : HasDerivWithinAt G (g (z - 1)) (Ici (z - 1)) (z - 1) :=
      hG_right (z - 1) (by linarith)
    have hGshift0 : HasDerivWithinAt (fun s => G (s - 1)) (g (z - 1)) (Ici z) z := by
      simpa only [Function.comp_def, mul_one] using hGz₁.comp z hshift hmaps
    have hwindow := hGz.sub hGshift0
    have hwindow' := hwindow.congr
      (fun s hs => (hwindow_eq s (hz.trans hs)).symm) (hwindow_eq z hz).symm
    have hraw := hfirst.add hwindow'
    have hz0 : z ≠ 0 := by linarith
    have hzero :
        (-p (z + 1) / z) * F z + p z * P (z - 1) +
          (g z - g (z - 1)) = 0 := by
      dsimp only [F, g]
      field_simp
      ring
    have hout := hraw.congr_deriv hzero
    apply hout.congr
    · intro s hs
      unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    · unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
  have hpair_cont : ContinuousOn (upperSourcePairingFor P p) (Icc x y) := by
    have hpI : ContinuousOn p (Icc x y) := hpOn.mono (by
      intro s hs
      exact hx.trans hs.1)
    have hPI : ContinuousOn P (Icc x y) := hP_Icc x y (by linarith)
    have hfirst : ContinuousOn (fun s => p s * (s * P s)) (Icc x y) :=
      hpI.mul (continuousOn_id.mul hPI)
    have hGI : ContinuousOn G (Icc (1 : ℝ) y) := by
      have hint : IntervalIntegrable g volume 1 y :=
        (hgOn.mono (by
          intro t ht
          rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ y)] at ht
          exact ht.1)).intervalIntegrable
      simpa only [G, uIcc_of_le (show (1 : ℝ) ≤ y by linarith)] using
        (intervalIntegral.continuousOn_primitive_interval'
          (a := (1 : ℝ)) (b₁ := (1 : ℝ)) (b₂ := y) hint left_mem_uIcc)
    have hGs : ContinuousOn G (Icc x y) := hGI.mono (by
      intro s hs
      exact ⟨by linarith [hx, hs.1], hs.2⟩)
    have hGshift : ContinuousOn (fun s => G (s - 1)) (Icc x y) :=
      hGI.comp (continuousOn_id.sub continuousOn_const) (by
        intro s hs
        exact ⟨by linarith [hx, hs.1], by linarith [hs.2]⟩)
    have hsum := hfirst.add (hGs.sub hGshift)
    apply hsum.congr
    intro s hs
    have hs2 : 2 ≤ s := hx.trans hs.1
    unfold upperSourcePairingFor
    rw [show s * p s * P s = p s * (s * P s) by ring]
    change p s * (s * P s) + (∫ t in (s - 1)..s, g t) =
      p s * (s * P s) + (G s - G (s - 1))
    rw [hwindow_eq s hs2]
  have hconst := constant_of_has_deriv_right_zero hpair_cont (fun z hz =>
    hpair_right z (hx.trans hz.1))
  exact hconst y ⟨hxy, le_rfl⟩

@[simp] theorem upperSourcePairingFor_actual (p : ℝ → ℝ) (s : ℝ) :
    upperSourcePairingFor suzukiUpperSourceP p s =
      suzukiUpperSourcePairing p s := rfl

theorem suzukiUpperSourcePairing_eq_of_productionDDE
    (hP : SuzukiUpperSourcePIntegralDDE)
    (hp : SuzukiStandardUpperAdjointDDE)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint y =
      suzukiUpperSourcePairing suzukiStandardUpperAdjoint x := by
  rcases hP with ⟨hcont, hDDE⟩
  simpa only [upperSourcePairingFor_actual] using
    upperSourcePairing_eq_of_integralDDE hcont hDDE hp hx hxy

theorem tendsto_suzukiUpperSourcePairing_two
    (hP : SuzukiUpperSourcePTail)
    (hp : SuzukiStandardUpperAdjointScaledTail)
    (hwindow : SuzukiUpperSourcePairingWindowTail) :
    Tendsto (suzukiUpperSourcePairing suzukiStandardUpperAdjoint)
      atTop (nhds 2) := by
  have hfirst : Tendsto (fun s : ℝ =>
      s * suzukiStandardUpperAdjoint s * suzukiUpperSourceP s)
      atTop (nhds 2) := by
    have hmul := hp.mul hP
    simpa only [one_mul] using hmul
  change Tendsto (fun s : ℝ =>
    s * suzukiStandardUpperAdjoint s * suzukiUpperSourceP s +
      ∫ t in (s - 1)..s,
        suzukiStandardUpperAdjoint (t + 1) * suzukiUpperSourceP t)
    atTop (nhds 2)
  simpa only [add_zero] using hfirst.add hwindow

theorem suzukiUpperSourcePairing_eq_two
    (hDDE : SuzukiUpperSourcePIntegralDDE)
    (hpDDE : SuzukiStandardUpperAdjointDDE)
    (hPtail : SuzukiUpperSourcePTail)
    (hptail : SuzukiStandardUpperAdjointScaledTail)
    (hwindow : SuzukiUpperSourcePairingWindowTail)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  let B := suzukiUpperSourcePairing suzukiStandardUpperAdjoint
  have hlim : Tendsto B atTop (nhds 2) :=
    tendsto_suzukiUpperSourcePairing_two hPtail hptail hwindow
  have hevent : ∀ᶠ x : ℝ in atTop, B x = B 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact suzukiUpperSourcePairing_eq_of_productionDDE hDDE hpDDE
      (x := (2 : ℝ)) (y := x) (by norm_num) hx
  have hconst : Tendsto B atTop (nhds (B 2)) :=
    tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)
  have hbase : B 2 = 2 := tendsto_nhds_unique hconst hlim
  rw [suzukiUpperSourcePairing_eq_of_productionDDE hDDE hpDDE
    (x := (2 : ℝ)) (y := s) (by norm_num) hs]
  exact hbase

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingWindowTail

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set

open scoped Interval

noncomputable section

theorem suzukiUpperSourcePairingWindowTail_of_sourceTail
    (hP : SuzukiUpperSourcePTail) :
    SuzukiUpperSourcePairingWindowTail := by
  unfold SuzukiUpperSourcePTail at hP
  have hp : SuzukiStandardUpperAdjointScaledTail :=
    suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  unfold SuzukiUpperSourcePairingWindowTail
  rw [Metric.tendsto_atTop] at hP hp ⊢
  intro ε hε
  obtain ⟨NP, hNP⟩ := hP 1 zero_lt_one
  obtain ⟨Np, hNp⟩ := hp 1 zero_lt_one
  refine ⟨max (max (NP + 1) Np) (max 2 (7 / ε)), ?_⟩
  intro s hs
  have hsNP : NP + 1 ≤ s :=
    le_trans (le_max_left (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hsNp : Np ≤ s :=
    le_trans (le_max_right (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hs2 : 2 ≤ s :=
    le_trans (le_max_left 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    have heps : 6 / s ≤ 6 / (7 / ε) := by
      gcongr
      exact le_trans (le_max_right 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
    have hcalc : 6 / (7 / ε) < ε := by
      field_simp
      nlinarith
    exact heps.trans_lt hcalc
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htNP : NP ≤ t := by linarith [hsNP, ht.1]
    have htNp : Np ≤ t + 1 := hsNp.trans htS
    have hPb := hNP t htNP
    have hpb := hNp (t + 1) htNp
    rw [Real.dist_eq] at hPb hpb
    have hPnorm : ‖suzukiUpperSourceP t‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      have : |suzukiUpperSourceP t| < 3 := by
        rw [abs_sub_lt_iff] at hPb
        rw [abs_lt]
        constructor <;> linarith [hPb.1, hPb.2]
      exact this.le
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      have : |(t + 1) * suzukiStandardUpperAdjoint (t + 1)| < 2 := by
        rw [abs_sub_lt_iff] at hpb
        rw [abs_lt]
        constructor <;> linarith [hpb.1, hpb.2]
      exact this.le
    have htpos : 0 < t + 1 := hspos.trans_le htS
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by
          field_simp]
    rw [norm_mul, norm_div]
    simp only [Real.norm_eq_abs, abs_of_pos htpos]
    calc
      ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ /
            (t + 1) * ‖suzukiUpperSourceP t‖
          ≤ 2 / (t + 1) * 3 := by gcongr
      _ ≤ 2 / s * 3 := by gcongr
      _ = 6 / s := by ring

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePTail

namespace MathlibNt.SieveTheory

open Filter Topology Set MeasureTheory intervalIntegral

open scoped Interval

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem tendsto_suzukiProposition118SourceQ_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceQ atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ :=
    suzukiProposition118SourceQ_eventually_le_mul_exp hH
  apply squeeze_zero' (hbound.mono fun _ hs => hs.1)
    (hbound.mono fun _ hs => hs.2)
  simpa [mul_assoc] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D

theorem tendsto_suzukiProposition118Source_parity_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceTPlus atTop (𝓝 0) ∧
      Tendsto suzukiProposition118SourceTMinus atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceTPlus s ∧
        0 ≤ suzukiProposition118SourceTMinus s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact ⟨tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith)),
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)⟩
  have hbound : ∀ᶠ s : ℝ in atTop,
      suzukiProposition118SourceTPlus s ≤ suzukiProposition118SourceQ s ∧
        suzukiProposition118SourceTMinus s ≤ suzukiProposition118SourceQ s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hnonneg] with s hs hsign
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr hs)]
    exact ⟨le_add_of_nonneg_right hsign.2, le_add_of_nonneg_left hsign.1⟩
  have hQ := tendsto_suzukiProposition118SourceQ_zero hH
  exact ⟨squeeze_zero' (hnonneg.mono fun _ hs => hs.1)
      (hbound.mono fun _ hs => hs.1) hQ,
    squeeze_zero' (hnonneg.mono fun _ hs => hs.2)
      (hbound.mono fun _ hs => hs.2) hQ⟩

private theorem wu442_suzukiUpperSourceP_eq_series
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [suzukiUpperSourceP_of_le_two (by norm_num),
      suzukiProposition118SourceTMinus_at_two_eq_one hH]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (2 : ℝ)) (by norm_num) (by norm_num)
    field_simp
    linarith
  · rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]

private theorem wu442_suzukiUpperSourceParity_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y ∧
      IntervalIntegrable (fun t => suzukiProposition118SourceTMinus (t - 1)) volume x y := by
  have hQ := suzukiProposition118SourceQ_shift_intervalIntegrable hH
    (by linarith : 2 ≤ x) hxy
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => suzukiLayer 1 2 n (t - 1)) (volume.restrict (Set.uIoc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    have hr := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    apply (hr.comp (continuousOn_id.sub continuousOn_const) ?_).congr
      (fun t _ => (KappaOneModel.layer_eq_suzukiLayer 2 n (t - 1)).symm)
    intro t ht
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    rw [Set.mem_uIoc] at ht
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2)))
    dsimp
    rcases ht with ht | ht <;> linarith
  have hpmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTPlus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
  have hmmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTMinus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * (k + 1)))
  constructor
  · apply hQ.mono_fun hpmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0,
      suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
  · apply hQ.mono_fun hmmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm0,
      suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith

private theorem wu442_suzukiUpperSourceP_shift_intervalIntegrable_of_le_three
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  have hc : ContinuousOn
      (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1)) (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
  apply hc.intervalIntegrable.congr
  intro t ht
  rw [uIoc_of_le hxy] at ht
  change suzukiLowerSieveAmplitude / (t - 1) = suzukiUpperSourceP (t - 1)
  rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]

private theorem wu442_suzukiUpperSourceP_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  by_cases hy : y ≤ 3
  · exact wu442_suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hxy hy
  by_cases hx3 : 3 ≤ x
  · rcases wu442_suzukiUpperSourceParity_shift_intervalIntegrable hH hx3 hxy with ⟨hp, hm⟩
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume x y :=
      intervalIntegrable_const
    apply (hc.add hp).sub hm |>.congr
    intro t ht
    rw [uIoc_of_le hxy] at ht
    change 2 + suzukiProposition118SourceTPlus (t - 1) -
      suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
    rw [wu442_suzukiUpperSourceP_eq_series hH (by linarith [hx3, ht.1] : 2 ≤ t - 1)]
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    exact (wu442_suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl).trans
      (by
        rcases wu442_suzukiUpperSourceParity_shift_intervalIntegrable hH le_rfl h3y with ⟨hp, hm⟩
        apply (intervalIntegrable_const.add hp).sub hm |>.congr
        intro t ht
        rw [uIoc_of_le h3y] at ht
        change 2 + suzukiProposition118SourceTPlus (t - 1) -
          suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
        rw [wu442_suzukiUpperSourceP_eq_series hH (by linarith [ht.1] : 2 ≤ t - 1)])

private theorem wu442_suzukiUpperSourceP_weighted_sub_of_le_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hminus := suzukiProposition118SourceTMinus_weighted_sub hH hx hxy
  have hplusInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    have hc : ContinuousOn
        (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1) - 1) (Set.uIcc x y) := by
      apply (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_).sub
        continuousOn_const
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
    apply hc.intervalIntegrable.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        (y - x) + ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    have hone : (∫ _t in x..y, (1 : ℝ)) = y - x := by simp
    rw [← hone, ← intervalIntegral.integral_add intervalIntegrable_const hplusInt]
    apply intervalIntegral.integral_congr_ae
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hweighted (s : ℝ) (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
      s * suzukiUpperSourceP s =
        suzukiLowerSieveAmplitude + s -
          s * suzukiProposition118SourceTMinus s := by
    rw [wu442_suzukiUpperSourceP_eq_series hH hs2]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (by linarith : 1 < s) hs3
    linarith
  rw [hweighted y (hx.trans hxy) hy, hweighted x hx (hxy.trans hy), hIntegral]
  linarith

private theorem wu442_suzukiUpperSourceP_weighted_sub_of_three_le
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hp := suzukiProposition118SourceTPlus_weighted_sub hH hx hxy
  have hm := suzukiProposition118SourceTMinus_weighted_sub hH (by linarith : 2 ≤ x) hxy
  rcases wu442_suzukiUpperSourceParity_shift_intervalIntegrable hH hx hxy with ⟨hpint, hmint⟩
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        2 * (y - x) +
          (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
          ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
    have htwo : (∫ _t in x..y, (2 : ℝ)) = 2 * (y - x) := by simp; ring
    calc
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
          ∫ t in x..y, (2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hxy] at ht
        change suzukiUpperSourceP (t - 1) =
          2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)
        rw [wu442_suzukiUpperSourceP_eq_series hH
          (by linarith [hx, ht.1] : 2 ≤ t - 1)]
      _ = (∫ _t in x..y, (2 : ℝ)) +
            (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
            ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hpint) hmint,
          intervalIntegral.integral_add intervalIntegrable_const hpint]
      _ = _ := by rw [htwo]
  rw [wu442_suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ y),
    wu442_suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ x), hIntegral]
  linarith

theorem suzukiUpperSourceP_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  by_cases hy : y ≤ 3
  · exact wu442_suzukiUpperSourceP_weighted_sub_of_le_three hH hx hxy hy
  by_cases hx3 : 3 ≤ x
  · exact wu442_suzukiUpperSourceP_weighted_sub_of_three_le hH hx3 hxy
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    have hlo := wu442_suzukiUpperSourceP_weighted_sub_of_le_three hH hx hx3' le_rfl
    have hhi := wu442_suzukiUpperSourceP_weighted_sub_of_three_le hH le_rfl h3y
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (wu442_suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl)
      (wu442_suzukiUpperSourceP_shift_intervalIntegrable hH (by norm_num) h3y)
    linarith

private theorem wu442_continuousOn_weighted_suzukiUpperSourceP
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn (fun s => s * suzukiUpperSourceP s) (Icc 2 M) := by
  let f : ℝ → ℝ := fun t => suzukiUpperSourceP (t - 1)
  have hf := wu442_suzukiUpperSourceP_shift_intervalIntegrable hH
    (x := (2 : ℝ)) (y := M) (by norm_num) hM
  have hprim : ContinuousOn (fun s => ∫ t in Ioc 2 s, f t) (Icc 2 M) :=
    intervalIntegral.continuousOn_primitive
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hM).1 hf)
  have hc : ContinuousOn
      (fun s => 2 * suzukiUpperSourceP 2 + ∫ t in Ioc 2 s, f t)
      (Icc 2 M) := continuousOn_const.add hprim
  apply hc.congr
  intro s hs
  have hd := suzukiUpperSourceP_weighted_sub hH
    (x := (2 : ℝ)) (y := s) (by norm_num) hs.1
  rw [intervalIntegral.integral_of_le hs.1] at hd
  exact ((sub_eq_iff_eq_add).mp hd).trans (add_comm _ _)

private theorem wu442_continuousOn_suzukiUpperSourceP
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ContinuousOn suzukiUpperSourceP (Ici (1 : ℝ)) := by
  intro s hs
  change 1 ≤ s at hs
  rcases lt_trichotomy s 2 with hs2 | rfl | hs2
  · have hr : ContinuousAt (fun u : ℝ => suzukiLowerSieveAmplitude / u) s :=
      continuousAt_const.div continuousAt_id (ne_of_gt (by linarith : 0 < s))
    apply hr.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hs2)] with u hu
      rw [suzukiUpperSourceP_of_le_two hu.le]
    · rw [suzukiUpperSourceP_of_le_two hs2.le]
  · have hr : ContinuousAt (fun u : ℝ => suzukiLowerSieveAmplitude / u) 2 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    have hlo : ContinuousWithinAt suzukiUpperSourceP (Iic (2 : ℝ)) 2 := by
      apply hr.continuousWithinAt.congr
      · intro u hu
        exact suzukiUpperSourceP_of_le_two hu
      · exact suzukiUpperSourceP_of_le_two le_rfl
    have hW := wu442_continuousOn_weighted_suzukiUpperSourceP hH
      (M := (3 : ℝ)) (by norm_num)
    have hWsmall : ContinuousWithinAt
        (fun u => u * suzukiUpperSourceP u) (Icc (2 : ℝ) 3) 2 :=
      hW.continuousWithinAt ⟨le_rfl, by norm_num⟩
    have hsets : Icc (2 : ℝ) 3 =ᶠ[𝓝 (2 : ℝ)] Ici 2 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)] with u hu
      change (2 ≤ u ∧ u ≤ 3) ↔ 2 ≤ u
      exact ⟨fun h => h.1, fun h => ⟨h, hu.le⟩⟩
    have hWright : ContinuousWithinAt
        (fun u => u * suzukiUpperSourceP u) (Ici (2 : ℝ)) 2 :=
      hWsmall.congr_set hsets
    have hdiv := hWright.div continuousWithinAt_id (by norm_num : (2 : ℝ) ≠ 0)
    have hhi : ContinuousWithinAt suzukiUpperSourceP (Ici (2 : ℝ)) 2 := by
      apply hdiv.congr
      · intro u hu
        change 2 ≤ u at hu
        change suzukiUpperSourceP u = (u * suzukiUpperSourceP u) / u
        field_simp [ne_of_gt (by linarith : 0 < u)]
      · norm_num
    have hall := hlo.union hhi
    have hat : ContinuousAt suzukiUpperSourceP 2 := by
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using hall
    exact hat.continuousWithinAt
  · have hW := wu442_continuousOn_weighted_suzukiUpperSourceP hH
      (M := s + 1) (by linarith)
    have hWat := hW.continuousAt (Icc_mem_nhds hs2 (by linarith : s < s + 1))
    have hdiv := hWat.div continuousAt_id (ne_of_gt (by linarith : 0 < s))
    apply hdiv.continuousWithinAt.congr
    · intro u hu
      change 1 ≤ u at hu
      change suzukiUpperSourceP u = (u * suzukiUpperSourceP u) / u
      field_simp [ne_of_gt (by linarith : 0 < u)]
    · change suzukiUpperSourceP s = (s * suzukiUpperSourceP s) / s
      field_simp [ne_of_gt (by linarith : 0 < s)]

theorem suzukiUpperSourceP_integralDDE_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePIntegralDDE :=
  ⟨wu442_continuousOn_suzukiUpperSourceP hH,
    fun _ _ hx hxy => suzukiUpperSourceP_weighted_sub hH hx hxy⟩

theorem suzukiUpperSourceP_tail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePTail := by
  rcases tendsto_suzukiProposition118Source_parity_zero hH with ⟨hp, hm⟩
  unfold SuzukiUpperSourcePTail
  have htail : Tendsto (fun s : ℝ =>
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add hp |>.sub hm
  apply htail.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
  rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]

theorem suzukiUpperSourcePairingWindowTail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePairingWindowTail :=
  suzukiUpperSourcePairingWindowTail_of_sourceTail
    (suzukiUpperSourceP_tail_of_sourceContract hH)

theorem suzukiUpperSourcePairing_eq_two_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  apply suzukiUpperSourcePairing_eq_two
    (suzukiUpperSourceP_integralDDE_of_sourceContract hH)
  · intro u hu
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith)
  · exact suzukiUpperSourceP_tail_of_sourceContract hH
  · exact suzukiStandardUpperAdjoint_scaledTail
  · exact suzukiUpperSourcePairingWindowTail_of_sourceContract hH
  · exact hs

theorem suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant := by
  have hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt suzukiStandardUpperAdjoint
        (-suzukiStandardUpperAdjoint (t + 1) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith [ht.1])
  have hpOn : ContinuousOn suzukiStandardUpperAdjoint (Ici (2 : ℝ)) := by
    intro t ht
    change 2 ≤ t at ht
    exact (suzukiStandardUpperAdjoint_hasDerivAt_dde
      (by linarith : 0 < t)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        simp only [Set.mem_Ici]
        linarith [ht.1])
    · exact continuousOn_id
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      exact ne_of_gt (by linarith [ht.1] : 0 < t)
  exact suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_upperPairing
    hp hint (suzukiUpperSourcePairing_eq_two_of_sourceContract hH (by norm_num))
    suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityProducer

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral Set

open SuzukiFiniteContinuousLayers

noncomputable section

def SuzukiContinuousUpperFactorFirstIntervalIdentity : Prop :=
  ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 3 →
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude / s

namespace SwitchingPrinciple

theorem suzukiContinuousUpperFactorFirstIntervalIdentity_of_sourceContract
    (H : SuzukiLemma144KappaOne.Section13HatLayers)
    (hH : SuzukiLemma144KappaOne.Section13HatSourceContract H) :
    SuzukiContinuousUpperFactorFirstIntervalIdentity := by
  intro s hslo hs3
  have hs1 : 1 < s := by linarith
  have hsource := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH hs1 hs3
  unfold suzukiContinuousUpperFactor
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  field_simp
  nlinarith

theorem suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor
    (H : SuzukiLemma144KappaOne.Section13HatLayers)
    (hH : SuzukiLemma144KappaOne.Section13HatSourceContract H)
    (hA : suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant)
    {s : ℝ} (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    suzukiContinuousUpperFactor s =
      jurkatRichertUpperLinearSieveFactor s := by
  by_cases hs3 : s ≤ 3
  · rw [suzukiContinuousUpperFactorFirstIntervalIdentity_of_sourceContract
      H hH s hslo hs3, hA]
    simp [jurkatRichertUpperLinearSieveFactor, hs3]
  · have h3s : 3 ≤ s := le_of_not_ge hs3
    have hsource :=
      suzukiContinuousUpperFactor_eq_second_source_formula
        hH h3s (hshi.trans (by norm_num : (4 : ℝ) ≤ 5))
    rw [hsource, hA]
    unfold jurkatRichertUpperLinearSieveFactor
    rw [ite_eq_right hs3]
    rfl

theorem suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor_of_sourceContract
    (H : SuzukiLemma144KappaOne.Section13HatLayers)
    (hH : SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {s : ℝ} (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    suzukiContinuousUpperFactor s =
      jurkatRichertUpperLinearSieveFactor s :=
  suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor H hH
    (suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract hH)
    hslo hshi

end SwitchingPrinciple

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.UpperRosserSuzukiActualBridge

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q *
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) k

private theorem wu444_upper_ceilDiv_ceilDiv_eq
    {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  exact MathlibNt.SieveTheory.ceilDiv_ceilDiv_eq ha hb

private theorem wu444_upperSuzukiUnnormalizedLayer_succ
    (S : BoundingSieve) (D z k : ℕ) :
    upperSuzukiUnnormalizedLayer S D z (k + 1) =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
          S.nu p₁ * upperSuzukiUnnormalizedLayer S
            (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
  classical
  let Z := suzukiSupportedBelow S z
  unfold upperSuzukiUnnormalizedLayer
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1)) = _
  have hexpand (q : ℕ) (hq : q ∈ Z) :
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1) =
        ∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k := by
    apply upperRosserBoundaryChainsFixedDepthDensity_succ S.nu
    · simp
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    · intro p hp
      exact Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.le
  have hrewrite :
      (∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          upperRosserBoundaryChainsFixedDepthDensity S.nu D q
            (Z.filter (fun p => q < p)) (k + 1)) =
      ∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ p₀ ∈ Z.filter (fun p => q < p),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu p₀ * S.nu p₁ *
                upperRosserBoundaryChainsFixedDepthDensity S.nu
                  (D ⌈/⌉ (p₀ * p₁)) q
                  ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hexpand q hq]
  rw [hrewrite]
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        (∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k)) = _
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ p₀ ∈ Z,
          ∑ q ∈ Z.filter (fun q => q < p₀),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_comm'
          intro q p₀
          simp only [Finset.mem_filter]
          tauto
    _ = ∑ p₀ ∈ Z,
          ∑ p₁ ∈ Z.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            ∑ q ∈ Z.filter (fun q => q < p₁),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_comm'
          intro q p₁
          constructor
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            have hp₁base := Finset.mem_filter.mp hp₁'.1
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hp₁base.2⟩,
              Finset.mem_filter.mpr ⟨hp₁base.1, hp₁'.2⟩⟩
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hq'.2.trans hp₁'.2.1⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hp₁'.1, hq'.2⟩, hp₁'.2⟩⟩
    _ = ∑ p₀ ∈ Z.filter (fun p => p ^ 3 < D),
          S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
            S.nu p₁ *
              (∑ q ∈ suzukiSupportedBelow S p₁,
                S.nu q * sourceDiscreteEuler S q *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((suzukiSupportedBelow S p₁).filter (fun p => q < p)) k) := by
          rw [Finset.sum_filter]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
          by_cases hcut : p₀ ^ 3 < D
          · rw [ite_eq_left hcut]
            apply Finset.sum_congr
            · ext p₁
              simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, _⟩
                exact ⟨hp₁S, hp₁p₀⟩
              · rintro ⟨hp₁S, hp₁p₀⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩,
                  hp₁p₀, hcut⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
              have hp₁z : p₁ < z := hp₁p₀.trans hp₀z
              apply Finset.sum_congr
              · ext q
                simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
                · rintro ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩,
                    hqp₁⟩
              · intro q hq
                have hcarrier :
                    (Z.filter (fun p => q < p)).filter (fun p => p < p₁) =
                      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
                  ext p
                  simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
                    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
                  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
                    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩
                rw [hcarrier]
                ring
          · rw [ite_eq_right hcut]
            apply Finset.sum_eq_zero
            intro p₁ hp₁
            exact False.elim (hcut (Finset.mem_filter.mp hp₁).2.2)
    _ = _ := by
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_congr rfl
          intro p₁ hp₁
          rfl

theorem suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hD : 1 < D) :
    suzukiSourceV S (2 * k + 1) D z =
      upperSuzukiUnnormalizedLayer S D z k := by
  induction k generalizing D z with
  | zero =>
      classical
      rw [show 2 * 0 + 1 = 1 by omega, suzukiSourceV_one]
      change (∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
          S.nu q * sourceDiscreteEuler S q) =
        ∑ q ∈ suzukiSupportedBelow S z,
          S.nu q * sourceDiscreteEuler S q *
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              ((suzukiSupportedBelow S z).filter (fun p => q < p)) 0
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hqprime : q.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [upperRosserBoundaryChainsFixedDepthDensity_zero S.nu hD
        (by simp) hqprime]
      · by_cases hcube : D ≤ q ^ 3 <;> simp [hcube]
      · intro p hp
        exact (Finset.mem_filter.mp hp).2.le
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
        suzukiSourceV_odd_succ_eq_upper_only S (by omega)
          (show Odd (2 * k + 3) from ⟨k + 1, by omega⟩)]
      rw [wu444_upperSuzukiUnnormalizedLayer_succ]
      apply Finset.sum_congr rfl
      intro p₀ hp₀
      apply congrArg (fun x : ℝ => S.nu p₀ * x)
      rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
        (by
          intro hodd
          exact (Nat.not_odd_iff_even.mpr
            (show Even (2 * k + 2) from ⟨k + 1, by omega⟩) hodd).elim)]
      apply Finset.sum_congr rfl
      intro p₁ hp₁
      have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1).pos
      have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp hp₁).1
      have hDres : 1 < (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
        have hcut : p₀ ^ 3 < D := (Finset.mem_filter.mp hp₀).2
        have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
        have hle : p₀ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
          by_contra hn
          have hc : (D ⌈/⌉ p₀) ⌈/⌉ p₁ < p₀ := Nat.lt_of_not_ge hn
          have hmul₁ := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hc.le
          have hmul₀ := (ceilDiv_le_iff_le_mul hp₀pos).1 hmul₁
          have hp₁le : p₁ ≤ p₀ := hp₁p₀.le
          nlinarith [hp₁prime.two_le]
        exact hp₁prime.one_lt.trans_le (hp₁p₀.le.trans hle)
      rw [ih ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hDres,
        wu444_upper_ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]

theorem suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hD : 1 < D) :
    suzukiActualT S (2 * m + 1) D z =
      ∑ k ∈ Finset.range (m + 1), upperSuzukiUnnormalizedLayer S D z k := by
  induction m with
  | zero =>
      rw [show 2 * 0 + 1 = 1 by omega, suzukiActualT_one,
        suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z 0 hD]
      simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        suzukiActualT_add_two]
      have hlayer : suzukiSourceV S (2 * m + 1 + 2) D z =
          upperSuzukiUnnormalizedLayer S D z (m + 1) := by
        simpa only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using
          suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z (m + 1) hD
      rw [hlayer, ih]
      simpa only [add_comm] using (Finset.sum_range_succ
        (fun k => upperSuzukiUnnormalizedLayer S D z k) (m + 1)).symm

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.UpperRosserSuzukiExactBridge

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def UpperRosserSuzukiExactBridge : Prop :=
  ∀ (S : BoundingSieve) (D z : ℕ),
    1 < D →
    (∀ p ∈ S.prodPrimes.primeFactors, p < D) →
    (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z

private theorem wu445_upper_euler_factor_ne_zero
    (S : BoundingSieve) {p : ℕ} (hp : p ∈ S.prodPrimes.primeFactors) :
    1 - S.nu p ≠ 0 := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes :=
    (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
  exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv))

private theorem wu445_upper_euler_product_split_at
    (S : BoundingSieve) {q : ℕ} (hq : q ∈ S.prodPrimes.primeFactors) :
    (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      sourceDiscreteEuler S q * (1 - S.nu q) *
        ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
          (1 - S.nu p) := by
  classical
  let P := S.prodPrimes.primeFactors
  let L := P.filter (fun p => p < q)
  let U := P.filter (fun p => q < p)
  have hrest : P.filter (fun p => ¬p < q) = insert q U := by
    ext p
    simp only [P, U, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hpP, hpq⟩
      by_cases hpqeq : p = q
      · exact Or.inl hpqeq
      · exact Or.inr ⟨hpP,
          Nat.lt_of_le_of_ne (Nat.le_of_not_gt hpq) (fun h => hpqeq h.symm)⟩
    · rintro (rfl | ⟨hpP, hqp⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hpP, by omega⟩
  have hqU : q ∉ U := by simp [U]
  calc
    (∏ p ∈ P, (1 - S.nu p)) =
        (∏ p ∈ L, (1 - S.nu p)) *
          ∏ p ∈ P.filter (fun p => ¬p < q), (1 - S.nu p) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p < q)
        (fun p => 1 - S.nu p)).symm
    _ = (∏ p ∈ L, (1 - S.nu p)) *
          ((1 - S.nu q) * ∏ p ∈ U, (1 - S.nu p)) := by
      rw [hrest, Finset.prod_insert hqU]
    _ = sourceDiscreteEuler S q * (1 - S.nu q) *
          ∏ p ∈ P.filter (fun p => q < p), (1 - S.nu p) := by
      unfold sourceDiscreteEuler suzukiSupportedBelow
      ring

private theorem wu445_upper_relative_depth_mul_fullEuler
    (S : BoundingSieve) {D q k : ℕ}
    (hq : q ∈ S.prodPrimes.primeFactors) :
    (S.nu q / (1 - S.nu q)) *
        upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k *
        (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  have hqfactor : 1 - S.nu q ≠ 0 := wu445_upper_euler_factor_ne_zero S hq
  have htailfactor :
      (∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
        (1 - S.nu p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact wu445_upper_euler_factor_ne_zero S (Finset.mem_filter.mp hp).1
  unfold upperRosserBoundaryChainsFixedDepthRelativeDensity
  rw [wu445_upper_euler_product_split_at S hq]
  field_simp [hqfactor, htailfactor]

private theorem wu445_upper_boundary_depth_sum_extend_to_support
    (S : BoundingSieve) (D q : ℕ) :
    (∑ k ∈ Finset.range
        ((S.prodPrimes.primeFactors.filter (fun p => q < p)).card + 1),
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        (S.prodPrimes.primeFactors.filter (fun p => q < p)) k) =
      ∑ k ∈ Finset.range (S.prodPrimes.primeFactors.card + 1),
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Nat.add_le_add_right
      (Finset.card_le_card (Finset.filter_subset (fun p => q < p)
        S.prodPrimes.primeFactors)) 1
  · intro k hkBig hkSmall
    apply upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    simp only [Finset.mem_range] at hkBig hkSmall
    omega

theorem mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    (S : BoundingSieve) (D z : ℕ) (hD : 1 < D)
    (hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z := by
  classical
  let P := S.prodPrimes.primeFactors
  let V := ∏ p ∈ P, (1 - S.nu p)
  have hprime : ∀ p ∈ P, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfactor : ∀ p ∈ P, 1 - S.nu p ≠ 0 :=
    fun _ hp => wu445_upper_euler_factor_ne_zero S hp
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr hfactor
  have hratio :=
    LinearSieve.upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
      S.nu P hD hprime hlevel hfactor
  have hterm (q : ℕ) (hq : q ∈ P) :
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
    calc
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            (S.nu q / (1 - S.nu q)) *
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k * V := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            S.nu q * sourceDiscreteEuler S q *
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
            apply Finset.sum_congr rfl
            intro k hk
            exact wu445_upper_relative_depth_mul_fullEuler S hq
      _ = S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
            rw [← Finset.mul_sum,
              wu445_upper_boundary_depth_sum_extend_to_support S D q]
  have hdensity :
      LinearSieve.upperRosserSetDensitySum S.nu D P =
        V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
    calc
      LinearSieve.upperRosserSetDensitySum S.nu D P =
          (LinearSieve.upperRosserSetDensitySum S.nu D P / V) * V :=
        (div_mul_cancel₀ _ hV).symm
      _ = (1 + ∑ q ∈ P,
          (S.nu q / (1 - S.nu q)) *
            ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k) * V := by rw [hratio]
      _ = V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        exact hterm q hq
  have hsupport : suzukiSupportedBelow S z = P := by
    ext p
    simp only [suzukiSupportedBelow, P, Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · exact fun hp => ⟨hp, hz p hp⟩
  have hboundary :
      (∑ q ∈ P,
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k) =
        ∑ k ∈ Finset.range (P.card + 1),
          upperSuzukiUnnormalizedLayer S D z k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    unfold upperSuzukiUnnormalizedLayer
    rw [hsupport]
  rw [LinearSieve.mainSum_upperRosserWeight_eq_setDensitySum]
  change LinearSieve.upperRosserSetDensitySum S.nu D P = _
  rw [hdensity, hboundary,
    ← suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
      S D z P.card hD]
  simp [P, V, AnalyticNumberTheory.Sieve.sieveProductPrimeFactors]

theorem upperRosserSuzukiExactBridge : UpperRosserSuzukiExactBridge := by
  intro S D z hD hlevel hz
  exact (mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    S D z hD hlevel hz).le

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserAllDepth

open Set Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

theorem errorEnvelope_odd_le_sixteen_on_upper_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {N : ℕ} (hN : Odd N) {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : 4 ^ d ≤ Real.log D)
    (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    errorEnvelope H N D d s ≤ 16 := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsd : s ^ d ≤ (4 : ℝ) ^ d :=
    Real.rpow_le_rpow hs0 (by linarith) hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 :=
    (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 16 := by
    calc
      (1 + s ^ d / Real.log D) ^ s ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hshi
      _ = 16 := by norm_num
  have hweighted_nonneg : 0 ≤ weightedHat H .plus s := by
    unfold weightedHat
    exact mul_nonneg (sq_nonneg s) (hH.positive .plus s (by linarith)).le
  have hweighted : weightedHat H .plus s ≤ 1 := by
    by_cases hs3 : s ≤ 3
    · rw [hH.initial_plus s (by linarith) (by norm_num; linarith)]
      norm_num
    · have h3s : 3 < s := lt_of_not_ge hs3
      have hanti : AntitoneOn (weightedHat H .plus) (Icc (3 : ℝ) s) :=
        weightedHat_antitoneOn_Icc_closed hH .plus (by norm_num [ErrorSign.epsilon])
      have hle := hanti ⟨le_rfl, h3s.le⟩ ⟨h3s.le, le_rfl⟩ h3s.le
      rw [hH.initial_plus 3 (by norm_num) (by norm_num)] at hle
      norm_num at hle ⊢
      exact hle
  have hT : 0 ≤ H.Tplus s := by
    exact (hH.positive .plus s (by linarith)).le
  have hsT : s * H.Tplus s ≤ 1 := by
    have hw : s ^ 2 * H.Tplus s ≤ 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hweighted
    nlinarith
  rw [errorEnvelope_odd hN]
  calc
    (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s =
        (1 + s ^ d / Real.log D) ^ s * (s * H.Tplus s) := by ring
    _ ≤ 16 * 1 := mul_le_mul hperturb hsT (mul_nonneg hs0 hT) (by norm_num)
    _ = 16 := by norm_num

theorem eventually_all_odd_depth_suzuki_error_upper_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {C K d Δ ρ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hΔ : 0 < Δ)
    (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ N : ℕ, Odd N → ∀ s : ℝ,
      3 / 2 ≤ s → s ≤ 4 →
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-Δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hΔ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * 16
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-Δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-Δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).mul hdecay)
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, (4 : ℝ) ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((4 : ℝ) ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with D hsmallD hlogD hD
  intro N hN s hslo hshi
  have hE := errorEnvelope_odd_le_sixteen_on_upper_window H hH hN hd hD hlogD hslo hshi
  have hE0 : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N) s (by linarith)).le
  have hlog0 : 0 ≤ Real.log D := (Real.log_pos hD).le
  have hdecay0 : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlog0 _
  constructor
  · positivity
  · calc
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ≤ A * (Real.log D) ^ (-Δ) := by
            apply mul_le_mul_of_nonneg_right _ hdecay0
            dsimp [A]
            exact mul_le_mul_of_nonneg_left hE
              (mul_nonneg hC (Real.exp_pos _).le)
      _ < ρ := hsmallD

theorem finiteSourceLayer_two_mul_add_one_eq_sum_oddLayers
    (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m + 1) s =
      ∑ k ∈ Finset.range (m + 1), suzukiLayer 1 2 (2 * k + 1) s := by
  classical
  have hcarrier :
      (Finset.Icc 1 (2 * m + 1)).filter (fun n => n % 2 = 1) =
        (Finset.range (m + 1)).image (fun k => 2 * k + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hnOdd⟩
      refine ⟨n / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      constructor <;> omega
  unfold finiteSourceLayer
  rw [show (2 * m + 1) % 2 = 1 by omega]
  rw [← Finset.sum_filter, hcarrier, Finset.sum_image]
  intro a ha b hb hab
  change 2 * a + 1 = 2 * b + 1 at hab
  omega

theorem finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (m : ℕ) {s : ℝ} (hs : 1 < s) :
    finiteSourceLayer 1 2 (2 * m + 1) s ≤
      suzukiContinuousUpperFactor s - 1 := by
  rw [finiteSourceLayer_two_mul_add_one_eq_sum_oddLayers]
  unfold suzukiContinuousUpperFactor suzukiProposition118SourceTPlus
  have hsum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH hs
  linarith [hsum.sum_le_tsum (Finset.range (m + 1))
    (fun k hk => suzukiLayer_one_two_odd_nonneg hs k)]

theorem upperRosserDensity_at_natCeil_of_allDepth
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hslo : 3 / 2 ≤ s) (_hshi : s ≤ 4)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S (z : ℝ)).le
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

theorem exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D → ∀ s : ℝ,
              3 / 2 ≤ s → s ≤ 4 → s ≤ sourceSigma (D : ℝ) d →
              2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
              (∀ p ∈ S.prodPrimes.primeFactors,
                p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
              S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
                AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
                  (suzukiContinuousUpperFactor s +
                    C * Real.exp (Real.sqrt K) *
                      errorEnvelope H
                        (2 * S.prodPrimes.primeFactors.card + 1)
                        (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  obtain ⟨C1min, hC1min, hall⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hdepth⟩ := hall C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC, ?_⟩
  intro S K hK hlocal D hD s hslo hshi hsSigma hz2 hcut
  exact upperRosserDensity_at_natCeil_of_allDepth H hH S
    (hdepth S K hK hlocal) D s hD hslo hshi hsSigma hz2 hcut

end

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147JurkatRichertInterval

open scoped Classical BigOperators Interval

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {α : Type*} (carrier : Finset α) {s : ℝ} (hs : 2 ≤ s) :
    suzukiContinuousLowerFactor s ≤
      suzukiFiniteLowerFactor (2 * (carrier.card + 1)) s := by
  have htail :=
    finiteSourceLayer_adaptive_le_suzukiProposition118SourceTMinus
      hH carrier hs
  rw [suzukiContinuousLowerFactor, suzukiContinuousLowerTail,
    suzukiFiniteLowerFactor]
  linarith

theorem exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D →
              ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
                2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
                let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
                let N := 2 * ((suzukiSupportedBelow S z).card + 1)
                suzukiVProduct S (z : ℝ) *
                    (suzukiContinuousLowerFactor s -
                      C * Real.exp (Real.sqrt K) *
                        errorEnvelope H N (D : ℝ) d s *
                          (Real.log (D : ℝ)) ^ (-Δ)) ≤
                  lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  obtain ⟨C1min, hC1min, hheadline⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC3, hall⟩ := hheadline C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal D hD s hs hsSigma hz2
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let N : ℕ := 2 * ((suzukiSupportedBelow S z).card + 1)
  have hNeven : Even N := by
    dsimp [N]
    exact even_two_mul _
  have hN1 : 1 ≤ N := by
    dsimp [N]
    omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.even_iff.mp hNeven, hs]
  have hzD : z ≤ D := by
    dsimp [z]
    exact natCeil_rpow_le_self_on_parityDomain hD hsdom
  have hSuzuki := hall S K hK hlocal N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hdensity := lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    S (show 1 < D by omega) hzD
  have hEuler := sourceDiscreteEuler_eq_suzukiVProduct_nat S z
  have hfactor :
      suzukiContinuousLowerFactor s ≤ suzukiFiniteLowerFactor N s := by
    dsimp only [N]
    exact suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
      hH (suzukiSupportedBelow S z) hs
  have hV : 0 ≤ suzukiVProduct S (z : ℝ) :=
    (suzukiVProduct_pos S (z : ℝ)).le
  have hfactorV := mul_le_mul_of_nonneg_left hfactor hV
  dsimp only [z, N] at hSuzuki hdensity hEuler hfactorV ⊢
  rw [suzukiFiniteLowerFactor] at hfactorV
  rw [hdensity, hEuler]
  linarith

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityEndpointDirect

open Set Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

theorem HasDimensionOneLocalProductBound.mono
    {S : BoundingSieve} {K K' : ℝ}
    (h : HasDimensionOneLocalProductBound S K) (hKK' : K ≤ K') :
    HasDimensionOneLocalProductBound S K' := by
  exact MathlibNt.SieveTheory.hasDimensionOneLocalProductBound_mono_K h hKK'

theorem real_level_to_natCeil_geometry
    {z Δ s : ℝ} (hz : 2 ≤ z) (hΔ : 0 < Δ)
    (hs : s = Real.log Δ / Real.log z) (hslo : 3 / 2 ≤ s) :
    let D := Nat.floor Δ + 1
    2 ≤ D ∧
      Δ < (D : ℝ) ∧
      z < (D : ℝ) ^ (1 / s) ∧
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
  have hzpos : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogzne : Real.log z ≠ 0 := ne_of_gt hlogz
  have hspos : 0 < s := by linarith
  have hsone : 1 ≤ s := by linarith
  have hΔeq : Δ = z ^ s := by
    rw [Real.rpow_def_of_pos hzpos, hs]
    have hcancel : Real.log z * (Real.log Δ / Real.log z) = Real.log Δ := by
      field_simp
    rw [hcancel, Real.exp_log hΔ]
  have hzΔ : z ≤ Δ := by
    rw [hΔeq]
    calc
      z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ s := Real.rpow_le_rpow_of_exponent_le hz1 hsone
  let D := Nat.floor Δ + 1
  have hD2 : 2 ≤ D := by
    dsimp [D]
    have : 2 ≤ Nat.floor Δ := Nat.le_floor (hz.trans hzΔ)
    omega
  have hΔD : Δ < (D : ℝ) := by
    dsimp [D]
    simpa using Nat.lt_floor_add_one Δ
  have hroot : Δ ^ (1 / s) = z := by
    rw [hΔeq, ← Real.rpow_mul hzpos.le]
    have hmul : s * (1 / s) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hrootlt : z < (D : ℝ) ^ (1 / s) := by
    rw [← hroot]
    exact Real.rpow_lt_rpow hΔ.le hΔD (by positivity)
  have hzceil : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
    have : (2 : ℕ) < ⌈(D : ℝ) ^ (1 / s)⌉₊ :=
      Nat.lt_ceil.mpr (hz.trans_lt hrootlt)
    omega
  exact ⟨hD2, hΔD, hrootlt, hzceil⟩

theorem dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    (H : Section13HatLayers) {d δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d δ Θ) :
    DimensionOneUpperRosserDensityFundamentalLemma := by
  obtain ⟨C1min, hC1min, hall⟩ :=
    exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth H hH hsrc
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hnat⟩ := hall C1min le_rfl
  intro K ρ hK hρ
  let K' : ℝ := max 2 K
  have hK' : 2 ≤ K' := le_max_left _ _
  have hKK' : K ≤ K' := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Dσ, hDσ1, hDσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold d 4 hsrc.d_pos.le
  have herrEv := eventually_all_odd_depth_suzuki_error_upper_window
    H hH.toSection13HatContract (C := C) (K := K') (d := d) (Δ := δ) (ρ := ρ)
      hC0 hsrc.d_pos.le hsrc.hDelta_pos hρ
  obtain ⟨DE, hDE⟩ := eventually_atTop.1 herrEv
  let z₀ : ℝ := max 2 (max Dσ DE)
  refine ⟨z₀, ?_⟩
  intro S z Δ s hz₀ hz2 hΔ hlocal hcut hs hslo hshi
  have hzσ : Dσ ≤ z :=
    (le_max_left Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz₀)
  have hzE : DE ≤ z :=
    (le_max_right Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz₀)
  let D : ℕ := Nat.floor Δ + 1
  have hgeom := real_level_to_natCeil_geometry hz2 hΔ hs hslo
  dsimp only at hgeom
  have hD2 : 2 ≤ D := by simpa [D] using hgeom.1
  have hΔD : Δ < (D : ℝ) := by simpa [D] using hgeom.2.1
  have hzroot : z < (D : ℝ) ^ (1 / s) := by simpa [D] using hgeom.2.2.1
  have hzceil : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by simpa [D] using hgeom.2.2.2
  have hzD : z < (D : ℝ) := by
    have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one (by linarith : 0 < s)).2 (by linarith))
    exact hzroot.trans_le hrootD
  have hσ : 4 ≤ sourceSigma (D : ℝ) d := hDσ _ (hzσ.trans hzD.le)
  have hsσ : s ≤ sourceSigma (D : ℝ) d := hshi.trans hσ
  have hcutCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
    intro p hp
    exact Nat.lt_ceil.mpr ((hcut p hp).trans_lt hzroot)
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.mono hlocal hKK'
  have hmain := hnat S K' hK' hlocal' D hD2 s hslo hshi hsσ hzceil hcutCeil
  let N : ℕ := 2 * S.prodPrimes.primeFactors.card + 1
  have hNodd : Odd N := ⟨S.prodPrimes.primeFactors.card, by rfl⟩
  have herr := hDE (D : ℝ) (hzE.trans hzD.le) N hNodd s hslo hshi
  have hfactor :=
    suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor_of_sourceContract
      H hH hslo hshi
  have hV0 : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    apply Finset.prod_nonneg
    intro p hp
    have hpDvd : p ∣ S.prodPrimes :=
      (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
    exact sub_nonneg.mpr
      (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) hpDvd).le
  dsimp only [D] at hmain ⊢
  dsimp only [N] at herr
  rw [hfactor] at hmain
  nlinarith

end

end MathlibNt.SieveTheory

end
