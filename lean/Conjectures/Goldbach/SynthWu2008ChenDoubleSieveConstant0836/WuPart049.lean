import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart044
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart045
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart046
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart047

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145OddLowStripSmallLogActual

open scoped Classical BigOperators

open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem suzukiActualT_odd_lowStrip_le_exp_sourceL
    (S : BoundingSieve) {N D z : ℕ} {K s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 1 < s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤ Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hroot : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
    Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hz2 : 2 ≤ z := by
    have hz1 : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      rw [Nat.lt_ceil]
      exact_mod_cast hroot
    rw [hz]
    omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal (by exact_mod_cast hz2)
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L 0 := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      omega
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp := (suzuki_lemma14_2_infinite_tail L 0 hL).2
  simpa [suzukiExponentialTail] using htail.trans hexp

set_option maxHeartbeats 1200000 in

theorem odd_lowStrip_half_le_errorEnvelope
    {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : 1 < D) (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (1 / 2 : ℝ) ≤ errorEnvelope H N D d s := by
  have hs0 : 0 < s := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
    linarith
  have hpow : 1 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.one_le_rpow hbase hs0.le
  have hinit : weightedHat H .plus s = 1 := by
    have hi := hH.initial_plus s hs0 (by linarith)
    norm_num at hi ⊢
    exact hi
  have hweighted : s * H.Tplus s = 1 / s := by
    have hh : s ^ 2 * H.Tplus s = 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hinit
    field_simp [ne_of_gt hs0]
    nlinarith
  have hTs : 0 ≤ s * H.Tplus s :=
    mul_nonneg hs0.le (hH.positive .plus s hs0).le
  rw [errorEnvelope_odd hN]
  calc
    (1 / 2 : ℝ) ≤ 1 / s := by
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs0).2
      linarith
    _ = s * H.Tplus s := hweighted.symm
    _ ≤ (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow hTs

set_option maxHeartbeats 1200000 in

theorem one_le_lowStrip_localFactor_mul_claimV
    (S : BoundingSieve) {D : ℕ} {K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hD : 2 ≤ D) :
    1 ≤ ((Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)) *
      claim14_5VProduct S (D : ℝ) := by
  exact MathlibNt.SieveTheory.one_le_claim145_local_factor_mul_vProduct S hlocal hD

set_option maxHeartbeats 1200000 in

theorem claim145_odd_lowStrip_pointwise_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s A : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 2 ≤ D) (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hscalar :
      let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
      2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
          (Real.log (D : ℝ)) ^ Δ ≤ A * Real.exp (Real.sqrt K)) :
    ActualClaim145BoundAt S H N D d Δ K s A := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let L := Real.log (D : ℝ)
  let R := (L / Real.log 2) * (1 + K / Real.log 2)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos hD1
  have hs0 : 0 < s := by linarith
  have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    exact Real.rpow_le_self_of_one_le hD1.le ((div_le_one hs0).2 hs1.le)
  have hzD : z ≤ D := by
    dsimp [z]
    exact Nat.ceil_le.mpr hrootD
  have hz2 : 2 ≤ z := by
    have hroot1 : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
      Real.one_lt_rpow hD1 (one_div_pos.mpr hs0)
    have hz1 : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      rw [Nat.lt_ceil]
      exact_mod_cast hroot1
    dsimp [z]
    omega
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogzD : Real.log (z : ℝ) ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
      (by exact_mod_cast hzD)
  have hKfactor : 0 < 1 + K / Real.log 2 := by
    positivity
  have hexpL : Real.exp (suzukiSourceL (z : ℝ) K) ≤ R := by
    have hzratio : 0 < Real.log (z : ℝ) / Real.log 2 := by positivity
    have heq : Real.exp (suzukiSourceL (z : ℝ) K) =
        (Real.log (z : ℝ) / Real.log 2) * (1 + K / Real.log 2) := by
      unfold suzukiSourceL
      rw [Real.exp_add, Real.exp_log hzratio, Real.exp_log hKfactor]
    rw [heq]
    dsimp [R, L]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlogzD (Real.log_pos (by norm_num)).le)
      hKfactor.le
  have hT := suzukiActualT_odd_lowStrip_le_exp_sourceL (N := N) S hlocal
    (show 1 < D by omega) hs1 rfl
  have hE := odd_lowStrip_half_le_errorEnvelope (d := d) hH hN hD1 hs1 hs2
  have hRV := one_le_lowStrip_localFactor_mul_claimV S hlocal hD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hpS) (Nat.mem_primeFactors.mp hpS).2.1).le
  have hsigma : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hpow : 0 < L ^ Δ := Real.rpow_pos_of_pos hL _
  have hsc : 2 * R ^ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ ≤
      A * Real.exp (Real.sqrt K) := by simpa [R, L, mul_assoc] using hscalar
  have htarget : R ≤ A * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s := by
    unfold claim14_5Scale
    rw [Real.rpow_neg (by exact hL.le)]
    have hden : 0 < L * sourceSigma (D : ℝ) d := mul_pos hL hsigma
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hRsqV : R ≤ R ^ 2 * claim14_5VProduct S (D : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hRV hR0
      nlinarith
    have hcoef0 : 0 ≤ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ := by positivity
    have hleft := mul_le_mul_of_nonneg_right hRsqV hcoef0
    have hmul := mul_le_mul_of_nonneg_left hsc hV0
    have hcore :
        2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ ≤
          claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := by
      calc
        2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ =
            R * (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := by ring
        _ ≤ (R ^ 2 * claim14_5VProduct S (D : ℝ)) *
            (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := hleft
        _ = claim14_5VProduct S (D : ℝ) *
            (2 * R ^ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := by ring
        _ ≤ claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := hmul
    have hEscale := mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) by positivity)
    rw [show A * (claim14_5VProduct S (D : ℝ) *
        (Real.exp (Real.sqrt K) / (L * sourceSigma (D : ℝ) d)) *
        errorEnvelope H N (D : ℝ) d s * (L ^ Δ)⁻¹) =
      (2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d s) /
          (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) by
            field_simp [hden.ne', hpow.ne']]
    apply (le_div_iff₀ (show 0 < 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ by
      positivity)).2
    calc
      R * (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) =
          2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ := by ring
      _ ≤ claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := hcore
      _ ≤ 2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d s := by nlinarith
  unfold ActualClaim145BoundAt
  exact hT.trans (hexpL.trans htarget)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIExactRatioDirectAssembly

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

theorem caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y z : ℕ} {σ C C1 K ΘK Δ d B0 s : ℝ}
    (hH : Section13HatContract H 2)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
    (hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (h3σ : 3 ≤ σ)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hy2 : 2 ≤ (y : ℝ))
    (hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3)
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ 3)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)))
    (hs1 : 1 < s) (hs3 : s ≤ 3)
    (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hsmall : (3 : ℝ) ^ d ≤ Real.log (D : ℝ))
    (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hClaim14_6_iii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3)
    (hLambdaCubic : lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3 ≤
      perturbation (D : ℝ) d 0 3 *
        lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s)
    (hP : 3 ≤ C * Real.exp (Real.sqrt K))
    (_hPE : 1 ≤ (C * Real.exp (Real.sqrt K)) *
      errorEnvelope H N (D : ℝ) d s) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      B0 + suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 N s +
          (C * Real.exp (Real.sqrt K)) *
            errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIConcreteRoundedRelativeBracketSourceLarge
              N (D : ℝ) d Δ σ K) := by

  let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let zr : ℝ := (D : ℝ) ^ (1 / s)
  have hs : 0 < s := zero_lt_one.trans hs1
  have hK0 : 0 ≤ K := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hF0 : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
  have hNm : (N - 1) % 2 = 0 := by
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
  have hF1 : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hSharp :=
    caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
      (σ := σ) (C := C) (C1 := C1) (K := K) (ΘK := ΘK)
      (Δ := Δ) (d := d) (B0 := B0) (s := s)
      hH hN hN2 hycube hyceil hyDhalf h3σ hD hDlarge hwy hy2 hyr2 hw2
      hEndpoint hnu hC hlog hSourceDomain hErrorTransport hIH
      hErrorThreshold hK hlocal hClaim14_6_ii hΔ0.le hCeilFull hT
      hClaim14_13 hs hs3 hyrzr hyz hyLower hyUpper hzceil hzr2
  have hPacket :=
    caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
      (S := S) (H := H) (N := N) (D := D) (z := z)
      (yr := yr) (zr := zr) (d := d) (Δ := Δ) (σ := σ)
      (C := C) (K := K) (B0 := B0) (s := s)
      hH hN hD hΔ0 hΔ1 h3σ hs1 hK0 hC hsmall hE hP rfl rfl
      (by simpa [zr] using hzceil)
  have hIntegral := caseIIRoundedIntegralPart_source_relative
    (H := H) (N := N) (D := (D : ℝ)) (yr := yr)
    (d := d) (Δ := Δ) (σ := σ) (C := C) (K := K) (s := s)
    rfl ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD) hs hC hK0
    hcut hClaim14_6_iii hLambdaCubic
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let E : ℝ := errorEnvelope H N (D : ℝ) d s
  let L : ℝ := (Real.log (D : ℝ)) ^ (-Δ)
  let R : ℝ := (1 + 3 * K / Real.log (D : ℝ)) *
    (1 - 1 / σ) ^ (1 - Δ) * perturbation (D : ℝ) d 0 3
  let C_end := caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K
  have hEndpointScaled :
      caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
          suzukiVProduct S (z : ℝ) *
            (K * 3 ^ 2 / (s * Real.log (D : ℝ))) ≤
        B0 + suzukiVProduct S (z : ℝ) *
          (P * E * L * R + P * E * L * C_end) := by
    calc
      _ ≤ B0 + suzukiVProduct S (z : ℝ) *
          (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
            P * E * L * C_end) := by
              simpa [P, E, L, C_end, yr, zr] using hPacket
      _ ≤ B0 + suzukiVProduct S (z : ℝ) *
          (P * E * L * R + P * E * L * C_end) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (suzukiVProduct_pos S (z : ℝ)).le
        exact add_le_add (by simpa [P, E, L, R] using hIntegral) le_rfl
  calc
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
        suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
          (caseIIRoundedTransportErr S H N (D : ℝ) yr zr
            d Δ σ C K B0 s + suzukiVProduct S (z : ℝ) *
              (K * 3 ^ 2 / (s * Real.log (D : ℝ)))) := by
        convert hSharp using 1; ring
    _ ≤ suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
          (B0 + suzukiVProduct S (z : ℝ) *
            (P * E * L * R + P * E * L * C_end)) := by
        linarith [hEndpointScaled]
    _ = B0 + suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 N s +
          (C * Real.exp (Real.sqrt K)) *
            errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ σ K) := by
      dsimp [P, E, L, R, C_end, caseIIConcreteRoundedRelativeBracketSourceLarge]
      ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145Complete

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem exists_claim145_source_complete_uniform_in_S
    (H : Section13HatLayers)
    {Δ₀ Δ d Θ : ℝ}
    (hparam : Claim145SourceParameterPacket Δ₀ Δ d Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 : ℝ, 0 < C145 ∧
          ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            2 ≤ D → 2 ≤ s →
            (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
              sourceSigma (D : ℝ) d ≤ s) →
            ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨C1min, CB, hC1min, hCB, hB⟩ :=
    claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hparam.one_le_theta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro C1 hC1
  have hC1pos : 0 < C1 := hC1min.trans_le hC1
  have hd2 : 2 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have hseven : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hden]
      nlinarith
    linarith
  exact claim145_source_actual_of_uniform_caseB_uniform_in_S H hH hd2 hC1pos
    hparam.theta_pos hparam.equation14_3 hΔ0 hΔ1 hparam.highS_gap hC1 hB

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BoxMassUniform

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

theorem box_eventually_log_power_budget (m : ℕ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, c * Real.log (N : ℝ) ^ m ≤ (N : ℝ) ^ α := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hα).bound (one_div_pos.mpr hc)
  have hr : ∀ᶠ x : ℝ in atTop, c * Real.log x ^ m ≤ x ^ α := by
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    simp only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog m),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) α)] at hx
    have hm := mul_le_mul_of_nonneg_left hx hc.le
    simpa only [← mul_assoc, mul_one_div_cancel (ne_of_gt hc), one_mul] using hm
  exact tendsto_natCast_atTop_atTop.eventually hr

theorem wu_primeWindow_reciprocal_mass_lower {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Δ V : ℝ,
      1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
      Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
      (N : ℝ) ^ α ≤ V → V ≤ N →
      1 / (12 * Real.log (N : ℝ) ^ 5) ≤
        ∑ p ∈ primeWindow N (V / Δ) V, (1 : ℝ) / p := by
  obtain ⟨C, hC, X₀, hfinite⟩ :=
    box_reciprocal_mass_trueLi_lower 8 (by norm_num)
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrowth : ∀ᶠ N : ℕ in atTop,
      96 * C ≤ α ^ 8 * Real.log (N : ℝ) ^ 3 :=
    (Tendsto.const_mul_atTop (pow_pos hα 8)
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hlogt)).eventually
        (eventually_ge_atTop (96 * C))
  have hαlog : ∀ᶠ N : ℕ in atTop, 1 ≤ α * Real.log (N : ℝ) :=
    (Tendsto.const_mul_atTop hα hlogt).eventually (eventually_ge_atTop 1)
  have hX : ∀ᶠ N : ℕ in atTop, (X₀ : ℝ) ≤ (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (X₀ : ℝ))
  have htwo : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (α / 2) :=
    ((tendsto_rpow_atTop (show 0 < α / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hbudget := box_eventually_log_power_budget 5
    (show 0 < 24 * (1 / (α / 2) + 2) by positivity) hα
  apply eventually_atTop.mp
  filter_upwards [hgrowth, hαlog, hX, htwo, hbudget,
    convolutionWuWindows_eventually_lower_cutoff hα,
    hlogt.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2 : ℕ)] with N hg hαL hNX hNtwo hbud hcut hL hN
  intro Δ V hΔlo hΔhi hVlo hVN
  let L := Real.log (N : ℝ)
  let X := (⌈V⌉₊ : ℝ)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hYlow := hcut Δ hΔlo hΔhi V hVlo
  have hY2 : 2 ≤ V / Δ := hNtwo.trans hYlow
  have hΔ1 : 1 ≤ Δ := by
    have := Real.rpow_nonneg (le_of_lt hL0) (-4)
    dsimp [L] at this
    linarith
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Real.log (N : ℝ) ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hΔ3 : Δ ≤ 3 := by linarith
  have hV0 : 0 < V := (Real.rpow_pos_of_pos hN0 α).trans_le hVlo
  have hYV : V / Δ ≤ V := (div_le_iff₀ hΔ0).mpr (by nlinarith)
  have hV2 : 2 ≤ V := hY2.trans hYV
  have hVX : V ≤ X := Nat.le_ceil V
  have hX2V : X ≤ 2 * V := by
    have := Nat.ceil_lt_add_one hV0.le
    dsimp [X]
    linarith
  have hX0 : 0 < X := hV0.trans_le hVX
  have hloglow : α * L ≤ Real.log X := by
    rw [← Real.log_rpow hN0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hN0 α) (hVlo.trans hVX)
  have hlogone : 1 ≤ Real.log X := hαL.trans hloglow
  have hlog0 : 0 < Real.log X := by linarith
  have hlogup : Real.log X ≤ 2 * L := by
    have hXNN : X ≤ (N : ℝ) ^ 2 := by
      have hc := Nat.ceil_lt_add_one hV0.le
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [X]
      nlinarith
    calc
      _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hX0 hXNN
      _ = 2 * L := by simp [Real.log_pow, L]
  have hcX : X₀ ≤ ⌈V⌉₊ := by
    have ht : (X₀ : ℝ) ≤ (⌈V⌉₊ : ℝ) := hNX.trans (hVlo.trans hVX)
    exact_mod_cast ht
  have hf := hfinite N (by omega) (α / 2) (by positivity) (V / Δ) V
    hY2 hYV hYlow hcX
  change (V - V / Δ - 1) / Real.log X ≤
    V * (∑ p ∈ primeWindow N (V / Δ) V, (1 : ℝ) / p) +
      1 / (α / 2) + 1 + 2 * (C * X / Real.log X ^ (8 : ℝ)) at hf
  rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast] at hf
  have hwidth : V / (3 * L ^ 4) ≤ V - V / Δ := by
    have hΔL : 1 / L ^ 4 ≤ Δ - 1 := by
      have he : Real.log (N : ℝ) ^ (-4 : ℝ) = 1 / L ^ 4 := by
        rw [Real.rpow_neg hL0.le, show (4 : ℝ) = (4 : ℕ) by norm_num,
          Real.rpow_natCast]
        simp only [one_div]
      rw [he] at hΔlo
      linarith
    calc
      _ ≤ V / (Δ * L ^ 4) := by gcongr
      _ = V * (1 / L ^ 4) / Δ := by ring
      _ ≤ V * (Δ - 1) / Δ := by gcongr
      _ = V - V / Δ := by field_simp
  have hmain : V / (6 * L ^ 5) ≤ (V - V / Δ) / Real.log X := by
    calc
      _ = (V / (3 * L ^ 4)) / (2 * L) := by ring
      _ ≤ (V - V / Δ) / Real.log X := by gcongr
  have hE : 2 * (C * X / Real.log X ^ 8) ≤ V / (24 * L ^ 5) := by
    calc
      _ = (2 * C) * X / Real.log X ^ 8 := by ring
      _ ≤ (2 * C) * (2 * V) / (α * L) ^ 8 := by gcongr
      _ = 4 * C * V / (α ^ 8 * L ^ 8) := by ring
      _ ≤ V / (24 * L ^ 5) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have ht := mul_le_mul_of_nonneg_right hg (show 0 ≤ V * L ^ 5 by positivity)
        dsimp [L] at *
        nlinarith
  have hD : 1 / (α / 2) + 2 ≤ V / (24 * L ^ 5) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (by nlinarith [hbud] : (1 / (α / 2) + 2) * (24 * L ^ 5) ≤ (N : ℝ) ^ α)
      |>.trans hVlo
  have hround : 1 / Real.log X ≤ 1 := (div_le_one hlog0).mpr hlogone
  have hsplit : (V - V / Δ) / Real.log X =
      (V - V / Δ - 1) / Real.log X + 1 / Real.log X := by ring
  have hresult : V / (12 * L ^ 5) ≤
      V * (∑ p ∈ primeWindow N (V / Δ) V, (1 : ℝ) / p) := by
    have heq : V / (6 * L ^ 5) - 2 * (V / (24 * L ^ 5)) =
        V / (12 * L ^ 5) := by ring
    linarith
  apply (mul_le_mul_iff_right₀ hV0).mp
  simpa only [mul_one_div, mul_comm, one_div_mul_eq_div] using hresult

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BoxMassConvolution

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

noncomputable def boxConvolutionSupport {i : ℕ} (W : Fin i → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset W).image (fun t => ∏ j, t j)

noncomputable def boxConvolutionReciprocalMass {i : ℕ} (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) / d

theorem mem_boxConvolutionSupport {i d : ℕ} {W : Fin i → Finset ℕ} :
    d ∈ boxConvolutionSupport W ↔ 0 < convolutionCoeff W d := by
  simp only [boxConvolutionSupport, mem_image, convolutionCoeff_pos_iff,
    Fintype.mem_piFinset]

theorem boxConvolution_sum_fibres {i : ℕ} (W : Fin i → Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * f d) =
      ∑ t ∈ Fintype.piFinset W, f (∏ j, t j) := by
  have h := sum_fiberwise_of_maps_to' (s := Fintype.piFinset W)
    (fun t ht => mem_image_of_mem (fun u : Fin i → ℕ => ∏ j, u j) ht) f
  simpa only [sum_const, nsmul_eq_mul, convolutionCoeff, boxConvolutionSupport] using h

theorem boxConvolutionReciprocalMass_eq_product {i : ℕ} (W : Fin i → Finset ℕ) :
    boxConvolutionReciprocalMass W =
      ∏ j, ∑ p ∈ W j, (1 : ℝ) / p := by
  unfold boxConvolutionReciprocalMass
  simp_rw [div_eq_mul_inv]
  rw [boxConvolution_sum_fibres, prod_univ_sum]
  apply sum_congr rfl
  intro t _
  simp only [Nat.cast_prod, prod_inv_distrib, one_mul]

theorem boxConvolutionSupport_pos {i : ℕ} {W : Fin i → Finset ℕ}
    (hW : ∀ j p, p ∈ W j → 0 < p) {d : ℕ} (hd : d ∈ boxConvolutionSupport W) :
    0 < d := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  exact prod_pos fun j _ => hW j (t j) (Fintype.mem_piFinset.mp ht j)

theorem boxConvolutionSupport_le_product {i : ℕ} {W : Fin i → Finset ℕ}
    {V : Fin i → ℝ} (hW : ∀ j p, p ∈ W j → (p : ℝ) ≤ V j)
    {d : ℕ} (hd : d ∈ boxConvolutionSupport W) :
    (d : ℝ) ≤ ∏ j, V j := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  rw [Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (t j))
    (fun j _ => hW j (t j) (Fintype.mem_piFinset.mp ht j))

theorem box_primeWindow_mass_upper {N : ℕ} {Δ V : ℝ}
    (hV : 1 ≤ V) (hΔ : 0 < Δ) (hΔ3 : Δ ≤ 3) :
    (∑ p ∈ primeWindow N (V / Δ) V, (1 : ℝ) / p) ≤ 6 := by
  have hY : 0 < V / Δ := div_pos (by linarith) hΔ
  have hcard : ((primeWindow N (V / Δ) V).card : ℝ) ≤ (⌈V⌉₊ : ℝ) := by
    exact_mod_cast (card_le_card (filter_subset
      (fun p : ℕ => p.Prime ∧ p.Coprime N ∧ V / Δ ≤ (p : ℝ)) (range ⌈V⌉₊))).trans
        (by simp : (range ⌈V⌉₊).card ≤ ⌈V⌉₊)
  have hceil : (⌈V⌉₊ : ℝ) ≤ 2 * V := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ V)
    linarith
  calc
    _ ≤ ∑ _p ∈ primeWindow N (V / Δ) V, (1 : ℝ) / (V / Δ) := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hY (mem_primeWindow.mp hp).2.2.1
    _ = ((primeWindow N (V / Δ) V).card : ℝ) / (V / Δ) := by simp [div_eq_mul_inv]
    _ ≤ (2 * V) / (V / Δ) := div_le_div_of_nonneg_right (hcard.trans hceil) hY.le
    _ = 2 * Δ := by field_simp
    _ ≤ 6 := by linarith

theorem wu_boxConvolution_mass_bounds (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
      1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
      Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
      ∀ V : Fin i → ℝ, (∀ j, (N : ℝ) ^ α ≤ V j) → (∀ j, V j ≤ N) →
        (1 / 12 : ℝ) ^ k / Real.log (N : ℝ) ^ (5 * k) ≤
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ∧
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ≤ 6 ^ k := by
  obtain ⟨N₁, hmass⟩ := wu_primeWindow_reciprocal_mass_lower hα
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  obtain ⟨N₂, hlog⟩ := eventually_atTop.mp hlog
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro N hN i hik Δ hΔlo hΔhi V hVlo hVhi
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hL := hlog N hN₂
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hbase : 1 / (12 * Real.log (N : ℝ) ^ 5) ≤ (1 : ℝ) := by
    apply (div_le_one (by positivity)).mpr
    have := one_le_pow₀ hL (n := 5)
    linarith
  have hΔ0 : 0 < Δ := by
    have := Real.rpow_nonneg hL0.le (-4)
    linarith
  have hΔ3 : Δ ≤ 3 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hL (show (-4 : ℝ) ≤ 0 by norm_num)
    linarith
  rw [boxConvolutionReciprocalMass_eq_product]
  constructor
  · calc
      _ = (1 / (12 * Real.log (N : ℝ) ^ 5)) ^ k := by
        simp only [div_pow, mul_pow, ← pow_mul]
        ring
      _ ≤ (1 / (12 * Real.log (N : ℝ) ^ 5)) ^ i :=
        pow_le_pow_of_le_one (by positivity) hbase hik
      _ = ∏ _j : Fin i, (1 / (12 * Real.log (N : ℝ) ^ 5)) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun j _ => hmass N hN₁ Δ (V j) hΔlo hΔhi (hVlo j) (hVhi j))
  · calc
      _ ≤ ∏ _j : Fin i, (6 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun j _ => sum_nonneg (fun p _ => by positivity))
        intro j _
        apply box_primeWindow_mass_upper _ hΔ0 hΔ3
        exact (Real.one_le_rpow (by exact_mod_cast hN1) hα.le).trans (hVlo j)
      _ = 6 ^ i := by simp
      _ ≤ 6 ^ k := pow_le_pow_right₀ (by norm_num) hik

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BoxMassTheta

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.SingularSeries

noncomputable def boxTheta {i : ℕ} (N : ℕ) (Q : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport W,
      (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * Real.log (Q / d))

theorem boxTheta_zero_depth (N : ℕ) (Q : ℝ) (W : Fin 0 → Finset ℕ) :
    boxTheta N Q W = 4 * logarithmicIntegral N * wuSingularSeries N / Real.log Q := by
  have hsupport : boxConvolutionSupport W = {1} := by
    ext d
    rw [mem_boxConvolutionSupport, convolutionCoeff_zero_depth, Finset.mem_singleton]
    by_cases hd : d = 1 <;> simp [hd]
  simp [boxTheta, hsupport, convolutionCoeff_zero_depth, Nat.totient_one] <;> ring

theorem box_trueLi_lower {N : ℕ} (hN : 4 ≤ N) :
    (N : ℝ) / (2 * Real.log N) ≤ logarithmicIntegral N := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hli := box_trueLi_sub_lower (show (2 : ℝ) ≤ N / 2 by linarith)
    (show (N : ℝ) / 2 ≤ N by linarith)
  have hpos : 0 ≤ logarithmicIntegral ((N : ℝ) / 2) :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by linarith)
  have heq : ((N : ℝ) - N / 2) / Real.log N = N / (2 * Real.log N) := by ring
  linarith

theorem boxTheta_lower_of_support {i N : ℕ} {Q : ℝ}
    (W : Fin i → Finset ℕ) (hN : 4 ≤ N)
    (hpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 < Q / d ∧ Q / d ≤ N) :
    2 * liuUniversalProduct * (N : ℝ) / Real.log N ^ 2 *
      boxConvolutionReciprocalMass W ≤ boxTheta N Q W := by
  have hU := liuUniversalProduct_pos
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
  have hli := box_trueLi_lower hN
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * Real.log N)).trans hli
  have hsum :
      liuUniversalProduct / Real.log N * boxConvolutionReciprocalMass W ≤
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
            ((Nat.totient d : ℝ) * Real.log (Q / d)) := by
    unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 := hpos d hd
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    have ht0 : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
    have ht : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hu0 : 0 < Real.log (Q / d) := Real.log_pos (hQ d hd).1
    have hu : Real.log (Q / d) ≤ Real.log N :=
      Real.log_le_log (by linarith [(hQ d hd).1]) (hQ d hd).2
    have hC : liuUniversalProduct ≤ wuSingularSeries (d * N) := by
      rw [wuSingularSeries_eq_liu _ (Nat.mul_pos hd0 (by omega))]
      exact liuUniversalProduct_le_liuSingularSeries _
    have hC0 : 0 < wuSingularSeries (d * N) := hU.trans_le hC
    calc
      _ = (convolutionCoeff W d : ℝ) * liuUniversalProduct /
          ((d : ℝ) * Real.log N) := by ring
      _ ≤ _ := by
        gcongr
  calc
    _ = 4 * ((N : ℝ) / (2 * Real.log N)) *
        (liuUniversalProduct / Real.log N * boxConvolutionReciprocalMass W) := by ring
    _ ≤ 4 * logarithmicIntegral N *
        (liuUniversalProduct / Real.log N * boxConvolutionReciprocalMass W) := by
      gcongr
    _ ≤ boxTheta N Q W := by
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hli0)

def boxSquaredPrefixes {i : ℕ} (Q : ℝ) (V : Fin i → ℝ) : Prop :=
  ∀ j, (∏ l ∈ univ.filter (fun l : Fin i => l < j), V l) * (V j) ^ 2 ≤ Q

theorem boxSquaredPrefixes_upper {i : ℕ} {Q T : ℝ} {V : Fin i → ℝ}
    (hV : ∀ j, 1 ≤ V j) (hprefix : boxSquaredPrefixes Q V) (hQT : Q ≤ T) :
    ∀ j, V j ≤ T := by
  intro j
  have hp : 1 ≤ ∏ l ∈ univ.filter (fun l : Fin i => l < j), V l :=
    Finset.one_le_prod₀ (fun l _ => hV l)
  have hsq : (V j) ^ 2 ≤ Q := by
    have := hprefix j
    nlinarith [sq_nonneg (V j)]
  exact (by nlinarith [hV j] : V j ≤ (V j) ^ 2).trans (hsq.trans hQT)

theorem boxSquaredPrefixes_product_mul_lower {i : ℕ} (hi : 0 < i)
    {Q w : ℝ} {V : Fin i → ℝ} (hw : 0 ≤ w)
    (hV : ∀ j, w ≤ V j) (hprefix : boxSquaredPrefixes Q V) :
    (∏ j, V j) * w ≤ Q := by
  let r : Fin i := ⟨i - 1, by omega⟩
  have hr : univ.filter (fun l : Fin i => l < r) = univ.erase r := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    have hl := l.isLt
    change l.val < i - 1 ↔ l ≠ r
    constructor
    · intro h he
      subst l
      simp [r] at h
    · intro h
      have hn : l.val ≠ i - 1 := by
        intro he
        exact h (Fin.ext he)
      omega
  have hpr := hprefix r
  rw [hr] at hpr
  have heq : (∏ j, V j) * V r =
      (∏ l ∈ univ.erase r, V l) * (V r) ^ 2 := by
    rw [← prod_erase_mul _ _ (mem_univ r)]
    ring
  calc
    _ ≤ (∏ j, V j) * V r :=
      mul_le_mul_of_nonneg_left (hV r) (prod_nonneg (fun j _ => hw.trans (hV j)))
    _ ≤ Q := by rwa [heq]

theorem boxSquaredPrefixes_support {i N : ℕ} {Q w Δ : ℝ} {V : Fin i → ℝ}
    (hw : 1 < w) (hQ : 1 < Q) (hQN : Q ≤ N)
    (hV : ∀ j, w ≤ V j) (hprefix : boxSquaredPrefixes Q V)
    {d : ℕ} (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ 1 < Q / d ∧ Q / d ≤ N := by
  have hd0 : 0 < d :=
    boxConvolutionSupport_pos (fun j p hp => (mem_convolutionWuWindows.mp hp).1.pos) hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hdprod := boxConvolutionSupport_le_product
    (fun j p hp => (mem_convolutionWuWindows.mp hp).2.2.2.le) hd
  refine ⟨hd0, ?_, ?_⟩
  · by_cases hi : i = 0
    · subst i
      have hdle : (d : ℝ) ≤ 1 := by simpa only [Fin.prod_univ_zero] using hdprod
      have hdeq : (d : ℝ) = 1 := le_antisymm hdle hd1
      simpa only [hdeq, div_one] using hQ
    · have hp := boxSquaredPrefixes_product_mul_lower (Nat.pos_of_ne_zero hi)
        (by linarith : 0 ≤ w) hV hprefix
      have hpay : (d : ℝ) * w ≤ Q :=
        (mul_le_mul_of_nonneg_right hdprod (by linarith)).trans hp
      exact hw.trans_le ((le_div_iff₀ hd0').mpr (by nlinarith [hpay]))
  · apply (div_le_iff₀ hd0').mpr
    exact hQN.trans (by nlinarith [show (0 : ℝ) ≤ N by positivity])

theorem wu_boxTheta_lower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          c * (N : ℝ) / Real.log N ^ (5 * k + 2) ≤
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let α := δ ^ (k + 1)
  have hα : 0 < α := pow_pos hδ _
  have hU := liuUniversalProduct_pos
  obtain ⟨N₁, hmass⟩ := wu_boxConvolution_mass_bounds k hα
  refine ⟨2 * liuUniversalProduct * (1 / 12 : ℝ) ^ k,
    by positivity, max 4 N₁, ?_⟩
  intro N hN i hik Δ hΔlo hΔhi V hV hprefix
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hw : 1 < (N : ℝ) ^ α := Real.one_lt_rpow hN1 hα
  have hQ : 1 < (N : ℝ) ^ (1 / 2 - δ) :=
    Real.one_lt_rpow hN1 (by linarith)
  have hQN : (N : ℝ) ^ (1 / 2 - δ) ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = _ := Real.rpow_one _
  have hupper := boxSquaredPrefixes_upper (fun j => hw.le.trans (hV j)) hprefix hQN
  have hmasslo := (hmass N ((le_max_right _ _).trans hN)
    i hik Δ hΔlo hΔhi V hV hupper).1
  have hs := fun d hd => boxSquaredPrefixes_support hw hQ hQN hV hprefix
    (Δ := Δ) (d := d) hd
  have htheta := boxTheta_lower_of_support (convolutionWuWindows N Δ V) hN4
    (fun d hd => (hs d hd).1) (fun d hd => (hs d hd).2)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  calc
    _ = (2 * liuUniversalProduct * (N : ℝ) / Real.log N ^ 2) *
        ((1 / 12 : ℝ) ^ k / Real.log N ^ (5 * k)) := by
      rw [pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmasslo (by positivity)).trans htheta

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RelativeSieveRemainder

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

theorem wu_signed_rosser_remainder_relative (k L : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ upper : Fin L → Bool, ∀ D : Fin L → ℕ → ℕ, ∀ z : Fin L → ℕ → ℝ,
          (∀ l, ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
            D l d ≤ convolutionModulusCutoff N δ / d + 1) →
          |∑ l, convolutionRosserRemainder N (convolutionWuWindows N Δ V)
            (upper l) (D l) (z l)| ≤
              ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
                (convolutionWuWindows N Δ V) := by
  obtain ⟨C, hC, N1, hBV⟩ := wu_signed_rosser_bombieri_vinogradov k L hδ
    (show (0 : ℝ) < (5 * k + 3 : ℕ) by positivity)
  obtain ⟨c, hc, N2, hTheta⟩ := wu_boxTheta_lower k hδ hδhi
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2,
    eventually_ge_atTop (2 : ℕ),
    hlogTop.eventually (eventually_ge_atTop ((L : ℝ) * C / (ε * c)))]
      with N hN1 hN2 hN hlogBudget
  intro i hik Δ hlo hhi V hV hprefix upper D z hD
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hB := hBV N hN1 i hik Δ hlo hhi V hV upper D z hD
  rw [Real.rpow_natCast] at hB
  have hT := hTheta N hN2 i hik Δ hlo hhi V hV hprefix
  have hbudget : (L : ℝ) * C / Real.log N ≤ ε * c := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hc)).mp hlogBudget
    nlinarith
  calc
    _ ≤ (L : ℝ) * (C * N / Real.log N ^ (5 * k + 3)) := hB
    _ = ((L : ℝ) * C / Real.log N) *
        ((N : ℝ) / Real.log N ^ (5 * k + 2)) := by
      rw [show 5 * k + 3 = (5 * k + 2) + 1 by omega, pow_succ]
      ring
    _ ≤ (ε * c) * ((N : ℝ) / Real.log N ^ (5 * k + 2)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = ε * (c * (N : ℝ) / Real.log N ^ (5 * k + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hε.le

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BoxMassUpper

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

theorem box_trueLi_sub_upper {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral b -
      AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral a ≤
        (b - a) / Real.log a := by
  have hia := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable ha
  have hib := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable
    (ha.trans hab)
  have hi := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable_of_two_le
    ha hab
  have heq :
      AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral b -
        AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral a =
          ∫ t in a..b, 1 / Real.log t := by
    simp only [AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral,
      MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral, zero_add]
    exact intervalIntegral.integral_interval_sub_left hib hia
  rw [heq]
  calc
    _ ≤ ∫ _t in a..b, 1 / Real.log a := by
      apply intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) ht.1)
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul, div_eq_mul_inv, one_mul]

theorem box_window_card_le_prefix_difference (N : ℕ) {Y V : ℝ} (hYV : Y ≤ V) :
    ((primeWindow N Y V).card : ℝ) ≤
      (boxPrimePrefix ⌈V⌉₊).card - (boxPrimePrefix ⌈Y⌉₊).card + 1 := by
  have hu : primeWindow N Y V ∪ boxPrimePrefix ⌈Y⌉₊ ⊆ boxPrimePrefix ⌈V⌉₊ := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp, _, _, hpV⟩ := mem_primeWindow.mp hp
      exact mem_boxPrimePrefix.mpr ⟨hp, (Nat.lt_ceil.mpr hpV).le⟩
    · obtain ⟨hp, hpY⟩ := mem_boxPrimePrefix.mp hp
      exact mem_boxPrimePrefix.mpr ⟨hp, hpY.trans (Nat.ceil_mono hYV)⟩
  have hi : primeWindow N Y V ∩ boxPrimePrefix ⌈Y⌉₊ ⊆ {⌈Y⌉₊} := by
    intro p hp
    obtain ⟨hp, hpY⟩ := mem_inter.mp hp
    have hlo : ⌈Y⌉₊ ≤ p := Nat.ceil_le.mpr (mem_primeWindow.mp hp).2.2.1
    exact mem_singleton.mpr (le_antisymm (mem_boxPrimePrefix.mp hpY).2 hlo)
  have hc := card_union_add_card_inter (primeWindow N Y V) (boxPrimePrefix ⌈Y⌉₊)
  have huc := card_le_card hu
  have hic : (primeWindow N Y V ∩ boxPrimePrefix ⌈Y⌉₊).card ≤ 1 := by
    simpa only [card_singleton] using card_le_card hi
  have hn : (primeWindow N Y V).card + (boxPrimePrefix ⌈Y⌉₊).card ≤
      (boxPrimePrefix ⌈V⌉₊).card + 1 := by omega
  have hr : ((primeWindow N Y V).card : ℝ) + (boxPrimePrefix ⌈Y⌉₊).card ≤
      (boxPrimePrefix ⌈V⌉₊).card + 1 := by exact_mod_cast hn
  linarith

theorem box_mul_reciprocal_mass_le_card (N : ℕ) (Y V : ℝ) :
    Y * (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) ≤
      ((primeWindow N Y V).card : ℝ) := by
  calc
    _ = ∑ p ∈ primeWindow N Y V, Y / (p : ℝ) := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ ∑ _p ∈ primeWindow N Y V, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact (div_le_one (by exact_mod_cast (mem_primeWindow.mp hp).1.pos)).mpr
        (mem_primeWindow.mp hp).2.2.1
    _ = _ := by simp

theorem box_reciprocal_mass_trueLi_upper (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ N : ℕ, ∀ Y V : ℝ,
      2 ≤ Y → Y ≤ V → X₀ ≤ ⌈V⌉₊ →
      Y * (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) ≤
        (V - Y + 1) / Real.log (⌈Y⌉₊ : ℝ) +
          2 * (C * (⌈V⌉₊ : ℝ) / Real.log (⌈V⌉₊ : ℝ) ^ A) + 1 := by
  obtain ⟨C, hC, X₀, hPNT⟩ := boxPrimePrefix_trueLi A hA
  refine ⟨C, hC, X₀, ?_⟩
  intro N Y V hY hYV hX
  have hcY : (2 : ℝ) ≤ ⌈Y⌉₊ := hY.trans (Nat.le_ceil Y)
  have hcYV : (⌈Y⌉₊ : ℝ) ≤ ⌈V⌉₊ := by exact_mod_cast Nat.ceil_mono hYV
  have hcV : (2 : ℝ) ≤ ⌈V⌉₊ := hcY.trans hcYV
  have hP := hPNT ⌈V⌉₊ hX ⌈V⌉₊ (by exact_mod_cast hcV) le_rfl
  have hQ := hPNT ⌈V⌉₊ hX ⌈Y⌉₊ (by exact_mod_cast hcY) (Nat.ceil_mono hYV)
  have hcard := box_window_card_le_prefix_difference N hYV
  have hmass := box_mul_reciprocal_mass_le_card N Y V
  have hli := box_trueLi_sub_upper hcY hcYV
  have hlen : (⌈V⌉₊ : ℝ) - ⌈Y⌉₊ ≤ V - Y + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ V)
    have := Nat.le_ceil Y
    linarith
  have hlen' := div_le_div_of_nonneg_right hlen
    (Real.log_nonneg (show (1 : ℝ) ≤ ⌈Y⌉₊ by linarith))
  have hP' := (abs_le.mp hP).2
  have hQ' := (abs_le.mp hQ).1
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RosserSieveConsumer

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.LinearSieve

theorem ordinarySievePrimeProduct_squarefree (M : ℕ) (z : ℝ) :
    Squarefree (ordinarySievePrimeProduct M z) := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      intro hs
      rw [prod_insert hp, Nat.squarefree_mul_iff]
      have hpprime := hs p (mem_insert_self p s)
      refine ⟨Nat.coprime_prod_right_iff.mpr ?_, hpprime.prime.squarefree,
        ih (fun q hq => hs q (mem_insert_of_mem hq))⟩
      intro q hq
      exact (Nat.coprime_primes hpprime (hs q (mem_insert_of_mem hq))).mpr
        (by intro he; subst q; exact hp hq)
  exact hgen _ (fun _p hp => (mem_primeWindow.mp hp).1)

theorem sifted_iff_product_coprime (M n : ℕ) (z : ℝ) :
    Sifted M n z ↔ (ordinarySievePrimeProduct M z).Coprime n := by
  rw [ordinarySievePrimeProduct, Nat.coprime_prod_left_iff]
  constructor
  · intro hs q hq
    obtain ⟨hp, hc, _, hz⟩ := mem_primeWindow.mp hq
    exact hp.coprime_iff_not_dvd.mpr (hs q hp hc hz)
  · intro hs q hp hc hz
    exact hp.coprime_iff_not_dvd.mp
      (hs q (mem_primeWindow.mpr ⟨hp, hc, Nat.cast_nonneg _, hz⟩))

theorem sourceSieveCount_eq_gcd_indicator (N d M : ℕ) (z : ℝ) :
    (sourceSieveCount N d M z : ℝ) =
      ∑ p ∈ goldbachDivisible N d,
        if Nat.gcd (ordinarySievePrimeProduct M z) (N - p) = 1 then 1 else 0 := by
  rw [sum_boole]
  have hc :
      sourceSieveCarrier N d M z =
        (goldbachDivisible N d).filter
          (fun p => Nat.gcd (ordinarySievePrimeProduct M z) (N - p) = 1) := by
    ext p
    simp only [sourceSieveCarrier, goldbachDivisible, mem_filter,
      sifted_iff_product_coprime, Nat.coprime_iff_gcd_eq_one]
    tauto
  simp only [sourceSieveCount, hc, Int.cast_natCast]

theorem source_weighted_count_eq_gcd_sum (N d P : ℕ) (hP : P ≠ 0)
    (coeff : ℕ → ℝ) :
    (∑ q ∈ P.divisors, coeff q * (sourceSequenceCount N d q : ℝ)) =
      ∑ p ∈ goldbachDivisible N d, ∑ q ∈ (Nat.gcd P (N - p)).divisors, coeff q := by
  unfold sourceSequenceCount
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter]
  have hf :
      P.divisors.filter (fun q => q ∣ N - p) = (Nat.gcd P (N - p)).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_left P (N - p))]
    ext q
    simp only [mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hq, hn⟩
      exact ⟨hq, (Nat.mem_divisors.mp hq).1, hn⟩
    · tauto
  rw [hf]

noncomputable def ordinaryRosserMainSum (upper : Bool) (N d D : ℕ) (z : ℝ) : ℝ :=
  ∑ q ∈ (ordinarySievePrimeProduct (d * N) z).divisors,
    ordinaryRosserWeight upper N d D z q / (Nat.totient q : ℝ)

theorem ordinaryRosser_density_identity (upper : Bool) (N d D : ℕ) (z : ℝ) :
    (∑ q ∈ (ordinarySievePrimeProduct (d * N) z).divisors,
      ordinaryRosserWeight upper N d D z q * (sourceSequenceCount N d q : ℝ)) =
      (logarithmicIntegral N / (Nat.totient d : ℝ)) *
        ordinaryRosserMainSum upper N d D z +
          ordinaryRosserRemainder upper N d D z := by
  unfold ordinaryRosserMainSum ordinaryRosserRemainder
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hc : d.Coprime q :=
    ((ordinarySievePrimeProduct_coprime (d * N) z).of_dvd_left
      (Nat.mem_divisors.mp hq).1 |>.of_dvd_right (dvd_mul_right d N)).symm
  unfold sourceSequenceRemainder
  rw [Nat.totient_mul hc, Nat.cast_mul, ← div_div]
  ring

theorem ordinaryRosser_upper_finite {N d D : ℕ} {z : ℝ}
    (hD : 1 < D) (hz : z ≤ (D : ℝ)) :
    (sourceSieveCount N d (d * N) z : ℝ) ≤
      (logarithmicIntegral N / (Nat.totient d : ℝ)) *
        ordinaryRosserMainSum true N d D z +
          ordinaryRosserRemainder true N d D z := by
  rw [← ordinaryRosser_density_identity, sourceSieveCount_eq_gcd_indicator,
    source_weighted_count_eq_gcd_sum N d _ (ordinarySievePrimeProduct_pos _ _).ne']
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors, p < D := by
    intro p hp
    rw [ordinarySievePrimeProduct, Nat.primeFactors_prod
      (fun _q hq => (mem_primeWindow.mp hq).1)] at hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hz
  have hcert := upperRosserWeight_certificate (ordinarySievePrimeProduct_squarefree _ _)
    (ordinarySievePrimeProduct_pos _ _).ne' hD hprime
  apply sum_le_sum
  intro p _
  exact upperRosserWeight_divisor_sum hcert (Nat.gcd_dvd_left _ _)

theorem ordinaryRosser_lower_finite {N d D : ℕ} {z : ℝ}
    (hz : z ≤ (D : ℝ)) :
    (logarithmicIntegral N / (Nat.totient d : ℝ)) *
        ordinaryRosserMainSum false N d D z +
          ordinaryRosserRemainder false N d D z ≤
      (sourceSieveCount N d (d * N) z : ℝ) := by
  rw [← ordinaryRosser_density_identity, sourceSieveCount_eq_gcd_indicator,
    source_weighted_count_eq_gcd_sum N d _ (ordinarySievePrimeProduct_pos _ _).ne']
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct (d * N) z).primeFactors, p < D := by
    intro p hp
    rw [ordinarySievePrimeProduct, Nat.primeFactors_prod
      (fun _q hq => (mem_primeWindow.mp hq).1)] at hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hz
  have hcert := lowerRosserWeight_certificate (ordinarySievePrimeProduct_squarefree _ _)
    (ordinarySievePrimeProduct_pos _ _).ne' hprime
  apply sum_le_sum
  intro p _
  exact lowerRosserWeight_divisor_sum hcert (Nat.gcd_dvd_left _ _)

noncomputable def convolutionSieveCount {i : ℕ} (N : ℕ)
    (W : Fin i → Finset ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
    (convolutionCoeff W d : ℝ) * (sourceSieveCount N d (d * N) (z d) : ℝ)

noncomputable def convolutionRosserMain {i : ℕ} (N : ℕ)
    (W : Fin i → Finset ℕ) (upper : Bool) (D : ℕ → ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
    (convolutionCoeff W d : ℝ) *
      ((logarithmicIntegral N / (Nat.totient d : ℝ)) *
        ordinaryRosserMainSum upper N d (D d) (z d))

theorem convolution_upper_sieve_with_AP_error {i N Q : ℕ}
    (W : Fin i → Finset ℕ) (D : ℕ → ℕ) (z : ℕ → ℝ)
    (hD : ∀ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
      1 < D d ∧ z d ≤ (D d : ℝ) ∧ D d ≤ Q / d + 1) :
    convolutionSieveCount N W z ≤
      convolutionRosserMain N W true D z + convolutionAPError N Q W := by
  have h :
      convolutionSieveCount N W z ≤ convolutionRosserMain N W true D z +
        convolutionRosserRemainder N W true D z := by
    unfold convolutionSieveCount convolutionRosserMain convolutionRosserRemainder
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (ordinaryRosser_upper_finite (N := N) (d := d) (hD d hd).1 (hD d hd).2.1)
      (Nat.cast_nonneg _)
  have he := convolutionRosserRemainder_le_AP (N := N) W true D z
    (fun d hd => (hD d hd).2.2)
  have hr := le_abs_self (convolutionRosserRemainder N W true D z)
  linarith

theorem convolution_lower_sieve_with_AP_error {i N Q : ℕ}
    (W : Fin i → Finset ℕ) (D : ℕ → ℕ) (z : ℕ → ℝ)
    (hD : ∀ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
      z d ≤ (D d : ℝ) ∧ D d ≤ Q / d + 1) :
    convolutionRosserMain N W false D z - convolutionAPError N Q W ≤
      convolutionSieveCount N W z := by
  have h :
      convolutionRosserMain N W false D z + convolutionRosserRemainder N W false D z ≤
        convolutionSieveCount N W z := by
    unfold convolutionSieveCount convolutionRosserMain convolutionRosserRemainder
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (ordinaryRosser_lower_finite (N := N) (d := d) (hD d hd).1) (Nat.cast_nonneg _)
  have he := convolutionRosserRemainder_le_AP (N := N) W false D z
    (fun d hd => (hD d hd).2)
  have hn := neg_abs_le (convolutionRosserRemainder N W false D z)
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LocalProductWu

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Topology Classical

noncomputable def wuLocalExponent (k : ℕ) (δ : ℝ) : ℝ :=
  min (δ ^ (k + 1)) (1 / 2 - δ)

theorem wuLocalExponent_pos (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    0 < wuLocalExponent k δ :=
  lt_min (pow_pos hδ _) (sub_pos.mpr hδ')

noncomputable def wuLocalCutoff (N : ℕ) (δ : ℝ) (d : ℕ) (s : ℝ) : ℝ :=
  ((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / s)

private theorem wu217_box_product_mul_lower_le {i : ℕ} (V : Fin i → ℝ)
    {W Q : ℝ} (hW : 0 < W) (hWQ : W ≤ Q)
    (hV : ∀ j, W ≤ V j)
    (hsq : ∀ j, (∏ l, if l < j then V l else 1) * V j ^ 2 ≤ Q) :
    (∏ j, V j) * W ≤ Q := by
  cases i with
  | zero => simpa only [Fin.prod_univ_zero, one_mul] using hWQ
  | succ n =>
    have hlast := hsq (Fin.last n)
    rw [Fin.prod_univ_castSucc] at hlast
    simp only [Fin.castSucc_lt_last, ite_true, lt_self_iff_false, ite_false, mul_one] at hlast
    rw [Fin.prod_univ_castSucc]
    have hp : 0 ≤ ∏ j : Fin n, V j.castSucc :=
      prod_nonneg fun j _ => (hW.trans_le (hV j.castSucc)).le
    have hl := hV (Fin.last n)
    nlinarith [mul_le_mul_of_nonneg_left hl
      (mul_nonneg hp (hW.trans_le hl).le)]

theorem wuLocal_support_bounds {i k N d : ℕ} {Δ δ : ℝ} {V : Fin i → ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hV : ∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j)
    (hsq : ∀ j, (∏ l, if l < j then V l else 1) * V j ^ 2 ≤
      (N : ℝ) ^ (1 / 2 - δ))
    (hd : d ∈ (Fintype.piFinset (convolutionWuWindows N Δ V)).image
      (fun t => ∏ j, t j)) :
    0 < d ∧ d ≤ N ∧
      (N : ℝ) ^ (wuLocalExponent k δ) ≤ (N : ℝ) ^ (1 / 2 - δ) / d := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  have ht' := Fintype.mem_piFinset.mp ht
  have hd0 : 0 < ∏ j, t j :=
    prod_pos fun j _ => (mem_convolutionWuWindows.mp (ht' j)).1.pos
  have hd0' : (0 : ℝ) < (∏ j, t j : ℕ) := by exact_mod_cast hd0
  have hdV : ((∏ j, t j : ℕ) : ℝ) ≤ ∏ j, V j := by
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (t j))
      (fun j _ => (mem_convolutionWuWindows.mp (ht' j)).2.2.2.le)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη := wuLocalExponent_pos k hδ hδ'
  have hlow : ∀ j, (N : ℝ) ^ (wuLocalExponent k δ) ≤ V j := by
    intro j
    exact (rpow_le_rpow_of_exponent_le hN' (min_le_left _ _)).trans (hV j)
  have hWQ : (N : ℝ) ^ (wuLocalExponent k δ) ≤ (N : ℝ) ^ (1 / 2 - δ) :=
    rpow_le_rpow_of_exponent_le hN' (min_le_right _ _)
  have hW : 0 < (N : ℝ) ^ (wuLocalExponent k δ) := rpow_pos_of_pos (by linarith) _
  have hprod := wu217_box_product_mul_lower_le V hW hWQ hlow hsq
  have hdW :
      ((∏ j, t j : ℕ) : ℝ) * (N : ℝ) ^ (wuLocalExponent k δ) ≤
        (N : ℝ) ^ (1 / 2 - δ) :=
    (mul_le_mul_of_nonneg_right hdV hW.le).trans hprod
  have hW1 : 1 ≤ (N : ℝ) ^ (wuLocalExponent k δ) := one_le_rpow hN' hη.le
  have hQN : (N : ℝ) ^ (1 / 2 - δ) ≤ N := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hN' (show 1 / 2 - δ ≤ 1 by linarith)
  refine ⟨hd0, ?_, (le_div_iff₀ hd0').mpr (by simpa [mul_comm] using hdW)⟩
  exact_mod_cast (show ((∏ j, t j : ℕ) : ℝ) ≤ N by nlinarith)

theorem wuLocalCutoff_lower {k N d : ℕ} {δ s : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hs : 1 ≤ s) (hs' : s ≤ 10)
    (hquot : (N : ℝ) ^ (wuLocalExponent k δ) ≤ (N : ℝ) ^ (1 / 2 - δ) / d) :
    (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ wuLocalCutoff N δ d s := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη := wuLocalExponent_pos k hδ hδ'
  have hsp : 0 < s := by linarith
  have hexp : wuLocalExponent k δ / 10 ≤ wuLocalExponent k δ * (1 / s) := by
    have := one_div_le_one_div_of_le hsp hs'
    nlinarith
  calc
    _ ≤ (N : ℝ) ^ (wuLocalExponent k δ * (1 / s)) :=
      rpow_le_rpow_of_exponent_le hN' hexp
    _ = ((N : ℝ) ^ (wuLocalExponent k δ)) ^ (1 / s) :=
      rpow_mul (by positivity) _ _
    _ ≤ _ := rpow_le_rpow (by positivity) hquot (by positivity)

theorem wuLocal_main_pos {i k N d : ℕ} {Δ δ s : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hV : ∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j)
    (hsq : ∀ j, (∏ l, if l < j then V l else 1) * V j ^ 2 ≤
      (N : ℝ) ^ (1 / 2 - δ))
    (hd : convolutionCoeff (convolutionWuWindows N Δ V) d ≠ 0) (hs : 0 < s) :
    0 < 2 * s * wuSingularSeries (d * N) /
      (exp eulerMascheroniConstant * log ((N : ℝ) ^ (1 / 2 - δ) / d)) := by
  obtain ⟨t, ht, htd⟩ := convolutionCoeff_pos_iff.mp (Nat.pos_of_ne_zero hd)
  have hdmem := mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr ht, htd⟩
  obtain ⟨hd0, _, hquot⟩ := wuLocal_support_bounds (by omega) hδ hδ' hV hsq hdmem
  have hq1 : 1 < (N : ℝ) ^ (1 / 2 - δ) / d :=
    (one_lt_rpow (by exact_mod_cast (by omega : 1 < N))
      (wuLocalExponent_pos k hδ hδ')).trans_le hquot
  exact div_pos (mul_pos (mul_pos (by norm_num) hs)
    (wuSingularSeries_pos _ (Nat.mul_pos hd0 (by omega))))
      (mul_pos (exp_pos _) (log_pos hq1))

theorem wu04_310_local_normalization (k : ℕ) (_hk : 1 ≤ k)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, Antitone V →
          (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          (∀ j, (∏ l, if l < j then V l else 1) * V j ^ 2 ≤
            (N : ℝ) ^ (1 / 2 - δ)) →
          ∀ d : ℕ, convolutionCoeff (convolutionWuWindows N Δ V) d ≠ 0 →
            ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
              |localSieveProduct (d * N) (wuLocalCutoff N δ d s) /
                (2 * s * wuSingularSeries (d * N) /
                  (exp eulerMascheroniConstant * log ((N : ℝ) ^ (1 / 2 - δ) / d))) - 1| ≤ ε := by
  let α := wuLocalExponent k δ / 10
  have hα : 0 < α := div_pos (wuLocalExponent_pos k hδ hδ') (by norm_num)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp
    (eventually_localSieveProduct_relative (2 / α) ε (by positivity) hε)
  have hpows : ∀ᶠ N : ℕ in atTop, max Z 3 ≤ (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max Z 3))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpows.and (eventually_ge_atTop 2))
  refine ⟨N₀, ?_⟩
  intro N hN hEven i _hik Δ _hΔlo _hΔhi V _horder hV hsq d hd s hs hs'
  have hlarge := hN₀ N hN
  have hN1 : 1 ≤ N := by omega
  have hdmem : d ∈ (Fintype.piFinset (convolutionWuWindows N Δ V)).image
      (fun t => ∏ j, t j) := by
    obtain ⟨t, ht, htd⟩ := convolutionCoeff_pos_iff.mp (Nat.pos_of_ne_zero hd)
    exact mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr ht, htd⟩
  obtain ⟨hd0, hdN, hquot⟩ := wuLocal_support_bounds hN1 hδ hδ' hV hsq hdmem
  have hcut : (N : ℝ) ^ α ≤ wuLocalCutoff N δ d s :=
    wuLocalCutoff_lower hN1 hδ hδ' hs hs' hquot
  have hz : 3 ≤ wuLocalCutoff N δ d s :=
    ((le_max_right _ _).trans hlarge.1).trans hcut
  have hZcut : Z ≤ wuLocalCutoff N δ d s :=
    ((le_max_left _ _).trans hlarge.1).trans hcut
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM0 : 0 < d * N := Nat.mul_pos hd0 (by omega)
  have hpoly : ((d * N : ℕ) : ℝ) ≤ (wuLocalCutoff N δ d s) ^ (2 / α) := by
    calc
      _ ≤ (N : ℝ) ^ (2 : ℝ) := by
        rw [Nat.cast_mul, Real.rpow_two, pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdN) hN0.le
      _ = ((N : ℝ) ^ α) ^ (2 / α) := by
        rw [← rpow_mul hN0.le]
        congr 1
        field_simp
      _ ≤ _ := rpow_le_rpow (by positivity) hcut (by positivity)
  have hrel := hZ (wuLocalCutoff N δ d s) hZcut (d * N) hM0
    (hEven.mul_left d) hpoly
  have hs0 : s ≠ 0 := by linarith
  have hq0 : 0 < (N : ℝ) ^ (1 / 2 - δ) / d :=
    div_pos (rpow_pos_of_pos hN0 _) (by exact_mod_cast hd0)
  have hlog : log (wuLocalCutoff N δ d s) =
      (1 / s) * log ((N : ℝ) ^ (1 / 2 - δ) / d) :=
    log_rpow hq0 _
  have hlz : log (wuLocalCutoff N δ d s) ≠ 0 :=
    ne_of_gt (log_pos (by linarith))
  have hlq : log ((N : ℝ) ^ (1 / 2 - δ) / d) ≠ 0 := by
    intro he
    simp only [he, mul_zero] at hlog
    exact hlz hlog
  have hmain :
      2 * exp (-eulerMascheroniConstant) * wuSingularSeries (d * N) /
          log (wuLocalCutoff N δ d s) =
        2 * s * wuSingularSeries (d * N) /
          (exp eulerMascheroniConstant * log ((N : ℝ) ^ (1 / 2 - δ) / d)) := by
    rw [hlog, exp_neg]
    field_simp
  rwa [hmain] at hrel

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.VariableLevelGeometry

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def wuVariableRosserLevel (N : ℕ) (δ : ℝ) (d : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 2 - δ) / d⌋₊ + 1

theorem wuVariableRosserLevel_eq_combined (N d : ℕ) (δ : ℝ) :
    wuVariableRosserLevel N δ d = convolutionModulusCutoff N δ / d + 1 := by
  simp only [wuVariableRosserLevel, convolutionModulusCutoff, Nat.floor_div_natCast]

theorem boxSquaredPrefixes_iff {i : ℕ} (Q : ℝ) (V : Fin i → ℝ) :
    boxSquaredPrefixes Q V ↔
      ∀ j, (∏ l, if l < j then V l else 1) * V j ^ 2 ≤ Q := by
  simp only [boxSquaredPrefixes, prod_filter]

theorem log_div_log_rpow_eq {q s : ℝ} (hq : 1 < q) (hs : 0 < s) :
    log q / log (q ^ (1 / s)) = s := by
  rw [log_rpow (by linarith : 0 < q)]
  have hl : log q ≠ 0 := (log_pos hq).ne'
  field_simp

theorem variableRosser_geometry {q s : ℝ} (hq : 1 < q) (hs : 1 ≤ s) :
    1 < ⌊q⌋₊ + 1 ∧ q ^ (1 / s) ≤ (⌊q⌋₊ + 1 : ℕ) ∧
      log q / log (q ^ (1 / s)) = s := by
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ 1 := (div_le_one hs0).mpr hs
  have hpow : q ^ (1 / s) ≤ q := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hq.le hexp
  have hfloor : q < (⌊q⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one q
  refine ⟨?_, hpow.trans hfloor.le, log_div_log_rpow_eq hq hs0⟩
  exact_mod_cast hq.trans hfloor

theorem wuVariableRosserLevel_geometry {i k N d : ℕ} {Δ δ s : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hV : ∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j)
    (hprefix : boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hs : 1 ≤ s) :
    0 < d ∧ 1 < (N : ℝ) ^ (1 / 2 - δ) / d ∧
      1 < wuVariableRosserLevel N δ d ∧
      wuLocalCutoff N δ d s ≤ (wuVariableRosserLevel N δ d : ℝ) ∧
      log ((N : ℝ) ^ (1 / 2 - δ) / d) / log (wuLocalCutoff N δ d s) = s ∧
      wuVariableRosserLevel N δ d = convolutionModulusCutoff N δ / d + 1 := by
  obtain ⟨hd0, _, hquot⟩ := wuLocal_support_bounds (by omega) hδ hδhi hV
    ((boxSquaredPrefixes_iff _ _).mp hprefix) hd
  have hq : 1 < (N : ℝ) ^ (1 / 2 - δ) / d :=
    (one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
      (wuLocalExponent_pos k hδ hδhi)).trans_le hquot
  obtain ⟨hD, hz, ht⟩ := variableRosser_geometry hq hs
  exact ⟨hd0, hq, hD, hz, ht, wuVariableRosserLevel_eq_combined N d δ⟩

theorem wuLocalCutoff_eventually_large (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (Z : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
        (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
        boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
        ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          ∀ s : ℝ, 1 ≤ s → s ≤ 10 → Z ≤ wuLocalCutoff N δ d s := by
  have hα : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have ht := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop Z)
  apply eventually_atTop.mp
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with N hZ hN
  intro i Δ V hV hprefix d hd s hs hs'
  have hb := wuLocal_support_bounds hN hδ hδhi hV
    ((boxSquaredPrefixes_iff _ _).mp hprefix) hd
  exact hZ.trans (wuLocalCutoff_lower hN hδ hδhi hs hs' hb.2.2)

theorem wu_variable_level_remainder_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          boxSquaredPrefixes ((N : ℝ) ^ (1 / 2 - δ)) V →
          ∀ upper : Bool, ∀ z : ℕ → ℝ,
          |convolutionRosserRemainder N (convolutionWuWindows N Δ V)
            upper (wuVariableRosserLevel N δ) z| ≤
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
              (convolutionWuWindows N Δ V) := by
  obtain ⟨N0, h⟩ := wu_signed_rosser_remainder_relative k 1 hδ hδhi hε
  refine ⟨N0, ?_⟩
  intro N hN i hik Δ hlo hhi V hV hprefix upper z
  have hb := h N hN i hik Δ hlo hhi V hV hprefix
    (fun _ => upper) (fun _ => wuVariableRosserLevel N δ) (fun _ => z)
    (fun _ d _ => (wuVariableRosserLevel_eq_combined N d δ).le)
  simpa using hb

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryPrimeMass

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

theorem reboxing_relative_width_of_log {Y V κ : ℝ}
    (hY : 0 < Y) (hYV : Y ≤ V) (hκ : κ ≤ 1 / 2)
    (hlog : log (V / Y) ≤ κ) :
    V ≤ 2 * Y ∧ V - Y ≤ 2 * κ * Y := by
  have hV : 0 < V := hY.trans_le hYV
  have hh := one_sub_inv_le_log_of_pos (div_pos hV hY)
  have hi : (V / Y)⁻¹ = Y / V := by simp [div_eq_mul_inv]
  rw [hi] at hh
  have hm := mul_le_mul_of_nonneg_right (hh.trans hlog) hV.le
  have he : (1 - Y / V) * V = V - Y := by field_simp
  rw [he] at hm
  have hhalf := mul_le_mul_of_nonneg_right hκ hV.le
  have hκ0 : 0 ≤ κ := by
    have := log_nonneg ((one_le_div hY).2 hYV)
    linarith
  have hVY : V ≤ 2 * Y := by linarith
  refine ⟨hVY, hm.trans ?_⟩
  nlinarith

theorem reboxing_short_prime_mass_linear {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ Y V : ℝ,
      (N : ℝ) ^ α ≤ Y → Y ≤ V → V ≤ 2 * Y →
      V - Y ≤ K * Y / log (N : ℝ) ^ (4 : ℕ) →
      (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) ≤
        (K / α + 2) / log (N : ℝ) ^ (5 : ℕ) := by
  obtain ⟨C, hC, X₀, hfinite⟩ := box_reciprocal_mass_trueLi_upper 8 (by norm_num)
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrowth : ∀ᶠ N : ℕ in atTop, 8 * C ≤ α ^ 8 * log (N : ℝ) ^ (3 : ℕ) :=
    (Tendsto.const_mul_atTop (pow_pos hα 8)
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hlogt)).eventually
        (eventually_ge_atTop (8 * C))
  have hαlog : ∀ᶠ N : ℕ in atTop, 1 ≤ α * log (N : ℝ) :=
    (Tendsto.const_mul_atTop hα hlogt).eventually (eventually_ge_atTop 1)
  have hX : ∀ᶠ N : ℕ in atTop, (X₀ : ℝ) ≤ (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (X₀ : ℝ))
  have htwo : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  apply eventually_atTop.mp
  filter_upwards [hgrowth, hαlog, hX, htwo,
    box_eventually_log_power_budget 5 (show (0 : ℝ) < 2 by norm_num) hα,
    hlogt.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2 : ℕ)] with N hg hαL hNX hNtwo hbud hL hN
  intro Y V hYlo hYV hVY hwidth
  let L := log (N : ℝ)
  let X := (⌈V⌉₊ : ℝ)
  let Z := (⌈Y⌉₊ : ℝ)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hY2 : 2 ≤ Y := hNtwo.trans hYlo
  have hY0 : 0 < Y := by linarith
  have hV0 : 0 < V := hY0.trans_le hYV
  have hVX : V ≤ X := Nat.le_ceil V
  have hYZ : Y ≤ Z := Nat.le_ceil Y
  have hX4Y : X ≤ 4 * Y := by
    have := Nat.ceil_lt_add_one hV0.le
    dsimp [X]
    linarith
  have hlogX : α * L ≤ log X := by
    rw [← log_rpow hN0]
    exact log_le_log (rpow_pos_of_pos hN0 α) (hYlo.trans (hYV.trans hVX))
  have hlogZ : α * L ≤ log Z := by
    rw [← log_rpow hN0]
    exact log_le_log (rpow_pos_of_pos hN0 α) (hYlo.trans hYZ)
  have hlogZ1 : 1 ≤ log Z := hαL.trans hlogZ
  have hlogZ0 : 0 < log Z := by linarith
  have hlogX0 : 0 < log X := (mul_pos hα hL0).trans_le hlogX
  have hcX : X₀ ≤ ⌈V⌉₊ := by
    have ht : (X₀ : ℝ) ≤ (⌈V⌉₊ : ℝ) := hNX.trans (hYlo.trans (hYV.trans hVX))
    exact_mod_cast ht
  have hf := hfinite N Y V hY2 hYV hcX
  change Y * (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) ≤
    (V - Y + 1) / log Z + 2 * (C * X / log X ^ (8 : ℝ)) + 1 at hf
  rw [show (8 : ℝ) = (8 : ℕ) by norm_num, rpow_natCast] at hf
  have hmain : (V - Y) / log Z ≤ Y * (K / α) / L ^ (5 : ℕ) := by
    calc
      _ ≤ (K * Y / L ^ (4 : ℕ)) / (α * L) := by gcongr
      _ = _ := by ring
  have hE : 2 * (C * X / log X ^ (8 : ℕ)) ≤ Y / L ^ (5 : ℕ) := by
    calc
      _ = (2 * C) * X / log X ^ (8 : ℕ) := by ring
      _ ≤ (2 * C) * (4 * Y) / (α * L) ^ (8 : ℕ) := by gcongr
      _ = 8 * C * Y / (α ^ (8 : ℕ) * L ^ (8 : ℕ)) := by ring
      _ ≤ Y / L ^ (5 : ℕ) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have ht := mul_le_mul_of_nonneg_right hg (show 0 ≤ Y * L ^ (5 : ℕ) by positivity)
        dsimp [L] at *
        nlinarith
  have hround : 2 ≤ Y / L ^ (5 : ℕ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact hbud.trans hYlo
  have hone : 1 / log Z ≤ 1 := (div_le_one hlogZ0).mpr hlogZ1
  have heq : (V - Y + 1) / log Z = (V - Y) / log Z + 1 / log Z := by ring
  have hm : Y * (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) ≤
      Y * ((K / α + 2) / L ^ (5 : ℕ)) := by
    have heq' : Y * ((K / α + 2) / L ^ (5 : ℕ)) =
        Y * (K / α) / L ^ (5 : ℕ) + 2 * (Y / L ^ (5 : ℕ)) := by ring
    linarith
  exact (mul_le_mul_iff_right₀ hY0).mp hm

theorem reboxing_short_prime_mass {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ Y V : ℝ,
      (N : ℝ) ^ α ≤ Y → Y ≤ V →
      log (V / Y) ≤ K / log (N : ℝ) ^ (4 : ℕ) →
      (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) ≤
        (2 * K / α + 2) / log (N : ℝ) ^ (5 : ℕ) := by
  obtain ⟨T, hT⟩ := reboxing_short_prime_mass_linear hα
    (show 0 < 2 * K by positivity)
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbudget : ∀ᶠ N : ℕ in atTop, 2 * K ≤ log (N : ℝ) ^ (4 : ℕ) :=
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hlogt).eventually
      (eventually_ge_atTop (2 * K))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (2 : ℕ), hbudget]
    with N hN hN2 hbud
  intro Y V hY hYV hwidth
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hY0 : 0 < Y := (rpow_pos_of_pos hN0 α).trans_le hY
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hκ : K / log (N : ℝ) ^ (4 : ℕ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨hVY, hlinear⟩ := reboxing_relative_width_of_log hY0 hYV hκ hwidth
  apply hT N hN Y V hY hYV hVY
  convert hlinear using 1
  ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2004MeanValue.CommonPrimitive

namespace Wu2004MeanValue

open Classical Finset Filter

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators Topology

noncomputable section

def commonPrimitiveSource (f : ℕ → ℂ) (r : ℕ → ℝ) (h Q L U : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
    ‖realMovingAmplitude (panSourceG f h) (panSourceD h) r L U χ‖

theorem panSourceD_sum_eq_lowPrimeSet {q : ℕ} (χ : PrimitiveCharacter q)
    (h : ℕ) (r : ℝ) :
    (∑ p ∈ Icc 1 ⌊r⌋₊, panSourceD h p * χ.1 (p : ZMod q)) =
      ∑ p ∈ lowPrimeSet r h, χ.1 (p : ZMod q) := by
  have hs : (Icc 1 ⌊r⌋₊).filter (fun p => p.Coprime h ∧ p.Prime) =
      lowPrimeSet r h := by
    ext p
    simp only [lowPrimeSet, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩, hc, hprime⟩
      exact ⟨by omega, hprime, hc⟩
    · rintro ⟨hp, hprime, hc⟩
      exact ⟨⟨hprime.one_le, by omega⟩, hc, hprime⟩
  rw [← hs, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [panSourceD, ite_mul, one_mul, zero_mul]

theorem commonPrimitiveSource_eq_lowRealMovingSource (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h Q L U : ℕ) :
    commonPrimitiveSource f r h Q L U =
      lowRealMovingSource (panSourceG f h) (fun _ _ => r) (Ioc L U) h Q := by
  simp only [commonPrimitiveSource, lowRealMovingSource, realMovingAmplitude,
    panSourceD_sum_eq_lowPrimeSet]

theorem commonPrimitiveSource_mono (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h L U : ℕ) {Q R : ℕ} (hQR : Q ≤ R) :
    commonPrimitiveSource f r h Q L U ≤ commonPrimitiveSource f r h R L U := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hQR)
  intro q _ _
  positivity

theorem commonPrimitiveSource_split (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h Q L U T : ℕ) (hT : 1 ≤ T) :
    commonPrimitiveSource f r h Q L U =
      commonPrimitiveSource f r h (min Q T) L U +
        ∑ q ∈ Ioc T Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
          ‖realMovingAmplitude (panSourceG f h) (panSourceD h) r L U χ‖ := by
  have hs : Icc 2 Q = Icc 2 (min Q T) ∪ Ioc T Q := by
    ext q
    simp only [mem_union, mem_Icc, mem_Ioc, le_min_iff]
    omega
  have hd : Disjoint (Icc 2 (min Q T)) (Ioc T Q) := by
    apply disjoint_left.mpr
    intro q hq hq'
    have := mem_Icc.mp hq
    have := mem_Ioc.mp hq'
    omega
  unfold commonPrimitiveSource
  rw [hs, sum_union hd]

theorem commonPrimitiveSource_le_low_add_high (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h x Q L U : ℕ) (b : ℝ)
    (hlog : 1 ≤ Real.log (x : ℝ)) (hb : 0 ≤ b)
    (hQ : (Q : ℝ) ≤ Real.sqrt x / Real.log (x : ℝ) ^ b) :
    commonPrimitiveSource f r h Q L U ≤
      lowRealMovingSource (panSourceG f h) (fun _ _ => r)
        (Ioc L U) h ⌊Real.log (x : ℝ) ^ b⌋₊ +
      realMovingHighSource f r h x L U b := by
  have hT : 1 ≤ ⌊Real.log (x : ℝ) ^ b⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using
      (Real.one_le_rpow hlog hb))
  rw [commonPrimitiveSource_split f r h Q L U _ hT]
  apply add_le_add
  · rw [← commonPrimitiveSource_eq_lowRealMovingSource]
    exact commonPrimitiveSource_mono f r h L U (min_le_right _ _)
  · apply sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (Nat.le_floor hQ))
    intro q _ _
    positivity

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedPrimitive

namespace Wu2004MeanValue

open Classical Finset Filter

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators Topology

noncomputable section

theorem balanced_commonPrimitiveSource_log_saving_of_split (A b eta : ℝ)
    (hA : 0 < A) (hb : 0 ≤ b) (hAb : A + 6 ≤ b) (heta : 0 < eta) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      ∀ (h Q L U : ℕ) (f : ℕ → ℂ) (r : ℕ → ℝ),
      1 ≤ h → h ≤ x →
      (U : ℝ) ≤ (x : ℝ) ^ (1 - eta) →
      (Q : ℝ) ≤ Real.sqrt x / Real.log (x : ℝ) ^ b →
      Real.log (x : ℝ) ^ (2 * b) ≤ L →
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ m ∈ Ioc L U, 0 ≤ r m ∧ (m : ℝ) * r m ≤ x) →
      commonPrimitiveSource f r h Q L U ≤ C * x / Real.log (x : ℝ) ^ A := by
  obtain ⟨C₁, hC₁, N₁, hlow⟩ :=
    balanced_low_source_real_moving A b eta 1 hA hb heta (by norm_num)
  obtain ⟨C₂, hC₂, hhigh⟩ := chosen_high_source_real_moving_profile_log_saving
  obtain ⟨N₂, hhigh⟩ := hhigh b eta hb heta
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  have hpay := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 2) (show (0 : ℝ) < 2 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num))
  refine ⟨C₁ + C₂ + 6984, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlog, hpay, eventually_ge_atTop (max 1 (max N₁ N₂))]
    with x hlog hpay hx
  intro h Q L U f r hh hhx hU hQ hL hf hr
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx₁ : N₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx₂ : N₂ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := by positivity
  have hlog0 : 0 < Real.log (x : ℝ) := by linarith
  have hlogA : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hlog0 A
  have hS : ∀ m ∈ Ioc L U, 1 ≤ m ∧ (m : ℝ) ≤ (x : ℝ) ^ (1 - eta) := by
    intro m hm
    obtain ⟨hmL, hmU⟩ := mem_Ioc.mp hm
    exact ⟨by omega, (by exact_mod_cast hmU : (m : ℝ) ≤ U).trans hU⟩
  have hlow' := hlow x hx₁ h ⌊Real.log (x : ℝ) ^ b⌋₊ (Ioc L U)
    (panSourceG f h) (fun _ _ => r) hh hhx hS
    (Nat.floor_le (Real.rpow_nonneg hlog0.le b))
    (fun m _ => panSourceG_norm_le f hf h m) (fun _ _ _ m hm => hr m hm)
  have hUx : U ≤ x := by
    have hp : (x : ℝ) ^ (1 - eta) ≤ (x : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hxR (by linarith : 1 - eta ≤ 1)
    exact_mod_cast hU.trans hp
  have hhigh' := hhigh x hx₂ h L U f r hr hUx hU hL hf
  have hmain : C₂ * (x : ℝ) * Real.log (x : ℝ) ^ (6 - b) ≤
      C₂ * x / Real.log (x : ℝ) ^ A := by
    calc
      _ ≤ C₂ * (x : ℝ) * Real.log (x : ℝ) ^ (-A) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlog (by linarith)) (by positivity)
      _ = _ := by rw [Real.rpow_neg hlog0.le]; rfl
  have hpay' : Real.log (x : ℝ) ^ (A + 2) ≤ (x : ℝ) ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (x : ℝ))] using hpay
  have hresidual : (Real.log (x : ℝ)) ^ 2 / (x : ℝ) ≤
      (x : ℝ) / Real.log (x : ℝ) ^ A := by
    apply (div_le_div_iff₀ hx0 hlogA).mpr
    calc
      _ = Real.log (x : ℝ) ^ (A + 2) := by
        rw [Real.rpow_add hlog0, Real.rpow_two]; ring
      _ ≤ (x : ℝ) ^ 2 := hpay'
      _ = _ := by ring
  calc
    _ ≤ lowRealMovingSource (panSourceG f h) (fun _ _ => r) (Ioc L U)
        h ⌊Real.log (x : ℝ) ^ b⌋₊ + realMovingHighSource f r h x L U b :=
      commonPrimitiveSource_le_low_add_high f r h x Q L U b hlog hb hQ
    _ ≤ C₁ * x / Real.log (x : ℝ) ^ A +
        (C₂ * (x : ℝ) * Real.log (x : ℝ) ^ (6 - b) +
          6984 * (Real.log (x : ℝ)) ^ 2 / (x : ℝ)) := by
      exact add_le_add hlow' hhigh'
    _ ≤ C₁ * x / Real.log (x : ℝ) ^ A +
        (C₂ * x / Real.log (x : ℝ) ^ A +
          6984 * ((x : ℝ) / Real.log (x : ℝ) ^ A)) := by
      apply add_le_add le_rfl
      apply add_le_add hmain
      simpa only [mul_div_assoc] using
        (mul_le_mul_of_nonneg_left hresidual (by norm_num : (0 : ℝ) ≤ 6984))
    _ = _ := by ring

theorem balanced_commonPrimitiveSource_log_saving_uniform_level (A eta : ℝ)
    (hA : 0 < A) (heta : 0 < eta) :
    ∃ b C : ℝ, 0 ≤ b ∧ 0 < C ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      ∀ B : ℝ, b ≤ B →
      ∀ (h Q L U : ℕ) (f : ℕ → ℂ) (r : ℕ → ℝ),
      1 ≤ h → h ≤ x →
      (U : ℝ) ≤ (x : ℝ) ^ (1 - eta) →
      (Q : ℝ) ≤ Real.sqrt x / Real.log (x : ℝ) ^ B →
      Real.log (x : ℝ) ^ (2 * b) ≤ L →
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ m ∈ Ioc L U, 0 ≤ r m ∧ (m : ℝ) * r m ≤ x) →
      commonPrimitiveSource f r h Q L U ≤ C * x / Real.log (x : ℝ) ^ A := by
  let b := A + 6
  have hb : 0 ≤ b := by dsimp [b]; linarith
  obtain ⟨C, hC, x₁, hbound⟩ :=
    balanced_commonPrimitiveSource_log_saving_of_split A b eta hA hb le_rfl heta
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  refine ⟨b, C, hb, hC, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlog, eventually_ge_atTop x₁] with x hlog hx
  intro B hB h Q L U f r hh hhx hU hQ hL hf hr
  apply hbound x hx h Q L U f r hh hhx hU _ hL hf hr
  exact hQ.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    (Real.rpow_pos_of_pos (by linarith) b)
    (Real.rpow_le_rpow_of_exponent_le hlog hB))

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedLargeAP

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open AnalyticNumberTheory.LargeSieve

noncomputable section

theorem balanced_large_actualAP_unweighted (A eta : ℝ)
    (hA : 0 < A) (heta : 0 < eta) :
    ∃ b C : ℝ, 0 ≤ b ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ B : ℝ, b ≤ B →
      ∀ (Q L U : ℕ) (f r : ℕ → ℝ) (a : ℕ → ℕ),
      (U : ℝ) ≤ (x : ℝ) ^ (1 - eta) →
      (Q : ℝ) ≤ Real.sqrt x / Real.log (x : ℝ) ^ B →
      Real.log (x : ℝ) ^ (2 * b) ≤ L →
      (∀ m, |f m| ≤ 1) →
      (∀ m ∈ Ioc L U, 2 ≤ r m ∧ (m : ℝ) * r m ≤ x) →
      (∀ d ∈ Icc 1 Q, (a d).Coprime d) →
      (∑ d ∈ Icc 1 Q, |actualAPSum (Ioc L U) f r d (a d)|) ≤
        C * x / Real.log (x : ℝ) ^ A := by
  obtain ⟨b, J, hb, hJ, X₁, hprimitive⟩ :=
    balanced_commonPrimitiveSource_log_saving_uniform_level (A + 2) eta (by linarith) heta
  obtain ⟨P, hP, X₂, hprincipal⟩ :=
    balanced_principal_selected_unweighted_log_saving A eta 1 hA heta (by norm_num)
  refine ⟨b, P + 4 * J, hb, by positivity, max 3 (max X₁ X₂), ?_⟩
  intro x hx B hB Q L U f r a hU hQ hL hf hr ha
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx₁ : X₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx₂ : X₂ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlog1 : 1 ≤ Real.log (x : ℝ) := by
    apply le_of_lt
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    exact (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
      (by exact_mod_cast hx3)
  have hlog0 : 0 < Real.log (x : ℝ) := by linarith
  have hQroot : (Q : ℝ) ≤ Real.sqrt x := by
    refine hQ.trans ?_
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hlog0 B)).mpr
    have hpow := Real.one_le_rpow hlog1 (hb.trans hB)
    nlinarith [Real.sqrt_nonneg (x : ℝ)]
  have hrootx : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hxR (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hQx : Q ≤ x := by exact_mod_cast hQroot.trans hrootx
  have hS : ∀ m ∈ Ioc L U, 1 ≤ m ∧ (m : ℝ) ≤ (x : ℝ) ^ (1 - eta) := by
    intro m hm
    exact ⟨by have := (mem_Ioc.mp hm).1; omega,
      (by exact_mod_cast (mem_Ioc.mp hm).2 : (m : ℝ) ≤ U).trans hU⟩
  have hprim (h : ℕ) (hh : h ∈ Icc 1 Q) :
      cofactorLedger (Ioc L U) f r h Q ≤ J * x / Real.log (x : ℝ) ^ (A + 2) := by
    rw [cofactorLedger_interval]
    apply hprimitive x hx₁ B hB h Q L U (fun m => (f m : ℂ)) r
      (mem_Icc.mp hh).1 ((mem_Icc.mp hh).2.trans hQx) hU hQ hL
    · intro m
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hf m
    · intro m hm
      exact ⟨by have := (hr m hm).1; linarith, (hr m hm).2⟩
  have hcofactor :
      (∑ h ∈ Icc 1 Q, (h.totient : ℝ)⁻¹ * cofactorLedger (Ioc L U) f r h Q) ≤
        (4 * J) * x / Real.log (x : ℝ) ^ A := by
    calc
      _ ≤ ∑ h ∈ Icc 1 Q, (h.totient : ℝ)⁻¹ *
          (J * x / Real.log (x : ℝ) ^ (A + 2)) :=
        sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hprim h hh) (by positivity)
      _ = (J * x / Real.log (x : ℝ) ^ (A + 2)) *
          ∑ h ∈ Icc 1 Q, (h.totient : ℝ)⁻¹ := by rw [← sum_mul, mul_comm]
      _ ≤ (J * x / Real.log (x : ℝ) ^ (A + 2)) * (1 + Real.log (x : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (PanCofactor.reciprocal_totient_mass_le_log_sq hQx)
          (by positivity)
      _ ≤ (J * x / Real.log (x : ℝ) ^ (A + 2)) *
          (4 * Real.log (x : ℝ) ^ (2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.rpow_two]
        nlinarith
      _ = _ := by rw [Real.rpow_add hlog0]; field_simp
  have hprincipal' := hprincipal x hx₂ Q (fun _ => Ioc L U) (fun _ => f) (fun _ => r)
    hQx (fun _ _ => hS) (fun _ _ m _ => hf m) (fun _ _ m hm => hr m hm)
  calc
    _ ≤ (∑ d ∈ Icc 1 Q,
        |coprimePrincipalSum ((Ioc L U).filter (fun m => m.Coprime d)) f r d| / d.totient) +
        ∑ h ∈ Icc 1 Q, (h.totient : ℝ)⁻¹ * cofactorLedger (Ioc L U) f r h Q :=
      sum_abs_actualAP_le_principal_add_cofactor _ _ _ _ _ (fun m hm => (hS m hm).1) ha
    _ ≤ P * x / Real.log (x : ℝ) ^ A + (4 * J) * x / Real.log (x : ℝ) ^ A := by
      exact add_le_add hprincipal' hcofactor
    _ = _ := by ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Richert.Richert1969Ordinary418Specialization

open AnalyticNumberTheory.LargeSieve


noncomputable section

open Finset Filter

open scoped BigOperators Topology

namespace MathlibNt.SieveTheory.Richert1969

open SwitchingPrinciple



open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

private theorem wu788_primeProduct_le_totient_ratio
    {x d : ℕ} (hd : 1 ≤ d) (hdx : d ≤ x) :
    MertensTheorem.primeProduct x ≤ (d.totient : ℝ) / d := by
  let S := d.primeFactors
  let T := (Finset.range (x + 1)).filter Nat.Prime
  let f : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ)
  have hST : S ⊆ T := by
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ≤ d := Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpprime⟩
  have hf0 : ∀ p ∈ T, 0 ≤ f p := by
    intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
    dsimp [f]
    have hpcast : (1 : ℝ) ≤ p := by exact_mod_cast hpprime.one_le
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hinv : 1 / (p : ℝ) ≤ 1 := (div_le_one hpR).2 hpcast
    linarith
  have hf1 : ∀ p ∈ T, f p ≤ 1 := by
    intro p hp
    dsimp [f]
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hprodS0 : 0 ≤ ∏ p ∈ S, f p :=
    Finset.prod_nonneg fun p hp => hf0 p (hST hp)
  have hdiff : ∏ p ∈ T \ S, f p ≤ 1 :=
    Finset.prod_le_one₀
      (fun p hp => hf0 p (Finset.sdiff_subset hp))
      (fun p hp => hf1 p (Finset.sdiff_subset hp))
  have hprod : (∏ p ∈ T, f p) ≤ ∏ p ∈ S, f p := by
    rw [← Finset.prod_sdiff hST]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff hprodS0
  have hEulerQ := Nat.totient_eq_mul_prod_factors d
  have hEulerR : (d.totient : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hmap := congrArg (algebraMap ℚ ℝ) hEulerQ
    simpa using hmap
  calc
    MertensTheorem.primeProduct x = ∏ p ∈ T, f p := rfl
    _ ≤ ∏ p ∈ S, f p := hprod
    _ = (d.totient : ℝ) / d := by
      rw [hEulerR]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast (by omega : d ≠ 0)]
      rfl

theorem exists_reciprocal_totient_le_richert_log_div :
    ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 2 ≤ N → 1 ≤ m → m ≤ N →
      (1 : ℝ) / m.totient ≤ C * Real.log N / m := by
  obtain ⟨c₁, _c₂, hc₁, hM⟩ :=
    MertensTheorem.primeProduct_asymptotic_order
  refine ⟨c₁⁻¹, inv_pos.mpr hc₁, ?_⟩
  intro N m hN hm hmN
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hphi : 0 < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlow : c₁ / Real.log N ≤ (m.totient : ℝ) / m :=
    (hM N hN).1.trans (wu788_primeProduct_le_totient_ratio hm hmN)
  have hcross : c₁ * (m : ℝ) ≤ (m.totient : ℝ) * Real.log N :=
    (div_le_div_iff₀ hlog hmR).mp hlow
  rw [div_le_div_iff₀ hphi hmR]
  calc
    1 * (m : ℝ) = c₁⁻¹ * (c₁ * (m : ℝ)) := by
      field_simp [ne_of_gt hc₁]
    _ ≤ c₁⁻¹ * ((m.totient : ℝ) * Real.log N) :=
      mul_le_mul_of_nonneg_left hcross (le_of_lt (inv_pos.mpr hc₁))
    _ = (c₁⁻¹ * Real.log N) * (m.totient : ℝ) := by ring

theorem primesInAP_le_div_add_one
    (N m l : ℕ) (_hm : 0 < m) :
    BombieriVinogradov.primesInAP N m l ≤ N / m + 1 := by
  let S := (Finset.range (N + 1)).filter (fun n => n ≡ l [MOD m])
  have hprimeSub :
      (Finset.range (N + 1)).filter
          (fun p => p.Prime ∧ p ≡ l [MOD m]) ⊆ S := by
    intro p hp
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
  have hinj : Set.InjOn (fun n : ℕ => n / m) S := by
    intro a ha b hb hab
    have hmod : a % m = b % m := by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact ha'.trans hb'.symm
    change a / m = b / m at hab
    calc
      a = a % m + m * (a / m) := (Nat.mod_add_div a m).symm
      _ = b % m + m * (b / m) := by rw [hmod, hab]
      _ = b := Nat.mod_add_div b m
  have himage :
      S.image (fun n => n / m) ⊆ Finset.range (N / m + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hnN : n ≤ N :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
  calc
    BombieriVinogradov.primesInAP N m l =
        ((Finset.range (N + 1)).filter
          (fun p => p.Prime ∧ p ≡ l [MOD m])).card := rfl
    _ ≤ S.card := Finset.card_le_card hprimeSub
    _ = (S.image (fun n => n / m)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / m + 1)).card :=
      Finset.card_le_card himage
    _ = N / m + 1 := Finset.card_range _

theorem modulus_mul_primesInAP_le
    (N m l : ℕ) (hm : 0 < m) :
    m * BombieriVinogradov.primesInAP N m l ≤ N + m := by
  have hcount := Nat.mul_le_mul_left m (primesInAP_le_div_add_one N m l hm)
  have hdiv : m * (N / m) ≤ N := Nat.mul_div_le N m
  calc
    m * BombieriVinogradov.primesInAP N m l ≤ m * (N / m + 1) :=
      hcount
    _ = m * (N / m) + m := by simp [mul_add]
    _ ≤ N + m := Nat.add_le_add_right hdiv m

noncomputable def richertReciprocalTotientConstant : ℝ :=
  Classical.choose exists_reciprocal_totient_le_richert_log_div

theorem richertReciprocalTotientConstant_pos :
    0 < richertReciprocalTotientConstant :=
  (Classical.choose_spec exists_reciprocal_totient_le_richert_log_div).1

theorem reciprocal_totient_le_richertConstant_log_div
    {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (1 : ℝ) / m.totient ≤
      richertReciprocalTotientConstant * Real.log N / m :=
  (Classical.choose_spec exists_reciprocal_totient_le_richert_log_div).2
    N m hN hm hmN

end MathlibNt.SieveTheory.Richert1969

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.SmallBV

namespace Wu2004MeanValue

open Classical Finset Filter

open scoped BigOperators Topology

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.Richert1969

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem wu_weighted_sum_eq_squarefree (S : Finset ℕ) (E : ℕ → ℝ) :
    (∑ d ∈ S, wuModulusWeight d * E d) =
      threeOmegaErrorMass (S.filter Squarefree) E := by
  unfold threeOmegaErrorMass
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : Squarefree d
  · simp only [hd, ite_true, wuModulusWeight,
      SwitchingPrinciple.moebius_sq_eq_one_of_squarefree hd, one_mul]
  · simp [hd, wuModulusWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanLiMainTermEnvelope

noncomputable section

open Finset

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

def liuPanLiEnvelopeConstant (κ : ℝ) : ℝ :=
  liuLogarithmicIntegralUpperConstant κ / Real.log 2

theorem liuPanLiEnvelopeConstant_pos (κ : ℝ) :
    0 < liuPanLiEnvelopeConstant κ := by
  unfold liuPanLiEnvelopeConstant liuLogarithmicIntegralUpperConstant
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

theorem liuPanLiEnvelopeConstant_nonneg (κ : ℝ) :
    0 ≤ liuPanLiEnvelopeConstant κ :=
  (liuPanLiEnvelopeConstant_pos κ).le

end MathlibNt.SieveTheory.LiuWeight

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.APWeightTransfer

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.Richert1969

noncomputable section

def actualAPError (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) : ℝ :=
  |∑ m ∈ S.filter (fun m => m.Coprime d),
    f m * ebar ((m : ℝ) * r m) d b m|

theorem actualAPError_nonneg (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) :
    0 ≤ actualAPError S f r d b := abs_nonneg _

theorem ap_source_reciprocal_bound (x : ℝ) (S : Finset ℕ) (hx : 2 ≤ x)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ x) :
    (∑ m ∈ S, (1 : ℝ) / m) ≤ 1 + Real.log x := by
  have hsub : S ⊆ Icc 1 ⌊x⌋₊ :=
    fun m hm => mem_Icc.mpr ⟨(hS m hm).1, Nat.le_floor (hS m hm).2⟩
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / m := by
      exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = liuHarmonic ⌊x⌋₊ := by simp [liuHarmonic, one_div]
    _ ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := liuHarmonic_le_one_add_log _
    _ ≤ _ := by
      gcongr
      · exact_mod_cast (show 0 < ⌊x⌋₊ from
          lt_of_lt_of_le (by norm_num : 0 < 2) (Nat.le_floor hx))
      · exact Nat.floor_le (by linarith)

theorem wuLi_abs_le_linear {r : ℝ} (hr : 2 ≤ r) :
    |wuLi r| ≤ liuPanLiEnvelopeConstant 0 * r := by
  have hlog : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  calc
    _ ≤ liuLogarithmicIntegralUpperConstant 0 * r / Real.log r :=
      liuLogarithmicIntegral_abs_le 0 hr
    _ ≤ liuLogarithmicIntegralUpperConstant 0 * r / Real.log 2 := by
      exact div_le_div_of_nonneg_left
        (mul_nonneg (liuLogarithmicIntegralUpperConstant_nonneg 0) (by linarith))
        (Real.log_pos (by norm_num)) hlog
    _ = _ := by unfold liuPanLiEnvelopeConstant; ring

theorem ap_totient_ratio_le_log (x : ℝ) (d : ℕ) (hx : 2 ≤ x)
    (hd : 0 < d) (hdx : (d : ℝ) ≤ x) :
    (d : ℝ) / Nat.totient d ≤ richertReciprocalTotientConstant * Real.log x := by
  have h := reciprocal_totient_le_richertConstant_log_div
    (Nat.le_floor hx) hd (Nat.le_floor hdx)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h' := mul_le_mul_of_nonneg_left h hdR.le
  have hratio : (d : ℝ) / Nat.totient d ≤
      richertReciprocalTotientConstant * Real.log (⌊x⌋₊ : ℝ) := by
    calc
      _ = (d : ℝ) * (1 / (Nat.totient d : ℝ)) := by ring
      _ ≤ d * (richertReciprocalTotientConstant * Real.log (⌊x⌋₊ : ℝ) / d) := h'
      _ = _ := by field_simp
  apply hratio.trans
  apply mul_le_mul_of_nonneg_left _ richertReciprocalTotientConstant_pos.le
  exact Real.log_le_log
    (by exact_mod_cast (show 0 < ⌊x⌋₊ from lt_of_lt_of_le (by norm_num : 0 < 2)
      (Nat.le_floor hx))) (Nat.floor_le (by linarith))

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.APWeightTransferPayment

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open MathlibNt.SieveTheory.Richert1969

noncomputable section

theorem wu_weighted_sq_le_envelope :
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∀ (x X : ℝ) (Q : ℕ) (E : ℕ → ℝ),
      2 ≤ x → (Q : ℝ) ≤ x → 0 ≤ X →
      (∀ d ∈ Icc 1 Q, 0 ≤ E d) →
      (∀ d ∈ Icc 1 Q, (d : ℝ) * E d ≤ X) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * E d) ^ 2 ≤
        (C₉ * Real.log x ^ (9 : ℝ)) * (X * ∑ d ∈ Icc 1 Q, E d) := by
  obtain ⟨J, hJ, hmoment⟩ := lemma3NineOmegaMass_le_polylog
  refine ⟨J * 2 ^ (9 : ℝ), by positivity, ?_⟩
  intro x X Q E hx hQ hX hE henv
  let T := (Icc 1 Q).filter Squarefree
  have hT : ∀ d ∈ T, d ∈ Icc 1 Q := fun d hd => (mem_filter.mp hd).1
  have hc := weightedError_sq_le_lemma3Mass_mul_ordinary T
    (fun d => (3 : ℝ) ^ d.primeFactors.card) E X
    (fun d hd => (mem_Icc.mp (hT d hd)).1)
    (fun d hd => hE d (hT d hd)) (fun d hd => henv d (hT d hd))
  have heq : (∑ d ∈ T, ((3 : ℝ) ^ d.primeFactors.card) ^ 2 / d) =
      lemma3NineOmegaMass T := by
    unfold lemma3NineOmegaMass
    apply sum_congr rfl
    intro d _
    rw [pow_two, ← mul_pow]
    norm_num
  rw [heq] at hc
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogQ : Real.log (Q + 2 : ℝ) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (x * x) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hm : lemma3NineOmegaMass T ≤
      (J * 2 ^ (9 : ℝ)) * Real.log x ^ (9 : ℝ) := by
    calc
      _ ≤ J * Real.log (Q + 2) ^ (9 : ℝ) := hmoment Q T
        (fun d hd => mem_range.mpr (by have := (mem_Icc.mp (hT d hd)).2; omega))
        (fun d hd => (mem_filter.mp hd).2)
      _ ≤ J * (2 * Real.log x) ^ (9 : ℝ) := by
        gcongr
        exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) Q; linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hlog.le]; ring
  rw [wu_weighted_sum_eq_squarefree]
  calc
    threeOmegaErrorMass T E ^ 2 ≤
        lemma3NineOmegaMass T * (X * ∑ d ∈ T, E d) := hc
    _ ≤ ((J * 2 ^ (9 : ℝ)) * Real.log x ^ (9 : ℝ)) *
        (X * ∑ d ∈ T, E d) :=
      mul_le_mul_of_nonneg_right hm
        (mul_nonneg hX (sum_nonneg (fun d hd => hE d (hT d hd))))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hX
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun d hd _ => hE d hd)

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.APWeightTransferActualAP

namespace Wu2004MeanValue

open Finset

open scoped BigOperators

open MathlibNt.SieveTheory.Richert1969

noncomputable section

theorem actualAPError_eq_abs_actualAPSum (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) :
    actualAPError S f r d b = |actualAPSum S f r d b| := by
  classical
  simp only [actualAPError, actualAPSum, sum_filter]

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedAPWeightCount

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open AnalyticNumberTheory.LargeSieve

noncomputable section

theorem balanced_scaledPrimeCount_sum_bound (x : ℝ) (S : Finset ℕ)
    (r : ℕ → ℝ) (d b : ℕ) (hx : 2 ≤ x) (hdx : (d : ℝ) ≤ x)
    (hS : ∀ m ∈ S, 0 < m)
    (hr : ∀ m ∈ S, 0 ≤ r m ∧ (m : ℝ) * r m ≤ x) :
    (d : ℝ) * (∑ m ∈ S, (scaledPrimeCount ((m : ℝ) * r m) d b m : ℝ)) ≤
      (2 / Real.log 2) * x * Real.log x := by
  let P := S.sigma (fun m => scaledPrimeSet ((m : ℝ) * r m) d b m)
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1 * z.2
  let T := P.image g
  have hP (z : Σ _ : ℕ, ℕ) (hz : z ∈ P) :
      0 < z.1 ∧ z.2.Prime ∧ (g z : ℝ) ≤ x ∧ g z ≡ b [MOD d] := by
    obtain ⟨hm, hp⟩ := mem_sigma.mp hz
    have h := (mem_scaledPrimeSet (mul_nonneg (Nat.cast_nonneg _) (hr _ hm).1)
      (hS _ hm)).mp hp
    exact ⟨hS _ hm, h.1, by exact_mod_cast h.2.1.trans (hr _ hm).2, h.2.2⟩
  have hT (n : ℕ) (hn : n ∈ T) :
      0 < n ∧ (n : ℝ) ≤ x ∧ n ≡ b [MOD d] := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
    have h := hP z hz
    exact ⟨Nat.mul_pos h.1 h.2.1.pos, h.2.2⟩
  have hfiber (n : ℕ) (hn : n ∈ T) :
      (P.filter (fun z => g z = n)).card ≤ n.primeFactors.card := by
    let R := P.filter (fun z => g z = n)
    have hinj : Set.InjOn (fun z : Σ _ : ℕ, ℕ => z.2) R := by
      intro z hz w hw heq
      change z.2 = w.2 at heq
      have hzP := (mem_filter.mp hz).1
      have hwP := (mem_filter.mp hw).1
      have hprod : z.1 * z.2 = w.1 * w.2 :=
        (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
      have hfirst : z.1 = w.1 := by
        rw [heq] at hprod
        exact Nat.eq_of_mul_eq_mul_right (hP w hwP).2.1.pos hprod
      exact Sigma.ext hfirst (by simpa using heq)
    have himage : R.image (fun z => z.2) ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      obtain ⟨hzP, hzn⟩ := mem_filter.mp hz
      apply Nat.mem_primeFactors.mpr
      exact ⟨(hP z hzP).2.1,
        by rw [← hzn]; exact dvd_mul_left _ _, (hT n hn).1.ne'⟩
    exact (card_image_of_injOn hinj).symm.trans_le (card_le_card himage)
  have hsum : (P.card : ℝ) ≤ T.card * ((Real.log 2)⁻¹ * Real.log x) := by
    have heq := card_eq_sum_card_image g P
    rw [heq, Nat.cast_sum]
    calc
      _ ≤ ∑ n ∈ T, (n.primeFactors.card : ℝ) := by
        apply sum_le_sum
        intro n hn
        exact_mod_cast hfiber n hn
      _ ≤ ∑ _n ∈ T, ((Real.log 2)⁻¹ * Real.log x) :=
        sum_le_sum fun n hn =>
          PanLow.primeFactors_card_le_log_of_le (hT n hn).1 (hT n hn).2.1
      _ = _ := by simp
  have hquotinj : Set.InjOn (fun n : ℕ => n / d) T := by
    intro a ha c hc heq
    change a / d = c / d at heq
    have hmod : a % d = c % d := (hT a ha).2.2.trans (hT c hc).2.2.symm
    calc
      a = a % d + d * (a / d) := (Nat.mod_add_div a d).symm
      _ = c % d + d * (c / d) := by rw [hmod, heq]
      _ = c := Nat.mod_add_div c d
  have hquotimage : T.image (fun n => n / d) ⊆ range (⌊x⌋₊ / d + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_floor (hT n hn).2.1)))
  have hcard : T.card ≤ ⌊x⌋₊ / d + 1 :=
    (card_image_of_injOn hquotinj).symm.trans_le
      ((card_le_card hquotimage).trans_eq (card_range _))
  have hmass : (d : ℝ) * T.card ≤ 2 * x := by
    have h := (Nat.mul_le_mul_left d hcard).trans
      (show d * (⌊x⌋₊ / d + 1) ≤ ⌊x⌋₊ + d by
        simpa only [Nat.mul_add, Nat.mul_one] using
          Nat.add_le_add_right (Nat.mul_div_le ⌊x⌋₊ d) d)
    have h' : (d : ℝ) * T.card ≤ ⌊x⌋₊ + d := by exact_mod_cast h
    have := Nat.floor_le (by linarith : 0 ≤ x)
    linarith
  have hcount : (∑ m ∈ S, (scaledPrimeCount ((m : ℝ) * r m) d b m : ℝ)) =
      (P.card : ℝ) := by
    simp only [P, card_sigma, Nat.cast_sum, scaledPrimeCount]
  rw [hcount]
  calc
    _ ≤ (d : ℝ) * (T.card * ((Real.log 2)⁻¹ * Real.log x)) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d)
    _ ≤ (2 * x) * ((Real.log 2)⁻¹ * Real.log x) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmass
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    _ = _ := by ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectNormalization

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directNormalization_floor_frequency_paid
    {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z) {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K) j positive) :
    wBlockAmplitude K j * (2 : ℝ) ^ j 0 ≤ 8 * Z / M := by
  have hD := (wExtractedKeyFiber_positive hN hQ (mem_filter.mp ht).1).1
  have hDr : (0 : ℝ) < K.D := by exact_mod_cast hD
  calc
    _ ≤ wBlockAmplitude K j *
        (8 * ((K.D : ℝ) * 2 ^ j 1 * 2 ^ j 3 * 2 ^ j 4) / M * Z) :=
      mul_le_mul_of_nonneg_left (directLocalScale_floor_frequency_le hM hZ hN hQ ht)
        (by unfold wBlockAmplitude; positivity)
    _ = _ := by unfold wBlockAmplitude; field_simp

theorem directNormalization_sqrt_three {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

theorem directNormalization_actual_cauchy_three
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K)
    (c : Finset (ℕ × ℕ)) (j : Fin 5 → ℕ) (β c₁ γ ζ : ℕ → ℝ)
    {B Ezero Eshort Elong : ℝ} (hB : 0 ≤ B) (hz : 0 ≤ Ezero) (hs : 0 ≤ Eshort)
    (hl : 0 ≤ Elong)
    (hMass : wCorrelationOuterMass x N S U c K β c₁ γ ≤ B)
    (hEnergy : wSeparatedCorrelationEnergy x N S U c K β ζ a ≤ Ezero + Eshort + Elong) :
    wBlockAmplitude K j *
      ‖∑ t ∈ wCoprimeFiber x N S U c,
        (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) * wExtractedArithmeticPhase a t.2 t.1‖ ≤
      wBlockAmplitude K j * Real.sqrt B *
        (Real.sqrt Ezero + Real.sqrt Eshort + Real.sqrt Elong) := by
  have he0 := wSeparatedCorrelationEnergy_nonneg hN hQ hU c β ζ
  have hh := (wCoprimeFiber_separated_cauchy hN hQ hU c β c₁ γ ζ).trans
    (mul_le_mul hMass hEnergy he0 hB)
  have hroot := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB] at hroot
  have hfinal := hroot.trans (mul_le_mul_of_nonneg_left
    (directNormalization_sqrt_three hz hs hl) (Real.sqrt_nonneg B))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hfinal
    (show 0 ≤ wBlockAmplitude K j by unfold wBlockAmplitude; positivity)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
