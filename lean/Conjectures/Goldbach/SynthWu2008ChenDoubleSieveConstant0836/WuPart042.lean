import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart039
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart040

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma12NatCeilClosed

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β C K d Δ s τ σ : ℝ} {N D z : ℕ}
    (hH : Section13HatContract H β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ)) (_hz2 : 2 ≤ (z : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hτerr : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ +
      sigmaTwelve S.prodPrimes.primeFactors S.nu
        (fun p => suzukiVProduct S p)
        (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
        (suzukiVProduct S z) C K Δ N D σ τ ≤
      suzukiVProduct S z *
        (finiteSourceLayer 1 β N s +
          (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) +
      C * Real.exp (Real.sqrt K) * suzukiVProduct S z *
        (Real.log (D : ℝ)) ^ (-Δ) *
        ((1 / s) * (∫ t in τ..σ,
            qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
          (6 * K ^ 2 *
              qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
  classical
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / τ)
  let r : ℝ := (D : ℝ) ^ (1 / s)
  have hDnat : 0 < D := by
    exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hr : 0 < r := by
    exact natCast_rpow_one_div_pos hDnat s
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S r :=
    suzukiVProduct_natCeil_eq_power S hr (by simpa [r] using hzceil)
  have hPrime : ∀ F : ℝ → ℝ,
      suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ) F =
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r F := by
    intro F
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    rw [suzukiSuffixCarrier_natCeil_eq_power S p hr
      (by simpa [r] using hzceil)]
  have h11 := sigma11_middle_le_finiteSourceLayer_add_endpoint
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
    hH.beta_gt_one hsdom hτdom hsτ hτσ hD hroot2 hv2 hw2 hwv hvroot
    rfl rfl rfl hK hlocal
  have h11scaled := mul_le_mul_of_nonneg_left h11
    (suzukiVProduct_pos S r).le
  have h11final :
      sigmaEleven (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S p) (suzukiVProduct S z)
          β N D σ τ ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 β N s +
            (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
              Real.log w) * (τ / s)) := by
    have hrz : r ≤ (z : ℝ) :=
      (Nat.le_ceil r).trans_eq (congrArg Nat.cast hzceil).symm
    rw [sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum S β σ τ w v N D z rfl rfl
      (hvroot.trans hrz)]
    rw [hPrime, hVz]
    exact h11scaled
  have h12final :=
    sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
      (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
      (w := w) (v := v) (s := s) (τ := τ) (σ := σ)
      (N := N) (D := D) (znat := z)
      hH hD hv2 hw2 hwv hvroot hzceil rfl rfl hτerr hτσ hK hlocal hii
      hC hΔ (by simpa [w, v] using hCeil) (by simpa [w, v] using hT)
      (by simpa [w, v] using h1413)
  simpa only [w, mul_assoc] using add_le_add h11final h12final

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISourceLargeCoefficientUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure

set_option maxHeartbeats 1600000 in

theorem exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
    {Amax d Δ Θ : ℝ}
    (hAmax : 0 ≤ Amax) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hΘ : 0 < Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D A : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        0 ≤ A → A ≤ Amax → C1 * K ^ Θ < Real.log D →
        ∃ q : Lemma144StrictFactor,
          q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
          caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
  have hev := eventually_caseISourceOrderCoefficient_le_sameC_gap
    hAmax hΔ0 hΔ1 hd
  obtain ⟨Dpre, hpre⟩ := eventually_atTop.1 hev
  let Dcut : ℝ := max Dpre (Real.exp (Real.exp 1))
  let C1min : ℝ := max 1 (Real.log Dcut)
  have hDcut0 : 0 < Dcut :=
    (Real.exp_pos (Real.exp 1)).trans_le (le_max_right _ _)
  have hC1min1 : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, hC1min1, ?_⟩
  intro C1 K D A hC1 hK hD2 hA hAAmax hlarge
  have hK0 : 0 < K := by linarith
  have hKpow1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hΘ.le
  have hC11 : 1 ≤ C1 := hC1min1.trans hC1
  have hbudget : C1min ≤ C1 * K ^ Θ := by
    calc
      C1min ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow1 (by linarith)
  have hlogcut : Real.log Dcut < Real.log D :=
    (le_max_right 1 (Real.log Dcut)).trans_lt (hbudget.trans_lt hlarge)
  have hD0 : 0 < D := by linarith
  have hcutD : Dcut < D := by
    have he := Real.exp_lt_exp.mpr hlogcut
    rw [Real.exp_log hDcut0, Real.exp_log hD0] at he
    exact he
  obtain ⟨q, hq, hcoefMax⟩ :=
    hpre D ((le_max_left Dpre (Real.exp (Real.exp 1))).trans hcutD.le)
  have hlogD_exp : Real.exp 1 < Real.log D := by
    have hcutExp : Real.exp (Real.exp 1) ≤ Dcut := le_max_right _ _
    have hExpD : Real.exp (Real.exp 1) < D := hcutExp.trans_lt hcutD
    exact (Real.lt_log_iff_exp_lt hD0).2 hExpD
  have hll : 0 < Real.log (Real.log D) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlogD_exp)
  have hd0 : 0 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
    linarith
  have hlog27 : 1 < Real.log (27 * D) := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)).2
    nlinarith [Real.exp_one_lt_d9]
  have hsigma : 0 < sourceSigma D d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
      (Real.log_pos hlog27)
  have hden : 0 < Real.log (Real.log D) * sourceSigma D d := mul_pos hll hsigma
  refine ⟨q, hq, ?_⟩
  unfold caseISourceOrderCoefficient at hcoefMax ⊢
  calc
    A / (Real.log (Real.log D) * sourceSigma D d) ≤
        Amax / (Real.log (Real.log D) * sourceSigma D d) :=
      (div_le_div_iff_of_pos_right hden).2 hAAmax
    _ ≤ 1 - q.ρ := hcoefMax

set_option maxHeartbeats 1600000 in

theorem caseISigmaZero_ratio_le_commonScale
    {A C C145 : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hscale : A * C145 ≤ C) :
    C145 / C ≤ 1 / A := by
  rw [div_le_div_iff₀ hC hA]
  nlinarith

set_option maxHeartbeats 1600000 in

theorem caseI_endpointCoefficient_le_commonScale
    {A C C145 K L R : ℝ}
    (hA : 0 < A) (hC3 : 3 ≤ C) (hscale : A * C145 ≤ C)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    C145 / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R ≤
      1 / A + 2 * L * R + 12 * R := by
  have hC : 0 < C := by linarith
  have hzero := caseISigmaZero_ratio_le_commonScale hA hC hscale
  have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
  have hden : 0 < C * Real.exp (Real.sqrt K) := mul_pos hC (Real.exp_pos _)
  have hden3 : 3 ≤ C * Real.exp (Real.sqrt K) := by nlinarith
  have hmid : 6 * L * R / (C * Real.exp (Real.sqrt K)) ≤ 2 * L * R := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hL hR]
  linarith

set_option maxHeartbeats 1600000 in

theorem exists_sigmaTwelve_internal_contraction_binderUniform_in_S
    {H : Section13HatLayers}
    {d Δ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd1 : 1 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ S : BoundingSieve,
      ∀ (C K : ℝ), 2 ≤ K → HasDimensionOneLocalProductBound S K → 0 ≤ C →
      ∀ (D N : ℕ) (s : ℝ) (z : ℕ), D₀ ≤ (D : ℝ) →
      0 < s →
      2 + (ErrorSign.ofDepth N).epsilon ≤ s →
      1 < sourceSigma (D : ℝ) d →
      s ≤ sourceSigma (D : ℝ) d →
      1 < (D : ℝ) →
      2 ≤ (D : ℝ) ^ (1 / s) →
      2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) →
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s) →
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ s →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D) →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) →
        0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) →
        Claim14_13PointwisePremise H N (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) →
      ∃ q : Lemma144StrictFactor,
        q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ) / 2 ∧
        sigmaTwelve S.prodPrimes.primeFactors S.nu
            (fun p => suzukiVProduct S (p : ℝ))
            (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
            (suzukiVProduct S (z : ℝ)) C K Δ N D
            (sourceSigma (D : ℝ) d) s ≤
          sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ *
              sigma12InheritedBudget S H N D z C K d Δ s +
            sigma12EndpointRemainder S H N D z C K d Δ s
              (sourceSigma (D : ℝ) d) ∧
        sigmaTwelve S.prodPrimes.primeFactors S.nu
            (fun p => suzukiVProduct S (p : ℝ))
            (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
            (suzukiVProduct S (z : ℝ)) C K Δ N D
            (sourceSigma (D : ℝ) d) s ≤
          q.ρ * sigma12InheritedBudget S H N D z C K d Δ s +
            sigma12EndpointRemainder S H N D z C K d Δ s
              (sourceSigma (D : ℝ) d) := by
  obtain ⟨D₀, hD₀, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma hH hd1 hΔ0 hΔ1
  refine ⟨D₀, hD₀, ?_⟩
  intro S C K hK hlocal hC D N s z hDlarge hs0 hsLower hσ1 hsσ hD hv2 hw2 hwv hz
    hthreshold hCeil hT h1413
  obtain ⟨_hi, hii, hiii⟩ := h146 (D : ℝ) hDlarge
  let σ : ℝ := sourceSigma (D : ℝ) d
  let a : ℝ := sigma12ContractionMultiplier σ Δ
  let A : ℝ := C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ)
  let B : ℝ := errorEnvelope H N (D : ℝ) d s
  let R : ℝ := (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
      (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ))) * (s / s)
  have h12 := sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
    (S := S) (H := H) (β := (2 : ℝ)) (C := C) (K := K) (d := d) (Δ := Δ)
    (w := (D : ℝ) ^ (1 / σ)) (v := (D : ℝ) ^ (1 / s))
    (s := s) (τ := s) (σ := σ) (N := N) (D := D) (znat := z)
    hH.toSection13HatContract hD hv2 hw2 hwv le_rfl hz rfl rfl
    hthreshold hsσ hK hlocal (by simpa [σ] using hii) hC hΔ0.le
    (by simpa [σ] using hCeil) (by simpa [σ] using hT) (by simpa [σ] using h1413)
  have hint := hiii (ErrorSign.ofDepth N) s hsLower hsσ
  have hintScaled :
      (1 / s) * (∫ t in s..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤ a * B := by
    have hmul := mul_le_mul_of_nonneg_left hint.le (one_div_nonneg.mpr hs0.le)
    calc
      (1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
          (1 / s) * (a * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by
            simpa [σ, a, sigma12ContractionMultiplier] using hmul
      _ = a * ((1 / s) * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by ring
      _ = a * B := by rw [one_div_mul_lambda_eq_errorEnvelope H hs0]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hC (Real.exp_nonneg _)) (suzukiVProduct_pos S (z : ℝ)).le)
      (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
  have hraw :
      sigmaTwelve S.prodPrimes.primeFactors S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ N D σ s ≤
        a * (A * B) + A * R := by
    apply h12.trans
    rw [show C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
        ((Real.log (D : ℝ)) ^ (-Δ) *
          ((1 / s) * (∫ t in s..σ,
            qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
            (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
              (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ))) * (s / s))) =
        A * ((1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) by
            dsimp [A, R]; ring]
    have hinside :
        (1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R ≤
          a * B + R := add_le_add hintScaled (le_refl R)
    calc
      A * ((1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) ≤
          A * (a * B + R) := mul_le_mul_of_nonneg_left hinside hA
      _ = a * (A * B) + A * R := by ring
  obtain ⟨q, hq, haq⟩ := exists_sigma12_sameC_strictFactor hσ1 hΔ1
  have hB : 0 ≤ B := by
    apply errorEnvelope_nonneg H N hD hs0.le
    exact (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hbudget : 0 ≤ A * B := mul_nonneg hA hB
  refine ⟨q, by simpa [σ] using hq, ?_, ?_⟩
  · simpa [σ, a, A, B, R, sigma12InheritedBudget,
      sigma12EndpointRemainder, mul_assoc] using hraw
  · have hρ : a ≤ q.ρ := haq.le
    have hslack : a * (A * B) + A * R ≤ q.ρ * (A * B) + A * R := by
      exact add_le_add (mul_le_mul_of_nonneg_right hρ hbudget) le_rfl
    have hfinal := hraw.trans hslack
    simpa [σ, a, A, B, R, sigma12InheritedBudget,
      sigma12EndpointRemainder, mul_assoc] using hfinal

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedTransportExactRatio

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D z : ℕ} {yr zr d Δ σ C K B0 s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 3 ≤ σ) (hs1 : 1 < s)
    (hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hsmall : (3 : ℝ) ^ d ≤ Real.log (D : ℝ))
    (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
    (hP : 3 ≤ C * Real.exp (Real.sqrt K))
    (hyr : yr = (D : ℝ) ^ (1 / (3 : ℝ)))
    (_hzr : zr = (D : ℝ) ^ (1 / s))
    (hz : z = ⌈zr⌉₊) :
    caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
        suzukiVProduct S (z : ℝ) *
          (K * 3 ^ 2 / (s * Real.log (D : ℝ))) ≤
      B0 + suzukiVProduct S (z : ℝ) *
        (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
          (C * Real.exp (Real.sqrt K)) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by
  have hD1 : 1 < (D : ℝ) := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD
  have hD0 : 0 < (D : ℝ) := zero_lt_one.trans hD1
  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1) hD0 hD
  have hlog : 0 < Real.log (D : ℝ) := zero_lt_one.trans_le hlog1
  have hs : 0 < s := zero_lt_one.trans hs1
  have hσ0 : 0 < σ := by linarith
  have hF : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
  have hNm : (N - 1) % 2 = 0 := by
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
  have hFp : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hlogyr : Real.log yr = (1 / 3 : ℝ) * Real.log (D : ℝ) := by
    rw [hyr, Real.log_rpow hD0]
  have hlogw : Real.log ((D : ℝ) ^ (1 / σ)) = (1 / σ) * Real.log (D : ℝ) := by
    rw [Real.log_rpow hD0]
  have hratio : 1 + K / Real.log yr = 1 + 3 * K / Real.log (D : ℝ) := by
    rw [hlogyr]; field_simp [ne_of_gt hlog]
  have hthree : 3 / s ≤ (3 : ℝ) := by
    simpa using div_le_self (by norm_num : (0 : ℝ) ≤ 3) hs1.le
  have hSigma : caseIIEndpointSigma11 K N (D : ℝ) σ =
      6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / Real.log (D : ℝ) := by
    unfold caseIIEndpointSigma11; rw [hlogw]; field_simp [ne_of_gt hσ0, ne_of_gt hlog]
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let E : ℝ := errorEnvelope H N (D : ℝ) d s
  have hP0 : 0 ≤ P := by positivity
  have hE0 : 0 ≤ E := by linarith
  have hPE : 1 ≤ P * E := by
    have hP3 : 3 ≤ P := by simpa [P] using hP
    calc 1 = 3 * (1 / 3 : ℝ) := by norm_num
      _ ≤ P * E := mul_le_mul hP3 hE (by norm_num) hP0
  have hmain :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 ≤
        P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := by
    rw [hlogyr]
    have hbase : 0 ≤ 9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (K / ((1 / 3 : ℝ) * Real.log (D : ℝ))) * finiteSourceLayer 1 2 N 3 =
          (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) / s := by ring
      _ ≤ 9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ) := div_le_self hbase hs1.le
      _ = 1 * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := by ring
      _ ≤ P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
  have h11 :
      (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ ≤
        P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := by
    rw [hratio, hSigma]
    let X : ℝ := 6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / Real.log (D : ℝ)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hratio_pos : 0 ≤ 1 + 3 * K / Real.log (D : ℝ) := by positivity
    have hbase : 0 ≤ σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) * X ≤ 3 * (1 + 3 * K / Real.log (D : ℝ)) * X := by gcongr
      _ = σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ) := by dsimp [X]; ring
      _ = 1 * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := by ring
      _ ≤ P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
  have hq3eq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log (D : ℝ)) ^ 2 * ((3 : ℝ) / 2) ^ Δ := qD_opposite_three_eq_of_odd hH hN
  have hx0 : 0 ≤ (3 : ℝ) ^ d / Real.log (D : ℝ) := by positivity
  have hx1 : (3 : ℝ) ^ d / Real.log (D : ℝ) ≤ 1 := (div_le_one hlog).2 hsmall
  have hq3 : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 ≤ 4 * ((3 : ℝ) / 2) ^ Δ := by
    rw [hq3eq]
    have hp : 0 ≤ ((3 : ℝ) / 2) ^ Δ := Real.rpow_nonneg (by norm_num) _
    apply mul_le_mul_of_nonneg_right _ hp
    nlinarith [sq_nonneg ((3 : ℝ) ^ d / Real.log (D : ℝ))]
  have hq3nonneg : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by rw [hq3eq]; positivity
  have hqend :
      (3 / s) * (1 + K / Real.log yr) *
          (P * (Real.log (D : ℝ)) ^ (-Δ) *
            (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
                Real.log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) ≤
        P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) := by
    rw [hratio, hlogw]
    unfold caseIIQDRelativeEndpointCoeffSourceLarge
    let X : ℝ := P * (Real.log (D : ℝ)) ^ (-Δ)
    have hX : 0 ≤ X := by dsimp [X, P]; positivity
    have htail : 0 ≤ 6 * K ^ 2 * σ / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) *
          (X * (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
              ((1 / σ) * Real.log (D : ℝ)) * (3 / 3))) =
          (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) * X *
            (6 * K ^ 2 * σ / Real.log (D : ℝ)) * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by field_simp [ne_of_gt hσ0, ne_of_gt hlog]
      _ ≤ 3 * (1 + 3 * K / Real.log (D : ℝ)) * X *
            (6 * K ^ 2 * σ / Real.log (D : ℝ)) * (4 * ((3 : ℝ) / 2) ^ Δ) := by gcongr
      _ = (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * P * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by dsimp [X]; ring
      _ = P * 1 * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by ring
      _ ≤ P * (3 * E) * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by
        have hbase2 : 0 ≤ P * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by positivity
        have h13 : (1 : ℝ) ≤ 3 * E := by
          calc (1 : ℝ) = 3 * (1 / 3 : ℝ) := by norm_num
            _ ≤ 3 * E := mul_le_mul_of_nonneg_left hE (by norm_num)
        nlinarith
      _ = P * E * ((σ * (216 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) := by ring
  have hlog_cancel :
      (Real.log (D : ℝ)) ^ (Δ - 1) * (Real.log (D : ℝ)) ^ (-Δ) =
        (Real.log (D : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlog]
    congr 1
    ring
  have hbracket :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
          (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K ≤
      caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
          P * E * (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
    have hqsplit :
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K =
          caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
            (3 / s) * (1 + K / Real.log yr) *
              (P * (Real.log (D : ℝ)) ^ (-Δ) *
                (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
                    Real.log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) := by
      unfold caseIIEndpointQD caseIIPositiveDeltaIntegralPart P
      ring
    rw [hqsplit]
    have ht :
        P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) +
        P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) +
        P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) =
        P * E * (Real.log (D : ℝ)) ^ (-Δ) * caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
        P * E * (Real.log (D : ℝ)) ^ (-Δ) * (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
      unfold caseIIEndpointRelativeCoeffSourceLarge caseIIAlgebraicEndpointCoeffSourceLarge
      simp only [div_eq_mul_inv]
      rw [← hlog_cancel]
      ring
    linarith [hmain, h11, hqend, ht]
  have hsource :
      K * 3 ^ 2 / (s * Real.log (D : ℝ)) ≤
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
    have hbase : 0 ≤ 9 * K / Real.log (D : ℝ) := by positivity
    calc
      K * 3 ^ 2 / (s * Real.log (D : ℝ)) =
          (9 * K / Real.log (D : ℝ)) / s := by ring
      _ ≤ 9 * K / Real.log (D : ℝ) := div_le_self hbase hs1.le
      _ ≤ P * E * (9 * K / Real.log (D : ℝ)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hPE hbase
      _ ≤ P * E * (27 * K / Real.log (D : ℝ)) := by
        have hPE0 : 0 ≤ P * E := hPE.trans' zero_le_one
        apply mul_le_mul_of_nonneg_left _ hPE0
        have : 9 * K / Real.log (D : ℝ) ≤ 27 * K / Real.log (D : ℝ) := by
          apply (div_le_div_iff_of_pos_right hlog).2
          nlinarith
        exact this
      _ = P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
        calc
          P * E * (27 * K / Real.log (D : ℝ)) =
              P * E * (27 * K) * (Real.log (D : ℝ))⁻¹ := by
                simp only [div_eq_mul_inv]
                ring
          _ = P * E * (27 * K) *
              ((Real.log (D : ℝ)) ^ (Δ - 1) *
                (Real.log (D : ℝ)) ^ (-Δ)) := by rw [hlog_cancel]
          _ = P * E * (Real.log (D : ℝ)) ^ (-Δ) *
              (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by ring
  have hbracket_source :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
          (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K +
        K * 3 ^ 2 / (s * Real.log (D : ℝ)) ≤
      caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K := by
    linarith
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr :=
    suzukiVProduct_natCeil_real_eq S hz
  unfold caseIIRoundedTransportErr
  rw [hVz]
  dsimp [P, E] at hbracket_source ⊢
  simpa only [mul_add, add_assoc, add_left_comm, add_comm] using add_le_add_left
    (mul_le_mul_of_nonneg_left hbracket_source (suzukiVProduct_pos S zr).le) B0

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144RecursiveCoordinateSourceSigma

open scoped Classical BigOperators Interval

open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private noncomputable def wu383_sourceRatio (d x : ℝ) : ℝ :=
  x ^ (1 - 1 / d) / Real.log (Real.log 27 + x)

set_option maxHeartbeats 2000000 in

private noncomputable def wu383_sourceRatioStart (d : ℝ) : ℝ :=
  Real.exp (2 / (1 - 1 / d))

set_option maxHeartbeats 2000000 in

private theorem wu383_sourceRatio_hasDerivAt {d x : ℝ} (hx : 0 < x)
    (hlog : Real.log (Real.log 27 + x) ≠ 0) :
    HasDerivAt (wu383_sourceRatio d)
      ((((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
          Real.log (Real.log 27 + x) -
        x ^ (1 - 1 / d) * (Real.log 27 + x)⁻¹) /
        Real.log (Real.log 27 + x) ^ 2) x := by
  unfold wu383_sourceRatio
  have hinner0 : 0 < Real.log 27 + x := by
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinner : HasDerivAt (fun y : ℝ => Real.log 27 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (Real.log 27)
  have hlogder : HasDerivAt (fun y : ℝ => Real.log (Real.log 27 + y))
      (Real.log 27 + x)⁻¹ x := by
    simpa using hinner.log (ne_of_gt hinner0)
  exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).div hlogder hlog

set_option maxHeartbeats 2000000 in

private theorem wu383_sourceRatio_monotoneOn {d : ℝ} (hd : 1 < d) :
    MonotoneOn (wu383_sourceRatio d) (Set.Ici (wu383_sourceRatioStart d)) := by
  have hb : 0 < 1 - 1 / d := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
    norm_num at h ⊢
    linarith
  have hstart1 : 1 < wu383_sourceRatioStart d := by
    unfold wu383_sourceRatioStart
    exact Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hb)
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    have hx0 : 0 < x := zero_lt_one.trans (hstart1.trans_le hx)
    have hx1 : 1 < x := hstart1.trans_le hx
    have hlog : Real.log (Real.log 27 + x) ≠ 0 := by
      apply ne_of_gt
      apply Real.log_pos
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      linarith
    exact (wu383_sourceRatio_hasDerivAt hx0 hlog).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := (Real.exp_pos _).trans hx
    have hlogne : Real.log (Real.log 27 + x) ≠ 0 := by
      apply ne_of_gt
      apply Real.log_pos
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      have hx1 : 1 < x := hstart1.trans hx
      linarith
    exact (wu383_sourceRatio_hasDerivAt hx0 hlogne).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := (Real.exp_pos _).trans hx
    have hinner0 : 0 < Real.log 27 + x := by
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      positivity
    have hlogpos : 0 < Real.log (Real.log 27 + x) := by
      apply Real.log_pos
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      have hx1 : 1 < x := hstart1.trans hx
      linarith
    have hderiv := wu383_sourceRatio_hasDerivAt (d := d) hx0 (ne_of_gt hlogpos)
    rw [hderiv.deriv]
    have hstart : wu383_sourceRatioStart d < x := hx
    have hlogx : 2 / (1 - 1 / d) < Real.log x := by
      rw [← Real.log_exp (2 / (1 - 1 / d))]
      exact Real.strictMonoOn_log (Real.exp_pos _) hx0 hstart
    have hloginner : Real.log x ≤ Real.log (Real.log 27 + x) := by
      have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
      exact Real.log_le_log hx0 (by linarith)
    have hbig : 1 ≤ (1 - 1 / d) * Real.log (Real.log 27 + x) := by
      have : 2 < (1 - 1 / d) * Real.log (Real.log 27 + x) := by
        have := lt_of_lt_of_le hlogx hloginner
        simpa [mul_comm] using (div_lt_iff₀ hb).mp this
      linarith
    have hfrac : x / (Real.log 27 + x) ≤ 1 := by
      apply (div_le_one hinner0).2
      have : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
      linarith
    have hpowpos : 0 < x ^ (1 - 1 / d - 1) := Real.rpow_pos_of_pos hx0 _
    have hpow : x ^ (1 - 1 / d) = x ^ (1 - 1 / d - 1) * x := by
      rw [Real.rpow_sub_one (ne_of_gt hx0)]
      field_simp
    rw [hpow]
    have hnum : 0 ≤
        ((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
              Real.log (Real.log 27 + x) -
          (x ^ (1 - 1 / d - 1) * x) *
              (Real.log 27 + x)⁻¹ := by
      rw [show ((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
              Real.log (Real.log 27 + x) -
          (x ^ (1 - 1 / d - 1) * x) * (Real.log 27 + x)⁻¹ =
          x ^ (1 - 1 / d - 1) *
            ((1 - 1 / d) * Real.log (Real.log 27 + x) -
              x / (Real.log 27 + x)) by ring]
      exact mul_nonneg hpowpos.le (sub_nonneg.mpr (hfrac.trans hbig))
    exact div_nonneg hnum (sq_nonneg _)

set_option maxHeartbeats 2000000 in

private theorem wu383_sourceSigma_log_form {X d : ℝ} (hX : 0 < X) :
    sourceSigma X d =
      (Real.log X) ^ (1 / d) * Real.log (Real.log 27 + Real.log X) := by
  unfold sourceSigma
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hX)]

set_option maxHeartbeats 2000000 in

private theorem wu383_sourceRatio_mul_sourceSigma {X d : ℝ}
    (hd : 1 < d) (hX : 1 < X)
    (hloglog : 0 < Real.log (Real.log 27 + Real.log X)) :
    wu383_sourceRatio d (Real.log X) * sourceSigma X d = Real.log X := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hden : Real.log (Real.log 27 + Real.log X) ≠ 0 := ne_of_gt hloglog
  rw [wu383_sourceRatio, wu383_sourceSigma_log_form (zero_lt_one.trans hX)]
  field_simp [hden]
  have hd0 : d ≠ 0 := ne_of_gt (zero_lt_one.trans hd)
  have he : (d - 1) / d + 1 / d = 1 := by
    field_simp
    ring
  rw [← Real.rpow_add hlogX, he, Real.rpow_one]

set_option maxHeartbeats 2000000 in

theorem recursiveCoordinate_le_quotient_sourceSigma
    {d : ℝ} (hd : 1 < d) {D p : ℕ}
    (hD : (Real.exp (wu383_sourceRatioStart d)) ^ 2 ≤ (D : ℝ))
    (hp : p.Prime) {s : ℝ} (hs : 2 ≤ s)
    (hlower : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ))
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hstart0 : 0 < wu383_sourceRatioStart d := by
    unfold wu383_sourceRatioStart
    positivity
  have hD1R : (1 : ℝ) < (D : ℝ) := by
    have : 1 < (Real.exp (wu383_sourceRatioStart d)) ^ 2 := by
      have := Real.one_lt_exp_iff.mpr hstart0
      nlinarith
    exact this.trans_le hD
  have hD0 : 0 < D := by exact_mod_cast (zero_lt_one.trans hD1R)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := hD1R.le
  have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hupper.trans_le hrootOrder
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  let q : ℕ := D ⌈/⌉ p
  have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
  have hpq : p < q := by
    dsimp [q]
    nlinarith [hmul.1]
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hqD : q ≤ D := by
    dsimp [q]
    apply (ceilDiv_le_iff_le_mul hp0).2
    nlinarith
  have hDqSquare : D < q ^ 2 := by
    calc
      D ≤ q * p := by simpa [q] using hmul.1
      _ < q * q := (Nat.mul_lt_mul_left hq0).2 hpq
      _ = q ^ 2 := by ring
  have hqStartR : Real.exp (wu383_sourceRatioStart d) < (q : ℝ) := by
    have hqSquareR : (D : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast hDqSquare
    nlinarith [sq_nonneg ((q : ℝ) - Real.exp (wu383_sourceRatioStart d))]
  have hlogqStart : wu383_sourceRatioStart d < Real.log (q : ℝ) := by
    rw [← Real.log_exp (wu383_sourceRatioStart d)]
    exact Real.strictMonoOn_log (Real.exp_pos _) hqR hqStartR
  have hlogOrder : Real.log (q : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log hqR (by exact_mod_cast hqD)
  have hloglogq : 0 < Real.log (Real.log 27 + Real.log (q : ℝ)) := by
    apply Real.log_pos
    have hstart1 : 1 < wu383_sourceRatioStart d := by
      unfold wu383_sourceRatioStart
      exact Real.one_lt_exp_iff.mpr (by
        have hb : 0 < 1 - 1 / d := by
          have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
          norm_num at h ⊢
          linarith
        positivity)
    have hlog27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hloglogD : 0 < Real.log (Real.log 27 + Real.log (D : ℝ)) := by
    apply hloglogq.trans_le
    apply Real.log_le_log _ (add_le_add_right hlogOrder _)
    have hlog27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith only [hlog27, hlogqStart, hstart0]
  have hmono : wu383_sourceRatio d (Real.log (q : ℝ)) ≤
      wu383_sourceRatio d (Real.log (D : ℝ)) :=
    wu383_sourceRatio_monotoneOn hd hlogqStart.le
      (hlogqStart.le.trans hlogOrder) hlogOrder
  have hsigDpos : 0 < sourceSigma (D : ℝ) d := by
    rw [wu383_sourceSigma_log_form (by positivity)]
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos hD1R) _) hloglogD
  have hcarrierLog : Real.log (D : ℝ) / sourceSigma (D : ℝ) d ≤
      Real.log (p : ℝ) := by
    have h := Real.log_le_log
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (D : ℝ)) _) hlower
    rw [Real.log_rpow (by positivity)] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  have hratioD : wu383_sourceRatio d (Real.log (D : ℝ)) =
      Real.log (D : ℝ) / sourceSigma (D : ℝ) d := by
    apply (eq_div_iff (ne_of_gt hsigDpos)).2
    exact wu383_sourceRatio_mul_sourceSigma hd hD1R hloglogD
  have hratioLog : wu383_sourceRatio d (Real.log (q : ℝ)) ≤ Real.log (p : ℝ) := by
    rw [hratioD] at hmono
    exact hmono.trans hcarrierLog
  have hsigqpos : 0 < sourceSigma (q : ℝ) d := by
    rw [wu383_sourceSigma_log_form hqR]
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by
      exact_mod_cast (show 1 < q by omega)) ) _) hloglogq
  have hproduct : Real.log (q : ℝ) ≤
      Real.log (p : ℝ) * sourceSigma (q : ℝ) d := by
    rw [← wu383_sourceRatio_mul_sourceSigma hd (by
      exact_mod_cast (show 1 < q by omega)) hloglogq]
    exact mul_le_mul_of_nonneg_right hratioLog hsigqpos.le
  unfold recursiveCoordinate
  dsimp [q] at hproduct ⊢
  exact (div_le_iff₀ hlogp).2 (by simpa [mul_comm] using hproduct)

set_option maxHeartbeats 2000000 in

theorem eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
    {d : ℝ} (hd : 1 < d) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (s : ℝ), 2 ≤ s →
      ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        recursiveCoordinate D p ≤
          sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (Real.exp (wu383_sourceRatioStart d))
  filter_upwards [eventually_ge_atTop (M ^ 2)] with D hD
  intro S s hs p hpCarrier
  have hp' := Finset.mem_filter.mp hpCarrier
  apply recursiveCoordinate_le_quotient_sourceSigma hd
  · have hcast : (M : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hD
    have hstart0 : 0 < Real.exp (wu383_sourceRatioStart d) := Real.exp_pos _
    nlinarith
  · exact Nat.prime_of_mem_primeFactors hp'.1
  · exact hs
  · exact hp'.2.1
  · exact hp'.2.2

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIErrorTransportUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

def CaseIIErrorEnvelopeTransport
    (S : BoundingSieve) (H : Section13HatLayers) (N D : ℕ) (d : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D (sourceSigma (D : ℝ) d) 3,
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
        (recursiveCoordinate D p) ≤
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
        (inheritedCoordinate D p)

set_option maxHeartbeats 2000000 in

theorem caseII_cubic_carrier_quotient_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp'.1).1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D by nlinarith)
  have hrootOrder : (D : ℝ) ^ (1 / (3 : ℝ)) ≤
      (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) (by norm_num)
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hp'.2.2.trans_le hrootOrder
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  by_cases hminp : Dmin ≤ p
  · calc
      Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
      _ = p ^ 2 := by ring
      _ ≤ D := Nat.le_of_lt hsquare
  · have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
    calc
      Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
      _ = Dmin ^ 2 := by ring
      _ ≤ D := hD

set_option maxHeartbeats 2000000 in

theorem eventually_caseII_errorEnvelope_transport_uniform_in_S
    (H : Section13HatLayers) {d : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
      Odd N → 1 < s → s ≤ 3 →
      (∀ p ∈ sigmaOneCarrier
          (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
          D (sourceSigma (D : ℝ) d) 3,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
        recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
      CaseIIErrorEnvelopeTransport S H N D d := by
  obtain ⟨D146, hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      (H := H) (d := d) (Δ := (1 / 2 : ℝ)) hH hd1 (by norm_num) (by norm_num)
  let C : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let A : ℝ := max D146 (Real.exp (3 * C))
  obtain ⟨Dmin, hDminA⟩ := exists_nat_gt A
  have hA1 : 1 < A := hD146.trans_le (le_max_left _ _)
  have hDmin2 : 2 ≤ Dmin := by
    have : (1 : ℝ) < (Dmin : ℝ) := hA1.trans hDminA
    exact_mod_cast this
  filter_upwards
    [eventually_ge_atTop (Dmin ^ 2),
      eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1]
    with D hD hrecursiveUpper
  intro S N s _hN _hs1 _hs3 hdomains p hpCarrier
  have hpFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) 3 := by
    have hp := hpCarrier
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2.1, hp.2.2⟩
  have hpSupport : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hpFull).1
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpSupport
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hp0 : 0 < p := hpPrime.pos
  have hscale := caseII_cubic_carrier_quotient_scale (d := d) S hDmin2 hD
  have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
    ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
  have h2pD : 2 * p ≤ D :=
    (Nat.mul_le_mul_right p hDmin2).trans (hscale p hpCarrier)
  have hD146A : D146 ≤ A := le_max_left _ _
  have hD146min : D146 ≤ (Dmin : ℝ) :=
    hD146A.trans (le_of_lt hDminA)
  have hD146q : D146 ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    exact hD146min.trans (by exact_mod_cast hqThreshold)
  have hi : Claim14_6_MonotoneLambdaPremise H
      ((D ⌈/⌉ p : ℕ) : ℝ) d
      (sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) :=
    (h146 ((D ⌈/⌉ p : ℕ) : ℝ) hD146q).1
  have hq1 : 1 < ((D ⌈/⌉ p : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < D ⌈/⌉ p by omega)
  have hExpA : Real.exp (3 * C) ≤ A := le_max_right _ _
  have hExpq : Real.exp (3 * C) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hExpA.trans ((le_of_lt hDminA).trans (by exact_mod_cast hqThreshold))
  have hlogLarge : 3 * C ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).2 hExpq
  have hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤
      (1 / 3 : ℝ) * Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    dsimp [C] at hlogLarge ⊢
    nlinarith
  exact errorEnvelope_coordinate_transport_full hH.toSection13HatContract
    (zero_le_one.trans hd1.le) hq1 hlarge hi
    (hdomains p hpCarrier).1 (coordinate_bounds hp2 h2pD).1
    (hrecursiveUpper S 3 (by norm_num) p hpFull)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIRawRoundedTransportRefactor

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

theorem caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y : ℕ} {β σ C C1 K ΘK Δ d B0 : ℝ}
    (hH : Section13HatContract H β)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (β + 1))⌉₊)
    (_hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (hβ1σ : β + 1 ≤ σ)
    (hD : 1 < (D : ℝ))
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (β + 1)))
    (hy2 : 2 ≤ (y : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (β + 1)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime β (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ (β + 1),
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ (β + 1),
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      β C K Δ N D σ (β + 1))
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ β + 1)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ : 0 ≤ Δ)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
      B0 +
        (suzukiVProduct S y *
            (finiteSourceLayer 1 β N (β + 1) +
              (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) β /
                Real.log ((D : ℝ) ^ (1 / σ))) * ((β + 1) / (β + 1))) +
          C * Real.exp (Real.sqrt K) * suzukiVProduct S y *
            (Real.log (D : ℝ)) ^ (-Δ) *
            ((1 / (β + 1)) * (∫ t in (β + 1)..σ,
                qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
              (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
                  (D : ℝ) d Δ (β + 1) /
                Real.log ((D : ℝ) ^ (1 / σ))) *
                  ((β + 1) / (β + 1)))) := by
  classical
  let s : ℝ := β + 1
  let r : ℝ := (D : ℝ) ^ (1 / s)
  let support := suzukiSupportedBelow S y
  let Tsrc : ℕ → ℕ → ℕ → ℝ := fun n D' p =>
    ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p
  have hτ : caseITau (D : ℝ) s = s :=
    caseITau_eq_beta_add_one_of_log_threshold hH.beta_gt_one hD hDlarge
  have hry : r ≤ (y : ℝ) :=
    (Nat.le_ceil r).trans_eq (congrArg Nat.cast hyceil).symm
  have hsdom : s ∈ KappaOneModel.parityDomain β N := by
    simp only [KappaOneModel.parityDomain, Nat.odd_iff.mp hN, ite_eq_left, Set.mem_Ioi]
    dsimp [s]
    linarith
  have hNm1mod : (N - 1) % 2 = 0 := by
    have hmod := Nat.odd_iff.mp hN
    omega
  have hsm1dom : s - 1 ∈ KappaOneModel.parityDomain β (N - 1) := by
    simp [KappaOneModel.parityDomain, hNm1mod, s]


  have hSource : ∀ p ∈ sigmaOneCarrier support D σ s,
      finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpSupport, hpw, hpr⟩
    have hceil := hCeilFull p (Finset.mem_filter.mp hpSupport).1 hpw hpr
    exact finiteSourceLayer_recursive_le_inherited hH.beta_gt_one (N - 1) D p
      hceil.1 hceil.2 (hSourceDomain p hp).1 (hSourceDomain p hp).2
  have hIHsource := naturalCeilContract_to_sourceCoordinate support Tsrc
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    β C K Δ N D σ s (fun p _ => (suzukiVProduct_pos S (p : ℝ)).le)
    hC hlog hSource hErrorTransport hIH
  have h14 := equation14_10_finset_assembly support S.nu
    (fun p => suzukiVProduct S p) Tsrc
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S y) β C K Δ N D σ s
    (ne_of_gt (suzukiVProduct_pos S y)) hnu hIHsource
  have hMiddle :=
    sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
      (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
      (s := s) (τ := s) (σ := σ) (N := N) (D := D) (z := y)
      hH hsdom hsm1dom le_rfl hβ1σ hD hy2 hroot2 hroot2 hw2
      hwy le_rfl hyceil hErrorThreshold hK hlocal hClaim14_6_ii hC hΔ
      hCeilFull hT hClaim14_13

  rw [← sigmaTwelve_supportedBelow_eq_full S
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S y) C K Δ N D y σ s hry] at hMiddle


  have hLow : support.filter (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
      suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊ := by
    dsimp [support]
    rw [hyceil, suzukiSupportedBelow_ceil_real, suzukiSupportedBelow_ceil_real,
      Finset.filter_filter]
    exact Finset.filter_congr fun p _ =>
      ⟨And.right, fun hp => ⟨hp.trans_le hwy, hp⟩⟩
  have hHigh : support.filter (fun p : ℕ => ¬ (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
      sigmaOneCarrier support D σ s := by
    apply Finset.filter_congr
    intro p hp
    have hpr := (nat_lt_of_eq_ceil_iff hyceil).mp (Finset.mem_filter.mp hp).2
    exact ⟨fun hpw => ⟨le_of_not_gt hpw, hpr⟩, fun hpw => not_lt.mpr hpw.1⟩
  rw [suzukiSourceParitySum_recurrence_of_odd_of_supported_cube S hN hycube,
    ← Finset.sum_filter_add_sum_filter_not support
      (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)), hLow, hHigh]
  apply add_le_add (hEndpoint (claim14_5_sigma_endpoint_regime (by linarith)))
  change sigmaOne support S.nu Tsrc N D σ s ≤ _
  simpa [s] using h14.trans hMiddle

set_option maxHeartbeats 3000000 in

theorem caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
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
    (hΔ0 : 0 ≤ Δ)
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
    (hs : 0 < s) (hs3 : s ≤ 3)
    (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
        caseIIRoundedTransportErr S H N (D : ℝ)
          ((D : ℝ) ^ (1 / (3 : ℝ))) ((D : ℝ) ^ (1 / s))
          d Δ σ C K B0 s +
        suzukiVProduct S (z : ℝ) * (9 * K / (s * Real.log (D : ℝ))) := by
  let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let zr : ℝ := (D : ℝ) ^ (1 / s)
  have hDone : 1 < (D : ℝ) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hF : 0 ≤ finiteSourceLayer 1 2 N 3 :=
    caseII_finiteSourceLayer_three_nonneg hN
  have hSigma11 : 0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ :=
    caseIIEndpointSigma11_nonneg hN hw2
  have hQD : 0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K :=
    caseIIEndpointQD_nonneg hH hDone h3σ hw2 hC
  have hcaseIRaw :=
    caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y)
      (β := (2 : ℝ)) (σ := σ) (C := C) (C1 := C1) (K := K)
      (ΘK := ΘK) (Δ := Δ) (d := d) (B0 := B0)
      hH hN hN2 hycube (by convert hyceil using 1; norm_num) hyDhalf
      (by norm_num at h3σ ⊢; exact h3σ) hDone
      (by norm_num at hDlarge ⊢; exact hDlarge)
      (by convert hwy using 1; norm_num) hy2
      (by convert hyr2 using 1; norm_num) hw2 hEndpoint
      (by norm_num at hnu ⊢; exact hnu) hC
      (by norm_num at hlog ⊢; exact hlog)
      (by norm_num at hSourceDomain ⊢; exact hSourceDomain)
      (by norm_num at hErrorTransport ⊢; exact hErrorTransport)
      (by norm_num at hIH ⊢; exact hIH)
      (by norm_num at hErrorThreshold ⊢; exact hErrorThreshold) hK hlocal
      hClaim14_6_ii hΔ0
      (by convert hCeilFull using 1; norm_num)
      (by convert hT using 1; norm_num)
      (by convert hClaim14_13 using 1; norm_num)
  have hVy : suzukiVProduct S (y : ℝ) = suzukiVProduct S yr := by
    exact suzukiVProduct_natCeil_eq S (by simpa [yr] using hyceil)
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr := by
    exact suzukiVProduct_natCeil_eq S (by simpa [zr] using hzceil)
  have hcaseI :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        B0 + suzukiVProduct S yr *
          (finiteSourceLayer 1 2 N 3 + caseIIEndpointSigma11 K N (D : ℝ) σ) +
          suzukiVProduct S yr * caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
    rw [← hVy]
    convert hcaseIRaw using 1;
      simp only [caseIIEndpointSigma11, caseIIEndpointQD]; ring
  have hVratio : suzukiVProduct S yr ≤
      suzukiVProduct S zr * (Real.log zr / Real.log yr) *
        (1 + K / Real.log yr) := by
    have hratio := hlocal yr zr (by simpa [yr] using hyr2)
      (by simpa [yr, zr] using hyrzr)
    have hprod : suzukiVProduct S yr =
        suzukiVProduct S zr * suzukiLocalRatio S yr zr := by
      classical
      let A := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < yr)
      let B := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => yr ≤ (p : ℝ) ∧ (p : ℝ) < zr)
      let Cset := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < zr)
      have hdisj : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro p hpA hpB
        simp only [A, B, mem_filter] at hpA hpB
        linarith [hpA.2, hpB.2.1]
      have hunion : A ∪ B = Cset := by
        ext p
        simp only [A, B, Cset, Finset.mem_union, mem_filter]
        constructor
        · rintro (hpA | hpB)
          · exact ⟨hpA.1, hpA.2.trans_le (by simpa [yr, zr] using hyrzr)⟩
          · exact ⟨hpB.1, hpB.2.2⟩
        · intro hpC
          by_cases hp : (p : ℝ) < yr
          · exact Or.inl ⟨hpC.1, hp⟩
          · exact Or.inr ⟨hpC.1, le_of_not_gt hp, hpC.2⟩
      have hBne : (∏ p ∈ B, (1 - S.nu p)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        have hpP : p ∈ S.prodPrimes.primeFactors :=
          (mem_filter.mp hp).1
        exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p
          (Nat.prime_of_mem_primeFactors hpP)
          (Nat.mem_primeFactors.mp hpP).2.1))
      unfold suzukiVProduct suzukiLocalRatio
      change (∏ p ∈ A, (1 - S.nu p)) =
        (∏ p ∈ Cset, (1 - S.nu p)) *
          ∏ p ∈ B, (1 - S.nu p)⁻¹
      rw [← hunion, Finset.prod_union hdisj]
      rw [Finset.prod_inv_distrib]
      field_simp [hBne]
    rw [hprod]
    simpa [suzukiLocalRatio, mul_assoc] using
      (mul_le_mul_of_nonneg_left hratio (suzukiVProduct_pos S zr).le)
  have hlogRatio : Real.log zr / Real.log yr = 3 / s := by
    exact caseII_log_ratio_of_power_identities
      (D := (D : ℝ)) (y := yr) (z := zr) hD hs (by simp [yr]) (by simp [zr])
  rw [hlogRatio] at hVratio
  have hmain := mul_le_mul_of_nonneg_right hVratio hF
  have h11 := mul_le_mul_of_nonneg_right hVratio hSigma11
  have hq := mul_le_mul_of_nonneg_right hVratio hQD
  have hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
          caseIIRoundedTransportErr S H N (D : ℝ) yr zr
            d Δ σ C K B0 s := by
    unfold caseIIRoundedTransportErr
    calc
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
          B0 + suzukiVProduct S yr * finiteSourceLayer 1 2 N 3 +
            suzukiVProduct S yr * caseIIEndpointSigma11 K N (D : ℝ) σ +
            suzukiVProduct S yr *
              caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
        nlinarith [hcaseI]
      _ ≤ B0 +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) * finiteSourceLayer 1 2 N 3 +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) * caseIIEndpointSigma11 K N (D : ℝ) σ +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) *
              caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
        gcongr
      _ = suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
          (B0 + suzukiVProduct S zr *
            ((3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
              (3 / s) * (1 + K / Real.log yr) *
                caseIIEndpointSigma11 K N (D : ℝ) σ +
              (3 / s) * (1 + K / Real.log yr) *
                caseIIEndpointQD H N (D : ℝ) d Δ σ C K)) := by ring
  have hfinal := caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
    S hN hD hs hs3 (by linarith) hyz hyLower hyUpper hzceil hzr2 hlocal hendpoint
  simpa [yr, zr] using hfinal

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointFinal

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

def Lemma144EvenEndpointMovingIH
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (n Dmin : ℕ) : Prop :=
  ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 n →
      x ≤ sourceSigma (D : ℝ) d →
      (D : ℝ) ^ (1 / x) = (z : ℝ) →
      suzukiActualT S n D z ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 2 n x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H n (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 2000000 in

def CaseIEvenEndpointSigma11Edge (S : BoundingSieve) (M D : ℕ) (K σ : ℝ) : Prop :=
  sigmaEleven (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) S.nu
      (fun p => suzukiVProduct S p)
      (suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) 2 M D σ 2 ≤
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      finiteSourceLayer 1 2 M 2 +
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
        Real.log ((D : ℝ) ^ (1 / σ)))

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma11EvenEndpoint

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

theorem finiteSourceLayer_continuousOn_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    ContinuousOn (finiteSourceLayer 1 β N) (KappaOneModel.closedDomain β N) := by
  classical
  unfold finiteSourceLayer
  apply continuousOn_finsetSum
  intro n hn
  by_cases hpar : n % 2 = N % 2
  · simp only [hpar, ite_true]
    have hclosed : KappaOneModel.closedDomain β n =
        KappaOneModel.closedDomain β N := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      rw [hpar]
    have hreg := (KappaOneModel.regular hβ n).continuous
    rw [hclosed] at hreg
    exact hreg.congr fun s _ =>
      (KappaOneModel.layer_eq_suzukiLayer β n s).symm
  · simpa only [hpar, ite_false] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)

set_option maxHeartbeats 2000000 in

private theorem wu400_finiteSourceLayer_nonneg_on_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) {s : ℝ}
    (hs : s ∈ KappaOneModel.closedDomain β N) :
    0 ≤ finiteSourceLayer 1 β N s := by
  classical
  unfold finiteSourceLayer
  apply Finset.sum_nonneg
  intro n hn
  by_cases hpar : n % 2 = N % 2
  · simp only [hpar, ite_true]
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    apply (KappaOneModel.regular hβ n).nonneg s
    unfold KappaOneModel.closedDomain KappaOneModel.eps at hs ⊢
    simpa [hpar] using hs
  · simp [hpar]

set_option maxHeartbeats 2000000 in

private theorem wu400_finiteSourceLayer_weighted_antitoneOn_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (fun s => s * finiteSourceLayer 1 β N s)
      (KappaOneModel.closedDomain β N) := by
  classical
  intro s hs t ht hst
  unfold finiteSourceLayer
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hpar : n % 2 = N % 2
  · simp only [hpar, ite_true]
    rw [← KappaOneModel.layer_eq_suzukiLayer,
      ← KappaOneModel.layer_eq_suzukiLayer]
    apply (KappaOneModel.regular hβ n).weighted_antitone
    · unfold KappaOneModel.closedDomain KappaOneModel.eps at hs ⊢
      simpa [hpar] using hs
    · unfold KappaOneModel.closedDomain KappaOneModel.eps at ht ⊢
      simpa [hpar] using ht
    · exact hst
  · simp [hpar]

set_option maxHeartbeats 2000000 in

private theorem wu400_finiteSourceLayer_antitoneOn_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (finiteSourceLayer 1 β N)
      (KappaOneModel.closedDomain β N) := by
  intro s hs t ht hst
  have hweighted := wu400_finiteSourceLayer_weighted_antitoneOn_closedDomain hβ N
    hs ht hst
  have hnonneg := wu400_finiteSourceLayer_nonneg_on_closedDomain hβ N ht
  have hspos := KappaOneModel.closedDomain_pos hβ hs
  have hscale : s * finiteSourceLayer 1 β N t ≤
      t * finiteSourceLayer 1 β N t :=
    mul_le_mul_of_nonneg_right hst hnonneg
  nlinarith

set_option maxHeartbeats 2000000 in

private noncomputable def wu400_sigma11EvenEndpointClamp
    (M : ℕ) (t : ℝ) : ℝ :=
  finiteSourceLayer 1 2 (M - 1) (max 1 (t - 1))

set_option maxHeartbeats 2000000 in

private theorem wu400_sigma11EvenEndpointClamp_eq_of_two_le
    (M : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    wu400_sigma11EvenEndpointClamp M t =
      finiteSourceLayer 1 2 (M - 1) (t - 1) := by
  simp [wu400_sigma11EvenEndpointClamp, max_eq_right (by linarith : 1 ≤ t - 1)]

set_option maxHeartbeats 2000000 in

private theorem wu400_sigma11EvenEndpointClamp_conditions
    {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) {σ : ℝ} (_hσ : 2 ≤ σ) :
    Continuous (wu400_sigma11EvenEndpointClamp M) ∧
      (∀ t ∈ Set.Icc (2 : ℝ) σ, 0 ≤ wu400_sigma11EvenEndpointClamp M t) ∧
      AntitoneOn (fun t => wu400_sigma11EvenEndpointClamp M t * t)
        (Set.Icc (2 : ℝ) σ) := by
  have hpred : (M - 1) % 2 = 1 := by
    have hm : M % 2 = 0 := Nat.even_iff.mp hM
    omega
  have hmap : ∀ t : ℝ, max 1 (t - 1) ∈
      KappaOneModel.closedDomain 2 (M - 1) := by
    intro t
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [hpred, Nat.cast_one, Set.mem_Ici]
    norm_num
  have hcont : Continuous (wu400_sigma11EvenEndpointClamp M) := by
    unfold wu400_sigma11EvenEndpointClamp
    apply (finiteSourceLayer_continuousOn_closedDomain (by norm_num) (M - 1)).comp_continuous
      (continuous_const.max (continuous_id.sub continuous_const))
    exact hmap
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [wu400_sigma11EvenEndpointClamp_eq_of_two_le M ht.1]
    apply wu400_finiteSourceLayer_nonneg_on_closedDomain (by norm_num) (M - 1)
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    exact ht.1
  · intro x hx y hy hxy
    change wu400_sigma11EvenEndpointClamp M y * y ≤ wu400_sigma11EvenEndpointClamp M x * x
    rw [wu400_sigma11EvenEndpointClamp_eq_of_two_le M hx.1,
      wu400_sigma11EvenEndpointClamp_eq_of_two_le M hy.1]
    have hxdom : x - 1 ∈ KappaOneModel.closedDomain 2 (M - 1) := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [hpred, Nat.cast_one, Set.mem_Ici]
      linarith [hx.1]
    have hydom : y - 1 ∈ KappaOneModel.closedDomain 2 (M - 1) := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [hpred, Nat.cast_one, Set.mem_Ici]
      linarith [hy.1]
    have hw := wu400_finiteSourceLayer_weighted_antitoneOn_closedDomain
      (by norm_num) (M - 1) hxdom hydom (by linarith : x - 1 ≤ y - 1)
    have hu := wu400_finiteSourceLayer_antitoneOn_closedDomain
      (by norm_num) (M - 1) hxdom hydom (by linarith : x - 1 ≤ y - 1)
    nlinarith

set_option maxHeartbeats 2000000 in

theorem sigma11_finiteSourceLayer_lemma8_7_even_endpoint
    {S : BoundingSieve} {D z v w σ K : ℝ} {M : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M)
    (hσ : 2 ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / (2 : ℝ)))
    (hv : v = D ^ (1 / (2 : ℝ)))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
      (1 / (2 : ℝ)) *
          (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
          Real.log w) := by
  let H : ℝ → ℝ := wu400_sigma11EvenEndpointClamp M
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    wu400_sigma11EvenEndpointClamp_conditions hM hM2 hσ
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hcoord : ∀ x ∈ Set.Icc w v,
      Real.log D / Real.log x ∈ Set.Icc (2 : ℝ) σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD (by norm_num) hσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show H (Real.log D / Real.log p) =
        finiteSourceLayer 1 2 (M - 1) (Real.log D / Real.log p - 1) by
      exact wu400_sigma11EvenEndpointClamp_eq_of_two_le M ht.1]
  have hint : (∫ t in (2 : ℝ)..σ, H t) =
      ∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hσ]
    intro t ht
    exact wu400_sigma11EvenEndpointClamp_eq_of_two_le M ht.1
  have hH2 : wu400_sigma11EvenEndpointClamp M 2 =
      finiteSourceLayer 1 2 (M - 1) 1 := by
    norm_num [wu400_sigma11EvenEndpointClamp]
  rw [hprime, hint, hH2] at h87
  norm_num at h87 ⊢
  simpa only [mul_one] using h87

set_option maxHeartbeats 2000000 in

private theorem wu400_one_step_closed_predecessor
    {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hsdom : s ∈ KappaOneModel.parityDomain β n)
    (hτclosed : τ - 1 ∈ KappaOneModel.closedDomain β (n - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
    (1 / s) * (∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
      suzukiLayer 1 β n s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let f : ℝ → ℝ := fun t => suzukiLayer 1 β (k + 1) (t - 1)
  let a : ℝ := recursionLower β s (k + 2)
  let b : ℝ := β + (k + 2 : ℕ)
  have hspos : 0 < s := KappaOneModel.closedDomain_pos hβ
    (KappaOneModel.parityDomain_subset_closedDomain β (k + 2) hsdom)
  have hpred : k + 2 - 1 = k + 1 := by omega
  rw [hpred] at hτclosed
  have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
    unfold KappaOneModel.closedDomain at hτclosed
    simp only [Set.mem_Ici] at hτclosed
    have he := KappaOneModel.eps_succ_succ_add k
    have heR : (KappaOneModel.eps (k + 2) : ℝ) +
        KappaOneModel.eps (k + 1) = 1 := by exact_mod_cast he
    linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    exact (KappaOneModel.lower_mem β s (k + 2)).2
  have hthra : β + KappaOneModel.eps (k + 2) ≤ a := by
    dsimp [a]
    exact (KappaOneModel.lower_mem β s (k + 2)).1
  have haτ : a ≤ τ := by
    dsimp [a]
    calc
      recursionLower β s (k + 2) ≤ max s (β + KappaOneModel.eps (k + 2)) :=
        min_le_left _ _
      _ ≤ τ := max_le hsτ hthreshold
  have hmodelcont : ContinuousOn
      (fun t : ℝ => KappaOneModel.layer β (k + 1) (t - 1))
      (Set.Icc a (max b σ)) := by
    apply (KappaOneModel.regular hβ (k + 1)).continuous.comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact KappaOneModel.shifted_mem_previous (hthra.trans ht.1)
  have hfcont : ContinuousOn f (Set.Icc a (max b σ)) := by
    apply hmodelcont.congr
    intro t ht
    exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm
  have hfnonneg : ∀ t ∈ Set.Icc a (max b σ), 0 ≤ f t := by
    intro t ht
    rw [show f t = KappaOneModel.layer β (k + 1) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm]
    exact (KappaOneModel.regular hβ (k + 1)).nonneg _
      (KappaOneModel.shifted_mem_previous (hthra.trans ht.1))
  have hfullint : IntervalIntegrable f MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfcont.mono (Set.Icc_subset_Icc_right (le_max_left _ _))
  have hrhs_nonneg : 0 ≤ suzukiLayer 1 β (k + 2) s := by
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    exact KappaOneModel.nonneg_on_parityDomain hβ (k + 2) s hsdom
  by_cases hτb : τ ≤ b
  · have hmain : (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := by
      by_cases hσb : σ ≤ b
      · apply intervalIntegral.integral_mono_interval haτ hτσ hσb
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          apply hfnonneg t
          exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
        · exact hfullint
      · have hbσ : b ≤ σ := le_of_not_ge hσb
        have hτb_int : IntervalIntegrable f MeasureTheory.volume τ b := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hτb]
          exact hfcont.mono (by
            intro t ht
            exact ⟨haτ.trans ht.1, ht.2.trans (le_max_left _ _)⟩)
        have hbσ_int : IntervalIntegrable f MeasureTheory.volume b σ := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hbσ]
          exact hfcont.mono (by
            intro t ht
            exact ⟨hab.trans ht.1, ht.2.trans (le_max_right _ _)⟩)
        have hsuffix : (∫ t in b..σ, f t) = 0 := by
          calc
            (∫ t in b..σ, f t) = ∫ _t in b..σ, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              rw [Set.uIcc_of_le hbσ]
              intro t ht
              dsimp [f, b]
              apply suzukiLayer_eq_zero_of_le
              have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
                push_cast
                ring
              dsimp [b] at ht
              rw [hcast] at ht
              linarith [ht.1]
            _ = 0 := intervalIntegral.integral_zero
        rw [← intervalIntegral.integral_add_adjacent_intervals hτb_int hbσ_int,
          hsuffix, add_zero]
        apply intervalIntegral.integral_mono_interval haτ hτb le_rfl
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          apply hfnonneg t
          exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
        · exact hfullint
    have hraw : (∫ t in τ..σ, f t) ≤ suzukiLayerNumerator 1 β (k + 2) s := by
      calc
        (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := hmain
        _ = suzukiLayerNumerator 1 β (k + 2) s := by
          symm
          simpa [a, b, f] using
            SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
              β s (by omega : 2 ≤ k + 2)
    have hscale := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ 1 / s)
    rw [← rpow_mul_suzukiLayer 1 β (k + 2) hspos] at hscale
    simpa [f, one_div, hspos.ne'] using hscale
  · have hbτ : b ≤ τ := le_of_not_ge hτb
    have hzero : (∫ t in τ..σ, f t) = 0 := by
      calc
        (∫ t in τ..σ, f t) = ∫ _t in τ..σ, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hτσ]
          intro t ht
          dsimp [f, b] at hbτ ⊢
          apply suzukiLayer_eq_zero_of_le
          have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            ring
          rw [hcast] at hbτ
          linarith [ht.1]
        _ = 0 := intervalIntegral.integral_zero
    rw [hpred]
    rw [show (∫ t in τ..σ, suzukiLayer 1 β (k + 1) (t - 1)) = 0 by
      simpa [f] using hzero, mul_zero]
    exact hrhs_nonneg

set_option maxHeartbeats 2000000 in

theorem Sigma11FiniteLayerMajorization_even_endpoint
    {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) {σ : ℝ} (hσ : 2 ≤ σ) :
    (1 / (2 : ℝ)) *
        (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
      finiteSourceLayer 1 2 M 2 := by
  classical
  rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
  unfold finiteSourceRecursionIntegrand
  have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
  have hpred : (M - 1) % 2 = 1 := by omega
  have hclosed : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (M - 1) := by
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    norm_num
  have hsdom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 M := by
    unfold KappaOneModel.parityDomain
    rw [ite_eq_right (by omega : M % 2 ≠ 1)]
    change (2 : ℝ) ≤ 2
    exact le_rfl
  have hint : ∀ n ∈ finiteSourceRecursionIndices M,
      IntervalIntegrable (fun t => suzukiLayer 1 2 (n - 1) (t - 1))
        MeasureTheory.volume 2 σ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    have hnN : n ≤ M := (Finset.mem_Icc.mp hn'.1).2
    have hpredpar : (n - 1) % 2 = (M - 1) % 2 := by omega
    have hdom : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (n - 1) := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps at hclosed ⊢
      simpa [hpredpar] using hclosed
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hσ]
    apply ((KappaOneModel.regular (by norm_num) (n - 1)).continuous.congr
      (fun x _ => (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) x).symm)).comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    unfold KappaOneModel.closedDomain KappaOneModel.eps at hdom ⊢
    simp only [Set.mem_Ici] at hdom ⊢
    change (2 : ℝ) - (((n - 1) % 2 : ℕ) : ℝ) ≤ t - 1
    calc
      (2 : ℝ) - (((n - 1) % 2 : ℕ) : ℝ) ≤ (1 : ℝ) := hdom
      _ ≤ t - 1 := by linarith [ht.1]
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  calc
    (∑ n ∈ finiteSourceRecursionIndices M,
        (1 / (2 : ℝ)) * ∫ t in (2 : ℝ)..σ,
          suzukiLayer 1 2 (n - 1) (t - 1)) ≤
        ∑ n ∈ finiteSourceRecursionIndices M, suzukiLayer 1 2 n 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnmem := Finset.mem_Icc.mp hn'.1
      have hnpar : n % 2 = M % 2 := hn'.2
      have hpredpar : (n - 1) % 2 = (M - 1) % 2 := by omega
      apply wu400_one_step_closed_predecessor (by norm_num) hnmem.1
      · simpa [KappaOneModel.parityDomain, hnpar] using hsdom
      · unfold KappaOneModel.closedDomain KappaOneModel.eps at hclosed ⊢
        simp only [hpredpar, hpred, Nat.cast_one, Set.mem_Ici]
        norm_num
      · exact le_rfl
      · exact hσ
    _ ≤ finiteSourceLayer 1 2 M 2 := by
      unfold finiteSourceRecursionIndices finiteSourceLayer
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      · intro n hn hnnot
        have hn' := Finset.mem_filter.mp hn
        have hndom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 n := by
          simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
        rw [← KappaOneModel.layer_eq_suzukiLayer]
        exact KappaOneModel.nonneg_on_parityDomain (by norm_num) n 2 hndom

set_option maxHeartbeats 2000000 in

theorem caseI_evenEndpointSigma11Edge
    (S : BoundingSieve) {M D : ℕ} {K σ : ℝ}
    (hM : Even M) (hM2 : 2 ≤ M) (hσ : 2 ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwroot : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    CaseIEvenEndpointSigma11Edge S M D K σ := by
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / (2 : ℝ))
  let r : ℝ := (D : ℝ) ^ (1 / (2 : ℝ))
  let z : ℕ := ⌈r⌉₊
  have h87 := sigma11_finiteSourceLayer_lemma8_7_even_endpoint
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (σ := σ) (K := K) (M := M) hM hM2 hσ hD hroot2 hroot2 hw2
    hwroot le_rfl rfl rfl rfl hK hlocal
  have hmain := Sigma11FiniteLayerMajorization_even_endpoint hM hM2 hσ
  have hprime := h87.trans (add_le_add hmain le_rfl)
  have hscale := mul_le_mul_of_nonneg_left hprime (suzukiVProduct_pos S z).le
  unfold CaseIEvenEndpointSigma11Edge
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    S 2 σ 2 w v r M D z rfl rfl le_rfl rfl]
  change suzukiVProduct S z *
      suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤ _
  simpa only [w, z, r, mul_add, mul_assoc] using hscale

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIBracketGapQuantitative

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem claim145_endpoint_absorbed_by_caseII_gap
    {VD Vz expK Eσ Es L logD σ C C145 Δ gap : ℝ}
    (hVD : 0 ≤ VD) (hV : VD ≤ Vz)
    (hexp : 0 ≤ expK) (hEσ : 0 ≤ Eσ) (hE : Eσ ≤ Es)
    (hL : 0 ≤ L) (hlog : 0 < logD) (hσ : 0 < σ)
    (hΔ1 : Δ ≤ 1) (hC145 : 0 ≤ C145) (hC : 0 ≤ C)
    (hgap : 27 * (1 - Δ) / (32 * σ) ≤ gap)
    (hconstant : C145 ≤ 27 * C * (1 - Δ) * logD / 32) :
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
      Vz * (C * expK * Es * L) * gap := by
  have hVz : 0 ≤ Vz := hVD.trans hV
  have hEs : 0 ≤ Es := hEσ.trans hE
  have hβ : 0 ≤ 1 - Δ := sub_nonneg.mpr hΔ1
  calc
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
        C145 * (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ ≤ (27 * C * (1 - Δ) * logD / 32) *
        (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ = Vz * (C * expK * Es * L) *
        (27 * (1 - Δ) / (32 * σ)) := by
          field_simp [ne_of_gt hlog, ne_of_gt hσ]
    _ ≤ Vz * (C * expK * Es * L) * gap := by gcongr

set_option maxHeartbeats 1200000 in

theorem exists_claim145_gap_constant_threshold
    {C C145 Δ : ℝ} (hC : 0 < C) (hΔ1 : Δ < 1) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      C145 ≤ 27 * C * (1 - Δ) * Real.log D / 32 := by
  let a : ℝ := 32 * C145 / (27 * C * (1 - Δ))
  let X : ℝ := max 1 a
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hlog : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  have ha : a ≤ Real.log D := (le_max_right 1 a).trans hlog
  have hcoef : 0 < 27 * C * (1 - Δ) := by positivity
  apply (le_div_iff₀ (show (0 : ℝ) < 32 by norm_num)).2
  have hmul : 32 * C145 ≤ Real.log D * (27 * C * (1 - Δ)) :=
    (div_le_iff₀ hcoef).mp (by simpa [a] using ha)
  nlinarith [hmul]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryActualCorrelation

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wActualCorrelationModulus (t u : WExtractedTuple × ℤ) : ℕ :=
  (wGCDTuple (wExtractedOriginal t.1)).n₁ * t.1.1.2.1 *
    t.1.1.2.2 * u.1.1.2.2

def wActualCorrelationNumerator (K : WExtractedKey) (a : ℤ)
    (t u : WExtractedTuple × ℤ) : ℤ :=
  iv3CorrelationNumerator K.1.2.1 (wGCDTuple (wExtractedOriginal t.1)).n₁
    (wGCDTuple (wExtractedOriginal t.1)).n₂ (wGCDTuple (wExtractedOriginal u.1)).n₂
    t.1.1.2.2 u.1.1.2.2 a t.2 u.2

def wActualReciprocalCorrelation (K : WExtractedKey) (a : ℤ)
    (t u : WExtractedTuple × ℤ) : ℂ :=
  fourier 1 (iv3ReciprocalCircle (wActualCorrelationModulus t u)
    (K.D' * (wGCDTuple (wExtractedOriginal t.1)).n₂ *
      (wGCDTuple (wExtractedOriginal u.1)).n₂ *
      (wGCDTuple (wExtractedOriginal t.1)).k₁)
    (wActualCorrelationNumerator K a t u))

def wActualSmallRootFactor (a : ℤ) (t : WExtractedTuple × ℤ) : ℂ :=
  let v := wGCDTuple (wExtractedOriginal t.1)
  fourier t.2 (wSmallRootPhase v.d v.d₁ v.δ v.δ₁ v.δ₂ v.k₁ v.k₂ v.n₁ v.n₂ a)

theorem norm_wActualReciprocalCorrelation (K : WExtractedKey) (a : ℤ)
    (t u : WExtractedTuple × ℤ) :
    ‖wActualReciprocalCorrelation K a t u‖ = 1 := by
  simp only [wActualReciprocalCorrelation, fourier_apply, Circle.norm_coe]

theorem norm_wActualSmallRootFactor (a : ℤ) (t : WExtractedTuple × ℤ) :
    ‖wActualSmallRootFactor a t‖ = 1 := by
  simp only [wActualSmallRootFactor, fourier_apply, Circle.norm_coe]

section Actual

variable {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
  (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
  {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
  {U : Finset (WExtractedTuple × ℤ)}
  (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
    R S (highOmegaCutoff x) b K)
  {c : Finset (ℕ × ℕ)} {t u : WExtractedTuple × ℤ}
  (ht : t ∈ wCoprimeFiber x N S U c) (hu : u ∈ wCoprimeFiber x N S U c)
  (hk : (wGCDTuple (wExtractedOriginal t.1)).k₁ =
    (wGCDTuple (wExtractedOriginal u.1)).k₁)
  (hr : t.1.1.2.1 = u.1.1.2.1)
  (hn : (wGCDTuple (wExtractedOriginal t.1)).n₁ =
    (wGCDTuple (wExtractedOriginal u.1)).n₁)

include hN hQ hU ht hu hk hr hn

theorem wCoprimeFiber_common_inverse_coprime :
    (K.D' * (wGCDTuple (wExtractedOriginal t.1)).n₂ *
      (wGCDTuple (wExtractedOriginal u.1)).n₂ *
      (wGCDTuple (wExtractedOriginal t.1)).k₁).Coprime
    ((wGCDTuple (wExtractedOriginal t.1)).n₁ * t.1.1.2.1 *
      t.1.1.2.2 * u.1.1.2.2) := by
  have htf := hU (mem_filter.mp ht).1
  have huf := hU (mem_filter.mp hu).1
  have htz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp htf).1).1).1
  have huz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp huf).1).1).1
  obtain ⟨hvt, hct⟩ := wExtractedOriginal_valid hN hQ htz
  obtain ⟨hvu, hcu⟩ := wExtractedOriginal_valid hN hQ huz
  obtain ⟨hDt, hkt, hnt⟩ := hvt.phase_coprime hct
  obtain ⟨hDu, hku, hnu⟩ := hvu.phase_coprime hcu
  have hDt' := hDt.symm
  have hDu' := hDu.symm
  rw [wExtracted_k₂_eq hN hQ htz, (wExtractedKeyFiber_moduli htf).2] at hDt'
  rw [wExtracted_k₂_eq hN hQ huz, (wExtractedKeyFiber_moduli huf).2,
    ← hk, ← hr, ← hn] at hDu'
  rw [wExtracted_k₂_eq hN hQ htz] at hkt hnt
  rw [← hk] at hku
  rw [wExtracted_k₂_eq hN hQ huz, ← hr, ← hn] at hku hnu
  have hcross := wCoprimeFiber_cross_coprime hN hQ hU ht hu
  dsimp only [wCoprimePair] at hcross
  rw [← hn] at hcross
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    at hDt' hDu' hkt hnt hku hnu hcross ⊢
  tauto

theorem wCoprimeFiber_reciprocal_correlation :
    fourier t.2 (wReciprocalPhase (wGCDTuple (wExtractedOriginal t.1)) a) *
      star (fourier u.2 (wReciprocalPhase (wGCDTuple (wExtractedOriginal u.1)) a)) =
      wActualReciprocalCorrelation K a t u := by
  have htf := hU (mem_filter.mp ht).1
  have huf := hU (mem_filter.mp hu).1
  have htz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp htf).1).1).1
  have huz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp huf).1).1).1
  have hdt : (wGCDTuple (wExtractedOriginal t.1)).d₁ = K.1.2.1 :=
    congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.1) (wExtractedKeyFiber_spec htf).1
  have hdu : (wGCDTuple (wExtractedOriginal u.1)).d₁ = K.1.2.1 :=
    congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.1) (wExtractedKeyFiber_spec huf).1
  have htp := wExtractedKeyFiber_positive hN hQ htf
  have hup := wExtractedKeyFiber_positive hN hQ huf
  rw [wReciprocalPhase_eq_iv3 (wExtracted_k₂_eq hN hQ htz),
    wReciprocalPhase_eq_iv3 (wExtracted_k₂_eq hN hQ huz),
    (wExtractedKeyFiber_moduli htf).2, (wExtractedKeyFiber_moduli huf).2,
    hdt, hdu, ← hk, ← hr, ← hn]
  exact iv3_reciprocal_correlation htp.2.2.2.2.2.1 htp.2.2.2.2.2.2.1
    htp.2.2.2.2.2.2.2.1 hup.2.2.2.2.2.2.2.1
    (wCoprimeFiber_common_inverse_coprime hN hQ hU ht hu hk hr hn) a t.2 u.2

theorem wCoprimeFiber_arithmetic_correlation :
    wExtractedArithmeticPhase a t.2 t.1 * star (wExtractedArithmeticPhase a u.2 u.1) =
      (wActualSmallRootFactor a t * star (wActualSmallRootFactor a u)) *
        wActualReciprocalCorrelation K a t u := by
  have he := wCoprimeFiber_reciprocal_correlation hN hQ hU ht hu hk hr hn
  rw [← he]
  simp only [wExtractedArithmeticPhase, wActualSmallRootFactor, star_mul]
  ring

end Actual

def wCorrelationOuter (t : WExtractedTuple × ℤ) : ℕ × ℕ × ℕ :=
  ((wGCDTuple (wExtractedOriginal t.1)).k₁, t.1.1.2.1,
    (wGCDTuple (wExtractedOriginal t.1)).n₁)

def wCorrelationOuterFiber (x : ℝ) (N : Finset ℕ) (S : ℝ)
    (U : Finset (WExtractedTuple × ℤ)) (c : Finset (ℕ × ℕ)) (o : ℕ × ℕ × ℕ) :
    Finset (WExtractedTuple × ℤ) :=
  (wCoprimeFiber x N S U c).filter (fun t => wCorrelationOuter t = o)

theorem sum_wCorrelationOuterFibers {A : Type*} [AddCommMonoid A]
    (x : ℝ) (N : Finset ℕ) (S : ℝ) (U : Finset (WExtractedTuple × ℤ))
    (c : Finset (ℕ × ℕ)) (F : WExtractedTuple × ℤ → A) :
    ∑ t ∈ wCoprimeFiber x N S U c, F t =
      ∑ o ∈ (wCoprimeFiber x N S U c).image wCorrelationOuter,
        ∑ t ∈ wCorrelationOuterFiber x N S U c o, F t := by
  exact (sum_fiberwise_of_maps_to
    (fun t ht => mem_image.mpr ⟨t, ht, rfl⟩) F).symm

section Gram

variable {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
  (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
  {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
  {U : Finset (WExtractedTuple × ℤ)}
  (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
    R S (highOmegaCutoff x) b K)

include hN hQ hU

theorem wCorrelationOuterFiber_gram (c : Finset (ℕ × ℕ)) (o : ℕ × ℕ × ℕ)
    (A : WExtractedTuple × ℤ → ℂ) :
    ((‖∑ t ∈ wCorrelationOuterFiber x N S U c o,
      A t * wExtractedArithmeticPhase a t.2 t.1‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ wCorrelationOuterFiber x N S U c o,
        ∑ u ∈ wCorrelationOuterFiber x N S U c o,
          (A t * star (A u)) *
            (wActualSmallRootFactor a t * star (wActualSmallRootFactor a u)) *
            wActualReciprocalCorrelation K a t u := by
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul_sum]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro u hu
  obtain ⟨ht, hto⟩ := mem_filter.mp ht
  obtain ⟨hu, huo⟩ := mem_filter.mp hu
  have ho : wCorrelationOuter t = wCorrelationOuter u := hto.trans huo.symm
  have hk := congrArg Prod.fst ho
  have hr := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) ho
  have hn := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) ho
  change (A t * wExtractedArithmeticPhase a t.2 t.1) *
    star (A u * wExtractedArithmeticPhase a u.2 u.1) = _
  rw [star_mul]
  calc
    _ = (A t * star (A u)) *
        (wExtractedArithmeticPhase a t.2 t.1 *
          star (wExtractedArithmeticPhase a u.2 u.1)) := by ring
    _ = _ := by
      rw [wCoprimeFiber_arithmetic_correlation hN hQ hU ht hu hk hr hn]
      ring

end Gram

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySeparatedCorrelation

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wCorrelationOuterWeight (K : WExtractedKey) (β c₁ γ : ℕ → ℝ)
    (o : ℕ × ℕ × ℕ) : ℝ :=
  γ (K.2 * o.2.1) * c₁ (K.1.2.2.1 * K.1.2.2.2.1 * o.1) *
    β (K.1.1 * K.1.2.1 * o.2.2)

def wCorrelationInnerWeight (K : WExtractedKey) (β ζ : ℕ → ℝ)
    (t : WExtractedTuple × ℤ) : ℝ :=
  ζ ((K.1.2.2.1 * K.1.2.2.2.2 / K.2) * t.1.1.2.2) *
    β (K.1.1 * (wGCDTuple (wExtractedOriginal t.1)).n₂)

theorem wExtractedCoefficient_eq_outer_inner
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ} {K : WExtractedKey}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K)
    (β c₁ γ ζ : ℕ → ℝ) :
    wExtractedCoefficient β c₁ γ ζ t.1 =
      wCorrelationOuterWeight K β c₁ γ (wCorrelationOuter t) *
        wCorrelationInnerWeight K β ζ t := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have hk := (wExtractedKeyFiber_spec ht).1
  have hd := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.1) hk
  have hd₁ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.1) hk
  have hδ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1) hk
  have hδ₁ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.2.1) hk
  have hq := hv.q_eq
  have hn₁ := hv.N₁_eq
  have hn₂ := hv.N₂_eq
  change t.1.2.1 = _ at hq
  change t.1.2.2.1 = _ at hn₁
  change t.1.2.2.2 = _ at hn₂
  change (wGCDTuple (wExtractedOriginal t.1)).d = K.1.1 at hd
  change (wGCDTuple (wExtractedOriginal t.1)).d₁ = K.1.2.1 at hd₁
  change (wGCDTuple (wExtractedOriginal t.1)).δ = K.1.2.2.1 at hδ
  change (wGCDTuple (wExtractedOriginal t.1)).δ₁ = K.1.2.2.2.1 at hδ₁
  rw [hd, hd₁] at hn₁
  rw [hd] at hn₂
  rw [hδ, hδ₁] at hq
  dsimp only [wExtractedCoefficient, wCorrelationOuterWeight,
    wCorrelationInnerWeight, wCorrelationOuter]
  rw [(wExtractedKeyFiber_spec ht).2.1, (wExtractedKeyFiber_spec ht).2.2.2.2,
    hq, hn₁, hn₂]
  ring

def wSeparatedCorrelationEnergy (x : ℝ) (N : Finset ℕ) (S : ℝ)
    (U : Finset (WExtractedTuple × ℤ)) (c : Finset (ℕ × ℕ))
    (K : WExtractedKey) (β ζ : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ o ∈ (wCoprimeFiber x N S U c).image wCorrelationOuter,
    (∑ t ∈ wCorrelationOuterFiber x N S U c o,
      ∑ u ∈ wCorrelationOuterFiber x N S U c o,
        ((wCorrelationInnerWeight K β ζ t : ℂ) *
          star (wCorrelationInnerWeight K β ζ u : ℂ)) *
          (wActualSmallRootFactor a t * star (wActualSmallRootFactor a u)) *
          wActualReciprocalCorrelation K a t u).re

def wCorrelationOuterMass (x : ℝ) (N : Finset ℕ) (S : ℝ)
    (U : Finset (WExtractedTuple × ℤ)) (c : Finset (ℕ × ℕ))
    (K : WExtractedKey) (β c₁ γ : ℕ → ℝ) : ℝ :=
  ∑ o ∈ (wCoprimeFiber x N S U c).image wCorrelationOuter,
    wCorrelationOuterWeight K β c₁ γ o ^ 2

theorem wSeparatedCorrelationEnergy_nonneg
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K)
    (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) :
    0 ≤ wSeparatedCorrelationEnergy x N S U c K β ζ a := by
  apply sum_nonneg
  intro o _
  have he := congrArg Complex.re (wCorrelationOuterFiber_gram hN hQ hU c o
    (fun t => (wCorrelationInnerWeight K β ζ t : ℂ)))
  rw [← he]
  exact sq_nonneg _

theorem wCoprimeFiber_separated_cauchy
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K)
    (c : Finset (ℕ × ℕ)) (β c₁ γ ζ : ℕ → ℝ) :
    ‖∑ t ∈ wCoprimeFiber x N S U c,
      (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
        wExtractedArithmeticPhase a t.2 t.1‖ ^ 2 ≤
      wCorrelationOuterMass x N S U c K β c₁ γ *
        wSeparatedCorrelationEnergy x N S U c K β ζ a := by
  let O := (wCoprimeFiber x N S U c).image wCorrelationOuter
  let B : ℕ × ℕ × ℕ → ℂ := fun o =>
    ∑ t ∈ wCorrelationOuterFiber x N S U c o,
      (wCorrelationInnerWeight K β ζ t : ℂ) * wExtractedArithmeticPhase a t.2 t.1
  have he : (∑ t ∈ wCoprimeFiber x N S U c,
      (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) * wExtractedArithmeticPhase a t.2 t.1) =
      ∑ o ∈ O, (wCorrelationOuterWeight K β c₁ γ o : ℂ) * B o := by
    rw [sum_wCorrelationOuterFibers]
    apply sum_congr rfl
    intro o _
    dsimp only [B]
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    obtain ⟨ht, ho⟩ := mem_filter.mp ht
    rw [wExtractedCoefficient_eq_outer_inner hN hQ (hU (mem_filter.mp ht).1),
      Complex.ofReal_mul, ho, mul_assoc]
  rw [he]
  calc
    _ ≤ (∑ o ∈ O, |wCorrelationOuterWeight K β c₁ γ o| * ‖B o‖) ^ 2 := by
      gcongr
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        norm_sum_le O (fun o => (wCorrelationOuterWeight K β c₁ γ o : ℂ) * B o)
    _ ≤ (∑ o ∈ O, |wCorrelationOuterWeight K β c₁ γ o| ^ 2) *
        ∑ o ∈ O, ‖B o‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq O _ _
    _ = _ := by
      simp only [sq_abs]
      congr 1
      apply sum_congr rfl
      intro o _
      exact congrArg Complex.re (wCorrelationOuterFiber_gram hN hQ hU c o
        (fun t => (wCorrelationInnerWeight K β ζ t : ℂ)))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionReconstruction

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wKSectionDeltaPrime (K : WExtractedKey) : ℕ :=
  K.1.2.2.1 * K.1.2.2.2.2 / K.2

def wKSectionData (K : WExtractedKey) (r n₁ n₂ s k : ℕ) : WGCDData :=
  { d := K.1.1, d₁ := K.1.2.1, δ := K.1.2.2.1,
    δ₁ := K.1.2.2.2.1, δ₂ := K.1.2.2.2.2,
    k₁ := k, k₂ := r * s, n₁ := n₁, n₂ := n₂ }

def wKSectionTuple (K : WExtractedKey) (r n₁ n₂ s : ℕ) (h : ℤ) (k : ℕ) :
    WExtractedTuple × ℤ :=
  (((((K.2, wKSectionDeltaPrime K), (r, s))),
    (K.1.2.2.1 * K.1.2.2.2.1 * k, (K.1.1 * K.1.2.1 * n₁, K.1.1 * n₂))), h)

def wKSectionFixedCanonical (K : WExtractedKey) (r n₁ n₂ s : ℕ) : Prop :=
  0 < K.1.1 ∧ 0 < K.1.2.1 ∧ 0 < K.1.2.2.1 ∧
  0 < K.1.2.2.2.1 ∧ 0 < K.1.2.2.2.2 ∧
  0 < r ∧ 0 < s ∧ 0 < n₁ ∧ 0 < n₂ ∧
  (∀ p : ℕ, p.Prime → p ∣ K.1.2.1 → p ∣ K.1.1) ∧
  (∀ p : ℕ, p.Prime → p ∣ K.1.2.2.2.1 → p ∣ K.1.2.2.1) ∧
  (∀ p : ℕ, p.Prime → p ∣ K.1.2.2.2.2 → p ∣ K.1.2.2.1) ∧
  n₁.Coprime K.1.1 ∧ (r * s).Coprime K.1.2.2.1 ∧
  (K.1.2.1 * n₁).Coprime n₂ ∧
  K.1.2.2.2.1.Coprime (K.1.2.2.2.2 * (r * s))

theorem wKSectionData_valid
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s) (hk : 0 < k)
    (hkδ : k.Coprime K.1.2.2.1)
    (hkr : k.Coprime (K.1.2.2.2.2 * (r * s))) :
    (wKSectionData K r n₁ n₂ s k).Valid
      (K.1.2.2.1 * K.1.2.2.2.1 * k)
      (K.1.2.2.1 * K.1.2.2.2.2 * (r * s))
      (K.1.1 * K.1.2.1 * n₁) (K.1.1 * n₂) := by
  obtain ⟨hd, hd₁, hδ, hδ₁, hδ₂, hr, hs, hn₁, hn₂,
    hds, hδs₁, hδs₂, hnd, hrs, hn, hδr⟩ := hf
  have hkp := hδr.mul_left hkr
  refine ⟨hd, hd₁, hδ, hδ₁, hδ₂, hk, Nat.mul_pos hr hs, hn₁, hn₂,
    rfl, rfl, rfl, rfl, ?_, ?_, hds, hδs₁, hδs₂, hnd, hkδ, hrs, hn, hkp⟩
  · change K.1.1 = _
    rw [mul_assoc, Nat.gcd_mul_left, hn.gcd_eq_one, mul_one]
  · change K.1.2.2.1 = _
    rw [mul_assoc K.1.2.2.1, mul_assoc K.1.2.2.1, Nat.gcd_mul_left,
      hkp.gcd_eq_one, mul_one]

theorem wKSectionTuple_original
    {K : WExtractedKey} (he : K.2 * wKSectionDeltaPrime K =
      K.1.2.2.1 * K.1.2.2.2.2) (r n₁ n₂ s k : ℕ) (h : ℤ) :
    wExtractedOriginal (wKSectionTuple K r n₁ n₂ s h k).1 =
      (wKSectionData K r n₁ n₂ s k).original := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    change (K.2 * r) * (wKSectionDeltaPrime K * s) =
      K.1.2.2.1 * K.1.2.2.2.2 * (r * s)
    calc
      _ = (K.2 * wKSectionDeltaPrime K) * (r * s) := by ring
      _ = _ := by rw [he]
  · rfl

theorem wKSectionTuple_canonical
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s) (hk : 0 < k)
    (hkδ : k.Coprime K.1.2.2.1)
    (hkr : k.Coprime (K.1.2.2.2.2 * (r * s)))
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2)
    (h : ℤ) :
    wGCDTuple (wExtractedOriginal (wKSectionTuple K r n₁ n₂ s h k).1) =
      wKSectionData K r n₁ n₂ s k := by
  rw [wKSectionTuple_original he]
  exact (wKSectionData_valid hf hk hkδ hkr).eq_canonical.symm

theorem wExtractedKeyFiber_kSection_reconstruct
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    wKSectionTuple K t.1.1.2.1 (wGCDTuple (wExtractedOriginal t.1)).n₁
      (wGCDTuple (wExtractedOriginal t.1)).n₂ t.1.1.2.2 t.2
      (wGCDTuple (wExtractedOriginal t.1)).k₁ = t := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  obtain ⟨hk, hΔ, _, _, hΔ'⟩ := wExtractedKeyFiber_spec ht
  have hd := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.1) hk
  have hd₁ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.1) hk
  have hδ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1) hk
  have hδ₁ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.2.1) hk
  have hq := hv.q_eq
  have hn₁ := hv.N₁_eq
  have hn₂ := hv.N₂_eq
  change (wGCDTuple (wExtractedOriginal t.1)).d = K.1.1 at hd
  change (wGCDTuple (wExtractedOriginal t.1)).d₁ = K.1.2.1 at hd₁
  change (wGCDTuple (wExtractedOriginal t.1)).δ = K.1.2.2.1 at hδ
  change (wGCDTuple (wExtractedOriginal t.1)).δ₁ = K.1.2.2.2.1 at hδ₁
  rw [hd, hd₁] at hn₁
  rw [hd] at hn₂
  rw [hδ, hδ₁] at hq
  change t.1.2.1 = _ at hq
  change t.1.2.2.1 = _ at hn₁
  change t.1.2.2.2 = _ at hn₂
  unfold wKSectionTuple
  refine Prod.ext ?_ rfl
  refine Prod.ext ?_ (Prod.ext hq.symm (Prod.ext hn₁.symm hn₂.symm))
  exact Prod.ext (Prod.ext hΔ.symm hΔ'.symm) rfl

theorem wExtractedKeyFiber_kSection_data
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    wGCDTuple (wExtractedOriginal t.1) =
      wKSectionData K t.1.1.2.1 (wGCDTuple (wExtractedOriginal t.1)).n₁
        (wGCDTuple (wExtractedOriginal t.1)).n₂ t.1.1.2.2
        (wGCDTuple (wExtractedOriginal t.1)).k₁ := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have he := (wExtractedKeyFiber_spec ht).1
  apply WGCDData.ext
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.1) he
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.1) he
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1) he
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.2.1) he
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.2.2) he
  · rfl
  · exact wExtracted_k₂_eq hN hQ hz
  · rfl
  · rfl

theorem wExtractedKeyFiber_kSection_arithmetic
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    let v := wGCDTuple (wExtractedOriginal t.1)
    wKSectionFixedCanonical K t.1.1.2.1 v.n₁ v.n₂ t.1.1.2.2 ∧
      0 < v.k₁ ∧ v.k₁.Coprime K.1.2.2.1 ∧
      v.k₁.Coprime (K.1.2.2.2.2 * (t.1.1.2.1 * t.1.1.2.2)) ∧
      0 < K.2 ∧ 0 < wKSectionDeltaPrime K ∧
      K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2 := by
  dsimp only
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have hd := wExtractedKeyFiber_kSection_data hN hQ ht
  rw [hd] at hv
  have hmem := mem_wFactorExtractionTuples_iff.mp hz
  have hs := wExtractedKeyFiber_spec ht
  have he := (wExtracted_extraction_spec hz).2.2.1
  rw [hd] at he
  change t.1.1.1.1 * t.1.1.1.2 = K.1.2.2.1 * K.1.2.2.2.2 at he
  rw [hs.2.1, hs.2.2.2.2] at he
  have hp := Nat.coprime_mul_iff_left.mp hv.k_primitive
  have hΔ' : 0 < wKSectionDeltaPrime K := by
    change 0 < K.1.2.2.1 * K.1.2.2.2.2 / K.2
    rw [← hs.2.2.2.2]
    exact hs.2.2.2.1
  exact ⟨⟨hv.d_pos, hv.d₁_pos, hv.δ_pos, hv.δ₁_pos, hv.δ₂_pos,
    (mem_Ioc.mp hmem.2.2.1).1, (mem_Ioc.mp hmem.2.2.2.1).1,
    hv.n₁_pos, hv.n₂_pos, hv.d₁_support, hv.δ₁_support, hv.δ₂_support,
    hv.n₁_d, hv.k₂_δ, hv.n_primitive, hp.1⟩,
    hv.k₁_pos, hv.k₁_δ, hp.2, hs.2.2.1, hΔ', he⟩

theorem wKSectionTuple_canonical_of_mem
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ} {h : ℤ}
    (hd : 0 < K.1.1) (hd₁ : 0 < K.1.2.1)
    (hδ : 0 < K.1.2.2.1) (hδ₁ : 0 < K.1.2.2.2.1)
    (ht : wKSectionTuple K r n₁ n₂ s h k ∈
      wExtractedKeyFiber H N Q a P R S ξ b K) :
    wGCDTuple (wExtractedOriginal (wKSectionTuple K r n₁ n₂ s h k).1) =
      wKSectionData K r n₁ n₂ s k := by
  let t := wKSectionTuple K r n₁ n₂ s h k
  have he := wExtractedKeyFiber_kSection_reconstruct hN hQ ht
  have hk := congrArg (fun u : WExtractedTuple × ℤ => u.1.2.1) he
  have hn₁ := congrArg (fun u : WExtractedTuple × ℤ => u.1.2.2.1) he
  have hn₂ := congrArg (fun u : WExtractedTuple × ℤ => u.1.2.2.2) he
  change (K.1.2.2.1 * K.1.2.2.2.1) *
    (wGCDTuple (wExtractedOriginal t.1)).k₁ = (K.1.2.2.1 * K.1.2.2.2.1) * k at hk
  change (K.1.1 * K.1.2.1) * (wGCDTuple (wExtractedOriginal t.1)).n₁ =
    (K.1.1 * K.1.2.1) * n₁ at hn₁
  change K.1.1 * (wGCDTuple (wExtractedOriginal t.1)).n₂ = K.1.1 * n₂ at hn₂
  have hk' := Nat.mul_left_cancel (Nat.mul_pos hδ hδ₁) hk
  have hn₁' := Nat.mul_left_cancel (Nat.mul_pos hd hd₁) hn₁
  have hn₂' := Nat.mul_left_cancel hd hn₂
  calc
    _ = wKSectionData K r (wGCDTuple (wExtractedOriginal t.1)).n₁
      (wGCDTuple (wExtractedOriginal t.1)).n₂ s
      (wGCDTuple (wExtractedOriginal t.1)).k₁ :=
        wExtractedKeyFiber_kSection_data hN hQ ht
    _ = _ := by rw [hk', hn₁', hn₂']

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
