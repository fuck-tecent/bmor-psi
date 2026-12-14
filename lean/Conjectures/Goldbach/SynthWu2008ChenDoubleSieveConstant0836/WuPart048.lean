import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart044
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart045

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKPartialSummation

open LiLiuPrereqFouvry


noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry



theorem wAnalyticGridWeight_variation_bound_kscale
    {Cscale M T x Z y : ℝ} (hCscale : 1 ≤ Cscale) (hM : 0 < M) (hT : 0 < T) (hZ : 0 ≤ Z)
    (hx : x = 4 * M * T) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 3)
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, T ≤ (n : ℝ))
    (hQ : ∀ q ∈ Q, 0 < q) {a : ℤ} (ha : |(a : ℝ)| ≤ Cscale*x)
    {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ} {K : WExtractedKey}
    {j : Fin 5 → ℕ} {positive : Bool} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K) j positive) :
    Rectangle.variation (wAnalyticBoxLo j) (wAnalyticBoxHi j)
      (wAnalyticGridWeight K j positive a (M * y)) ≤ wAnalyticVariationConstant (Cscale*Z) := by
  exact Rectangle.variation_normalizedWeight_div_le_all _ _ _
    (wAnalyticDyadicBlock_parameter_budget_kscale hCscale hM hT hZ hx hy hN hQ ha ht)
    (wAnalyticBoxLo j) (wAnalyticBoxHi j) (fun i => (2 : ℝ) ^ j i)
    (fun _ => by positivity)
    (fun i => by simp [wAnalyticBoxLo])
    (fun i => by simp [wAnalyticBoxHi])

theorem wAnalyticDyadicWeightedBlock_norm_le_prefix_kscale
    {Cscale M T x Z y : ℝ} (hCscale : 1 ≤ Cscale) (hM : 0 < M) (hT : 0 < T) (hZ : 0 ≤ Z)
    (hx : x = 4 * M * T) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 3)
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, T ≤ (n : ℝ))
    (hQ : ∀ q ∈ Q, 0 < q) {a : ℤ} (ha : |(a : ℝ)| ≤ Cscale*x)
    (β c₁ γ ζ : ℕ → ℝ) (P : WOriginalTuple → Prop) (R S ξ : ℝ)
    (b : ℕ) (K : WExtractedKey) (j : Fin 5 → ℕ) (positive : Bool) :
    let U := wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K
    ‖wAnalyticDyadicWeightedBlock U K j positive β c₁ γ ζ a (M * y)‖ ≤
      wBlockAmplitude K j * wAnalyticVariationConstant (Cscale*Z) *
        wAnalyticBlockPrefixMax (wAnalyticDyadicBlock U j positive) j β c₁ γ ζ a := by
  dsimp only
  have hNp : ∀ n ∈ N, 0 < n := fun n hn =>
    Nat.cast_pos.mp (lt_of_lt_of_le hT (hN n hn))
  have hA : 0 ≤ wBlockAmplitude K j := by unfold wBlockAmplitude; positivity
  have hC := wAnalyticVariationConstant_nonneg (mul_nonneg (by linarith : 0 ≤ Cscale) hZ)
  have hP := wAnalyticBlockPrefixMax_nonneg
    (wAnalyticDyadicBlock (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K)
      j positive) j β c₁ γ ζ a
  by_cases hn : (wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K) j positive).Nonempty
  · obtain ⟨t, ht⟩ := hn
    have hv := wAnalyticGridWeight_variation_bound_kscale hCscale hM hT hZ hx hy hN hQ ha ht
    exact (wAnalyticDyadicWeightedBlock_norm_le_variation hNp hQ
      (wFloorCutoff M Z) β c₁ γ ζ a P R S ξ b K j positive (M * y)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hA) hP)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [wAnalyticDyadicWeightedBlock, he, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg hA hC)
      (wAnalyticBlockPrefixMax_nonneg ∅ j β c₁ γ ζ a)

theorem wExtractedFloorKeyExponential_norm_le_prefixes_kscale
    {Cscale M T x Z y : ℝ} (hCscale : 1 ≤ Cscale) (hM : 0 < M) (hT : 0 < T) (hZ : 0 ≤ Z)
    (hx : x = 4 * M * T) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 3)
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, T ≤ (n : ℝ))
    (hQ : ∀ q ∈ Q, 0 < q) {a : ℤ} (ha : |(a : ℝ)| ≤ Cscale*x)
    (β c₁ γ ζ : ℕ → ℝ) (P : WOriginalTuple → Prop) (R S ξ : ℝ)
    (b : ℕ) (K : WExtractedKey) :
    ‖wExtractedKeyExponential (wFloorCutoff M Z) N Q β c₁ γ ζ a P R S ξ b K
      (M * y)‖ ≤
      wAnalyticVariationConstant (Cscale*Z) *
        wAnalyticKeyPrefixMajorant
          (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K)
          K β c₁ γ ζ a := by
  have hNp : ∀ n ∈ N, 0 < n := fun n hn =>
    Nat.cast_pos.mp (lt_of_lt_of_le hT (hN n hn))
  rw [wExtractedKeyExponential_eq_dyadicWeightedBlocks hNp hQ]
  unfold wAnalyticKeyPrefixMajorant
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  apply (norm_add_le _ _).trans
  have hp := wAnalyticDyadicWeightedBlock_norm_le_prefix_kscale hCscale hM hT hZ hx hy hN hQ ha
    β c₁ γ ζ P R S ξ b K j true
  have hn := wAnalyticDyadicWeightedBlock_norm_le_prefix_kscale hCscale hM hT hZ hx hy hN hQ ha
    β c₁ γ ζ P R S ξ b K j false
  exact (add_le_add hp hn).trans (by ring_nf; rfl)

theorem wAnalyticVariationConstant_kscale {Cscale Z : ℝ}
    (hC : 1 ≤ Cscale) (hZ : 0 ≤ Z) :
    wAnalyticVariationConstant (Cscale*Z) ≤ Cscale^5*wAnalyticVariationConstant Z := by
  unfold wAnalyticVariationConstant
  have hb : 1+112*(Cscale*Z) ≤ Cscale*(1+112*Z) := by nlinarith
  calc
    _ ≤ 2048*(6+2*Real.pi)^5*(Cscale*(1+112*Z))^5 := by gcongr
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIRawRoundedFinal

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

theorem sourceParityIndices_eq_actualParityCarrier (n : ℕ) :
    sourceParityIndices n = suzukiActualParityCarrier n := by
  ext m
  simp [sourceParityIndices, suzukiActualParityCarrier]
  omega

set_option maxHeartbeats 3000000 in

private theorem wu392_caseII_raw_cubic_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  exact MathlibNt.SieveTheory.caseII_cubic_carrier_quotient_scale
    (D := D) (Dmin := Dmin) (d := d) S hDmin hD

set_option maxHeartbeats 3000000 in

theorem caseII_raw_inherited_gt_two
    {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ))) :
    2 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (3 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hlogp]
  norm_num [one_div] at hloglt ⊢
  nlinarith

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIFinalProducer

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

def Lemma144CaseIIFinalSide (N : ℕ) (s : ℝ) : Prop :=
  Odd N ∧ s ≤ 3

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144MovingDomainFiniteInduction

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

def Lemma144MovingDomainGlobalDepthAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ) : Prop :=
  ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 N →
      x ≤ sourceSigma (D : ℝ) d →
      (D : ℝ) ^ (1 / x) = (z : ℝ) →
      suzukiActualT S N D z ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 2 N x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H N (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 1200000 in

def Lemma144MovingDomainNatCeilAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ) : Prop :=
  ∀ D : ℕ, Dmin ≤ D → 2 ≤ D →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 N →
      x ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / x)⌉₊ →
      suzukiActualT S N D ⌈(D : ℝ) ^ (1 / x)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / x)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 N x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H N (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 1200000 in

theorem lemma144MovingDomainGlobalDepthAt_of_natCeil
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ)
    (hceil : Lemma144MovingDomainNatCeilAt S H C K d Δ N Dmin) :
    Lemma144MovingDomainGlobalDepthAt S H C K d Δ N Dmin := by
  intro D z hDmin hD2 hz2 x hx hxSigma hpower
  have hceilz : ⌈(D : ℝ) ^ (1 / x)⌉₊ = z := by
    rw [hpower]
    exact Nat.ceil_natCast z
  have hc := hceil D hDmin hD2 x hx hxSigma
  rw [hceilz] at hc
  exact hc hz2

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointSourceLargeLogSameC

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

theorem evenEndpoint_carrier_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ 2 := by
  have _ := hDmin
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) := hp'.2.2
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

theorem evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (M D Dmin : ℕ)
    (hDmin : 2 ≤ Dmin) (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D Dmin
        (sourceSigma (D : ℝ) d) 2)
    (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D
        (sourceSigma (D : ℝ) d) 2,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
    (hError : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D
        (sourceSigma (D : ℝ) d) 2,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
    (hC : 0 ≤ C)
    (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) Dmin) :
    PointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊)
      (suzukiActualT S) (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ M D (sourceSigma (D : ℝ) d) 2 := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  have hpkt := lemma144_caseI_even_endpoint_source_packet S hM hM2 hD (z := z) rfl
  have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp; exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hnatural : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S z) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ M D (sourceSigma (D : ℝ) d) 2 := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpPrime := hprime p hpS
    have hqThreshold := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    exact hIH (D ⌈/⌉ p) p hqThreshold hq2 hpPrime.two_le
      (recursiveCoordinate D p) (hpkt p hpS).2.1
      (hrecursiveSigma p hp) (recursiveCoordinate_power_identity hpPrime.two_le hq2)
  apply naturalCeilContract_to_sourceCoordinate
    (suzukiSupportedBelow S z) (suzukiActualT S)
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    2 C K Δ M D (sourceSigma (D : ℝ) d) 2
  · intro p _; exact (suzukiVProduct_pos S p).le
  · exact hC
  · intro p hp
    have hpPrime := hprime p (Finset.mem_filter.mp hp).1
    have hqThreshold := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    exact (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega))).le
  · intro p hp; exact (hpkt p (Finset.mem_filter.mp hp).1).2.2
  · exact hError
  · simpa [z] using hnatural

set_option maxHeartbeats 2000000 in

private theorem wu401_finiteSourceLayer_continuousOn_closedDomain_even
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    ContinuousOn (finiteSourceLayer 1 β N) (KappaOneModel.closedDomain β N) := by
  classical
  unfold finiteSourceLayer
  induction Finset.Icc 1 N using Finset.induction_on with
  | empty => simpa using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)
  | @insert n u hn ih =>
      simp only [Finset.sum_insert hn]
      by_cases hpar : n % 2 = N % 2
      · simp only [hpar, ite_true]
        have hclosed : KappaOneModel.closedDomain β n =
            KappaOneModel.closedDomain β N := by
          unfold KappaOneModel.closedDomain KappaOneModel.eps
          rw [hpar]
        have hreg := (KappaOneModel.regular hβ n).continuous
        rw [hclosed] at hreg
        exact (hreg.congr fun s _ =>
          (KappaOneModel.layer_eq_suzukiLayer β n s).symm).add ih
      · simp only [hpar, ite_false]
        exact continuousOn_const.add ih

set_option maxHeartbeats 2000000 in

theorem lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℕ, Even M → 2 ≤ M →
      finiteSourceLayer 1 2 (M - 1) 1 ≤
        L * H.T (ErrorSign.ofDepth M).opposite 1 := by
  obtain ⟨L, hL, hmajor⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨L, hL, ?_⟩
  intro M hM hM2
  have hpred : (M - 1) % 2 = 1 := by
    have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
    omega
  have hMpred : 1 ≤ M - 1 := by omega
  let F : ℝ → ℝ := fun x => x * finiteSourceLayer 1 2 (M - 1) x
  let G : ℝ → ℝ := fun x => L * x ^ 2 * H.T (ErrorSign.ofDepth (M - 1)) x
  have hclosed : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (M - 1) := by
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    norm_num
  have hFC : ContinuousWithinAt F (KappaOneModel.closedDomain 2 (M - 1)) 1 := by
    apply continuousWithinAt_id.mul
    exact (wu401_finiteSourceLayer_continuousOn_closedDomain_even (by norm_num) (M - 1))
      1 hclosed
  have hGC : ContinuousAt G 1 := by
    dsimp [G]
    have hTcont := (hH.continuous (ErrorSign.ofDepth (M - 1))).continuousAt
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact (continuousAt_const.mul (continuousAt_id.pow 2)).mul hTcont
  have hsub : Set.Ioi (1 : ℝ) ⊆ KappaOneModel.closedDomain 2 (M - 1) := by
    intro x hx
    change (1 : ℝ) < x at hx
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    linarith
  have hFt : Tendsto F (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (F 1)) :=
    hFC.mono_left (nhdsWithin_mono 1 hsub)
  have hGt : Tendsto G (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (G 1)) :=
    hGC.tendsto.mono_left inf_le_left
  have hEventually : ∀ᶠ x in 𝓝[Set.Ioi (1 : ℝ)] 1, F x ≤ G x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxdom : x ∈ KappaOneModel.parityDomain 2 (M - 1) := by
      simp [KappaOneModel.parityDomain, hpred]
      norm_num
      exact hx
    exact hmajor (M - 1) x hMpred hxdom
  have hlim : F 1 ≤ G 1 := le_of_tendsto_of_tendsto hFt hGt hEventually
  dsimp [F, G] at hlim
  rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ M)] at hlim
  simpa using hlim

set_option maxHeartbeats 2000000 in

private lemma wu401_evenEndpoint_sigma11_front
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu401_evenEndpoint_sigma11_budget
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hll : 0 < logLog) (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hll, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu401_evenEndpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤ logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
        K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

set_option maxHeartbeats 2000000 in

private lemma wu401_evenEndpoint_sigma12_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog ≤ R * E0 * V * logD * 12 := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ ^ 2 := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V := by positivity
  calc
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ ^ 2) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ ^ 2) *
        (V * 2 * R * σ * logσ * E0) :=
      mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by ring
    _ ≤ (12 * R * E0 * V) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 := by ring

set_option maxHeartbeats 2000000 in

theorem caseI1423EndpointSourceBounds_evenEndpoint_explicit
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ M : ℕ, Even M → 2 ≤ M →
      finiteSourceLayer 1 2 (M - 1) 1 ≤
        L * H.T (ErrorSign.ofDepth M).opposite 1)
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * Real.log (Real.exp 1 * σ))) :
    ∀ (D M : ℕ), 3 ≤ D →
        K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
            Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
            Real.log (Real.log (D : ℝ)) /
            (Real.log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
        Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
        let σ := sourceSigma (D : ℝ) d
        let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
        let B := sigma12InheritedBudget S H M D z C K d Δ 2
        suzukiVProduct S z *
            (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
              Real.log ((D : ℝ) ^ (1 / σ))) ≤
            (6 * L * R / (C * Real.exp (Real.sqrt K))) *
              caseI1423RemainderUnit B (D : ℝ) σ ∧
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
            (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  have _ := hd
  let E : ℝ := Real.exp (Real.sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D M hD3 hscalar hM hM2 h2σ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  let E0 := errorEnvelope H M (D : ℝ) d 2
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H M hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)).le
  have hrev := hratio (ErrorSign.ofDepth M) 2 σ (by norm_num) h2σ
  have hfin := hfinite M hM hM2
  have htransport : finiteSourceLayer 1 2 (M - 1) 1 ≤
      L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : 2 * H.T (ErrorSign.ofDepth M) 2 ≤ E0 := by
      dsimp [E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + (2 : ℝ) ^ d / Real.log (D : ℝ) := by
        have : 0 ≤ (2 : ℝ) ^ d / Real.log (D : ℝ) :=
          div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase (by norm_num : (0 : ℝ) ≤ 2)
      have hsp : 1 * (2 * H.T (ErrorSign.ofDepth M) 2) ≤
          (1 + (2 : ℝ) ^ d / Real.log (D : ℝ)) ^ (2 : ℝ) *
            (2 * H.T (ErrorSign.ofDepth M) 2) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (by norm_num) hTpos.le)
      simpa [errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (M - 1) 1 ≤
          L * H.T (ErrorSign.ofDepth M).opposite 1 := hfin
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) *
          (2 * H.T (ErrorSign.ofDepth M) 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        norm_num at hquot
        have hA : 0 ≤ R * (σ * Real.log (Real.exp 1 * σ)) := by positivity
        calc
          H.T (ErrorSign.ofDepth M).opposite 1 ≤
              R * (σ * Real.log (Real.exp 1 * σ)) * H.T (ErrorSign.ofDepth M) 2 := hquot
          _ ≤ R * (σ * Real.log (Real.exp 1 * σ)) *
              (2 * H.T (ErrorSign.ofDepth M) 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hTpos.le]) hA
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
      2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract M (D := (D : ℝ)) (d := d) (Δ := Δ)
        (s := (2 : ℝ)) hD (by norm_num)
    norm_num [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hfixed
    norm_num [proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth M).opposite 1 /
        H.T (ErrorSign.ofDepth M) 2 :=
      div_nonneg (hH.positive _ _ (by norm_num)).le
        (hH.positive _ _ (by norm_num)).le
    have hpow : (2 : ℝ) ^ Δ ≤ 2 := by
      calc
        (2 : ℝ) ^ Δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
        _ = 2 := by norm_num
    have hfac : (2 : ℝ) ^ Δ *
        (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) ≤
        2 * (R * (σ * Real.log (Real.exp 1 * σ))) :=
      mul_le_mul hpow hrev hratio0 (by positivity)
    calc
      qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
          (2 : ℝ) ^ Δ *
            (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) * E0 := hfixed
      _ ≤ (2 * (R * (σ * Real.log (Real.exp 1 * σ)))) * E0 :=
        mul_le_mul_of_nonneg_right hfac hE0
      _ = 2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring

  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact ((Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he).le
  have hpowden : (Real.log (D : ℝ)) ^ (1 - Δ) ≤ Real.log (D : ℝ) := by
    calc
      (Real.log (D : ℝ)) ^ (1 - Δ) ≤ (Real.log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ = Real.log (D : ℝ) := by norm_num
  have hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
          (Real.log (D : ℝ)) ^ (-Δ) * (Real.log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (Real.log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (Real.log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
      Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ) :=
    (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    have hnorm := wu401_evenEndpoint_sigma11_normalization K σ
      (Real.log (Real.exp 1 * σ)) (Real.log (D : ℝ))
      (Real.log (Real.log (D : ℝ))) Δ hlog hll hσ0 hscalarMul hpowe
    have hL0 : 0 ≤ L := by linarith [hL]
    have hR0 : 0 ≤ R := by linarith [hR]
    calc
      suzukiVProduct S z *
          (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
            (Real.log (D : ℝ) / σ)) =
          6 * suzukiVProduct S z * (K ^ 2 * σ / Real.log (D : ℝ)) *
            finiteSourceLayer 1 2 (M - 1) 1 :=
        wu401_evenEndpoint_sigma11_front _ _ _ _ _ hlog hσ0
      _ ≤ 6 * suzukiVProduct S z * (K ^ 2 * σ / Real.log (D : ℝ)) *
          (L * R * (σ * Real.log (Real.exp 1 * σ)) * E0) := by
        apply mul_le_mul_of_nonneg_left htransport
        exact mul_nonneg
          (mul_nonneg (by norm_num) (suzukiVProduct_pos S (z : ℝ)).le)
          (div_nonneg (mul_nonneg (sq_nonneg K) hσ0.le) hlog.le)
      _ = 6 * L * R * suzukiVProduct S z * E0 *
          (K ^ 2 * σ ^ 2 * Real.log (Real.exp 1 * σ) / Real.log (D : ℝ)) := by ring
      _ ≤ 6 * L * R * suzukiVProduct S z * E0 *
          ((Real.log (D : ℝ)) ^ (-Δ) /
            (Real.log (Real.log (D : ℝ)) * σ)) := by
        apply mul_le_mul_of_nonneg_left hnorm
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hL0) hR0)
              (suzukiVProduct_pos S (z : ℝ)).le) hE0
      _ = A11 * caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
        dsimp [A11, E, E0, caseI1423RemainderUnit, sigma12InheritedBudget]
        exact wu401_evenEndpoint_sigma11_budget L R C (Real.exp √K)
          (suzukiVProduct S (z : ℝ))
          (errorEnvelope H M (D : ℝ) d 2) ((Real.log (D : ℝ)) ^ (-Δ))
          (Real.log (Real.log (D : ℝ))) σ hC (Real.exp_pos _) hll hσ0
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12 : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ) ≤ 1 := by
      calc
        _ ≤ K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
            Real.log (Real.log (D : ℝ)) /
              (Real.log (D : ℝ)) ^ (1 - Δ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpowden
        _ ≤ 1 := by simpa [σ] using hscalar
    have hscalar12Mul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) :=
      (div_le_one hlog).mp hscalar12
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact wu401_evenEndpoint_sigma12_algebra
      (qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2)
      (suzukiVProduct S (z : ℝ)) K R σ (Real.log (Real.exp 1 * σ)) E0
      (Real.log (Real.log (D : ℝ))) (Real.log (D : ℝ))
      (by linarith [hR]) hσ0 hE0 (suzukiVProduct_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointSourceLargeLogPointwise

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

theorem exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ),
        C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K →
        Even M → 2 ≤ M →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
        suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
          suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
            finiteSourceLayer 1 2 M 2 +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2 := by
  have hd1 : 1 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
    have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
    have hseven : 7 < 7 / (1 - Δ) := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    linarith [hsrc.h14_1]
  obtain ⟨L, hL, hfinite⟩ :=
    lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer hH
  obtain ⟨R, hR, _hratio⟩ :=
    proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
  let Amax : ℝ := 1 + 2 * L * R + 12 * R
  have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
  obtain ⟨C1coef, hC1coef, hcoef⟩ :=
    exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
      hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
  obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
    exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_sigmaZero_uniform_even_in_S H hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
  obtain ⟨D12, hD12pos, h12⟩ :=
    exists_sigmaTwelve_internal_contraction_binderUniform_in_S
      (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨D146, hD146pos, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
  obtain ⟨Dσ, hDσpos, hσlarge⟩ := exists_sourceSigma_three_threshold d hsrc.d_pos
  obtain ⟨Drec, hrec⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨Derr, herr⟩ := eventually_atTop.1
    (eventually_caseI_errorEnvelope_transport_uniform_in_S
      H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
  let Dcut : ℝ := max 4 (max D12 (max D146
    (max Dg (max Dσ (max (Drec : ℝ) (Derr : ℝ))))))
  have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨C1cut, hC1cut, hcut⟩ :=
    exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
  let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
  have hC1min : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K M D hC1 hCcommon hK hlocal hM hM2 hlarge hglobal
  have hCBC : CB ≤ C := (le_max_right 3 CB).trans hCcommon
  have hC3 : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
  have hCpos : 0 < C := by linarith
  have hcoefC1 : C1coef ≤ C1 :=
    (le_max_left C1coef (max C1scalar (max C1B C1cut))).trans
      ((le_max_right 1 _).trans hC1)
  have hscalarC1 : C1scalar ≤ C1 :=
    (le_max_left C1scalar (max C1B C1cut)).trans
      ((le_max_right C1coef _).trans ((le_max_right 1 _).trans hC1))
  have hcaseBC1 : C1B ≤ C1 :=
    (le_max_left C1B C1cut).trans
      ((le_max_right C1scalar _).trans
        ((le_max_right C1coef _).trans ((le_max_right 1 _).trans hC1)))
  have hcutC1 : C1cut ≤ C1 :=
    (le_max_right C1B C1cut).trans
      ((le_max_right C1scalar _).trans
        ((le_max_right C1coef _).trans ((le_max_right 1 _).trans hC1)))
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D by
      by_contra hn
      have hD0 : D = 0 := by omega
      subst D
      norm_num at hlarge
      have hC10 : 0 ≤ C1 :=
        (show (0 : ℝ) ≤ 1 by norm_num).trans (hC1min.trans hC1)
      have hKpow : 0 ≤ K ^ Θ := Real.rpow_nonneg (by linarith) _
      nlinarith [mul_nonneg hC10 hKpow])
  have hDcutD : Dcut < (D : ℝ) := hcut C1 K (D : ℝ) hcutC1 hK hDpos hlarge
  have hD4 : 4 ≤ D := by
    exact_mod_cast ((le_max_left 4 _).trans hDcutD.le)
  have hD3 : 3 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hD12 : D12 ≤ (D : ℝ) :=
    (le_max_left D12 _).trans ((le_max_right 4 _).trans hDcutD.le)
  have hD146 : D146 ≤ (D : ℝ) :=
    (le_max_left D146 _).trans
      ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))
  have hDg : Dg ≤ (D : ℝ) :=
    (le_max_left Dg _).trans
      ((le_max_right D146 _).trans
        ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le)))
  have hDσ : Dσ ≤ (D : ℝ) :=
    (le_max_left Dσ _).trans
      ((le_max_right Dg _).trans
        ((le_max_right D146 _).trans
          ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))))
  have hDrec : Drec ≤ D := by
    exact_mod_cast ((le_max_left (Drec : ℝ) (Derr : ℝ)).trans
      ((le_max_right Dσ _).trans
        ((le_max_right Dg _).trans
          ((le_max_right D146 _).trans
            ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))))))
  have hDerr : Derr ≤ D := by
    exact_mod_cast ((le_max_right (Drec : ℝ) (Derr : ℝ)).trans
      ((le_max_right Dσ _).trans
        ((le_max_right Dg _).trans
          ((le_max_right D146 _).trans
            ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))))))
  have hσ3 : (3 : ℝ) ≤ sourceSigma (D : ℝ) d := hσlarge _ hDσ
  have h2σ : (2 : ℝ) ≤ sourceSigma (D : ℝ) d := by linarith
  have g := hg D M hDg 2 (by norm_num) h2σ
  let σ : ℝ := sourceSigma (D : ℝ) d
  let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  have hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ := rfl
  have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2 →
      p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
    intro p hp
    simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
  have hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S z) D 2 σ 2 := by
    intro p hp
    exact evenEndpoint_carrier_scale S (by norm_num) (by norm_num [show 4 ≤ D from hD4])
      p (toFull p hp)
  have hrecursiveD := hrec D hDrec S
  have hrecursiveSigma : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
    intro p hp
    exact hrecursiveD 2 (by norm_num) p (toFull p hp)
  have hinheritedFull : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp
    apply lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD4 hz p
    apply Finset.mem_filter.mpr
    exact ⟨(Finset.mem_filter.mp hp).1,
      (nat_lt_natCeil_iff_lt_real (natCast_rpow_one_div_pos (by omega) (2 : ℝ)) hz).2
        (Finset.mem_filter.mp hp).2.2⟩
  have herrorD := herr D hDerr S
  have herror : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
    intro p hp
    exact herrorD M 2 (by norm_num) hinheritedFull
      (hrecursiveD 2 (by norm_num)) p (toFull p hp)
  have hpoint := evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
    S H C K d Δ M D 2 (by norm_num) hM hM2 hD4 hscale hrecursiveSigma herror
      (by
        have hC3' : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
        linarith) hglobal
  have h10 := equation14_10_finset_assembly
    (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
    (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S z) 2 C K Δ M D σ 2
    (ne_of_gt (suzukiVProduct_pos S z))
    (by intro p hp; have hpS := (Finset.mem_filter.mp hp).1
        exact (S.nu_pos_of_prime p (hprime p hpS)
          ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
  have h149 : suzukiActualT S M D z =
      suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / (2 : ℝ))) +
          suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) := by
    simpa [σ] using suzuki_equation14_9_strict (D := D) (z := z) S hM2
      (fun hOdd => (Nat.not_even_iff_odd.mpr hOdd hM).elim) g.hpowerOrder
  have h11 := caseI_evenEndpointSigma11Edge S hM hM2 h2σ hDreal
    g.hpowerS g.hpowerSigma g.hpowerOrder hK hlocal
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp hpw hpv
    have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpw, hpv⟩
    exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      evenEndpoint_carrier_scale S (by norm_num)
        (by norm_num [show 4 ≤ D from hD4]) p hpc⟩
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (M - 1)) (inheritedCoordinate D p) := by
    intro p hp hpw hpv
    have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpw, hpv⟩
    have hcoord := hinheritedFull p hpc
    have hpred : (M - 1) % 2 = 1 := by
      have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
      omega
    have hcoord0 : 0 < inheritedCoordinate D p := by
      simp only [KappaOneModel.parityDomain, hpred, ite_eq_left, Set.mem_Ioi] at hcoord
      norm_num at hcoord
      linarith
    exact (hH.positive _ _ hcoord0).le
  have hEvenLower : 2 + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
    have hnotOdd : ¬ Odd M := fun ho => (Nat.not_even_iff_odd.mpr ho) hM
    simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
  have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
    rw [hH.betaHat_eq]
    exact hEvenLower
  obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
    h12 S C K hK hlocal (by linarith [hCcommon]) D M 2 z hD12
      (by norm_num) hEvenLower (by linarith [hσ3]) h2σ hDreal
      g.hpowerS g.hpowerSigma g.hpowerOrder hz hthreshold hceil hT
      (by
        intro p hp hpw hpv
        have hcp := hceil p hp hpw hpv
        exact claim14_13_pointwise_carrier H (by omega) hcp.1 hcp.2 hd1
          hsrc.hDelta_pos (hT p hp hpw hpv))
  have h12qSupported :
      sigmaTwelve (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ M D σ 2 ≤
        q12.ρ * sigma12InheritedBudget S H M D z C K d Δ 2 +
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ := by
    rw [show suzukiSupportedBelow S z =
      S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
    rw [sigmaTwelve_supportedBelow_eq_full S
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ M D z σ 2
      (by dsimp [z]; exact Nat.le_ceil _)]
    simpa [sigma12EndpointRemainder, caseI1423Sigma12Endpoint] using h12q
  have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
    (by exact_mod_cast hD2) hlarge
  have hend := caseI1423EndpointSourceBounds_evenEndpoint_explicit
    S H C K d Δ L R hH hCpos hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hL hfinite hR _hratio
      D M hD3 hscalarD hM hM2 h2σ
  have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) := by
    simpa [z, σ] using g.hpowerOrder.trans (Nat.le_ceil _)
  have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
    hlarge hM hM2 hzσ
  have hi := (h146 (D : ℝ) hD146).1
  have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
      errorEnvelope H M (D : ℝ) d 2 := by
    apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
    rw [hH.betaHat_eq]
    exact ⟨hEvenLower, by simpa [σ] using h2σ⟩
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hDreal
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast hD3
    exact (Real.lt_log_iff_exp_lt hDpos).2 he
  have hlllog : Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog]
  have hzD : (z : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (Nat.ceil_le.mpr (by
      calc
        (D : ℝ) ^ (1 / (2 : ℝ)) ≤ (D : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hDreal.le
          norm_num
        _ = (D : ℝ) := by norm_num))
  have hEσ0 : 0 ≤ errorEnvelope H M (D : ℝ) d σ :=
    errorEnvelope_nonneg H M hDreal (by dsimp [σ]; linarith [h2σ])
      (hH.positive _ _ (by dsimp [σ]; linarith [h2σ])).le
  have hzeroDirect : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      caseISigmaZeroDirectRemainder S H M D CB K d Δ := by
    have hCpos : 0 < C := by linarith [hC3]
    have hzraw := hzeroRaw
    have heq : (CB / C) * (C * claim14_5Scale S H M (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) =
        caseISigmaZeroDirectRemainder S H M D CB K d Δ := by
      unfold caseISigmaZeroDirectRemainder
      field_simp [ne_of_gt hCpos]
    rw [heq] at hzraw
    simpa [σ] using hzraw
  have hzeroSource := caseISigmaZeroDirectRemainder_le_sourceOrder
    (S := S) (H := H) (N := M) (D := D) (z := z)
    (C := C) (C145 := CB) (K := K) (d := d) (Δ := Δ)
    hDreal hll hlllog hzD (by simpa [σ] using (show (0 : ℝ) <
      sourceSigma (D : ℝ) d by linarith [h2σ]))
    hCpos hCB.le (by simpa [σ] using hEσ0)
  have hbudgetTransport : sigma12InheritedBudget S H M D z C K d Δ σ ≤
      sigma12InheritedBudget S H M D z C K d Δ 2 := by
    unfold sigma12InheritedBudget
    apply mul_le_mul_of_nonneg_left hEtransport
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hCpos.le (Real.exp_pos _).le)
        (suzukiVProduct_pos S (z : ℝ)).le)
      (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _)
  have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
    apply hzeroDirect.trans
    calc
      caseISigmaZeroDirectRemainder S H M D CB K d Δ ≤
          caseISourceOrderCoefficient (CB / C) (D : ℝ) d *
            sigma12InheritedBudget S H M D z C K d Δ σ := hzeroSource
      _ ≤ caseISourceOrderCoefficient (CB / C) (D : ℝ) d *
            sigma12InheritedBudget S H M D z C K d Δ 2 := by
        apply mul_le_mul_of_nonneg_left hbudgetTransport
        unfold caseISourceOrderCoefficient
        exact div_nonneg (div_nonneg hCB.le hCpos.le) (by positivity)
      _ = (CB / C) * caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
        simp [caseISourceOrderCoefficient, caseI1423RemainderUnit, σ]
        ring
  have hAactual : 0 ≤ CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R := by
    positivity
  have hAupper : CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R ≤ Amax := by
    have hb := caseI_endpointCoefficient_le_commonScale
      (A := (1 : ℝ)) (C := C) (C145 := CB) (K := K) (L := L) (R := R)
      (by norm_num) hC3 (by simpa using hCBC) (by linarith [hL]) (by linarith [hR])
    norm_num at hb
    simpa [Amax] using hb
  obtain ⟨qgap, hqgap, hcoefGap⟩ := hcoef C1 K (D : ℝ)
    (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R)
    hcoefC1 hK (by exact_mod_cast hD2) hAactual hAupper hlarge
  have hqrho : q12.ρ = qgap.ρ := by rw [hq12, hqgap]
  have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ 2 := by
    unfold sigma12InheritedBudget
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hCpos.le (Real.exp_pos _).le)
          (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
      (errorEnvelope_nonneg H M hDreal (by norm_num)
        (hH.positive _ _ (by norm_num)).le)
  have hunit : (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ =
      caseISourceOrderCoefficient
          (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R)
          (D : ℝ) d * sigma12InheritedBudget S H M D z C K d Δ 2 := by
    simp [caseI1423RemainderUnit, caseISourceOrderCoefficient, σ]
    ring
  have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiVProduct S z * (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
          Real.log ((D : ℝ) ^ (1 / σ))) +
        caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
      (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ 2 := by
    have hsrcBound := add_le_add (add_le_add hzeroUnit hend.1) hend.2
    calc
      _ ≤ (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R) *
          caseI1423RemainderUnit
            (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
        linarith
      _ = _ := hunit
      _ ≤ (1 - qgap.ρ) * sigma12InheritedBudget S H M D z C K d Δ 2 :=
        mul_le_mul_of_nonneg_right hcoefGap hbudget
      _ = _ := by rw [hqrho]
  have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (N := M) S hD4 (by norm_num : (2 : ℝ) ≤ 2) hz
  have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) = 0 := by
    simpa [lemma144_realTau_eq_s_of_caseI hD4 (by norm_num : (2 : ℝ) ≤ 2)] using h2raw
  have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
      ((D : ℝ) ^ (1 / (2 : ℝ))) ≤
      sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (suzukiVProduct S z) 2 M D σ 2 +
        sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S z) C K Δ M D σ 2 := by
    change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ 2 ≤ _
    exact h10
  dsimp [CaseIEvenEndpointSigma11Edge] at h11
  rw [h149, h2]
  linarith [hmiddle, h11, h12qSupported, hside]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIMovingFinal

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

private theorem wu408_caseII_raw_cubic_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  exact MathlibNt.SieveTheory.caseII_cubic_carrier_quotient_scale
    (D := D) (Dmin := Dmin) (d := d) S hDmin hD

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIMovingSuccessor

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

theorem pointwiseInductionContract_of_movingDomainIH
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N D Dmin : ℕ) (σ τ : ℝ)
    (hDmin : 2 ≤ Dmin)
    (hprime : ∀ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊, p.Prime)
    (hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D Dmin σ τ)
    (hinherited : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hV : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      0 ≤ suzukiVProduct S p)
    (hC : 0 ≤ C)
    (hSource : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p))
    (hError : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
    (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
    (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin) :
    PointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ τ := by
  have hnatural : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ τ := by
    intro p hpCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊ :=
      (Finset.mem_filter.mp hpCarrier).1
    have hpPrime : p.Prime := hprime p hpSupport
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hp0 : 0 < p := hpPrime.pos
    have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
      ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    have h2pD : 2 * p ≤ D :=
      (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)
    have hrecursive : recursiveCoordinate D p ∈
        KappaOneModel.parityDomain 2 (N - 1) :=
      parityDomain_mono (hinherited p hpCarrier)
        (coordinate_bounds hp2 h2pD).1
    exact hIH (D ⌈/⌉ p) p hqThreshold hq2 hp2
      (recursiveCoordinate D p) hrecursive (hrecursiveSigma p hpCarrier)
      (recursiveCoordinate_power_identity hp2 hq2)
  have hlog : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    intro p hpCarrier
    have hpSupport := (Finset.mem_filter.mp hpCarrier).1
    have hp0 : 0 < p := (hprime p hpSupport).pos
    have hqThreshold := ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    exact (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega))).le
  exact naturalCeilContract_to_sourceCoordinate
    (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    2 C K Δ N D σ τ hV hC hlog hSource hError hnatural

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISourceLargeLogPointwiseProducer

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in

private lemma wu397_endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 3000000 in

private lemma wu397_endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring

set_option maxHeartbeats 3000000 in

private lemma wu397_endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]

set_option maxHeartbeats 3000000 in

private lemma wu397_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

set_option maxHeartbeats 3000000 in

private lemma wu397_endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        wu397_endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          wu397_endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          wu397_endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ

set_option maxHeartbeats 3000000 in

private theorem wu397_endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
  rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD]
  have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) / Real.log (D : ℝ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) /
        (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    exact wu397_endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
      hscalarMul hpowe
  exact wu397_endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
    hlog hσ0 hC (Real.exp_pos _) hll
    (suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
    hL hR hE0 htransport hnorm

set_option maxHeartbeats 3000000 in

private lemma wu397_endpoint_sigma12_final_algebra_pointwise
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V / σ := by positivity
  calc
    q * σ * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ) *
        (V * 2 * R * σ * logσ * E0) :=
          mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V / σ) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by
          field_simp [ne_of_gt hσ]
          ring
    _ ≤ (12 * R * E0 * V / σ) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 / σ := by ring

set_option maxHeartbeats 3000000 in

theorem caseI1423EndpointSourceBounds_sharp_of_source
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ (N : ℕ) (s : ℝ), 2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)))
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * Real.log (Real.exp 1 * σ))) :
    ∀ (D N : ℕ) (s : ℝ), 3 ≤ D →
      K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
          Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
          Real.log (Real.log (D : ℝ)) /
          (Real.log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
      2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      s ≤ sourceSigma (D : ℝ) d →
      let σ := sourceSigma (D : ℝ) d
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      let B := sigma12InheritedBudget S H N D z C K d Δ s
      caseI1423Sigma11Endpoint S N D z K s σ ≤
          (6 * L * R / (C * Real.exp (Real.sqrt K))) *
            caseI1423RemainderUnit B (D : ℝ) σ ∧
        caseI1423Sigma12Endpoint S H N D z C K d Δ s σ ≤
          (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := Real.exp (Real.sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D N s hD3 hscalar hN hs hdom
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hdelta : (s / (s - 1)) ^ Δ ≤ 2 := by
    have hb : s / (s - 1) ≤ 2 := by
      apply (div_le_iff₀ hsm0).2
      linarith
    have hb1 : 1 ≤ s / (s - 1) := by
      apply (le_div_iff₀ hsm0).2
      linarith
    calc
      (s / (s - 1)) ^ Δ ≤ (2 : ℝ) ^ Δ :=
        Real.rpow_le_rpow (zero_le_one.trans hb1) hb hΔ0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
      _ = 2 := by norm_num
  intro hsσ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let T := H.T (ErrorSign.ofDepth N) s
  let E0 := errorEnvelope H N (D : ℝ) d s
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    have : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 this
  have hσ2 : 2 ≤ σ := hs.trans hsσ
  have hσ0 : 0 < σ := by linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H N hD hs0.le
      (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hrev := hratio (ErrorSign.ofDepth N) s σ hs hsσ
  have hfin := hfinite N s hN hs hdom
  have htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth N) s hs0
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : s * T ≤ E0 := by
      dsimp [T, E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + s ^ d / Real.log (D : ℝ) := by
        have : 0 ≤ s ^ d / Real.log (D : ℝ) := div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase hs0.le
      have hsp := mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le hTpos.le)
      simpa [E0, errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
          L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := hfin
      _ ≤ L * (s * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        exact mul_le_mul_of_nonneg_right (by linarith)
          (hH.positive _ _ hsm0).le
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * (s * T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [T, proposition131iiiReverseRatio] at hquot ⊢
        nlinarith [hquot, hTpos.le]
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s ≤
      2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract N (D := (D : ℝ)) (d := d) (Δ := Δ) (s := s) hD hs
    apply hfixed.trans
    dsimp [caseISigma12QDFixedFactor]
    dsimp [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1) /
        H.T (ErrorSign.ofDepth N) s := by
      exact div_nonneg (hH.positive _ _ hsm0).le (hH.positive _ _ hs0).le
    have hfac : (s / (s - 1)) ^ Δ *
        (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
          H.T (ErrorSign.ofDepth N) s) ≤
        2 * (R * (σ * Real.log (Real.exp 1 * σ))) := by
      exact mul_le_mul hdelta hrev hratio0 (by positivity)
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hfac) hE0
  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact ((Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he).le
  have hpowden : (Real.log (D : ℝ)) ^ (1 - Δ) ≤ Real.log (D : ℝ) := by
    calc
      (Real.log (D : ℝ)) ^ (1 - Δ) ≤ (Real.log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ = Real.log (D : ℝ) := by norm_num
  have hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
          (Real.log (D : ℝ)) ^ (-Δ) * (Real.log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (Real.log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (Real.log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
      Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ) := by
    exact (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · exact wu397_endpoint_sigma11_bound S H C K d Δ L R N D s hC
      (by linarith : 0 < (D : ℝ)) hlog hll hσ0
      (by linarith [hL]) (by linarith [hR]) (by simpa [E0] using hE0)
      (by simpa [σ, E0] using htransport)
      (by simpa [σ] using hscalarMul) hpowe
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12 : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ) ≤ 1 := by
      calc
        K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
            Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ) ≤
          K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
            Real.log (Real.log (D : ℝ)) /
              (Real.log (D : ℝ)) ^ (1 - Δ) := by
                apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpowden
        _ ≤ 1 := hscalar
    have hscalar12Mul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) :=
      (div_le_one hlog).mp hscalar12
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact wu397_endpoint_sigma12_final_algebra_pointwise
      (qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s)
      (suzukiVProduct S (z : ℝ)) K R σ
      (Real.log (Real.exp 1 * σ)) E0 (Real.log (Real.log (D : ℝ)))
      (Real.log (D : ℝ)) (by linarith [hR] : 0 ≤ R) hσ0 hE0
      (suzukiVProduct_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul

set_option maxHeartbeats 3000000 in

private theorem wu397_caseI_inheritedCoordinate_gt_pointwise
    {D p : ℕ} {s : ℝ}
    (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    s - 1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / s) ∈ Set.Ioi 0 by exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have hsne : s ≠ 0 := ne_of_gt hs
  have : s < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    field_simp [hsne] at hloglt ⊢
    nlinarith
  linarith

set_option maxHeartbeats 3000000 in

theorem exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ) (s : ℝ),
        C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K →
        2 ≤ M →
        s ∈ KappaOneModel.parityDomain 2 M →
        s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
        2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        s ≤ sourceSigma (D : ℝ) d →
        H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
        suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
          suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ *
            finiteSourceLayer 1 2 M s +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s := by
  have hd1 : 1 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
    have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
    have hseven : 7 < 7 / (1 - Δ) := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    linarith [hsrc.h14_1]
  obtain ⟨L, hL, hfinite⟩ :=
    finiteSourceLayer_pred_le_uniform_oppositeHat
      (lemma132_finiteLayerHatUniform_slack hH)
  obtain ⟨R, hR, hratio⟩ :=
    proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
  let Amax : ℝ := 1 + 2 * L * R + 12 * R
  have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
  obtain ⟨C1coef, hC1coef, hcoef⟩ :=
    exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
      hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
  obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
    exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_sigmaZero_uniform_strict_in_S H hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
  obtain ⟨D12, hD12pos, h12⟩ :=
    exists_sigmaTwelve_internal_contraction_binderUniform_in_S
      (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨D146, hD146pos, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
  obtain ⟨Drec, hrec⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨Derr, herr⟩ := eventually_atTop.1
    (eventually_caseI_errorEnvelope_transport_uniform_in_S
      H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
  obtain ⟨Dpkt, hpkt⟩ := eventually_atTop.1
    (eventually_caseI_strict_pointwise_packet_uniform_in_S H hH hd1 hsrc.hDelta_pos
      (show 2 ≤ (2 : ℕ) by norm_num))
  let Dcut : ℝ := max 4 (max D12 (max D146 (max Dg
    (max (Drec : ℝ) (max (Derr : ℝ) (Dpkt : ℝ))))))
  have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨C1cut, hC1cut, hcut⟩ :=
    exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
  let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
  have hC1min : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K M D s hC1 hCcommon hK hlocal hM hsdom hspred hs hsLower
    hlarge hsσ hthreshold hglobal
  have hCBC : CB ≤ C := (le_max_right 3 CB).trans hCcommon
  have hC3 : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
  have hCpos : 0 < C := by linarith
  have hcoefC1 : C1coef ≤ C1 :=
    (le_max_left C1coef (max C1scalar (max C1B C1cut))).trans
      ((le_max_right 1 _).trans hC1)
  have hscalarC1 : C1scalar ≤ C1 :=
    (le_max_left C1scalar (max C1B C1cut)).trans
      ((le_max_right C1coef _).trans ((le_max_right 1 _).trans hC1))
  have hcaseBC1 : C1B ≤ C1 :=
    (le_max_left C1B C1cut).trans
      ((le_max_right C1scalar _).trans
        ((le_max_right C1coef _).trans ((le_max_right 1 _).trans hC1)))
  have hcutC1 : C1cut ≤ C1 :=
    (le_max_right C1B C1cut).trans
      ((le_max_right C1scalar _).trans
        ((le_max_right C1coef _).trans ((le_max_right 1 _).trans hC1)))
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D by
      by_contra hn
      have hD0 : D = 0 := by omega
      subst D
      norm_num at hlarge
      have hC10 : 0 ≤ C1 :=
        (show (0 : ℝ) ≤ 1 by norm_num).trans (hC1min.trans hC1)
      have hKpow : 0 ≤ K ^ Θ := Real.rpow_nonneg (by linarith) _
      nlinarith [mul_nonneg hC10 hKpow])
  have hDcutD : Dcut < (D : ℝ) := hcut C1 K (D : ℝ) hcutC1 hK hDpos hlarge
  have hD4 : 4 ≤ D := by
    exact_mod_cast ((le_max_left 4 _).trans hDcutD.le)
  have hD3 : 3 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hD12 : D12 ≤ (D : ℝ) :=
    (le_max_left D12 _).trans ((le_max_right 4 _).trans hDcutD.le)
  have hD146 : D146 ≤ (D : ℝ) :=
    (le_max_left D146 _).trans
      ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))
  have hDg : Dg ≤ (D : ℝ) :=
    (le_max_left Dg _).trans
      ((le_max_right D146 _).trans
        ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le)))
  have hDrec : Drec ≤ D := by
    exact_mod_cast ((le_max_left (Drec : ℝ) _).trans
      ((le_max_right Dg _).trans
        ((le_max_right D146 _).trans
          ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le)))))
  have hDerr : Derr ≤ D := by
    exact_mod_cast ((le_max_left (Derr : ℝ) (Dpkt : ℝ)).trans
      ((le_max_right (Drec : ℝ) _).trans
        ((le_max_right Dg _).trans
          ((le_max_right D146 _).trans
            ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))))))
  have hDpkt : Dpkt ≤ D := by
    exact_mod_cast ((le_max_right (Derr : ℝ) (Dpkt : ℝ)).trans
      ((le_max_right (Drec : ℝ) _).trans
        ((le_max_right Dg _).trans
          ((le_max_right D146 _).trans
            ((le_max_right D12 _).trans ((le_max_right 4 _).trans hDcutD.le))))))
  have g := hg D M hDg s hs hsσ
  have hrecursiveD := hrec D hDrec S
  have hinheritedForError : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    apply parityDomain_mono hspred
    exact (wu397_caseI_inheritedCoordinate_gt_pointwise
      (Nat.prime_of_mem_primeFactors hp'.1).two_le (by omega)
      (by linarith) hp'.2.2).le
  have herrorD := herr D hDerr S
  have herror := herrorD M s hs hinheritedForError (hrecursiveD s hs)
  obtain ⟨hprime, hscale, hinherited, hsource, herror', hceil, hT, h1413⟩ :=
    hpkt D hDpkt S M s hM hspred hs herror
  let σ : ℝ := sourceSigma (D : ℝ) d
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊ := rfl
  have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hprimeZ : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp; exact hprime p (Finset.mem_filter.mp hp).1
  have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s →
      p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s := by
    intro p hp
    simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
  have hscaleZ : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S z) D 2 σ s := by
    intro p hp; exact hscale p (toFull p hp)
  have hinheritedZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp; exact hinherited p (toFull p hp)
  have hsourceZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      finiteSourceLayer 1 2 (M - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (M - 1) (inheritedCoordinate D p) := by
    intro p hp; exact hsource p (toFull p hp)
  have herrorZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
    intro p hp; exact herror' p (toFull p hp)
  have hrecursiveZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
    intro p hp; exact hrecursiveD s hs p (toFull p hp)
  have hpoint : PointwiseInductionContract
      (suzukiSupportedBelow S z) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ M D σ s :=
    pointwiseInductionContract_of_movingDomainIH S H C K d Δ M D 2 σ s
      (by norm_num) hprimeZ hscaleZ hinheritedZ
      (by intro p _; exact (suzukiVProduct_pos S p).le) hCpos.le hsourceZ herrorZ
      hrecursiveZ hglobal
  have h10 := equation14_10_finset_assembly
    (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
    (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S z) 2 C K Δ M D σ s
    (ne_of_gt (suzukiVProduct_pos S z))
    (by intro p hp; have hpS := (Finset.mem_filter.mp hp).1
        exact (S.nu_pos_of_prime p (hprimeZ p hpS)
          ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
  have h149 : suzukiActualT S M D z =
      suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / s)) +
          suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / s)) := by
    by_cases hOddM : Odd M
    · have hs3 : 3 ≤ s := by
        norm_num [ErrorSign.ofDepth, hOddM, ErrorSign.epsilon] at hsLower
        exact hsLower
      exact suzuki_equation14_9_natCeil S hM (by omega) hs3 hz g.hpowerOrder
    · exact suzuki_equation14_9_strict S hM
        (by intro hodd; exact (hOddM hodd).elim) g.hpowerOrder
  have h11raw := caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
    (S := S) (β := (2 : ℝ)) (s := s) (τ := s) (σ := σ)
    (K := K) (N := M) (D := D) (z := z)
    (by norm_num) hsdom hspred le_rfl hsσ hDreal g.hpowerS g.hpowerS
      g.hpowerSigma g.hpowerOrder le_rfl hz hK hlocal
  have h11 : sigmaEleven (suzukiSupportedBelow S z) S.nu
      (fun p => suzukiVProduct S p) (suzukiVProduct S z) 2 M D σ s ≤
      suzukiVProduct S z * finiteSourceLayer 1 2 M s +
        caseI1423Sigma11Endpoint S M D z K s σ := by
    simpa [caseI1423Sigma11Endpoint, div_self (ne_of_gt (by linarith : 0 < s))] using h11raw
  obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
    h12 S C K hK hlocal hCpos.le D M s z hD12 (by linarith) hsLower
      g.hsigma hsσ hDreal g.hpowerS g.hpowerSigma g.hpowerOrder hz
      hthreshold.le hceil hT h1413
  have hcarrier : sigmaOneCarrier (suzukiSupportedBelow S z) D σ s =
      sigmaOneCarrier S.prodPrimes.primeFactors D σ s := by
    ext p
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, _⟩, hpw, hpv⟩; exact ⟨hpS, hpw, hpv⟩
    · rintro ⟨hpS, hpw, hpv⟩
      exact ⟨⟨hpS, (nat_lt_natCeil_iff_lt_real
        (natCast_rpow_one_div_pos (by omega) s) hz).2 hpv⟩, hpw, hpv⟩
  have h12qSupported :
      sigmaTwelve (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ M D σ s ≤
        q12.ρ * sigma12InheritedBudget S H M D z C K d Δ s +
          caseI1423Sigma12Endpoint S H M D z C K d Δ s σ := by
    rw [show suzukiSupportedBelow S z =
      S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
    rw [sigmaTwelve_supportedBelow_eq_full S
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ M D z σ s (Nat.le_ceil _)]
    simpa [σ, caseI1423Sigma12Endpoint, sigma12EndpointRemainder,
      div_self (ne_of_gt (by linarith : 0 < s))] using h12q
  have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
    (by exact_mod_cast hD2) hlarge
  have hend := caseI1423EndpointSourceBounds_sharp_of_source
    S H C K d Δ L R hH hCpos hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
      hL hfinite hR hratio D M s hD3 hscalarD hM hs hspred hsσ
  have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) :=
    g.hpowerOrder.trans (Nat.le_ceil _)
  have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
    hlarge hM hzσ
  have hzeroDirect : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      caseISigmaZeroDirectRemainder S H M D CB K d Δ := by
    have hzraw := hzeroRaw
    have heq : (CB / C) * (C * claim14_5Scale S H M (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) =
        caseISigmaZeroDirectRemainder S H M D CB K d Δ := by
      unfold caseISigmaZeroDirectRemainder
      field_simp [ne_of_gt hCpos]
    rw [heq] at hzraw
    simpa [σ] using hzraw
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hDreal
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast hD3
    exact (Real.lt_log_iff_exp_lt hDpos).2 he
  have hlllog : Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog]
  have hzD : (z : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (Nat.ceil_le.mpr (by
      calc
        (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hDreal.le
          have hs0 : 0 < s := by linarith
          exact (div_le_one (by linarith : 0 < s)).2 (by linarith)
        _ = (D : ℝ) := by norm_num))
  have hEσ : 0 ≤ errorEnvelope H M (D : ℝ) d σ :=
    errorEnvelope_nonneg H M hDreal (by dsimp [σ]; linarith [g.hsigma])
      (hH.positive _ _ (by dsimp [σ]; linarith [g.hsigma])).le
  have hzeroSource := caseISigmaZeroDirectRemainder_le_sourceOrder
    (S := S) (H := H) (N := M) (D := D) (z := z)
    (C := C) (C145 := CB) (K := K) (d := d) (Δ := Δ)
    hDreal hll hlllog hzD (by simpa [σ] using (show (0 : ℝ) <
      sourceSigma (D : ℝ) d by linarith [g.hsigma]))
    hCpos hCB.le (by simpa [σ] using hEσ)
  have hi := (h146 (D : ℝ) hD146).1
  have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
      errorEnvelope H M (D : ℝ) d s := by
    apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
    rw [hH.betaHat_eq]
    exact ⟨hsLower, by simpa [σ] using hsσ⟩
  have hbudgetTransport : sigma12InheritedBudget S H M D z C K d Δ σ ≤
      sigma12InheritedBudget S H M D z C K d Δ s := by
    unfold sigma12InheritedBudget
    apply mul_le_mul_of_nonneg_left hEtransport
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hCpos.le (Real.exp_pos _).le)
        (suzukiVProduct_pos S (z : ℝ)).le)
      (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _)
  have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H M D z C K d Δ s) (D : ℝ) σ := by
    apply hzeroDirect.trans
    calc
      caseISigmaZeroDirectRemainder S H M D CB K d Δ ≤
          caseISourceOrderCoefficient (CB / C) (D : ℝ) d *
            sigma12InheritedBudget S H M D z C K d Δ σ := hzeroSource
      _ ≤ caseISourceOrderCoefficient (CB / C) (D : ℝ) d *
            sigma12InheritedBudget S H M D z C K d Δ s := by
        apply mul_le_mul_of_nonneg_left hbudgetTransport
        unfold caseISourceOrderCoefficient
        exact div_nonneg (div_nonneg hCB.le hCpos.le)
          (mul_nonneg hll.le (by linarith [g.hsigma]))
      _ = _ := by
        simp [caseISourceOrderCoefficient, caseI1423RemainderUnit, σ]
        ring
  have hAactual : 0 ≤ CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R := by positivity
  have hAupper : CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R ≤ Amax := by
    have hb := caseI_endpointCoefficient_le_commonScale
      (A := (1 : ℝ)) (C := C) (C145 := CB) (K := K) (L := L) (R := R)
      (by norm_num) hC3 (by simpa using hCBC) (by linarith [hL]) (by linarith [hR])
    norm_num at hb
    simpa [Amax] using hb
  obtain ⟨qgap, hqgap, hcoefGap⟩ := hcoef C1 K (D : ℝ)
    (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R)
    hcoefC1 hK (by exact_mod_cast hD2) hAactual hAupper hlarge
  have hqrho : q12.ρ = qgap.ρ := by rw [hq12, hqgap]
  have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ s := by
    unfold sigma12InheritedBudget
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hCpos.le (Real.exp_pos _).le)
          (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
      (errorEnvelope_nonneg H M hDreal (by linarith)
        (hH.positive _ _ (by linarith)).le)
  have hunit : (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ s) (D : ℝ) σ =
      caseISourceOrderCoefficient
          (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R)
          (D : ℝ) d * sigma12InheritedBudget S H M D z C K d Δ s := by
    simp [caseI1423RemainderUnit, caseISourceOrderCoefficient, σ]
    ring
  have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        caseI1423Sigma11Endpoint S M D z K s σ +
        caseI1423Sigma12Endpoint S H M D z C K d Δ s σ ≤
      (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ s := by
    have hsrcBound := add_le_add (add_le_add hzeroUnit hend.1) hend.2
    calc
      _ ≤ (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R) *
          caseI1423RemainderUnit
            (sigma12InheritedBudget S H M D z C K d Δ s) (D : ℝ) σ := by
        linarith
      _ = _ := hunit
      _ ≤ (1 - qgap.ρ) * sigma12InheritedBudget S H M D z C K d Δ s :=
        mul_le_mul_of_nonneg_right hcoefGap hbudget
      _ = _ := by rw [hqrho]
  have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (N := M) S hD4 hs hz
  have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / s)) = 0 := by
    simpa [lemma144_realTau_eq_s_of_caseI hD4 hs] using h2raw
  have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
      ((D : ℝ) ^ (1 / s)) ≤
      sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (suzukiVProduct S z) 2 M D σ s +
        sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S z) C K Δ M D σ s := by
    change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ s ≤ _
    exact h10
  rw [h149, h2]
  linarith [hzeroDirect, hmiddle, h11, h12qSupported, hside]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144NoDminMovingBridge

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem claim14_5VProduct_le_suzukiVProduct
    (S : BoundingSieve) {z D : ℝ} (hzD : z ≤ D) :
    claim14_5VProduct S D ≤ suzukiVProduct S z := by
  simpa only [claim14_5VProduct, suzukiVProduct] using
    (suzukiVProduct_mono_antitone S hzD)

set_option maxHeartbeats 1200000 in

theorem ActualClaim145BoundAt.to_lemma144_moving_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ))
    (hscalar : C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤ C)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hsig : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by
    by_cases hodd : N % 2 = 1
    · rw [KappaOneModel.parityDomain, ite_eq_left hodd] at hs
      norm_num at hs
      exact lt_trans zero_lt_one hs
    · rw [KappaOneModel.parityDomain, ite_eq_right hodd] at hs
      exact lt_of_lt_of_le (by norm_num) hs
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hV := claim14_5VProduct_le_suzukiVProduct S hzD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz0 : 0 ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) :=
    (suzukiVProduct_pos S _).le
  have hratio0 : 0 ≤ C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) :=
    div_nonneg hC145 (mul_pos hlog hsig).le
  have hmain := finiteSourceLayer_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2) N hs
  change suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K s at hclaim
  apply hclaim.trans
  unfold claim14_5Scale
  calc
    C145 * (claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ))
        = claim14_5VProduct S (D : ℝ) *
            (C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) *
              Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
                (Real.log (D : ℝ)) ^ (-Δ)) := by ring
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
      gcongr
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 N s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmain) hVz0

set_option maxHeartbeats 1200000 in

noncomputable def claim145UniformNormalizationConstant (C145 d : ℝ) : ℝ :=
  C145 / (Real.log 2 * sourceSigma 2 d)

set_option maxHeartbeats 1200000 in

theorem claim145_uniform_scalar_normalization
    (C145 d : ℝ) (hC145 : 0 ≤ C145) (hd : 0 < d) :
    0 ≤ claim145UniformNormalizationConstant C145 d ∧
      ∀ D : ℕ, 2 ≤ D →
        C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
          claim145UniformNormalizationConstant C145 d := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hinner2 : 1 < Real.log (27 * (2 : ℝ)) := by
    have harg : 0 < 27 * (2 : ℝ) := by norm_num
    apply (Real.lt_log_iff_exp_lt harg).2
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hsigma2 : 0 < sourceSigma 2 d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hlog2 _) (Real.log_pos hinner2)
  have hden2 : 0 < Real.log 2 * sourceSigma 2 d := mul_pos hlog2 hsigma2
  constructor
  · exact div_nonneg hC145 hden2.le
  intro D hD
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : 0 < (D : ℝ) := by positivity
  have hlogD : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlog_mono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hDpos hDreal
  have hrpow_mono :
      (Real.log (2 : ℝ)) ^ (1 / d) ≤
        (Real.log (D : ℝ)) ^ (1 / d) :=
    Real.rpow_le_rpow hlog2.le hlog_mono (by positivity)
  have h27mono : (27 : ℝ) * 2 ≤ 27 * (D : ℝ) := by nlinarith
  have hlog27Dpos : 0 < Real.log (27 * (D : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog27mono :
      Real.log (27 * (2 : ℝ)) ≤ Real.log (27 * (D : ℝ)) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < 27 * (2 : ℝ) by norm_num)
      (show 0 < 27 * (D : ℝ) by positivity) h27mono
  have hloglog_mono :
      Real.log (Real.log (27 * (2 : ℝ))) ≤
        Real.log (Real.log (27 * (D : ℝ))) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < Real.log (27 * (2 : ℝ)) by linarith [hinner2])
      hlog27Dpos hlog27mono
  have hsigma_mono : sourceSigma 2 d ≤ sourceSigma (D : ℝ) d := by
    unfold sourceSigma
    exact mul_le_mul hrpow_mono hloglog_mono
      (Real.log_pos hinner2).le (Real.rpow_nonneg hlogD.le _)
  have hden_mono :
      Real.log 2 * sourceSigma 2 d ≤
        Real.log (D : ℝ) * sourceSigma (D : ℝ) d :=
    mul_le_mul hlog_mono hsigma_mono hsigma2.le hlogD.le
  exact div_le_div_of_nonneg_left hC145 hden2 hden_mono

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144NoDminFullInduction

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem natCeil_rpow_le_self_on_parityDomain
    {N D : ℕ} {s : ℝ} (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 N) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hs1 : 1 < s := by
    by_cases hodd : N % 2 = 1
    · simp [KappaOneModel.parityDomain, hodd] at hs
      norm_num at hs ⊢
      exact hs
    · have hs2 : 2 ≤ s := by
        simpa [KappaOneModel.parityDomain, hodd] using hs
      linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  apply Nat.ceil_le.mpr
  calc
    (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one hs0).2 hs1.le)
    _ = (D : ℝ) := Real.rpow_one _

set_option maxHeartbeats 1200000 in

theorem actualClaim145_to_moving_at_common_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply ActualClaim145BoundAt.to_lemma144_moving_of_scalar S H hC145 hH hD hs
    (by exact_mod_cast natCeil_rpow_le_self_on_parityDomain hD hs)
  · exact (claim145_uniform_scalar_normalization C145 d hC145 hd).2 D hD |>.trans hCnorm
  · exact hclaim

set_option maxHeartbeats 1200000 in

theorem lemma14_4_noDmin_successor_of_actual_cases
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ} (N : ℕ)
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (_hK : 2 ≤ K) (_hlocal : HasDimensionOneLocalProductBound S K)
    (hpred : Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (hclaim : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H (N + 1) D d Δ K s C145)
    (hcaseI : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ¬ (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ¬ Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)))
    (hcaseII : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2 := by
  have hpredGlobal := lemma144MovingDomainGlobalDepthAt_of_natCeil
    S H C K d Δ N 2 hpred
  intro D _hcut hD s hs hsSigma hz
  by_cases hs2 : 2 ≤ s
  · by_cases hregime :
        Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s
    · exact actualClaim145_to_moving_at_common_constant S H hC145 hd hCnorm hH hD hs
        (hclaim D s hD hs2 hregime)
    · by_cases hII : Lemma144CaseIIFinalSide (N + 1) s
      · exact hcaseII D s hD hs hsSigma hz hII hpredGlobal
      · exact hcaseI D s hD hs hsSigma hz hregime hII hpredGlobal
  · have hodd : Odd (N + 1) := by
      by_contra heven
      have hmod : (N + 1) % 2 ≠ 1 := by simpa [Nat.odd_iff] using heven
      have : 2 ≤ s := by simpa [KappaOneModel.parityDomain, hmod] using hs
      exact hs2 this
    have hII : Lemma144CaseIIFinalSide (N + 1) s :=
      ⟨hodd, le_trans (le_of_not_ge hs2) (by norm_num)⟩
    exact hcaseII D s hD hs hsSigma hz hII hpredGlobal

set_option maxHeartbeats 1200000 in

theorem lemma14_4_noDmin_allDepth_induction
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ)
    (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
    (hsucc : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 →
      Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hbase
  | succ N hN ih => exact hsucc N hN ih

set_option maxHeartbeats 1200000 in

theorem lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
    (hclaim : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145)
    (hcaseI : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ¬ (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ¬ Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)))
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
  apply lemma14_4_noDmin_allDepth_induction S H C K d Δ hbase
  intro N hN hpred
  exact lemma14_4_noDmin_successor_of_actual_cases S H N hC145 hd hCnorm
    hH hK hlocal hpred
    (fun D s hD hs hregime => hclaim (N + 1) D s (by omega) hD hs hregime)
    (fun D s hD hs hsSigma hz hregime hside hglobal =>
      hcaseI N D s hN hD hs hsSigma hz hregime hside hglobal)
    (fun D s hD hs hsSigma hz hside hglobal =>
      hcaseII N D s hN hD hs hsSigma hz hside hglobal)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144BaseOneAllD

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

noncomputable def lemma144BaseOneUniformConstant (K Δ : ℝ) : ℝ :=
  9 * K * (Real.log 2) ^ (Δ - 1) / Real.exp (Real.sqrt K)

set_option maxHeartbeats 1200000 in

noncomputable def lemma144BaseOneGlobalConstant (Δ : ℝ) : ℝ :=
  18 * (Real.log 2) ^ (Δ - 1)

set_option maxHeartbeats 1200000 in

theorem lemma144BaseOneUniformConstant_le_global
    {K Δ : ℝ} (hK : 0 ≤ K) :
    lemma144BaseOneUniformConstant K Δ ≤ lemma144BaseOneGlobalConstant Δ := by
  have hsqrt : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsquare : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK
  have hseries := Real.pow_div_factorial_le_exp (Real.sqrt K) hsqrt 2
  norm_num [Nat.factorial] at hseries
  rw [hsquare] at hseries
  have hexp : 0 < Real.exp (Real.sqrt K) := Real.exp_pos _
  have hratio : K / Real.exp (Real.sqrt K) ≤ 2 := by
    apply (div_le_iff₀ hexp).2
    linarith
  have hpow : 0 ≤ (Real.log 2) ^ (Δ - 1) := Real.rpow_nonneg (Real.log_pos (by norm_num)).le _
  unfold lemma144BaseOneUniformConstant lemma144BaseOneGlobalConstant
  calc
    9 * K * (Real.log 2) ^ (Δ - 1) / Real.exp (Real.sqrt K) =
        9 * (Real.log 2) ^ (Δ - 1) * (K / Real.exp (Real.sqrt K)) := by ring
    _ ≤ 9 * (Real.log 2) ^ (Δ - 1) * 2 := by gcongr
    _ = 18 * (Real.log 2) ^ (Δ - 1) := by ring

set_option maxHeartbeats 1200000 in

private theorem wu412_baseOne_localError_le_uniformEnvelope
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D : ℕ} {d Δ C K s : ℝ}
    (hD : 2 ≤ D) (hΔ1 : Δ < 1) (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
    (hK : 2 ≤ K) (hs : 1 < s) (hs3 : s ≤ 3) :
    9 * K / (s * Real.log (D : ℝ)) ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
        (Real.log (D : ℝ)) ^ (-Δ) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogmono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show (0 : ℝ) < 2 by norm_num) (zero_lt_one.trans hD1)
      (by exact_mod_cast hD)
  have hexp0 : 0 < Real.exp (Real.sqrt K) := Real.exp_pos _
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hpow :
      (Real.log (D : ℝ)) ^ (Δ - 1) ≤ (Real.log 2) ^ (Δ - 1) :=
    Real.rpow_le_rpow_of_nonpos hlog2 hlogmono (by linarith)
  have hcoef0 :
      9 * K * (Real.log 2) ^ (Δ - 1) ≤
        C * Real.exp (Real.sqrt K) := by
    have hm := mul_le_mul_of_nonneg_right hC hexp0.le
    simpa [lemma144BaseOneUniformConstant, div_eq_mul_inv] using hm
  have hcoef :
      9 * K * (Real.log (D : ℝ)) ^ (Δ - 1) ≤
        C * Real.exp (Real.sqrt K) := by
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hK0)).trans hcoef0
  have hraw :
      9 * K / (s * Real.log (D : ℝ)) ≤
        C * Real.exp (Real.sqrt K) * (1 / s) *
          (Real.log (D : ℝ)) ^ (-Δ) := by
    rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hs) hlog)]
    have hp := mul_le_mul_of_nonneg_right hcoef
      (Real.rpow_nonneg hlog.le (1 - Δ))
    have hpowcancel :
        (Real.log (D : ℝ)) ^ (Δ - 1) *
          (Real.log (D : ℝ)) ^ (1 - Δ) = 1 := by
      rw [← Real.rpow_add hlog]
      norm_num
    calc
      9 * K ≤
          (9 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) *
            (Real.log (D : ℝ)) ^ (1 - Δ) := by
              rw [mul_assoc, hpowcancel, mul_one]
      _ ≤ (C * Real.exp (Real.sqrt K)) *
            (Real.log (D : ℝ)) ^ (1 - Δ) := hp
      _ = (C * Real.exp (Real.sqrt K) * (1 / s) *
            (Real.log (D : ℝ)) ^ (-Δ)) *
              (s * Real.log (D : ℝ)) := by
            rw [show (1 - Δ : ℝ) = -Δ + 1 by ring, Real.rpow_add hlog,
              Real.rpow_one]
            field_simp [ne_of_gt (zero_lt_one.trans hs)]
  have hE : 1 / s ≤ errorEnvelope H 1 (D : ℝ) d s :=
    one_div_le_errorEnvelope_one_lowStrip hH hD1 (zero_lt_one.trans hs) hs3
  have hC0 : 0 ≤ C := by
    have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
      unfold lemma144BaseOneUniformConstant
      positivity
    exact hconst0.trans hC
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg hC0 hexp0.le))
    (Real.rpow_nonneg hlog.le _))

set_option maxHeartbeats 1200000 in

private theorem wu412_baseOne_lowStrip_le_uniformEnvelope
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (D : ℕ) (s : ℝ) (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 1) (hs3 : s ≤ 3)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 1 s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hs1 : 1 < s := by
    norm_num [KappaOneModel.parityDomain] at hs ⊢
    exact hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  by_cases hroot : 2 ≤ (D : ℝ) ^ (1 / s)
  · have hdom : s ∈ suzukiParityDomainOne 2 1 := by
      simpa [suzukiParityDomainOne] using hs
    have hbase := lemma14_4_base_one_natCeil
      (S := S) (D := D) (z := ⌈(D : ℝ) ^ (1 / s)⌉₊)
      (s := s) (K := K) rfl hD1 hdom hs3 hroot
      (le_trans (by norm_num) hK) hlocal
    have habs := wu412_baseOne_localError_le_uniformEnvelope
      (d := d) hH hD hΔ1 hC hK hs1 hs3
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) habs) (suzukiVProduct_nonneg S _))
  · have hrootlt : (D : ℝ) ^ (1 / s) < 2 := lt_of_not_ge hroot
    have hzle : ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ 2 := Nat.ceil_le.mpr hrootlt.le
    have hzEq : ⌈(D : ℝ) ^ (1 / s)⌉₊ = 2 := by omega
    rw [suzukiActualT_one]
    rw [suzukiSourceV_one_eq_zero_of_cube_lt_below S (by
      intro p hp
      rw [hzEq] at hp
      interval_cases p <;> norm_num <;> omega)]
    apply mul_nonneg (suzukiVProduct_nonneg S _)
    have hmain : 0 ≤ finiteSourceLayer 1 2 1 s := by
      rw [finiteSourceLayer_one_eq_lowStrip hs3]
      positivity
    have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
      errorEnvelope_nonneg H 1 hD1 hs0.le
        (hH.positive _ s hs0).le
    have hC0 : 0 ≤ C := by
      have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
        unfold lemma144BaseOneUniformConstant
        positivity
      exact hconst0.trans hC
    exact add_nonneg hmain (by positivity)

set_option maxHeartbeats 1200000 in

theorem lemma14_4_base_one_lowStrip_global_allD
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hC : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 1 → s ≤ 3 →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 1 s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
  intro D s hD hs hs3 hz2
  exact wu412_baseOne_lowStrip_le_uniformEnvelope hH hΔ1
    ((lemma144BaseOneUniformConstant_le_global (by linarith : 0 ≤ K)).trans hC)
    hK hlocal D s hD hs hs3 hz2

end MathlibNt.SieveTheory

end
