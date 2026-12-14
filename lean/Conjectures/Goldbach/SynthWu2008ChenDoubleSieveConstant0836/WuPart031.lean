import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart026

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma87FiniteSourceRecursion

open scoped Classical BigOperators

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in

noncomputable def finiteSourceLayerShiftClamp
    (β : ℝ) (M : ℕ) (τ : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayerOneClamp β M (τ - 1) (t - 1)

set_option maxHeartbeats 800000 in

@[simp] theorem finiteSourceLayerShiftClamp_eq_of_le
    (β : ℝ) (M : ℕ) {τ t : ℝ} (hτt : τ ≤ t) :
    finiteSourceLayerShiftClamp β M τ t = finiteSourceLayer 1 β M (t - 1) := by
  unfold finiteSourceLayerShiftClamp
  rw [finiteSourceLayerOneClamp_eq_of_le β M (by linarith)]

set_option maxHeartbeats 800000 in

private theorem wu252_shifted_parityDomain_mono
    {β x y : ℝ} {M : ℕ}
    (hx : x - 1 ∈ suzukiParityDomainOne β M) (hxy : x ≤ y) :
    y - 1 ∈ suzukiParityDomainOne β M := by
  by_cases hpar : M % 2 = 1
  · simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
      ite_true, Set.mem_Ioi] at hx ⊢
    linarith
  · simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
      ite_false, Set.mem_Ici] at hx ⊢
    linarith

set_option maxHeartbeats 800000 in

theorem finiteSourceLayerShiftClamp_lemmaEightSeven_conditions
    {β τ σ : ℝ} (hβ : 1 < β) (M : ℕ)
    (hτdom : τ - 1 ∈ suzukiParityDomainOne β M) (_hτσ : τ ≤ σ) :
    Continuous (finiteSourceLayerShiftClamp β M τ) ∧
      (∀ t ∈ Set.Icc τ σ, 0 ≤ finiteSourceLayerShiftClamp β M τ t) ∧
      AntitoneOn (fun t => finiteSourceLayerShiftClamp β M τ t * t)
        (Set.Icc τ σ) := by
  have hcont0 := finiteSourceLayerOneClamp_continuous hβ M hτdom
  have hcont : Continuous (finiteSourceLayerShiftClamp β M τ) := by
    unfold finiteSourceLayerShiftClamp
    exact hcont0.comp (continuous_id.sub continuous_const)
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [finiteSourceLayerShiftClamp_eq_of_le β M ht.1]
    exact finiteSourceLayer_nonneg_on_parityDomain hβ M
      (wu252_shifted_parityDomain_mono hτdom ht.1)
  · intro x hx y hy hxy
    change finiteSourceLayerShiftClamp β M τ y * y ≤
      finiteSourceLayerShiftClamp β M τ x * x
    rw [finiteSourceLayerShiftClamp_eq_of_le β M hx.1,
      finiteSourceLayerShiftClamp_eq_of_le β M hy.1]
    have hxdom := wu252_shifted_parityDomain_mono hτdom hx.1
    have hydom := wu252_shifted_parityDomain_mono hτdom hy.1
    have hw := finiteSourceLayer_weighted_antitoneOn_parityDomain hβ M
      hxdom hydom (by linarith : x - 1 ≤ y - 1)
    have hu := finiteSourceLayer_antitoneOn_parityDomain hβ M
      hxdom hydom (by linarith : x - 1 ≤ y - 1)
    nlinarith

set_option maxHeartbeats 800000 in

theorem suzukiLemmaEightSeven_finiteSourceLayer_shift
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hτdom : τ - 1 ∈ suzukiParityDomainOne β (N - 1))
    (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  let H : ℝ → ℝ := finiteSourceLayerShiftClamp β (N - 1) τ
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    finiteSourceLayerShiftClamp_lemmaEightSeven_conditions hβ (N - 1) hτdom hτσ
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hτpos : 0 < τ := by
    have hprevpos : 0 < τ - 1 :=
      KappaOneModel.closedDomain_pos hβ
        (KappaOneModel.parityDomain_subset_closedDomain β (N - 1) hτdom)
    linarith
  have hcoord : ∀ x ∈ Set.Icc w v,
      Real.log D / Real.log x ∈ Set.Icc τ σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show H (Real.log D / Real.log p) =
        finiteSourceLayer 1 β (N - 1) (Real.log D / Real.log p - 1) by
      exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1]
  have hint : (∫ t in τ..σ, H t) =
      ∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hτσ]
    intro t ht
    exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1
  rw [hprime, hint,
    finiteSourceLayerShiftClamp_eq_of_le β (N - 1) le_rfl] at h87
  exact h87

set_option maxHeartbeats 800000 in

def finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)

set_option maxHeartbeats 800000 in

noncomputable def finiteSourceRecursionIntegrand
    (β : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β (n - 1) (t - 1)

set_option maxHeartbeats 800000 in

theorem finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    finiteSourceRecursionIntegrand β N t =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold finiteSourceRecursionIntegrand finiteSourceRecursionIndices
    finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor
    · omega
    · omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨n - 1, ?_, ?_⟩
    · constructor <;> omega
    · omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1

set_option maxHeartbeats 800000 in

theorem integral_finiteSourceLayer_shift_eq_recursionIntegrand
    (β : ℝ) (N : ℕ) (τ σ : ℝ) :
    (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) =
      ∫ t in τ..σ, finiteSourceRecursionIntegrand β N t := by
  apply intervalIntegral.integral_congr
  intro t _
  exact (finiteSourceRecursionIntegrand_eq β N t).symm

set_option maxHeartbeats 800000 in

theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn

set_option maxHeartbeats 800000 in

private theorem wu252_one_step
    {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hsdom : s ∈ KappaOneModel.parityDomain β n)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1))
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
  rw [hpred] at hτdom
  have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
    unfold KappaOneModel.parityDomain at hτdom
    by_cases hp : (k + 2) % 2 = 1
    · have hprev : (k + 1) % 2 = 0 := by omega
      simp [hprev] at hτdom
      simp [KappaOneModel.eps, hp]
      linarith
    · have hp0 : (k + 2) % 2 = 0 := by omega
      have hprev : (k + 1) % 2 = 1 := by omega
      simp [hprev] at hτdom
      simp [KappaOneModel.eps, hp0]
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
            suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s (by omega : 2 ≤ k + 2)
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

set_option maxHeartbeats 800000 in

theorem parityDomain_upperClosed {β : ℝ} {m : ℕ} :
    ∀ {x y : ℝ}, x ∈ KappaOneModel.parityDomain β m → x ≤ y →
      y ∈ KappaOneModel.parityDomain β m := by
  intro x y hx hxy
  by_cases hpar : m % 2 = 1
  · simp [KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · simp [KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans hxy

set_option maxHeartbeats 800000 in

theorem Sigma11FiniteLayerMajorization
    {β s τ σ : ℝ} {N : ℕ} (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
    (1 / s) *
        (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      finiteSourceLayer 1 β N s := by
  classical
  rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
  unfold finiteSourceRecursionIntegrand
  have hint : ∀ n ∈ finiteSourceRecursionIndices N,
      IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
        MeasureTheory.volume τ σ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
    have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
    have hdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1) := by
      simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hτσ]
    apply (suzukiLayer_one_continuousOn_parityDomain hβ (n - 1)).comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    have hm := parityDomain_upperClosed hdom (sub_le_sub_right ht.1 1)
    simpa using hm
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  calc
    (∑ n ∈ finiteSourceRecursionIndices N,
        (1 / s) * ∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
        ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β n s := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnmem := Finset.mem_Icc.mp hn'.1
      have hnpar : n % 2 = N % 2 := hn'.2
      have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
      apply wu252_one_step hβ hnmem.1
      · simpa [KappaOneModel.parityDomain, hnpar] using hsdom
      · simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
      · exact hsτ
      · exact hτσ
    _ ≤ finiteSourceLayer 1 β N s := by
      unfold finiteSourceRecursionIndices finiteSourceLayer
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      · intro n hn hnnot
        have hn' := Finset.mem_filter.mp hn
        have hndom : s ∈ KappaOneModel.parityDomain β n := by
          simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
        rw [← KappaOneModel.layer_eq_suzukiLayer]
        exact KappaOneModel.nonneg_on_parityDomain hβ n s hndom

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection14LegalDomainBridge

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

theorem suzukiSourceV_eq_zero_of_pow_le
    (S : BoundingSieve) {n D z : ℕ} (hn : 1 ≤ n) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  classical
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          norm_num at hzD
          apply sum_eq_zero
          intro p hp
          have hmem := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hmem.1).2
          have hp3z3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by norm_num)
          omega
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega)]
          apply sum_eq_zero
          intro p hp
          have hcarrier := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hcarrier.1).2
          have hDpow : D ≤ p ^ (n + 4) := by
            simpa [Nat.add_assoc] using hcarrier.2.1
          have hzD' : z ^ (n + 4) ≤ D := by
            simpa [Nat.add_assoc] using hzD
          have hpPow : p ^ (n + 4) < z ^ (n + 4) :=
            Nat.pow_lt_pow_left hpz (by omega)
          omega

theorem suzukiSourceV_inner_eq_zero_of_outer_lower_fails
    (S : BoundingSieve) {n D p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (hfail : ¬ D ≤ p ^ (n + 3)) :
    suzukiSourceV S n (D ⌈/⌉ p) p = 0 := by
  apply suzukiSourceV_eq_zero_of_pow_le S hn
  by_contra h
  have hceil : D ⌈/⌉ p ≤ p ^ (n + 2) := Nat.le_of_not_ge h
  have hDmul : D ≤ p * p ^ (n + 2) :=
    (ceilDiv_le_iff_le_mul hp).1 hceil
  have hpow : p * p ^ (n + 2) = p ^ (n + 3) := by ring
  apply hfail
  simpa [hpow] using hDmul

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIEndpointBridge

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

theorem suzukiSupportedBelow_ceil_real
    (S : BoundingSieve) (y : ℝ) :
    suzukiSupportedBelow S ⌈y⌉₊ =
      S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) := by
  ext p
  simp [suzukiSupportedBelow, Nat.lt_ceil]

namespace SwitchingPrinciple.SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

end SwitchingPrinciple.SuzukiLemma144KappaOne

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseISourceRecurrence

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiSourceV_eq_recurrence_of_supported_cube
    (S : BoundingSieve) {n D z : ℕ} (hn : 2 ≤ n)
    (hcube : Odd n → ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
    suzukiSourceV S n D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S (n - 1) (D ⌈/⌉ p) p := by
  classical
  have hpred : 0 < n - 1 := by omega
  have hnrepr : n - 1 + 1 = n := by omega
  rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred]
  apply sum_subset
  · intro p hp
    exact (mem_filter.mp hp).1
  · intro p hpfull hpsource
    have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hpfull).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hp0 : 0 < p := hpprime.pos
    have hnotPred : ¬ (D ≤ p ^ ((n - 1 + 1) + 2) ∧
        (Odd (n - 1 + 1) → p ^ 3 < D)) := by
      intro hpreds
      apply hpsource
      exact mem_filter.mpr ⟨hpfull, hpreds⟩
    have hlowerFail : ¬ D ≤ p ^ (n + 2) := by
      intro hlower
      apply hnotPred
      refine ⟨?_, ?_⟩
      · simpa [hnrepr] using hlower
      · intro hnodd
        exact hcube (by simpa [hnrepr] using hnodd) p hpfull
    have hzero : suzukiSourceV S (n - 1) (D ⌈/⌉ p) p = 0 := by
      apply suzukiSourceV_inner_eq_zero_of_outer_lower_fails S (by omega) hp0
      simpa [show n - 1 + 3 = n + 2 by omega] using hlowerFail
    rw [hzero, mul_zero]

theorem sourceParityIndices_odd_eq_insert_image_pred
    {N : ℕ} (hN : Odd N) :
    sourceParityIndices N =
      insert 1 ((sourceParityIndices (N - 1)).image (fun m => m + 1)) := by
  classical
  ext n
  simp only [sourceParityIndices, mem_filter, mem_Icc, mem_insert, mem_image]
  have hN1 : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hpar⟩
    by_cases hn : n = 1
    · exact Or.inl hn
    · right
      refine ⟨n - 1, ?_, by omega⟩
      constructor
      · constructor <;> omega
      · have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
        omega
  · rintro (rfl | ⟨m, ⟨⟨hm1, hmN⟩, hmpar⟩, rfl⟩)
    · exact ⟨⟨le_rfl, hN1⟩, by simpa using (Nat.odd_iff.mp hN).symm⟩
    · constructor
      · constructor <;> omega
      · have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
        omega

theorem suzukiSourceParitySum_recurrence_of_odd_of_supported_cube
    (S : BoundingSieve) {N D z : ℕ} (hN : Odd N)
    (hcube : ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      ∑ p ∈ suzukiSupportedBelow S z, S.nu p *
        (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p) := by
  classical
  rw [sourceParityIndices_odd_eq_insert_image_pred hN, sum_insert]
  · have hbase : suzukiSourceV S 1 D z = 0 := by
      rw [suzukiSourceV_one]
      apply sum_eq_zero
      intro p hp
      have hpfull : p ∈ suzukiSupportedBelow S z := (mem_filter.mp hp).1
      exact False.elim ((Nat.not_lt_of_ge (mem_filter.mp hp).2) (hcube p hpfull))
    rw [hbase, zero_add]
    rw [sum_image]
    · apply Eq.trans (sum_congr rfl (fun n hn =>
        suzukiSourceV_eq_recurrence_of_supported_cube S (by
          simp only [sourceParityIndices, mem_filter, mem_Icc] at hn
          omega) (fun _ p hp => hcube p hp)))
      rw [sum_comm]
      simp_rw [mul_sum, Nat.add_sub_cancel]
    · intro a ha b hb hab
      exact Nat.add_right_cancel hab
  · simp only [mem_image]
    rintro ⟨m, hm, h⟩
    simp only [sourceParityIndices, mem_filter, mem_Icc] at hm
    omega

noncomputable def caseITau (D s : ℝ) : ℝ :=
  max s (1 - Real.log 2 / Real.log D)⁻¹

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Equation1410

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144Equation1410

open SuzukiFiniteContinuousLayers

open SuzukiLemma144KappaOne

noncomputable def sigmaOneCarrier
    (support : Finset ℕ) (D : ℕ) (σ τ : ℝ) : Finset ℕ :=
  support.filter fun p =>
    (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) ∧ (p : ℝ) < (D : ℝ) ^ (1 / τ)

noncomputable def inheritedCoordinate (D p : ℕ) : ℝ :=
  Real.log (D : ℝ) / Real.log (p : ℝ) - 1

noncomputable def recursiveCoordinate (D p : ℕ) : ℝ :=
  Real.log ((D ⌈/⌉ p : ℕ) : ℝ) / Real.log (p : ℝ)

lemma ceilDiv_mul_bounds {D p : ℕ} (hp : 0 < p) :
    D ≤ (D ⌈/⌉ p) * p ∧ (D ⌈/⌉ p) * p ≤ D + p - 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  constructor
  · have hmod := Nat.mod_lt (D + p - 1) hp
    have hdecomp := Nat.div_add_mod (D + p - 1) p
    have hcomm : p * ((D + p - 1) / p) = ((D + p - 1) / p) * p := Nat.mul_comm _ _
    omega
  · exact Nat.div_mul_le_self _ _

lemma inheritedCoordinate_eq_log_div (D p : ℕ) (hD : 0 < D) (hp : 2 ≤ p) :
    inheritedCoordinate D p = Real.log ((D : ℝ) / p) / Real.log p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  rw [inheritedCoordinate, Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt hD))
    (Nat.cast_ne_zero.mpr (by omega))]
  field_simp [hlogp]

theorem coordinate_bounds {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
    inheritedCoordinate D p ≤ recursiveCoordinate D p ∧
      recursiveCoordinate D p ≤ inheritedCoordinate D p +
        Real.log (3 / 2 : ℝ) / Real.log (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hD0 : 0 < D := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
  have hlowerNat := hmul.1
  have hupperNat := hmul.2
  have hlowerR : (D : ℝ) / p ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast hlowerNat
  have hDdivpos : (0 : ℝ) < (D : ℝ) / p := div_pos (by positivity) hpR
  have hqpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hDdivpos.trans_le hlowerR
  have hloglower : Real.log ((D : ℝ) / p) ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hDdivpos hqpos hlowerR
  have hupperProdR : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (3 / 2 : ℝ) * D := by
    have hraw : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (D : ℝ) + p := by
      have : (D ⌈/⌉ p) * p ≤ D + p := hupperNat.trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hhalf : (2 : ℝ) * p ≤ D := by exact_mod_cast hDp
    linarith
  have hupperR : (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * ((D : ℝ) / p) := by
    calc
      (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ ((3 / 2 : ℝ) * D) / p :=
        (le_div_iff₀ hpR).2 hupperProdR
      _ = (3 / 2 : ℝ) * ((D : ℝ) / p) := by ring
  have hthreepos : (0 : ℝ) < 3 / 2 := by norm_num
  have hrhspos : 0 < (3 / 2 : ℝ) * ((D : ℝ) / p) := mul_pos hthreepos hDdivpos
  have hlogupper : Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ≤
      Real.log ((3 / 2 : ℝ) * ((D : ℝ) / p)) :=
    Real.strictMonoOn_log.monotoneOn hqpos hrhspos hupperR
  rw [inheritedCoordinate_eq_log_div D p hD0 hp]
  constructor
  · exact (div_le_div_iff_of_pos_right hlogp).2 hloglower
  · rw [Real.log_mul (ne_of_gt hthreepos) (ne_of_gt hDdivpos)] at hlogupper
    calc
      Real.log ((D ⌈/⌉ p : ℕ) : ℝ) / Real.log (p : ℝ) ≤
          (Real.log (3 / 2 : ℝ) + Real.log ((D : ℝ) / p)) / Real.log p :=
        (div_le_div_iff_of_pos_right hlogp).2 hlogupper
      _ = Real.log ((D : ℝ) / p) / Real.log p +
          Real.log (3 / 2 : ℝ) / Real.log p := by ring

theorem finiteSourceLayer_recursive_le_inherited
    {β : ℝ} (hβ : 1 < β) (N D p : ℕ) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
    (hx : inheritedCoordinate D p ∈ KappaOneModel.parityDomain β N)
    (hy : recursiveCoordinate D p ∈ KappaOneModel.parityDomain β N) :
    finiteSourceLayer 1 β N (recursiveCoordinate D p) ≤
      finiteSourceLayer 1 β N (inheritedCoordinate D p) := by
  exact finiteSourceLayer_antitoneOn_parityDomain hβ N hx hy (coordinate_bounds hp hDp).1

theorem ceilDiv_log_rpow_neg_le_div_log_rpow_neg
    {D p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) (hΔ : 0 ≤ Δ) :
    (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv2 : (2 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast hDp
  have hdivpos : (0 : ℝ) < (D : ℝ) / (p : ℝ) := zero_lt_two.trans_le hdiv2
  have hceilLower : (D : ℝ) / (p : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast (ceilDiv_mul_bounds (D := D) (p := p) hp0).1
  have hceilpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := hdivpos.trans_le hceilLower
  have hlogdiv : 0 < Real.log ((D : ℝ) / (p : ℝ)) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) hdiv2)
  have hlogceil : Real.log ((D : ℝ) / (p : ℝ)) ≤
      Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hdivpos hceilpos hceilLower
  exact Real.rpow_le_rpow_of_nonpos hlogdiv hlogceil (neg_nonpos.mpr hΔ)

theorem errorEnvelope_antitone_cutoff
    (H : Section13HatLayers) (n : ℕ) {X Y d s : ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) (hs : 0 ≤ s)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth n) s) :
    errorEnvelope H n Y d s ≤ errorEnvelope H n X d s := by
  have hY : 1 < Y := hX.trans_le hXY
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogXY : Real.log X ≤ Real.log Y :=
    Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hX)
      (zero_lt_one.trans hY) hXY
  have hsd : 0 ≤ s ^ d := Real.rpow_nonneg hs _
  have hquot : s ^ d / Real.log Y ≤ s ^ d / Real.log X :=
    div_le_div_of_nonneg_left hsd hlogX hlogXY
  have hbase : 1 + s ^ d / Real.log Y ≤ 1 + s ^ d / Real.log X := by
    linarith
  have hbaseY : 0 ≤ 1 + s ^ d / Real.log Y := by
    have : 0 ≤ s ^ d / Real.log Y := div_nonneg hsd hlogY.le
    linarith
  have hpow := Real.rpow_le_rpow hbaseY hbase hs
  have hspow : 0 ≤ s ^ (H.kappaHat - 1 + 1) := Real.rpow_nonneg hs _
  unfold errorEnvelope
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow hspow) hT

def NaturalCeilPointwiseInductionContract
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ,
    T (N - 1) (D ⌈/⌉ p) p ≤
      V p *
        (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
          C * Real.exp (Real.sqrt K) *
            E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
              (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))

def PointwiseInductionContract
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ,
    T (N - 1) (D ⌈/⌉ p) p ≤
      V p *
        (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
          C * Real.exp (Real.sqrt K) *
            E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
              (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))

theorem naturalCeilContract_to_sourceCoordinate
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hV : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ V p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier support D σ τ,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSource : ∀ p ∈ sigmaOneCarrier support D σ τ,
      finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p))
    (hError : ∀ p ∈ sigmaOneCarrier support D σ τ,
      E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) ≤
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract support T V E β C K Δ N D σ τ) :
    PointwiseInductionContract support T V E β C K Δ N D σ τ := by
  intro p hp
  calc
    T (N - 1) (D ⌈/⌉ p) p ≤
        V p *
          (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
            C * Real.exp (Real.sqrt K) *
              E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := hIH p hp
    _ ≤ V p *
          (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
            C * Real.exp (Real.sqrt K) *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := by
      apply mul_le_mul_of_nonneg_left _ (hV p hp)
      apply add_le_add (hSource p hp)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hlog p hp) _)
      exact mul_le_mul_of_nonneg_left (hError p hp)
        (mul_nonneg hC (Real.exp_nonneg _))

noncomputable def sigmaOne
    (support : Finset ℕ) (omega : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * T (N - 1) (D ⌈/⌉ p) p

noncomputable def sigmaEleven
    (support : Finset ℕ) (omega V : ℕ → ℝ) (Vz β : ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  Vz * ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * V p / Vz *
      finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)

noncomputable def sigmaTwelve
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (E : ℕ → ℕ → ℝ → ℝ) (Vz C K Δ : ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * Vz *
    ∑ p ∈ sigmaOneCarrier support D σ τ,
      omega p * V p / Vz *
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
          (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)

theorem equation14_10_finset_assembly
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (T : ℕ → ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hVz : Vz ≠ 0)
    (homega : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ omega p)
    (hIH : PointwiseInductionContract support T V E β C K Δ N D σ τ) :
    sigmaOne support omega T N D σ τ ≤
      sigmaEleven support omega V Vz β N D σ τ +
        sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaOne sigmaEleven sigmaTwelve
  calc
    (∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p * T (N - 1) (D ⌈/⌉ p) p) ≤
      ∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p *
          (V p *
            (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
              C * Real.exp (Real.sqrt K) *
                E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                  (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hIH p hp) (homega p hp)
    _ = Vz *
          (∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)) +
        C * Real.exp (Real.sqrt K) * Vz *
          ∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      field_simp

end SuzukiLemma144Equation1410

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigma11Sigma12MiddleRange

open scoped Classical BigOperators

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in

theorem sigma11_finiteSourceLayer_lemma8_7
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  exact suzukiLemmaEightSeven_finiteSourceLayer_shift
    hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal

set_option maxHeartbeats 800000 in

theorem suzukiLemmaEightSevenPrimeSum_mono_on_middle
    (S : BoundingSieve) (D w v z : ℝ) (F G : ℝ → ℝ)
    (hFG : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      F (Real.log D / Real.log p) ≤ G (Real.log D / Real.log p)) :
    suzukiLemmaEightSevenPrimeSum S D w v z F ≤
      suzukiLemmaEightSevenPrimeSum S D w v z G := by
  classical
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp'.1).2.1
  have hnu : 0 ≤ S.nu p := (S.nu_pos_of_prime p hpprime hpdiv).le
  have hsuffix : 0 ≤ ∏ q ∈ S.prodPrimes.primeFactors.filter
      (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹ := by
    apply Finset.prod_nonneg
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hq'.1).2.1
    exact inv_nonneg.mpr
      (sub_nonneg.mpr (S.nu_lt_one_of_prime q hqprime hqdiv).le)
  exact mul_le_mul_of_nonneg_left
    (hFG p hp'.1 hp'.2.1 hp'.2.2) (mul_nonneg hnu hsuffix)

set_option maxHeartbeats 800000 in

theorem sigma11_middle_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      finiteSourceLayer 1 β N s +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  have h87 := sigma11_finiteSourceLayer_lemma8_7
    hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal
  exact h87.trans (add_le_add
    (Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ) le_rfl)

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaTwelveGlobalScaling

open scoped Classical BigOperators

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

open SuzukiLemma144Equation1410

set_option maxHeartbeats 800000 in

theorem suzukiVProduct_div_eq_suffix
    (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
    suzukiVProduct S (p : ℝ) / suzukiVProduct S z =
      ∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹ := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < (p : ℝ))
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
  have hA : B.filter (fun q : ℕ => (q : ℝ) < (p : ℝ)) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hq, hqp⟩
      exact ⟨⟨hq, hqp.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q : ℕ => ¬ (q : ℝ) < (p : ℝ)) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hqz⟩, hnqp⟩
      exact ⟨hq, (by exact_mod_cast (le_of_not_gt hnqp) : p ≤ q), hqz⟩
    · rintro ⟨hq, hpq, hqz⟩
      exact ⟨⟨hq, hqz⟩, not_lt_of_ge (by exact_mod_cast hpq : (p : ℝ) ≤ (q : ℝ))⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q : ℕ => (q : ℝ) < (p : ℝ))
      (fun q => 1 - S.nu q)).symm
  have hAne : (∏ q ∈ A, (1 - S.nu q)) ≠ 0 :=
    (suzukiVProduct_pos S (p : ℝ)).ne'
  unfold suzukiVProduct
  change (∏ q ∈ A, (1 - S.nu q)) / (∏ q ∈ B, (1 - S.nu q)) =
    ∏ q ∈ C, (1 - S.nu q)⁻¹
  rw [Finset.prod_inv_distrib, hpartition, div_mul_eq_div_div, div_self hAne, one_div]

set_option maxHeartbeats 800000 in

theorem naturalCeil_inherited_error_le_claim14_13
    (H : Section13HatLayers) {N D p : ℕ} {d Δ : ℝ}
    (hp : 2 ≤ p) (hDp : 2 * p ≤ D) (hΔ : 0 ≤ Δ)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : Claim14_13PointwisePremise H N (D : ℝ) d Δ
      (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p) *
        (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) *
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv2 : (2 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast hDp
  have hceilLower : (D : ℝ) / (p : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast (ceilDiv_mul_bounds (D := D) (p := p) (by omega : 0 < p)).1
  have hlogdiv : 0 ≤ Real.log ((D : ℝ) / (p : ℝ)) :=
    (Real.log_pos (lt_of_lt_of_le (by norm_num) hdiv2)).le
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hinherited_nonneg : 0 ≤ inheritedCoordinate D p := by
    rw [inheritedCoordinate_eq_log_div D p (by omega) hp]
    exact div_nonneg hlogdiv hlogp.le
  have hcutoff := errorEnvelope_antitone_cutoff H (N - 1) (d := d)
    (lt_of_lt_of_le (by norm_num) hdiv2) hceilLower hinherited_nonneg hT
  have hceil2 : (2 : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := hdiv2.trans hceilLower
  have herror_nonneg := errorEnvelope_nonneg H (N - 1) (d := d)
    (lt_of_lt_of_le (by norm_num) hceil2) hinherited_nonneg hT
  have hdivFactor : 0 ≤ (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
    Real.rpow_nonneg hlogdiv _
  have hfactor := ceilDiv_log_rpow_neg_le_div_log_rpow_neg hp hDp hΔ
  have hsourceCoord :
      Real.log (D : ℝ) / Real.log (p : ℝ) - 1 = inheritedCoordinate D p := rfl
  calc
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p) *
        (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p) *
        (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
      mul_le_mul_of_nonneg_left hfactor herror_nonneg
    _ ≤ errorEnvelope H (N - 1) ((D : ℝ) / (p : ℝ)) d
          (inheritedCoordinate D p) *
        (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
      mul_le_mul_of_nonneg_right hcutoff hdivFactor
    _ ≤ (Real.log (D : ℝ)) ^ (-Δ) *
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) := by
      rw [← hsourceCoord]
      exact h1413

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaTwelveCarrierEquality

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144Equation1410

theorem sigmaOneCarrier_filter_lt_eq
    (support : Finset ℕ) {D z : ℕ} {σ τ : ℝ}
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaOneCarrier (support.filter fun p => p < z) D σ τ =
      sigmaOneCarrier support D σ τ := by
  ext p
  simp only [sigmaOneCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, hlow, hupp⟩
    exact ⟨hp, hlow, hupp⟩
  · rintro ⟨hp, hlow, hupp⟩
    refine ⟨⟨hp, ?_⟩, hlow, hupp⟩
    exact_mod_cast hupp.trans_le hvz

theorem sigmaTwelve_filter_lt_eq
    (support : Finset ℕ) (omega V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (support.filter fun p => p < z) omega V E
        Vz C K Δ N D σ τ =
      sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaTwelve
  rw [sigmaOneCarrier_filter_lt_eq support hvz]

theorem sigmaTwelve_supportedBelow_eq_full
    (S : BoundingSieve) (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (S.prodPrimes.primeFactors.filter fun p => p < z)
        S.nu V E Vz C K Δ N D σ τ =
      sigmaTwelve S.prodPrimes.primeFactors S.nu V E
        Vz C K Δ N D σ τ :=
  sigmaTwelve_filter_lt_eq S.prodPrimes.primeFactors S.nu V E
    Vz C K Δ N D z σ τ hvz

end SuzukiLemma144Equation1410

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiErrorEnvelopeCeilBridge

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

open SuzukiLemma144Equation1410

theorem errorEnvelope_eq_lambda_div
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIILambdaShortInterval

open scoped Classical BigOperators Interval

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem lambda_three_le_perturb_three_mul_lambda_caseII
    {H : Section13HatLayers} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hD : 1 < D) (_hd : 0 ≤ d)
    (hs : 0 < s) (hs3 : s ≤ 3) :
    lambda H .plus D d 0 3 ≤
      perturbation D d 0 3 * lambda H .plus D d 0 s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hquot : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le d) hlogD.le
    linarith
  have hpert_s : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    norm_num
    exact Real.one_le_rpow hbase hs.le
  have hpert3 : 0 ≤ perturbation D d 0 3 := by
    rw [perturbation]
    positivity
  rw [lambda_eq_perturb_mul_weightedHat,
      lambda_eq_perturb_mul_weightedHat]
  have hinit3 := hH.initial_plus 3 (by norm_num) (by norm_num)
  norm_num at hinit3
  have hinits := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  norm_num at hinits
  rw [hinit3, hinits]
  have hm := mul_le_mul_of_nonneg_left hpert_s hpert3
  simpa only [perturbation, zero_add, mul_one] using hm

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIEndpointRegime

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem caseITau_eq_s_of_beta_le
    {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s)
    (hDcorr : 1 / β ≤ 1 - Real.log 2 / Real.log D) :
    caseITau D s = s := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hden : 0 < 1 - Real.log 2 / Real.log D :=
    (div_pos (by norm_num) hβ0).trans_le hDcorr
  rw [caseITau, max_eq_left]
  exact ((inv_le_comm₀ hden hβ0).2 (by simpa [one_div] using hDcorr)).trans hβs

theorem caseITau_eq_s_of_log_threshold
    {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s) (hD : 1 < D)
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log D) :
    caseITau D s = s := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlog2 : Real.log 2 ≤ ((β - 1) * Real.log D) / β := by
    rw [le_div_iff₀ hβ0]
    simpa [mul_comm] using hDlarge
  have hratio : Real.log 2 / Real.log D ≤ (β - 1) / β := by
    rw [div_le_iff₀ hlogD]
    calc
      Real.log 2 ≤ ((β - 1) * Real.log D) / β := hlog2
      _ = ((β - 1) / β) * Real.log D := by ring
  apply caseITau_eq_s_of_beta_le hβ hβs
  have hid : (β - 1) / β = 1 - 1 / β := by
    field_simp [ne_of_gt hβ0]
  rw [hid] at hratio
  linarith

theorem claim14_5_sigma_endpoint_regime
    {β D σ C1 K ΘK : ℝ} (hβσ : β ≤ σ) :
    Claim14_5Regime β D σ C1 K ΘK σ :=
  ⟨hβσ, Or.inr le_rfl⟩

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiVOneNaturalBridge

open scoped Classical BigOperators Interval

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

theorem SwitchingPrinciple.suzukiVProduct_natCeil_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt, hz, Nat.lt_ceil]

theorem cube_carrier_bridge (Dnat p : ℕ) :
    Dnat ≤ p ^ 3 ↔ (Dnat : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
  have hcast : (Dnat : ℝ) ≤ (p : ℝ) ^ 3 ↔ Dnat ≤ p ^ 3 := by
    norm_cast
  have hr := Real.rpow_inv_le_iff_of_pos
    (x := (Dnat : ℝ)) (y := (p : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr ⊢
  exact hcast.symm.trans hr.symm

@[simp] theorem suzukiYOne_two (D : ℝ) :
    suzukiYOne D 2 = D ^ (1 / 3 : ℝ) := by
  norm_num [suzukiYOne]

theorem suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler
    (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
    suzukiVProduct S z * suzukiLocalRatio S (p : ℝ) z = sourceDiscreteEuler S p := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => q < p)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hA : B.filter (fun q => q < p) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hqP, hqp⟩
      have hqr : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      exact ⟨⟨hqP, hqr.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q => ¬ q < p) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqP, hqz⟩, hnqp⟩
      have hpq : p ≤ q := Nat.le_of_not_gt hnqp
      exact ⟨hqP, (by exact_mod_cast hpq), hqz⟩
    · rintro ⟨hqP, hpq, hqz⟩
      have hpq' : p ≤ q := by exact_mod_cast hpq
      exact ⟨⟨hqP, hqz⟩, Nat.not_lt_of_ge hpq'⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q => q < p)
      (fun q => 1 - S.nu q)).symm
  have hCne : (∏ q ∈ C, (1 - S.nu q)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqP : q ∈ S.prodPrimes.primeFactors := by
      exact (Finset.mem_filter.mp hq).1
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqP
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hqP).2.1
    exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime q hqprime hqdiv))
  unfold suzukiVProduct suzukiLocalRatio sourceDiscreteEuler suzukiSupportedBelow
  change (∏ q ∈ B, (1 - S.nu q)) *
      (∏ q ∈ C, (1 - S.nu q)⁻¹) = ∏ q ∈ A, (1 - S.nu q)
  rw [Finset.prod_inv_distrib, hpartition, mul_assoc, mul_inv_cancel₀ hCne, mul_one]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaElevenPrimeSumIdentification

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144Equation1410

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in

theorem sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
    (S : BoundingSieve) (β σ τ w v : ℝ) (N D znat : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvz : v ≤ (znat : ℝ)) :
    sigmaEleven (suzukiSupportedBelow S znat) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S znat)
        β N D σ τ =
      suzukiVProduct S znat *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (znat : ℝ)
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  classical
  have hcarrier :
      sigmaOneCarrier (suzukiSupportedBelow S znat) D σ τ =
        S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
    ext p
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
    rw [← hw, ← hv]
    constructor
    · rintro ⟨⟨hpS, _hpz⟩, hpw, hpv⟩
      exact ⟨hpS, hpw, hpv⟩
    · rintro ⟨hpS, hpw, hpv⟩
      have hpzR : (p : ℝ) < (znat : ℝ) := hpv.trans_le hvz
      have hpz : p < znat := by exact_mod_cast hpzR
      exact ⟨⟨hpS, hpz⟩, hpw, hpv⟩
  unfold sigmaEleven suzukiLemmaEightSevenPrimeSum
  rw [hcarrier]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpz : (p : ℝ) < (znat : ℝ) := hp'.2.2.trans_le hvz
  have hprod :
      suzukiVProduct S znat * suzukiLocalRatio S (p : ℝ) (znat : ℝ) =
        suzukiVProduct S p := by
    rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]
    unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
    congr 1
    ext q
    simp
  have hratio :
      suzukiVProduct S p / suzukiVProduct S znat =
        suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
    apply (div_eq_iff (ne_of_gt (suzukiVProduct_pos S znat))).2
    simpa [mul_comm] using hprod.symm
  have hsuffix :
      (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (znat : ℝ)),
        (1 - S.nu q)⁻¹) =
        suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
    unfold suzukiLocalRatio
    congr 2
    ext q
    simp
  simp only
  rw [mul_div_assoc, hratio, hsuffix]
  rfl

end SuzukiLemma144Equation1410

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointFromCaseI

open scoped Classical BigOperators

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem caseITau_eq_beta_add_one_of_log_threshold
    {β D : ℝ} (hβ : 1 < β) (hD : 1 < D)
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log D) :
    caseITau D (β + 1) = β + 1 :=
  caseITau_eq_s_of_log_threshold hβ (by linarith) hD hDlarge

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ActualRecurrence

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

noncomputable def suzukiActualT (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z => suzukiSourceV S 1 D z
  | n + 2, D, z => suzukiSourceV S (n + 2) D z + suzukiActualT S n D z

@[simp] theorem suzukiActualT_one (S : BoundingSieve) (D z : ℕ) :
    suzukiActualT S 1 D z = suzukiSourceV S 1 D z := rfl

@[simp] theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl

def suzukiActualParityCarrier (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => 1 ≤ n ∧ n % 2 = N % 2

theorem suzukiActualT_eq_parity_sum (S : BoundingSieve) (N D z : ℕ) :
    suzukiActualT S N D z =
      ∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z := by
  induction N using Nat.twoStepInduction with
  | zero =>
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp [suzukiActualParityCarrier] at hn
      omega
  | one =>
      have hc : suzukiActualParityCarrier 1 = {1} := by
        ext n
        simp [suzukiActualParityCarrier]
        omega
      rw [hc]
      simp
  | more n ih ih1 =>
      rw [suzukiActualT_add_two, ih]
      simp only [suzukiActualParityCarrier, Finset.sum_filter,
        Finset.sum_range_succ]
      have hsame : (n + 2) % 2 = n % 2 := by omega
      have hflip : (n + 1) % 2 ≠ n % 2 := by omega
      simp [hsame, hflip]
      ring

theorem suzukiSourceV_eq_zero_of_pow_le_allDepth
    (S : BoundingSieve) (n D z : ℕ) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp with ⟨hpSupport, hDp⟩
          have hpSupport' :
              (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
            simpa [suzukiSupportedBelow] using hpSupport
          have hpz : p < z := hpSupport'.2
          have hpow : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ 3 ≤ D := by simpa using hzD
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega : 0 < n + 1)]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
          rcases hp with ⟨⟨hpP, hpz⟩, hDp, _⟩
          have hpow : p ^ ((n + 2) + 2) < z ^ ((n + 2) + 2) :=
            Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ ((n + 2) + 2) ≤ D := by
            convert hzD using 1
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')

theorem suzukiSourceV_succ_eq_unrestricted
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddBoundary : Odd (n + 1) → z ^ 3 ≤ D) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpSupport hpNotCarrier
    have hpSupport' :
        (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
    have hpz : p < z := hpSupport'.2
    have hpPrime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      exact hpSupport'.1
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hp0 : 0 < p := by omega
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      have hpz3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
      exact hpz3.trans_le (hOddBoundary hodd)
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩,
        hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have := Nat.lt_of_not_ge hLowerFails
      convert this using 1
    have hDceil : D ≤ p * (D ⌈/⌉ p) :=
      (ceilDiv_le_iff_le_mul hp0).1 le_rfl
    have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hp0).2 hlt
      have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ (n + 3) := by congr 1
      rw [hpowsucc] at hmul
      omega
    rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]

noncomputable def suzukiSigmaZero
    (S : BoundingSieve) (N D z : ℕ) (a : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p

noncomputable def suzukiSigmaOne
    (S : BoundingSieve) (N D z : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter
      (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p

noncomputable def suzukiSigmaTwo
    (S : BoundingSieve) (N D z : ℕ) (b : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => b ≤ (p : ℝ)),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceCaseIICutoff

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def SuzukiSourceCubeCut
    (S : BoundingSieve) (D y z : ℕ) : Prop :=
  ∀ p ∈ suzukiSupportedBelow S z, (p < y ↔ p ^ 3 < D)

theorem suzukiSourceCubeCut_of_ceilingCube
    (S : BoundingSieve) {D y z : ℕ}
    (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    SuzukiSourceCubeCut S D y z := by
  intro p _
  constructor
  · intro hpy
    have hp : p ≤ y - 1 := by omega
    have hpow : p ^ 3 ≤ (y - 1) ^ 3 := Nat.pow_le_pow_left hp 3
    omega
  · intro hpD
    by_contra hpy
    have hyp : y ≤ p := Nat.le_of_not_gt hpy
    have hpow : y ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hyp 3
    omega

theorem suzukiSourceV_one_eq_zero_of_cubeCut
    (S : BoundingSieve) {D y z : ℕ} (hyz : y ≤ z)
    (hcut : SuzukiSourceCubeCut S D y z) :
    suzukiSourceV S 1 D y = 0 := by
  classical
  rw [suzukiSourceV_one]
  apply sum_eq_zero
  intro p hp
  have hp' := mem_filter.mp hp
  have hpy : p ∈ suzukiSupportedBelow S y := hp'.1
  have hpz : p ∈ suzukiSupportedBelow S z := by
    simp only [suzukiSupportedBelow, mem_filter] at hpy ⊢
    exact ⟨hpy.1, hpy.2.trans_le hyz⟩
  have hp3 : p ^ 3 < D := (hcut p hpz).mp ((mem_filter.mp hpy).2)
  exact False.elim ((Nat.not_lt_of_ge hp'.2) hp3)

theorem suzukiSourceV_eq_of_cubeCut_of_odd
    (S : BoundingSieve) {n D y z : ℕ} (hn2 : 2 ≤ n) (hn : Odd n)
    (hyz : y ≤ z) (hcut : SuzukiSourceCubeCut S D y z) :
    suzukiSourceV S n D z = suzukiSourceV S n D y := by
  classical
  have hpred : 0 < n - 1 := by omega
  have hnrepr : n - 1 + 1 = n := by omega
  rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred,
    suzukiSourceV_succ_of_pos S hpred]
  apply sum_congr
  · ext p
    simp only [suzukiSourceOuterCarrier, mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpzlt⟩, hlower, hupper⟩
      have hpz : p ∈ suzukiSupportedBelow S z := by
        exact mem_filter.mpr ⟨hpP, hpzlt⟩
      have hp3 : p ^ 3 < D := hupper (by simpa [hnrepr] using hn)
      exact ⟨⟨hpP, (hcut p hpz).mpr hp3⟩, hlower, hupper⟩
    · rintro ⟨⟨hpP, hpylt⟩, hlower, hupper⟩
      exact ⟨⟨hpP, hpylt.trans_le hyz⟩, hlower, hupper⟩
  · intro p hp
    rfl

theorem suzukiSourceParitySum_caseII_cut
    (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
    (hcut : SuzukiSourceCubeCut S D y z) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z := by
  classical
  have hN1 : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
  have hone : 1 ∈ sourceParityIndices N := by
    simp [sourceParityIndices, hN1, hNmod]
  have hbase : suzukiSourceV S 1 D y = 0 :=
    suzukiSourceV_one_eq_zero_of_cubeCut S hyz hcut
  rw [← Finset.sum_erase_add _ _ hone, ← Finset.sum_erase_add _ _ hone]
  rw [hbase, add_zero]
  have htail :
      (∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D z) =
        ∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D y := by
    apply sum_congr rfl
    intro n hnmem
    have hnsel : n ∈ sourceParityIndices N := mem_of_mem_erase hnmem
    have hn1 : n ≠ 1 := ne_of_mem_erase hnmem
    have hnbounds : 1 ≤ n ∧ n ≤ N := by
      exact mem_Icc.mp (mem_filter.mp hnsel).1
    have hnodd : Odd n := by
      rw [Nat.odd_iff]
      exact (mem_filter.mp hnsel).2.trans hNmod
    exact suzukiSourceV_eq_of_cubeCut_of_odd S (by omega) hnodd hyz hcut
  rw [htail]

theorem suzukiSourceParitySum_caseII_cut_of_ceilingCube
    (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
    (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z :=
  suzukiSourceParitySum_caseII_cut S hN hyz
    (suzukiSourceCubeCut_of_ceilingCube S hyLower hyUpper)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceFiniteAssembly

open scoped Classical BigOperators Interval

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

theorem suzukiSourceV_one_eq_suzukiVOne_two
    (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 (z : ℝ) := by
  classical
  rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne_two,
    suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
  apply Finset.sum_congr
  · ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpz⟩, hp3⟩
      exact ⟨hpP, (cube_carrier_bridge D p).mp hp3, by exact_mod_cast hpz⟩
    · rintro ⟨hpP, hrootp, hpz⟩
      exact ⟨⟨hpP, by exact_mod_cast hpz⟩,
        (cube_carrier_bridge D p).mpr hrootp⟩
  · intro p hp
    have hpz : (p : ℝ) < (z : ℝ) := (Finset.mem_filter.mp hp).2.2
    simp only [mul_one]
    symm
    have hratio :
        (∏ q ∈ S.prodPrimes.primeFactors.filter
            (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
          (1 - S.nu q)⁻¹) = suzukiLocalRatio S (p : ℝ) (z : ℝ) := by
      unfold suzukiLocalRatio
      congr 2
      ext q
      simp
    rw [hratio]
    calc
      suzukiVProduct S (z : ℝ) *
          (S.nu p * suzukiLocalRatio S (p : ℝ) (z : ℝ)) =
          S.nu p * (suzukiVProduct S (z : ℝ) *
            suzukiLocalRatio S (p : ℝ) (z : ℝ)) := by ring
      _ = S.nu p * sourceDiscreteEuler S p := by
        rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]

set_option maxHeartbeats 800000 in

theorem caseII_source_finite_assembly
    {S : BoundingSieve} {β s K Vz endpointErr : ℝ} {N D y z : ℕ}
    (hN : Odd N) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr)
    (hbase : suzukiSourceV S 1 D z ≤
      Vz * (finiteSourceLayer 1 β 1 s +
        K * (β + 1) ^ 2 / (s * Real.log (D : ℝ)))) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      Vz * finiteSourceLayer 1 β N s + endpointErr +
        Vz * (K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
  rw [suzukiSourceParitySum_caseII_cut_of_ceilingCube S hN hyz hyLower hyUpper]
  calc
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z ≤
      Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr +
        Vz * (finiteSourceLayer 1 β 1 s +
          K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
      exact add_le_add hendpoint hbase
    _ = Vz * finiteSourceLayer 1 β N s + endpointErr +
          Vz * (K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
      rw [← finiteSourceLayer_caseII_identity hN hs hsβ]
      ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointTransport

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def caseIIEndpointSigma11
    (K : ℝ) (N : ℕ) (D σ : ℝ) : ℝ :=
  (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 /
    Real.log (D ^ (1 / σ))) * (3 / 3)

set_option maxHeartbeats 800000 in

noncomputable def caseIIEndpointQD
    (H : Section13HatLayers) (N : ℕ) (D d Δ σ C K : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * (Real.log D) ^ (-Δ) *
    ((1 / 3) * (∫ t in (3 : ℝ)..σ,
      qD H (ErrorSign.ofDepth N).opposite D d Δ t) +
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite D d Δ 3 /
        Real.log (D ^ (1 / σ))) * (3 / 3))

set_option maxHeartbeats 800000 in

theorem caseII_finiteSourceLayer_three_nonneg {N : ℕ} (hN : Odd N) :
    0 ≤ finiteSourceLayer 1 2 N 3 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) N
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
  simp [KappaOneModel.parityDomain, hmod]
  norm_num

set_option maxHeartbeats 800000 in

theorem caseIIEndpointSigma11_nonneg {N D : ℕ} {K σ : ℝ}
    (hN : Odd N) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) :
    0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ := by
  have hFprev : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
    have hprev : (N - 1) % 2 = 0 := by omega
    simp [KappaOneModel.parityDomain, hprev]
  have hlogw : 0 < Real.log ((D : ℝ) ^ (1 / σ)) :=
    Real.log_pos (by linarith)
  unfold caseIIEndpointSigma11
  positivity

set_option maxHeartbeats 800000 in

theorem caseIIEndpointQD_nonneg
    {H : Section13HatLayers} {N D : ℕ} {d Δ σ C K : ℝ}
    (hH : Section13HatContract H 2) (hD : 1 < (D : ℝ))
    (h3σ : 3 ≤ σ) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) (hC : 0 ≤ C) :
    0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
  have hqnonneg : ∀ t ∈ Set.Icc (3 : ℝ) σ,
      0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t := by
    intro t ht
    rcases ht with ⟨ht3, _htσ⟩
    exact (qD_pos H (ErrorSign.ofDepth N).opposite hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N).opposite (t - 1) (by linarith))).le
  have hint : 0 ≤ ∫ t in (3 : ℝ)..σ,
      qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t :=
    intervalIntegral.integral_nonneg h3σ hqnonneg
  have hq3 : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 :=
    (qD_pos H (ErrorSign.ofDepth N).opposite hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth N).opposite (3 - 1) (by norm_num))).le
  have hlogw : 0 < Real.log ((D : ℝ) ^ (1 / σ)) :=
    Real.log_pos (by linarith)
  unfold caseIIEndpointQD
  positivity

set_option maxHeartbeats 800000 in

theorem caseII_log_ratio_of_power_identities
    {D y z s : ℝ} (hD : Real.exp 1 ≤ D) (hs : 0 < s)
    (hy : y = D ^ (1 / 3 : ℝ)) (hz : z = D ^ (1 / s)) :
    Real.log z / Real.log y = 3 / s := by
  have hDpos : 0 < D := (Real.exp_pos 1).trans_le hD
  have hDgt1 : 1 < D := by
    have hexp : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hexp.trans_le hD
  have hlogD : 0 < Real.log D := Real.log_pos hDgt1
  have hlogy : Real.log y = (1 / 3 : ℝ) * Real.log D := by
    rw [hy, Real.log_rpow hDpos]
  have hlogz : Real.log z = (1 / s) * Real.log D := by
    rw [hz, Real.log_rpow hDpos]
  rw [hlogz, hlogy]
  field_simp

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointQuantitative

open scoped Classical BigOperators Interval

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem one_third_le_errorEnvelope_caseII
    {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : 1 < D) (hs1 : 1 < s) (hs3 : s ≤ 3) :
    (1 / 3 : ℝ) ≤ errorEnvelope H N D d s := by
  have hs : 0 < s := zero_lt_one.trans hs1
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hq : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le d) hlog.le
    linarith
  have hpert : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    norm_num
    exact Real.one_le_rpow hbase hs.le
  have hinit := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  norm_num at hinit
  rw [errorEnvelope_eq_lambda_div H hs,
      lambda_eq_perturb_mul_weightedHat,
      ErrorSign.ofDepth_of_odd hN, hinit]
  have hinv : (1 / 3 : ℝ) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hs hs3
  have hmul : 1 / s ≤ perturbation D d 0 s / s := by
    exact (div_le_div_iff_of_pos_right hs).2 hpert
  exact hinv.trans (by simpa only [perturbation, zero_add, mul_one] using hmul)

theorem qD_minus_three_eq
    {H : Section13HatLayers} {D d Δ : ℝ}
    (hH : Section13HatContract H 2) :
    qD H .minus D d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
  have hinit := hH.initial_minus 2 (by norm_num) (by norm_num)
  simp only [qD, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  have hT : H.T .minus 2 = 1 / 2 := by
    rw [weightedHat] at hinit
    norm_num [Real.rpow_two] at hinit ⊢
    linarith
  rw [hT]
  have hc : (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * 2 * (1 / 2) =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) := by ring
  exact Or.inl hc

theorem qD_opposite_three_eq_of_odd
    {H : Section13HatLayers} {N : ℕ} {D d Δ : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N) :
    qD H (ErrorSign.ofDepth N).opposite D d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
  rw [ErrorSign.ofDepth_of_odd hN]
  exact qD_minus_three_eq hH

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceSigmaDecay

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def sourceSigma (D d : ℝ) : ℝ :=
  (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D))

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingSigmaClaim146SourceAssembly

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

def Proposition131TailDecayContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
    4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / M ^ 2) * weightedHat H sign s

set_option maxHeartbeats 800000 in

def FixedCompactPerturbationContract (d M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ), 2 + sign.epsilon ≤ s → s ≤ M →
      perturbation D d 0 (M + 2) ≤ 2 * perturbation D d 0 s

set_option maxHeartbeats 800000 in

def Lemma133WeightedHeadContract
    (H : Section13HatLayers) (d Δ gap M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ), 2 + sign.epsilon ≤ s → s ≤ M →
      (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
        (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          (1 - gap / (4 * M)) * lambda H sign D d 0 s

set_option maxHeartbeats 800000 in

noncomputable def claim146iiiFixedM (C gap : ℝ) : ℝ :=
  max 4 (16 * C / gap + 1)

set_option maxHeartbeats 800000 in

lemma tendsto_source_weight (gap : ℝ) :
    Tendsto (fun σ : ℝ => (1 - 1 / σ) ^ gap) atTop (𝓝 1) := by
  have hinv : Tendsto (fun σ : ℝ => 1 / σ) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hbase : Tendsto (fun σ : ℝ => 1 - 1 / σ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  simpa using hbase.rpow_const (Or.inl one_ne_zero)

set_option maxHeartbeats 800000 in

lemma lambda_pos_of_source_range
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {D d s : ℝ} (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s) :
    0 < lambda H sign D d 0 s := by
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  rw [lambda_eq_perturb_mul_weightedHat]
  apply mul_pos
  · apply Real.rpow_pos_of_pos
    have : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (zero_le_one.trans hs1.le) _) hlog.le
    simpa only [add_zero] using (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) this)
  · exact mul_pos (sq_pos_of_pos (zero_lt_one.trans hs1))
      (hH.positive sign s (zero_lt_one.trans hs1))

set_option maxHeartbeats 800000 in

lemma lambda_fixed_endpoint_decay
    {H : Section13HatLayers} {d C M D s : ℝ}
    (sign : ErrorSign) (hM : 4 ≤ M) (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s)
    (h131 : weightedHat H sign (M + 2) ≤
      (C / M ^ 2) * weightedHat H sign s)
    (hpert : perturbation D d 0 (M + 2) ≤
      2 * perturbation D d 0 s)
    (hpos : ∀ sign t, 0 < t → 0 < H.T sign t) :
    lambda H sign D d 0 (M + 2) ≤
      (2 * C / M ^ 2) * lambda H sign D d 0 s := by
  have hMpos : 0 < M := by linarith
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hWend : 0 ≤ weightedHat H sign (M + 2) := by
    exact mul_nonneg (sq_nonneg _) (hpos sign (M + 2) (by linarith)).le
  have hPs : 0 ≤ perturbation D d 0 s := by
    exact Real.rpow_nonneg (by
      have hlog := (Real.log_pos hD).le
      have hu : 0 ≤ s ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg hspos.le _) hlog
      simpa [perturbation] using (show 0 ≤ 1 + s ^ d / Real.log D by linarith)) _
  rw [lambda_eq_perturb_mul_weightedHat, lambda_eq_perturb_mul_weightedHat]
  calc
    perturbation D d 0 (M + 2) * weightedHat H sign (M + 2) ≤
        (2 * perturbation D d 0 s) * weightedHat H sign (M + 2) :=
      mul_le_mul_of_nonneg_right hpert hWend
    _ ≤ (2 * perturbation D d 0 s) *
        ((C / M ^ 2) * weightedHat H sign s) :=
      mul_le_mul_of_nonneg_left h131 (mul_nonneg (by norm_num) hPs)
    _ = (2 * C / M ^ 2) *
        (perturbation D d 0 s * weightedHat H sign s) := by ring

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131TailDecay

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 400000 in

def Section13HatAsymptoticContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M : ℝ), 4 ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
        weightedHat H sign M

set_option maxHeartbeats 400000 in

theorem weightedHat_antitoneOn_Icc_closed
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s M : ℝ}
    (hs : 2 + sign.epsilon ≤ s) :
    AntitoneOn (weightedHat H sign) (Icc s M) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs0 : 0 < s := by linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc s M)
  · exact (continuousOn_id.pow 2).mul
      ((hH.continuous sign).mono (by
        intro x hx
        exact hs0.trans_le hx.1))
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    exact (hH.dde sign x (lt_of_le_of_lt hs hx'.1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    rw [(hH.dde sign x (lt_of_le_of_lt hs hx'.1)).deriv]
    have hx0 : 0 ≤ x := (hs0.trans hx'.1).le
    have hs2 : 2 ≤ s := by linarith
    have hxm1 : 0 < x - 1 := by linarith [hs2, hx'.1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0)
      (le_of_lt (hH.positive sign.opposite (x - 1) hxm1))

set_option maxHeartbeats 400000 in

private lemma wu284_log_e_mul_ge_one {M : ℝ} (hM : 4 ≤ M) :
    1 ≤ Real.log (Real.exp 1 * M) := by
  have hM1 : 1 ≤ M := by linarith
  have hMne : M ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hMne, Real.log_exp]
  linarith [Real.log_nonneg hM1]

set_option maxHeartbeats 400000 in

theorem proposition131_source_strength_tail_decay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
      4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
      weightedHat H sign (M + 2) ≤
        (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
          weightedHat H sign s := by
  obtain ⟨C, hC, hAdjacent⟩ := hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hmono : weightedHat H sign M ≤ weightedHat H sign s :=
    weightedHat_antitoneOn_Icc_closed hH sign hs
      (show s ∈ Icc s M by exact ⟨le_rfl, hsM⟩)
      (show M ∈ Icc s M by exact ⟨hsM, le_rfl⟩) hsM
  have hMpos : 0 < M := by linarith
  have hlog : 0 < Real.log (Real.exp 1 * M) :=
    lt_of_lt_of_le zero_lt_one (wu284_log_e_mul_ge_one hM)
  have hcoef : 0 ≤ C /
      (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    div_nonneg hC (sq_nonneg _)
  exact (hAdjacent sign M hM).trans
    (mul_le_mul_of_nonneg_left hmono hcoef)

set_option maxHeartbeats 400000 in

theorem section13HatAsymptoticContract_implies_proposition131TailDecay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    Proposition131TailDecayContract H := by
  obtain ⟨C, hC, hstrong⟩ :=
    proposition131_source_strength_tail_decay hH hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hMpos : 0 < M := by linarith
  have hL : 1 ≤ Real.log (Real.exp 1 * M) := wu284_log_e_mul_ge_one hM
  have hML : M ≤ M * Real.log (Real.exp 1 * M) := by
    nlinarith
  have hsq : M ^ 2 ≤ (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    (sq_le_sq₀ hMpos.le (mul_nonneg hMpos.le (zero_le_one.trans hL))).2 hML
  have hcoef : C / (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C / M ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hMpos) hsq
  have hWs : 0 ≤ weightedHat H sign s := by
    have hs0 : 0 < s := by
      have heps : 0 ≤ sign.epsilon := by
        cases sign <;> simp [ErrorSign.epsilon]
      linarith
    exact (mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)).le
  exact (hstrong sign M s hM hs hsM).trans
    (mul_le_mul_of_nonneg_right hcoef hWs)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceSigmaGeometryEventually

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem exists_sourceSigma_three_threshold (d : ℝ) (hd : 0 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D → 3 ≤ sourceSigma D d := by
  let D0 : ℝ := Real.exp (Real.exp 3)
  have hD0 : 1 < D0 := Real.one_lt_exp_iff.mpr (Real.exp_pos 3)
  refine ⟨D0, hD0, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 3)).trans_le hD
  have hx : Real.exp 3 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hxone : 1 ≤ Real.log D := by
    have : 1 ≤ Real.exp 3 := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hpow : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hxone
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp 3 ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : 3 ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) hinner
  unfold sourceSigma
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hll)]

theorem sourceSigma_rpow_le_cubeRoot
    {D d : ℝ} (hD : 1 ≤ D) (hσ : 3 ≤ sourceSigma D d) :
    D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) := by
  have hσpos : 0 < sourceSigma D d := lt_of_lt_of_le (by norm_num) hσ
  have hexp : 1 / sourceSigma D d ≤ 1 / (3 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hσ
  exact Real.rpow_le_rpow_of_exponent_le hD hexp

theorem exists_two_le_rpow_inv_sourceSigma_threshold
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      2 ≤ D ^ (1 / sourceSigma D d) := by
  let a : ℝ := (1 - 1 / d) / 2
  have hd0 : 0 < d := zero_lt_one.trans hd
  have ha : 0 < a := by
    dsimp [a]
    have hrecip := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
    have : 1 / d < 1 := by norm_num at hrecip ⊢; exact hrecip
    linarith
  let C : ℝ := max 1 (2 * Real.log 2 / a)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let X : ℝ := max 2 (max (Real.log 27) (C ^ (1 / a)))
  have hX2 : 2 ≤ X := le_max_left _ _
  have hXpos : 0 < X := by linarith
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr hXpos, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hxX : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  let x : ℝ := Real.log D
  have hx2 : 2 ≤ x := hX2.trans hxX
  have hxpos : 0 < x := by linarith
  have hlog27x : Real.log 27 ≤ x := by
    exact ((le_max_left (Real.log 27) (C ^ (1 / a))).trans
      (le_max_right 2 _)).trans hxX
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner_le : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinner_pos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hll_le : Real.log (Real.log (27 * D)) ≤ 2 * Real.log x := by
    have h : Real.log (Real.log (27 * D)) ≤ Real.log (2 * x) :=
      Real.strictMonoOn_log.monotoneOn hinner_pos
      (show 0 < 2 * x by positivity) hinner_le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hxpos)] at h
    have hlog2 : Real.log 2 ≤ Real.log x :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hxpos hx2
    linarith
  have hlogx : Real.log x ≤ x ^ a / a := Real.log_le_rpow_div hxpos.le ha
  have hll_bound : Real.log (Real.log (27 * D)) ≤ (2 / a) * x ^ a := by
    calc
      _ ≤ 2 * Real.log x := hll_le
      _ ≤ 2 * (x ^ a / a) := mul_le_mul_of_nonneg_left hlogx (by norm_num)
      _ = (2 / a) * x ^ a := by ring
  have hCroot : C ^ (1 / a) ≤ x := by
    exact ((le_max_right (Real.log 27) (C ^ (1 / a))).trans
      (le_max_right 2 _)).trans hxX
  have hCa : C ≤ x ^ a := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hCpos.le _) hCroot ha.le
    have hp : (C ^ (1 / a)) ^ a = C := by
      rw [← Real.rpow_mul hCpos.le]
      have : (1 / a) * a = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hp] at hr
  have htargeta : 2 * Real.log 2 / a ≤ x ^ a :=
    (le_max_right (1 : ℝ) _).trans hCa
  have hllpos : 0 < Real.log (Real.log (27 * D)) := by
    apply Real.log_pos
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hsigpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hxpos _) hllpos
  have hexponents : 1 / d + a + a = 1 := by
    dsimp [a]
    ring
  have hlog2sigma : Real.log 2 * sourceSigma D d ≤ x := by
    unfold sourceSigma
    have hnonneg : 0 ≤ Real.log 2 * x ^ (1 / d) := by positivity
    calc
      Real.log 2 * (x ^ (1 / d) * Real.log (Real.log (27 * D))) ≤
          Real.log 2 * (x ^ (1 / d) * ((2 / a) * x ^ a)) := by
            gcongr
      _ = (2 * Real.log 2 / a) * (x ^ (1 / d) * x ^ a) := by ring
      _ ≤ x ^ a * (x ^ (1 / d) * x ^ a) := by gcongr
      _ = x := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        have he : a + (1 / d + a) = 1 := by linarith [hexponents]
        rw [he, Real.rpow_one]
  have hquot : Real.log 2 ≤ Real.log D / sourceSigma D d := by
    rw [le_div_iff₀ hsigpos]
    simpa [x, mul_comm] using hlog2sigma
  rw [Real.rpow_def_of_pos hDpos]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using hquot)

theorem exists_sourceSigma_geometry_threshold (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      3 ≤ sourceSigma D d ∧
      D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) ∧
      2 ≤ D ^ (1 / sourceSigma D d) := by
  obtain ⟨D3, hD3, hthree⟩ := exists_sourceSigma_three_threshold d (zero_lt_one.trans hd)
  obtain ⟨D2, hD2, htwo⟩ := exists_two_le_rpow_inv_sourceSigma_threshold d hd
  let D0 := max D3 D2
  refine ⟨D0, hD3.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have h3D : D3 ≤ D := (le_max_left _ _).trans hD
  have h2D : D2 ≤ D := (le_max_right _ _).trans hD
  have hDone : 1 ≤ D := (le_of_lt hD3).trans h3D
  exact ⟨hthree D h3D, sourceSigma_rpow_le_cubeRoot hDone (hthree D h3D), htwo D h2D⟩

theorem cubeRoot_le_of_nat_cubic_upper {D y : ℕ} (hyUpper : D ≤ y ^ 3) :
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
  have hcast : (D : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by exact_mod_cast hyUpper
  have hnonneg : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hy0 : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have := Real.rpow_le_rpow hnonneg hcast (by norm_num : (0 : ℝ) ≤ 1 / 3)
  calc
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ ((y : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := this
    _ = (y : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      norm_num

theorem nat_pred_lt_cubeRoot_of_cubic_lower {D y : ℕ} (hyLower : (y - 1) ^ 3 < D) :
    ((y - 1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) := by
  have hcast : (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) < (D : ℝ) := by exact_mod_cast hyLower
  have hbase0 : 0 ≤ (((y - 1 : ℕ) : ℝ)) := Nat.cast_nonneg _
  have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hcub0 : 0 ≤ (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by positivity
  have h := Real.rpow_lt_rpow hcub0 hcast (by norm_num : (0 : ℝ) < 1 / 3)
  calc
    ((y - 1 : ℕ) : ℝ) = ((((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase0]
      norm_num
    _ < (D : ℝ) ^ (1 / 3 : ℝ) := h

theorem two_le_nat_cutoff_of_cubic_upper {D y : ℕ}
    (hD8 : 8 ≤ D) (hyUpper : D ≤ y ^ 3) : 2 ≤ y := by
  by_contra h
  have hy : y ≤ 1 := by omega
  interval_cases y <;> norm_num at hyUpper <;> omega

theorem nat_cutoff_le_half_of_cubic_lower {D y : ℕ}
    (hD8 : 8 ≤ D) (hyLower : (y - 1) ^ 3 < D)
    (hyUpper : D ≤ y ^ 3) :
    (y : ℝ) ≤ (D : ℝ) / 2 := by
  have hy2 : 2 ≤ y := two_le_nat_cutoff_of_cubic_upper hD8 hyUpper
  by_cases hy : y = 2
  · subst y
    have hD8R : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD8
    norm_num
    linarith
  have hy3 : 3 ≤ y := by omega
  have hcubic : (y - 1) ^ 3 + 1 ≤ D := by omega
  have halg : 2 * y ≤ (y - 1) ^ 3 + 1 := by
    let t : ℝ := ((y - 1 : ℕ) : ℝ)
    have ht2 : 2 ≤ t := by
      dsimp [t]
      exact_mod_cast (show 2 ≤ y - 1 by omega)
    have hpoly : 2 * (t + 1) ≤ t ^ 3 + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (t + 1))]
    have hyt : (y : ℝ) = t + 1 := by
      dsimp [t]
      rw [Nat.cast_sub (by omega : 1 ≤ y)]
      norm_num
    have halgR : 2 * (y : ℝ) ≤ ((y - 1 : ℕ) : ℝ) ^ 3 + 1 := by
      calc
        2 * (y : ℝ) = 2 * (t + 1) := by rw [hyt]
        _ ≤ t ^ 3 + 1 := hpoly
        _ = ((y - 1 : ℕ) : ℝ) ^ 3 + 1 := by rfl
    exact_mod_cast halgR
  have h2y : 2 * y ≤ D := halg.trans hcubic
  have h2yR : (2 : ℝ) * (y : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2y
  linarith

theorem nat_cubic_cutoff_real_geometry {D y : ℕ}
    (hD8 : 8 ≤ D) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    ((y - 1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) ∧
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) ∧
    2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ (D : ℝ) / 2 := by
  refine ⟨nat_pred_lt_cubeRoot_of_cubic_lower hyLower,
    cubeRoot_le_of_nat_cubic_upper hyUpper, ?_,
    nat_cutoff_le_half_of_cubic_lower hD8 hyLower hyUpper⟩
  exact_mod_cast two_le_nat_cutoff_of_cubic_upper hD8 hyUpper

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDDEUnitShiftRatioSanitized

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def section10Pairing
    (R r : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * r s * R s - ∫ t in s - 1..s, r (t + 1) * R t

set_option maxHeartbeats 800000 in

structure Section10DDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s → section10Pairing R adjoint s = 0

set_option maxHeartbeats 800000 in

private lemma wu285_log_e_mul_pos {s : ℝ} (hs : 3 ≤ s) :
    0 < Real.log (Real.exp 1 * s) := by
  have hs1 : 1 ≤ s := by linarith
  have hsne : s ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hsne, Real.log_exp]
  linarith [Real.log_nonneg hs1]

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PairingComparison

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def section10SignedPairing (b : ℝ) (R r : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * r s * R s - b * ∫ t in s - 1..s, r (t + 1) * R t

set_option maxHeartbeats 800000 in

private theorem wu286_movingWindow_hasDerivAt
    {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in u - 1..u, f t) (f s - f (s - 1)) s := by
  have hi₁ : IntervalIntegrable f volume (s - 1) s := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f volume s s := hf.intervalIntegrable _ _
  have hl0 := intervalIntegral.integral_hasDerivAt_left hi₁
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hl := hl0.comp s ((hasDerivAt_id s).sub_const 1)
  have hr := intervalIntegral.integral_hasDerivAt_right hi₂
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hsum := hl.add hr
  have heq : (fun u => (∫ t in u - 1..s, f t) + ∫ t in s..u, f t) =
      (fun u => ∫ t in u - 1..u, f t) := by
    funext u
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hev :
      (((fun u => ∫ t in u..s, f t) ∘ fun x => id x - 1) +
          fun u => ∫ t in s..u, f t) =ᶠ[𝓝 s]
        (fun u => ∫ t in u - 1..u, f t) := by
    filter_upwards [] with u
    simp only [Pi.add_apply, Function.comp_apply, id_eq]
    exact congrFun heq u
  have hsum' := hsum.congr_of_eventuallyEq hev.symm
  apply hsum'.congr_deriv
  ring

set_option maxHeartbeats 800000 in

theorem section10SignedPairing_hasDerivAt_zero
    {a b β s : ℝ} {R r : ℝ → ℝ}
    (hRcont : Continuous R) (hrcont : Continuous r)
    (_hs : β < s) (hs0 : s ≠ 0)
    (hR : HasDerivAt R (-(a * R s + b * R (s - 1)) / s) s)
    (hr : HasDerivAt (fun u => u * r u) (a * r s + b * r (s + 1)) s) :
    HasDerivAt (section10SignedPairing b R r) 0 s := by
  let f : ℝ → ℝ := fun t => r (t + 1) * R t
  have hf : Continuous f := (hrcont.comp (continuous_id.add continuous_const)).mul hRcont
  have hint := wu286_movingWindow_hasDerivAt hf s
  have hprod := hr.mul hR
  have hout := hprod.sub (hint.const_mul b)
  have hev :
      ((fun u => u * r u) * R - fun y => b * ∫ t in y - 1..y, f t) =ᶠ[𝓝 s]
        section10SignedPairing b R r := by
    filter_upwards [] with u
    rfl
  have hout' := hout.congr_of_eventuallyEq hev.symm
  apply hout'.congr_deriv
  simp only [f, sub_add_cancel]
  field_simp [hs0]
  ring

set_option maxHeartbeats 800000 in

theorem section10SignedPairing_eq_of_dde
    {a b β x y : ℝ} {R r : ℝ → ℝ}
    (hxy : x ≤ y) (hβ : 1 ≤ β) (hx : β < x)
    (hRcont : Continuous R) (hrcont : Continuous r)
    (hR : ∀ s, β < s →
      HasDerivAt R (-(a * R s + b * R (s - 1)) / s) s)
    (hr : ∀ s, 0 < s →
      HasDerivAt (fun u => u * r u) (a * r s + b * r (s + 1)) s) :
    section10SignedPairing b R r y = section10SignedPairing b R r x := by
  have hx0 : 0 < x := by
    linarith
  have hd : ∀ s ∈ Icc x y, HasDerivAt (section10SignedPairing b R r) 0 s := by
    intro s hs
    have hβs : β < s := hx.trans_le hs.1
    exact section10SignedPairing_hasDerivAt_zero hRcont hrcont hβs
      (ne_of_gt (hx0.trans_le hs.1)) (hR s hβs) (hr s (hx0.trans_le hs.1))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (HasDerivAt.continuousOn hd)
    (fun s hs => hd s ⟨hs.1.le, hs.2.le⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x y)
  norm_num at hFTC
  linarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PairingZero

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

def Section13HatExponentialDecay (H : Section13HatLayers) : Prop :=
  ∀ sign, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, |H.T sign s| ≤ C * Real.exp (-s)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PairingZeroSpecialized

open scoped Classical BigOperators Interval

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def section13AdjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in

def section13AdjointMinus (_s : ℝ) : ℝ := 1

set_option maxHeartbeats 800000 in

theorem section13AdjointPlus_dde (s : ℝ) :
    HasDerivAt (fun u => u * section13AdjointPlus u)
      (2 * section13AdjointPlus s + section13AdjointPlus (s + 1)) s := by
  have h := (hasDerivAt_id s).mul
    (((hasDerivAt_pow 2 s).sub ((hasDerivAt_id s).const_mul 2)).add_const (1 / 2))
  change HasDerivAt (id * fun u : ℝ => u ^ 2 - 2 * u + 1 / 2)
    (2 * section13AdjointPlus s + section13AdjointPlus (s + 1)) s
  apply h.congr_deriv
  norm_num [section13AdjointPlus]
  ring

set_option maxHeartbeats 800000 in

theorem section13AdjointMinus_dde (s : ℝ) :
    HasDerivAt (fun u => u * section13AdjointMinus u)
      (2 * section13AdjointMinus s - section13AdjointMinus (s + 1)) s := by
  have heq : (fun u : ℝ => u * section13AdjointMinus u) = id := by
    funext u
    simp [section13AdjointMinus]
  rw [heq]
  apply (hasDerivAt_id s).congr_deriv
  norm_num [section13AdjointMinus]

set_option maxHeartbeats 800000 in

structure Section13HatSourceContract (H : Section13HatLayers) : Prop
    extends Section13HatContract H 2 where
  t5 : Section13HatExponentialDecay H

set_option maxHeartbeats 800000 in

theorem section13AdjointPlus_eventual_bounds :
    (∀ᶠ s : ℝ in atTop, |section13AdjointPlus s| ≤ 4 * s ^ 2) ∧
    (∀ᶠ s : ℝ in atTop, ∀ t ∈ Ι (s - 1) s,
      |section13AdjointPlus (t + 1)| ≤ 4 * s ^ 2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    rw [abs_of_nonneg]
    · dsimp [section13AdjointPlus]
      nlinarith
    · dsimp [section13AdjointPlus]
      nlinarith [sq_nonneg (s - 1)]
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    intro t ht
    have hab : s - 1 ≤ s := by linarith
    have ht' : t ∈ Ioc (s - 1) s := by
      simpa [uIoc_of_le hab] using ht
    rw [abs_of_nonneg]
    · norm_num [section13AdjointPlus]
      have hprod : 0 ≤ (s - t) * (s + t) :=
        mul_nonneg (by linarith [ht'.2]) (by linarith [ht'.1])
      nlinarith
    · norm_num [section13AdjointPlus]
      ring_nf
      have ht1 : (1 : ℝ) ≤ t := by linarith [ht'.1]
      have hsq : (1 : ℝ) ≤ t ^ 2 := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ t * t := mul_le_mul ht1 ht1 (by norm_num) (by linarith)
          _ = t ^ 2 := by ring
      linarith

set_option maxHeartbeats 800000 in

theorem section13AdjointMinus_eventual_bounds :
    (∀ᶠ s : ℝ in atTop, |section13AdjointMinus s| ≤ 1 * s ^ 2) ∧
    (∀ᶠ s : ℝ in atTop, ∀ t ∈ Ι (s - 1) s,
      |section13AdjointMinus (t + 1)| ≤ 1 * s ^ 2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [section13AdjointMinus, abs_one, one_mul]
    nlinarith [sq_nonneg (s - 1)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    intro t _ht
    rw [section13AdjointMinus, abs_one, one_mul]
    nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in

theorem section13Qhat_exponential_decay
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in atTop, |section13Qhat H s| ≤ C * Real.exp (-s) := by
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
  filter_upwards [hp, hm] with s hps hms
  calc
    |section13Qhat H s| ≤ |H.T .plus s| + |H.T .minus s| := by
      exact abs_add_le _ _
    _ ≤ Cp * Real.exp (-s) + Cm * Real.exp (-s) := add_le_add hps hms
    _ = (Cp + Cm) * Real.exp (-s) := by ring

set_option maxHeartbeats 800000 in

theorem section13Phat_exponential_decay
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in atTop, |section13Phat H s| ≤ C * Real.exp (-s) := by
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
  filter_upwards [hp, hm] with s hps hms
  calc
    |section13Phat H s| ≤ |H.T .plus s| + |H.T .minus s| := abs_sub _ _
    _ ≤ Cp * Real.exp (-s) + Cm * Real.exp (-s) := add_le_add hps hms
    _ = (Cp + Cm) * Real.exp (-s) := by ring

set_option maxHeartbeats 800000 in

theorem section10SignedPairing_tendsto_zero_of_exp_bound
    {R q : ℝ → ℝ} {b C K : ℝ}
    (hb : |b| ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : ∀ᶠ s in atTop, |R s| ≤ C * Real.exp (-s))
    (hq : ∀ᶠ s in atTop, |q s| ≤ K * s ^ 2)
    (hqwin : ∀ᶠ s in atTop, ∀ t ∈ Ι (s - 1) s, |q (t + 1)| ≤ K * s ^ 2) :
    Tendsto (section10SignedPairing b R q) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrhs : Tendsto (fun s : ℝ =>
      (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 2 * Real.exp (-s)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2) :
          Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 2 * Real.exp (-s))) atTop
            (𝓝 (Real.exp 1 * 0)))
    have hsum := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).add h2
    have hmul : Tendsto (fun s : ℝ => (C * K) *
        (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))))
        atTop (𝓝 ((C * K) * (0 + 0))) := tendsto_const_nhds.mul hsum
    simpa using hmul
  apply squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
    (show ∀ᶠ s in atTop,
      ‖section10SignedPairing b R q s‖ ≤
        (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))) from ?_)
    hrhs
  rcases eventually_atTop.1 hR with ⟨A, hA⟩
  filter_upwards [hq, hqwin, eventually_ge_atTop (max 1 (A + 1))] with s hqs hqw hs
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hAs : A + 1 ≤ s := le_trans (le_max_right _ _) hs
  have hs0 : 0 ≤ s := by linarith
  have hab : s - 1 ≤ s := by linarith
  have hint :
      ‖∫ t in s - 1..s, q (t + 1) * R t‖ ≤
        (K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s))) * |s - (s - 1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc (s - 1) s := by simpa [uIoc_of_le hab] using ht
    have hRt' : |R t| ≤ C * Real.exp (-t) := hA t (by linarith [ht'.1])
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |q (t + 1)| * |R t| ≤ (K * s ^ 2) * (C * Real.exp (-t)) :=
        mul_le_mul (hqw t ht) hRt' (abs_nonneg _) (mul_nonneg hK (sq_nonneg s))
      _ ≤ (K * s ^ 2) * (C * Real.exp 1 * Real.exp (-s)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (sq_nonneg s))
        calc
          C * Real.exp (-t) ≤ C * (Real.exp 1 * Real.exp (-s)) := by
            apply mul_le_mul_of_nonneg_left _ hC
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [ht'.1])
          _ = C * Real.exp 1 * Real.exp (-s) := by ring
  rw [show |s - (s - 1)| = 1 by rw [abs_eq_self.mpr] <;> linarith, mul_one] at hint
  simp only [section10SignedPairing]
  calc
    ‖s * q s * R s - b * ∫ t in s - 1..s, q (t + 1) * R t‖ ≤
        ‖s * q s * R s‖ + ‖b * ∫ t in s - 1..s, q (t + 1) * R t‖ := norm_sub_le _ _
    _ ≤ (s * (K * s ^ 2) * (C * Real.exp (-s))) +
        (K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s))) := by
      gcongr
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqs hs0) (hA s (by linarith))
          (abs_nonneg _) (mul_nonneg hs0 (mul_nonneg hK (sq_nonneg s)))
      · rw [norm_mul, Real.norm_eq_abs]
        calc
          |b| * ‖∫ t in s - 1..s, q (t + 1) * R t‖ ≤
              1 * ‖∫ t in s - 1..s, q (t + 1) * R t‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ ≤ K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s)) := by simpa using hint
    _ = (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))) := by ring

set_option maxHeartbeats 800000 in

private def wu288_clampAboveTwo (R : ℝ → ℝ) (s : ℝ) : ℝ := R (max s 2)

set_option maxHeartbeats 800000 in

private theorem wu288_clampAboveTwo_continuous {R : ℝ → ℝ}
    (hR : ContinuousOn R (Ioi 0)) : Continuous (wu288_clampAboveTwo R) := by
  change Continuous (R ∘ fun s : ℝ => max s 2)
  apply hR.comp_continuous (continuous_id.max continuous_const)
  intro s
  exact lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_max_right s 2)

set_option maxHeartbeats 800000 in

private theorem wu288_pairing_clampAboveTwo {R q : ℝ → ℝ} {b s : ℝ} (hs : 3 < s) :
    section10SignedPairing b (wu288_clampAboveTwo R) q s = section10SignedPairing b R q s := by
  have hs2 : 2 ≤ s := by linarith
  simp only [section10SignedPairing, wu288_clampAboveTwo, max_eq_left hs2]
  have hi :
      (∫ t in s - 1..s, q (t + 1) * R (max t 2)) =
        ∫ t in s - 1..s, q (t + 1) * R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hab : s - 1 ≤ s := by linarith
    have ht' : t ∈ Icc (s - 1) s := by simpa [uIcc_of_le hab] using ht
    have ht2 : 2 ≤ t := by linarith [ht'.1]
    simp [max_eq_left ht2]
  rw [hi]

set_option maxHeartbeats 800000 in

theorem section10SignedPairing_eq_of_dde_on_section13_range
    {b x y : ℝ} {R q : ℝ → ℝ}
    (hxy : x ≤ y) (hx : 3 < x)
    (hRcont : ContinuousOn R (Ioi 0)) (hqcont : Continuous q)
    (hR : ∀ s, 3 < s → HasDerivAt R (-(2 * R s + b * R (s - 1)) / s) s)
    (hq : ∀ s, 0 < s → HasDerivAt (fun u => u * q u) (2 * q s + b * q (s + 1)) s) :
    section10SignedPairing b R q y = section10SignedPairing b R q x := by
  let Rc := wu288_clampAboveTwo R
  have hRccont : Continuous Rc := wu288_clampAboveTwo_continuous hRcont
  have hRc : ∀ s, 3 < s →
      HasDerivAt Rc (-(2 * Rc s + b * Rc (s - 1)) / s) s := by
    intro s hs
    have hs2 : 2 < s := by linarith
    have hsm2 : 2 < s - 1 := by linarith
    have hev : Rc =ᶠ[𝓝 s] R := by
      filter_upwards [eventually_gt_nhds hs2] with z hz
      simp [Rc, wu288_clampAboveTwo, max_eq_left hz.le]
    have hd := (hR s hs).congr_of_eventuallyEq hev
    apply hd.congr_deriv
    simp [Rc, wu288_clampAboveTwo, max_eq_left hs2.le, max_eq_left hsm2.le]
  have hc := section10SignedPairing_eq_of_dde hxy (by norm_num : (1 : ℝ) ≤ 3) hx
    hRccont hqcont hRc hq
  rw [wu288_pairing_clampAboveTwo (R := R) (q := q) (b := b) (s := y) (hx.trans_le hxy),
      wu288_pairing_clampAboveTwo (R := R) (q := q) (b := b) (s := x) hx] at hc
  exact hc

set_option maxHeartbeats 800000 in

theorem section13Qhat_pairing_tendsto_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (section10SignedPairing 1 (section13Qhat H) section13AdjointPlus)
      atTop (𝓝 0) := by
  rcases section13Qhat_exponential_decay hH with ⟨C, hC, hdec⟩
  rcases section13AdjointPlus_eventual_bounds with ⟨hq, hqwin⟩
  exact section10SignedPairing_tendsto_zero_of_exp_bound (by norm_num) hC
    (by norm_num : (0 : ℝ) ≤ 4) hdec hq hqwin

set_option maxHeartbeats 800000 in

theorem section13Phat_pairing_tendsto_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (section10SignedPairing (-1) (section13Phat H) section13AdjointMinus)
      atTop (𝓝 0) := by
  rcases section13Phat_exponential_decay hH with ⟨C, hC, hdec⟩
  rcases section13AdjointMinus_eventual_bounds with ⟨hq, hqwin⟩
  exact section10SignedPairing_tendsto_zero_of_exp_bound (by norm_num) hC
    (by norm_num : (0 : ℝ) ≤ 1) hdec hq hqwin

set_option maxHeartbeats 800000 in

theorem section13Qhat_pairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    section10SignedPairing 1 (section13Qhat H) section13AdjointPlus s = 0 := by
  let F := section10SignedPairing 1 (section13Qhat H) section13AdjointPlus
  have hzero : Tendsto F atTop (𝓝 0) := section13Qhat_pairing_tendsto_zero hH
  have hev : F =ᶠ[atTop] fun _ => F s := by
    filter_upwards [eventually_ge_atTop s] with y hy
    exact section10SignedPairing_eq_of_dde_on_section13_range hy hs
      (section13Qhat_continuousOn hH.toSection13HatContract)
      ((continuous_id.pow 2).sub (continuous_const.mul continuous_id) |>.add continuous_const)
      (fun u hu => (section13Qhat_dde hH.toSection13HatContract hu).congr_deriv (by ring))
      (fun u hu => (section13AdjointPlus_dde u).congr_deriv (by ring))
  have hconst : Tendsto F atTop (𝓝 (F s)) := tendsto_const_nhds.congr' hev.symm
  exact (tendsto_nhds_unique hzero hconst).symm

set_option maxHeartbeats 800000 in

theorem section13Phat_pairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    section10SignedPairing (-1) (section13Phat H) section13AdjointMinus s = 0 := by
  let F := section10SignedPairing (-1) (section13Phat H) section13AdjointMinus
  have hzero : Tendsto F atTop (𝓝 0) := section13Phat_pairing_tendsto_zero hH
  have hPcont : ContinuousOn (section13Phat H) (Ioi 0) :=
    (hH.continuous .plus).sub (hH.continuous .minus)
  have hqcont : Continuous section13AdjointMinus := continuous_const
  have hev : F =ᶠ[atTop] fun _ => F s := by
    filter_upwards [eventually_ge_atTop s] with y hy
    exact section10SignedPairing_eq_of_dde_on_section13_range hy hs hPcont hqcont
      (fun u hu => (section13Phat_dde hH.toSection13HatContract hu).congr_deriv (by ring))
      (fun u hu => (section13AdjointMinus_dde u).congr_deriv (by ring))
  have hconst : Tendsto F atTop (𝓝 (F s)) := tendsto_const_nhds.congr' hev.symm
  exact (tendsto_nhds_unique hzero hconst).symm

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SigmaTwoDichotomy

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

set_option maxHeartbeats 1600000 in

noncomputable def lemma144RealTau (D : ℕ) (s : ℝ) : ℝ :=
  max s ((1 - Real.log 2 / Real.log (D : ℝ))⁻¹)

end MathlibNt.SieveTheory

end
