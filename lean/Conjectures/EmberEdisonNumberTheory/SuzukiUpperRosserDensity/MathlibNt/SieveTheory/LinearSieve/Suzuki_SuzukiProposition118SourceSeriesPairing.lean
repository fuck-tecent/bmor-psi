import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiProposition118KappaOneBoundaryAdjoint

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceSeriesPairing (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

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
  rw [suzukiProposition118SourceQ, if_neg (by norm_num : ¬ (2 : ℝ) < 2)]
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
    rw [suzukiProposition118SourceQ, if_pos htlt]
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
