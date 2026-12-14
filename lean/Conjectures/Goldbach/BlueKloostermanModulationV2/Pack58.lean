import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack52
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack57

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 58 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/DilDecay.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter
open Erdos287.BesselTransform (oppositeSignTransform oppositeSignKernel)
open Erdos287.KuznetsovRadial (dilateDITest inverseWatsonRoot inverseWatsonRoot_pos
  inverseWatsonRoot_ge_one oppositeLogIntegral translatedLogProfile translatedLogProfile_smooth
  translatedLogProfile_compact)

lemma oppositeSignTransform_dilate_eq_logProfile' (φ : ℝ → ℂ) (s t : ℝ) :
    oppositeSignTransform (dilateDITest φ s) (t : ℂ) =
      (1 / inverseWatsonRoot s : ℝ) • oppositeLogIntegral
        (translatedLogProfile (fun u => φ (Real.exp u)) (Real.log (inverseWatsonRoot s))) t := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • ((1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp (Real.log x)) *
          translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [dilateDITest, translatedLogProfile, Real.exp_sub, Real.exp_log hx,
        Real.exp_log hc, oppositeSignKernel, Complex.real_smul]
      dsimp only [c]
      push_cast
      field_simp
    _ = ∫ u : ℝ, (1 / c : ℝ) • (oppositeSignKernel (t : ℂ) (Real.exp u) *
        translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) u) := by
      exact integral_comp_log_Ioi_zero (fun u : ℝ => (1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp u) *
          translatedLogProfile (fun u => φ (Real.exp u)) (Real.log c) u))
    _ = _ := by rw [integral_smul]; rfl

noncomputable def WinTest.shift {a b : ℝ} (g : WinTest a b) (c : ℝ) (hc : 0 < c) :
    WinTest (c * a) (c * b) where
  profile := translatedLogProfile g.profile (Real.log c)
  smooth := translatedLogProfile_smooth g.smooth _
  compact := translatedLogProfile_compact g.compact _
  window u hu := by
    have hw := g.window (u - Real.log c) hu
    rw [Real.exp_sub, Real.exp_log hc] at hw
    obtain ⟨h1, h2⟩ := hw
    rw [le_div_iff₀ hc] at h1
    rw [div_le_iff₀ hc] at h2
    exact ⟨by rw [mul_comm]; exact h1, by rw [mul_comm]; exact h2⟩

lemma WinTest.budget_shift {a b : ℝ} (g : WinTest a b) (c : ℝ) (hc : 0 < c) :
    budget (g.shift c hc) = budget g := by
  unfold budget
  apply Finset.sum_congr rfl
  intro j _
  show ∫ u, ‖iteratedDeriv j (fun z => g.profile (z - Real.log c)) u‖ = _
  rw [iteratedDeriv_comp_sub_const]
  exact integral_sub_right_eq_self (fun u => ‖iteratedDeriv j g.profile u‖) (Real.log c)

lemma WinTest.physical_exp {a b : ℝ} (g : WinTest a b) :
    (fun u => g.physical (Real.exp u)) = g.profile := by
  funext u
  simp [WinTest.physical, Real.exp_pos]

lemma oppositeLogIntegral_shift {a b : ℝ} (g : WinTest a b) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    oppositeLogIntegral (translatedLogProfile g.profile (Real.log c)) t =
      oppositeSignTransform (g.shift c hc).physical (t : ℂ) := by
  rw [oppositeSignTransform_eq_logIntegral_win]
  rfl

lemma oppK5_dilate {a b c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    oppK5 (c * a) (c * b) ≤ c ^ 6 * oppK5 a b := by
  unfold oppK5
  have hc0 : 0 < c := by linarith
  have hE : 32 * Real.exp Real.pi / Real.sqrt (c * a) ≤ 32 * Real.exp Real.pi / Real.sqrt a :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt (by nlinarith))
  have hc2 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ hc
  have hQ : (1 + (c * b) ^ 2) ^ 3 ≤ c ^ 6 * (1 + b ^ 2) ^ 3 := by
    have h1 : 1 + (c * b) ^ 2 ≤ c ^ 2 * (1 + b ^ 2) := by nlinarith [sq_nonneg b]
    calc (1 + (c * b) ^ 2) ^ 3 ≤ (c ^ 2 * (1 + b ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = c ^ 6 * (1 + b ^ 2) ^ 3 := by ring
  calc 32 * (32 * Real.exp Real.pi / Real.sqrt (c * a)) * (100 * (1 + (c * b) ^ 2) ^ 3)
      ≤ 32 * (32 * Real.exp Real.pi / Real.sqrt a) * (100 * (c ^ 6 * (1 + b ^ 2) ^ 3)) := by gcongr
    _ = _ := by ring

theorem dilDecay_win {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (s t : ℝ) (ht : 0 ≤ t) :
    ‖oppositeSignTransform (dilateDITest g.physical s) (t : ℂ)‖ ≤
      oppK5 a b * budget g * inverseWatsonRoot s ^ 6 / (1 + t) ^ 5 := by
  set c := inverseWatsonRoot s with hcdef
  have hc1 : 1 ≤ c := inverseWatsonRoot_ge_one s
  have hc : 0 < c := by linarith
  rw [oppositeSignTransform_dilate_eq_logProfile', WinTest.physical_exp,
    oppositeLogIntegral_shift g c hc, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / c)]
  have hbd := oppTransform_reg_bound5 (mul_pos hc ha) (g.shift c hc) t ht
  rw [WinTest.budget_shift] at hbd
  have hK : oppK5 (c * a) (c * b) ≤ c ^ 6 * oppK5 a b := oppK5_dilate ha hc1
  have hB := budget_nonneg g
  have hp : 0 < (1 + t) ^ 5 := by positivity
  have h1c : 1 / c ≤ 1 := (div_le_one hc).mpr hc1
  calc 1 / c * ‖oppositeSignTransform (g.shift c hc).physical (t : ℂ)‖
      ≤ 1 * (oppK5 (c * a) (c * b) * budget g / (1 + t) ^ 5) :=
        mul_le_mul h1c hbd (norm_nonneg _) zero_le_one
    _ ≤ c ^ 6 * oppK5 a b * budget g / (1 + t) ^ 5 := by
        rw [one_mul]
        apply div_le_div_of_nonneg_right _ hp.le
        calc oppK5 (c * a) (c * b) * budget g ≤ (c ^ 6 * oppK5 a b) * budget g :=
              mul_le_mul_of_nonneg_right hK hB
          _ = c ^ 6 * oppK5 a b * budget g := by ring
    _ = oppK5 a b * budget g * c ^ 6 / (1 + t) ^ 5 := by ring

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/OppTraceGen.lean (this project)
section
namespace BlueMod.CRK.OppTrace

noncomputable section

open MeasureTheory Set Filter
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.DoubleHeight
open scoped Topology ContDiff ComplexConjugate


set_option maxHeartbeats 800000 in
def DilDecay (φ : ℝ → ℂ) (C : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ t → ‖oppositeSignTransform (dilateDITest φ s) (t : ℂ)‖ ≤
    C * inverseWatsonRoot s ^ 6 / (1 + t) ^ 5

section Profile

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
lemma diTestProfile_dilate_regular_fifth_bound_gen (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l Hgt C : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt)
    (hdec : DilDecay φ C) (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest φ s) r‖ ≤
      (Real.pi / 2 * C) * inverseWatsonRoot s ^ 6 * fifthRegularSurfaceWeight (q r) := by
  have hroot := inverseWatsonRoot_pos s
  have hscaled := dilateDITest_support hcut s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos hl hroot) hscaled r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left (hdec s (Real.sqrt (q r - 1 / 4)) (Real.sqrt_nonneg _))
    (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  convert hh using 1 <;>
    simp only [fifthRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight,
      div_eq_mul_inv] <;> ring

set_option maxHeartbeats 800000 in
def cutoffFifthDecayBudgetG (C : ℝ) : ℝ :=
  (Real.pi / 2 * C) * ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

set_option maxHeartbeats 800000 in
lemma cutoffFifthDecayBudgetG_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ cutoffFifthDecayBudgetG C := by
  unfold cutoffFifthDecayBudgetG
  exact mul_nonneg (mul_nonneg (by positivity) hC)
    (integral_nonneg (fun s => mul_nonneg (by positivity) (norm_nonneg _)))

set_option maxHeartbeats 800000 in
theorem cutoffDITestProfile_regular_fifth_bound_gen (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l Hgt C D : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt)
    (hC : 0 ≤ C) (hdec : DilDecay φ C) (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q φ D r‖ ≤ cutoffFifthDecayBudgetG C * fifthRegularSurfaceWeight (q r) := by
  have hi := integrable_kTestProfile_dilation_average q hφ hl hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hl hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest φ (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  let K := (Real.pi / 2 * C) * fifthRegularSurfaceWeight (q r)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) hC) (fifthRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * K := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const K)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_regular_fifth_bound_gen q hφ hl hcut hdec (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (K * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [K, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (K * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [K, cutoffFifthDecayBudgetG]; ring

end Profile

section Ordinary

set_option maxHeartbeats 800000 in
theorem cutoff_regular_tail_integral_bound_gen {N : ℕ} (hN : 0 < N) (U : ℝ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C V D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D r‖
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U B hB I a hn0)) ≤
      (cutoffFifthDecayBudgetG C / (1 + Real.sqrt (V - 1 / 4))) *
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hC' := cutoffFifthDecayBudgetG_nonneg hC
  apply subband_regular_profile_integral_bound hN U B hB
    (fun r hr => ⟨hV.trans (hBU hr).1, (hBU hr).2⟩) I a hP hn0 hnP _ (div_nonneg hC' (by positivity))
  intro r hr
  apply (cutoffDITestProfile_regular_fifth_bound_gen (operatorCoordinate (bandLaplacian hN U))
    hφ hl hcut hC hdec hD r (hV.trans (hBU hr).1)).trans
  have hh := mul_le_mul_of_nonneg_left (fifthRegularSurfaceWeight_tail (hBU hr).1) hC'
  have hq : (operatorCoordinate (bandLaplacian hN U)) r = (r : ℝ) := rfl
  rw [hq]
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hh

set_option maxHeartbeats 800000 in
theorem cutoff_regular_tail_bilinear_bound_gen {N : ℕ} (hN : 0 < N) (U : ℝ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C V D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖Inner.inner ℂ (subbandCoefficientVector hN U B hB I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
          (subbandCoefficientVector hN U B hB J b hm0))‖ ^ 2 ≤
      ((cutoffFifthDecayBudgetG C / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := cutoff_regular_tail_integral_bound_gen hN U hφ hl hcut hC hdec hD hV B hB hBU I a hP hn0 hnP
  have hb := cutoff_regular_tail_integral_bound_gen hN U hφ hl hcut hC hdec hD hV B hB hBU J b hQ hm0 hmQ
  have hC' := cutoffFifthDecayBudgetG_nonneg hC
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) _ _ _).trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem cutoffBandPairing_uniform_tail_gen {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T)
    (hTU : T ≤ U) {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖cutoffBandPairing hN U I J a b hn0 hm0 φ D -
      cutoffBandPairing hN T I J a b hn0 hm0 φ D‖ ^ 2 ≤
      ((cutoffFifthDecayBudgetG C / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  rw [cutoffBandPairing_sub_eq_tail hN (by linarith) hTU I J a b hn0 hm0 hφ hl hcut (by linarith)]
  exact cutoff_regular_tail_bilinear_bound_gen hN U hφ hl hcut hC hdec hD hT (Ioc T U)
    measurableSet_Ioc (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
theorem diBandPairing_tendsto_of_cutoff_trace_gen {N : ℕ} (hN : 0 < N)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 φ D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 φ) atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((cutoffFifthDecayBudgetG C / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 φ)
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 φ) G L R 1
  · intro j
    exact cutoffBandPairing_tendsto hN (j : ℝ) I J a b hn0 hm0 hφ hl hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := cutoffFifthDecayBudgetG C)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact cutoffBandPairing_uniform_tail_gen hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) hφ hl hcut hC hdec hD I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
theorem ordinary_singleton_di_tendsto_of_cutoff_trace_gen {N : ℕ} (hN : 0 < N) (n m : ℤ)
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by
    intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := diBandPairing_tendsto_of_cutoff_trace_gen hN hφ hl hcut hC hdec {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [cutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [diBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

set_option maxHeartbeats 800000 in
theorem nAtiveDI_ordinary_opposite_trace_gen {N : ℕ} (hN : 0 < N) {n m : ℤ} (hn : 0 < n) (hm : m < 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U C : ℝ} (hl : 0 < l) (hlU : l ≤ U)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hC : 0 ≤ C) (hdec : DilDecay φ C) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl φ)) :=
  ordinary_singleton_di_tendsto_of_cutoff_trace_gen hN n m (ne_of_gt hn) (ne_of_lt hm)
    hφ.continuous hl hcut hC hdec
    (ordinaryCutoffGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl φ)
    (ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl φ)
    (fun D hD => nAtiveDI_ordinary_cutoff_trace hN hn hm hφ hl hlU
      (lt_of_lt_of_le zero_lt_one hD) hcut)
    (ordinaryCutoffGeometricSum_tendsto N (ne_of_gt hn) (ne_of_lt hm) hφ.continuous hl hcut)

end Ordinary

section Mixed

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 800000 in
theorem mixed_cutoff_regular_tail_bilinear_bound_gen (U : ℝ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C V D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖Inner.inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) φ D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB J b hm0))‖ ^ 2 ≤
      ((cutoffFifthDecayBudgetG C / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
          ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D
  let z := subbandCoefficientVector hN U B hB I a hn0
  let z' := subbandCoefficientVector hN U B hB J b hm0
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hz := surfaceSubband_fixed_band hN U B hB hB0
    (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) z hz
  change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (CuspTransport.unitary w hu z) =
    scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) z at hmeasure
  have ha := cutoff_regular_tail_integral_bound_gen hN U hφ hl hcut hC hdec hD hV B hB hBU I a hP hn0 hnP
  have hb := cutoff_regular_tail_integral_bound_gen hN U hφ hl hcut hC hdec hD hV B hB hBU J b hQ hm0 hmQ
  have ha' : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu z)) ≤
      (cutoffFifthDecayBudgetG C / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000 *
        (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [hmeasure]; exact ha
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hC' := cutoffFifthDecayBudgetG_nonneg hC
  have hmul := mul_le_mul ha' hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (CuspTransport.unitary w hu z) z').trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem mixedCutoffBandPairing_uniform_tail_gen {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 φ D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 φ D‖ ^ 2 ≤
      ((cutoffFifthDecayBudgetG C / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
          ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  rw [mixedCutoffBandPairing_sub_eq_tail w hu hv (by linarith) hTU I J a b hn0 hm0 hφ
    hl hcut (by linarith)]
  exact mixed_cutoff_regular_tail_bilinear_bound_gen w hu hv U hφ hl hcut hC hdec hD hT (Ioc T U)
    measurableSet_Ioc (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
theorem mixedDiBandPairing_tendsto_of_cutoff_trace_gen
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto
      (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 φ D) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 φ) atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((cutoffFifthDecayBudgetG C / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 φ)
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 φ) G L R 1
  · intro j
    exact mixedCutoffBandPairing_tendsto w hu hv (j : ℝ) I J a b hn0 hm0 hφ hl hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := cutoffFifthDecayBudgetG C)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact mixedCutoffBandPairing_uniform_tail_gen w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) hφ hl hcut hC hdec hD I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
theorem mixed_singleton_di_tendsto_of_cutoff_trace_gen (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt C : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hC : 0 ≤ C) (hdec : DilDecay φ C)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => Inner.inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) φ)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by
    intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := mixedDiBandPairing_tendsto_of_cutoff_trace_gen w hu hv hφ hl hcut hC hdec {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [mixedCutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [mixedDiBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end Mixed

set_option maxHeartbeats 800000 in
theorem nAtiveDI_mixed_opposite_trace_gen {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u)
    (hv : 0 < v) {n m : ℤ} (hn : 0 < n) (hm : m < 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U C : ℝ} (hl : 0 < l) (hlU : l ≤ U)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hC : 0 ≤ C) (hdec : DilDecay φ C) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) φ)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_lt hm) hl φ)) := by
  let hu0 : 0 < u := by omega
  exact mixed_singleton_di_tendsto_of_cutoff_trace_gen w hu0 hv n m (ne_of_gt hn) (ne_of_lt hm)
    hφ.continuous hl hcut hC hdec
    (mixedCutoffGeometricSum hu0 hv (ne_of_gt hn) (ne_of_lt hm) hl φ)
    (mixedPhysicalGeometricSum hu0 hv (ne_of_gt hn) (ne_of_lt hm) hl φ)
    (fun D hD => nAtiveDI_mixed_cutoff_trace w hu hv hn hm hφ hl hlU
      (lt_of_lt_of_le zero_lt_one hD) hcut)
    (mixedCutoffGeometricSum_tendsto hu0 hv (ne_of_gt hn) (ne_of_lt hm) hφ.continuous hl hcut)

end

end BlueMod.CRK.OppTrace
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/OppTraceWin.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight
open Erdos287.BesselTransform (oppositeSignTransform)
open scoped Topology ContDiff

lemma WinTest.physical_support {a b : ℝ} (g : WinTest a b) {x : ℝ} (hx : g.physical x ≠ 0) :
    a ≤ x ∧ x ≤ b := by
  unfold WinTest.physical at hx
  split_ifs at hx with h
  · have hw := g.window (Real.log x) hx
    rwa [Real.exp_log h] at hw
  · exact absurd rfl hx

lemma WinTest.physical_contDiff {a b : ℝ} (ha : 0 < a) (g : WinTest a b) :
    ContDiff ℝ ∞ g.physical := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with t ht
      exact ite_eq_left ht
    exact (g.smooth.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')).congr_of_eventuallyEq he
  · have hxl : x < a := lt_of_le_of_lt (not_lt.mp hx) ha
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hxl)] with t ht
      by_contra hn
      exact not_le_of_gt ht (g.physical_support hn).1
    exact contDiffAt_const.congr_of_eventuallyEq he

lemma WinTest.physical_cut {a b : ℝ} (g : WinTest a b) :
    ∀ P, g.physical P ≠ 0 → a ≤ P ∧ P ≤ max a b :=
  fun _ hP => ⟨(g.physical_support hP).1, (g.physical_support hP).2.trans (le_max_right a b)⟩

lemma cosh_specParam_ne_zero {e : ℝ} (he : 0 < e) :
    Complex.cosh ((Real.pi : ℂ) * specParam e) ≠ 0 := by
  unfold specParam
  split_ifs with h
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos _).ne'
  · rw [show (Real.pi : ℂ) * ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) =
        ((Real.pi * Real.sqrt (1 / 4 - e) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]
    have hlt : Real.sqrt (1 / 4 - e) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have h0 := Real.sqrt_nonneg (1 / 4 - e)
    have hpos : 0 < Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    exact_mod_cast hpos.ne'

lemma K_specParam_eq (e x : ℝ) :
    Erdos287.BesselTransform.K (2 * Complex.I * specParam e) x =
      Erdos287.BesselTransform.K (2 * spectralOrder e) x := by
  unfold specParam
  split_ifs with h
  · rw [spectralOrder_of_ge h]
    congr 1
    ring
  · rw [spectralOrder_of_le (le_of_lt (not_le.mp h)), ← Erdos287.BesselTransform.K_neg_order]
    congr 1
    linear_combination (-(2 * (Real.sqrt (1 / 4 - e) : ℂ))) * Complex.I_mul_I

theorem crkMult_neg_eq_diTestProfile {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]
    (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) (hr : 0 < q r) :
    crkMult (-1) φ (q r) = ((2 / Real.pi : ℝ) : ℂ) * diTestProfile q φ r := by
  have hcosh := cosh_specParam_ne_zero hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold crkMult
  rw [ite_eq_right (by norm_num), oppositeSignTransform, diTestProfile_apply q hφ hl hcut r]
  simp_rw [K_specParam_eq]
  push_cast
  field_simp
  ring

theorem nAtiveDI_mixed_opposite_trace_win {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u)
    (hv : 0 < v) {n m : ℤ} (hn : 0 < n) (hm : m < 0) {a b : ℝ} (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ)))
          g.physical)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_lt hm) ha g.physical)) :=
  OppTrace.nAtiveDI_mixed_opposite_trace_gen w hu hv hn hm (g.physical_contDiff ha) ha
    (le_max_left a b) g.physical_cut (mul_nonneg (oppK5_pos ha b).le (budget_nonneg g))
    (fun s t ht => dilDecay_win ha g s t ht)

theorem nAtiveDI_ordinary_opposite_trace_win {N : ℕ} (hN : 0 < N) {n m : ℤ} (hn : 0 < n) (hm : m < 0)
    {a b : ℝ} (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g.physical)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm) ha g.physical)) :=
  OppTrace.nAtiveDI_ordinary_opposite_trace_gen hN hn hm (g.physical_contDiff ha) ha
    (le_max_left a b) g.physical_cut (mul_nonneg (oppK5_pos ha b).le (budget_nonneg g))
    (fun s t ht => dilDecay_win ha g s t ht)

noncomputable def crkOppProfile {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]
    (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  ((2 / Real.pi : ℝ) : ℂ) • diTestProfile q φ

lemma crkOppProfile_apply {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]
    (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) (hr : 0 < q r) :
    crkOppProfile q φ r = crkMult (-1) φ (q r) := by
  rw [crkMult_neg_eq_diTestProfile q hφ hl hcut r hr]
  rfl

theorem crkOpp_mixed_trace_win {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u)
    (hv : 0 < v) {n m : ℤ} (hn : 0 < n) (hm : m < 0) {a b : ℝ} (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (crkOppProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ)))
          g.physical)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (((2 / Real.pi : ℝ) : ℂ) *
        mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_lt hm) ha g.physical)) := by
  refine ((nAtiveDI_mixed_opposite_trace_win w hu hv hn hm ha g).const_mul
    (((2 / Real.pi : ℝ) : ℂ))).congr (fun j => ?_)
  simp only [crkOppProfile, complexContinuousCalculus_smul, ContinuousLinearMap.smul_apply,
    inner_smul_right]

theorem crkOpp_ordinary_trace_win {N : ℕ} (hN : 0 < N) {n m : ℤ} (hn : 0 < n) (hm : m < 0)
    {a b : ℝ} (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (crkOppProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g.physical)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (((2 / Real.pi : ℝ) : ℂ) * ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm) ha g.physical)) := by
  refine ((nAtiveDI_ordinary_opposite_trace_win hN hn hm ha g).const_mul
    (((2 / Real.pi : ℝ) : ℂ))).congr (fun j => ?_)
  simp only [crkOppProfile, complexContinuousCalculus_smul, ContinuousLinearMap.smul_apply,
    inner_smul_right]

end BlueMod.CRK
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignWeightedKFifth.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ContDiff


set_option maxHeartbeats 800000 in
theorem norm_oppositeSignTransform_cutoffVolterraSource_fifth {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ)‖ ≤
      (2048 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)) /
        (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_cutoffVolterraSource_eq_log]
  apply (oppositeLogIntegral_weighted_fifth_decay (cutoffMellinSource_contDiff _ R)
    (cutoffMellinSource_hasCompactSupport _ (zero_lt_one.trans_le hR).ne') t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (cutoff_weighted_K_budget _ hR) (by positivity)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignDilatedFifth.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ContDiff BigOperators


set_option maxHeartbeats 800000 in
def sameSignDilationFifthBudget {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : ℝ :=
  2048 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma sameSignDilationFifthBudget_nonneg {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    0 ≤ sameSignDilationFifthBudget g hY := by
  have hh := cutoff_weighted_K_budget (sameSignVolterraQuotientSchwartz g hY) (R := 1) (le_refl _)
  have h0 := weightedKTestMass_nonneg (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) 1)
  have h3 := weightedKTestMass_nonneg (kTestOperator (kTestOperator (kTestOperator
    (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) 1))))
  unfold sameSignDilationFifthBudget
  have : 0 ≤ cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY) := by linarith
  positivity

set_option maxHeartbeats 800000 in
theorem norm_oppositeSignTransform_dilate_cutoffVolterraSource_fifth
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {R : ℝ} (hR : 1 ≤ R) (s t : ℝ) :
    ‖oppositeSignTransform (dilateDITest (cutoffVolterraSource g hY R) s) (t : ℂ)‖ ≤
      sameSignDilationFifthBudget g hY * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_dilate_eq_logProfile]
  simp_rw [cutoffVolterraSource_exp_eq_mellin]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hc := inverseWatsonRoot_ge_one s
  have hf := translatedLogProfile_smooth
    (cutoffMellinSource_contDiff (sameSignVolterraQuotientSchwartz g hY) R)
    (Real.log (inverseWatsonRoot s))
  have hcomp := translatedLogProfile_compact
    (cutoffMellinSource_hasCompactSupport (sameSignVolterraQuotientSchwartz g hY)
      (zero_lt_one.trans_le hR).ne') (Real.log (inverseWatsonRoot s))
  have hh := (oppositeLogIntegral_weighted_fifth_decay hf hcomp t).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (translated_cutoff_weighted_K_budget (sameSignVolterraQuotientSchwartz g hY) hR hc)
      (by positivity : 0 ≤ 2048 * Real.exp Real.pi)) (by positivity))
  have hinv : 1 / inverseWatsonRoot s ≤ 1 := (div_le_one (inverseWatsonRoot_pos s)).mpr hc
  calc
    _ ≤ ‖oppositeLogIntegral (translatedLogProfile
        (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R)
        (Real.log (inverseWatsonRoot s))) t‖ := mul_le_of_le_one_left (norm_nonneg _) hinv
    _ ≤ _ := by convert hh using 1 <;> dsimp only [sameSignDilationFifthBudget] <;> ring

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
theorem diTestProfile_dilate_cutoffVolterraSource_regular_fifth_bound
    (q : C(KSpace, ℝ)) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest (cutoffVolterraSource g hY R) s) r‖ ≤
      (Real.pi / 2 * sameSignDilationFifthBudget g hY) * inverseWatsonRoot s ^ 6 *
        fifthRegularSurfaceWeight (q r) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  have hroot := inverseWatsonRoot_pos s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos (Real.exp_pos _) hroot) (dilateDITest_support hcut s) r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left
    (norm_oppositeSignTransform_dilate_cutoffVolterraSource_fifth g hY hR s
      (Real.sqrt (q r - 1 / 4)))
    (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1 <;>
    simp only [fifthRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight, div_eq_mul_inv] <;> ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCutoffFifth.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 800000 in
def sameSignCutoffFifthBudget {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : ℝ :=
  (Real.pi / 2 * sameSignDilationFifthBudget g hY) *
    ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

set_option maxHeartbeats 800000 in
lemma sameSignCutoffFifthBudget_nonneg {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    0 ≤ sameSignCutoffFifthBudget g hY := by
  exact mul_nonneg (mul_nonneg (by positivity) (sameSignDilationFifthBudget_nonneg g hY))
    (integral_nonneg (fun s => mul_nonneg (by positivity) (norm_nonneg _)))

set_option maxHeartbeats 800000 in
theorem sameSignCutoffDITestProfile_regular_fifth_bound (q : C(KSpace, ℝ)) {Y Y' R D : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R)
    (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q (cutoffVolterraSource g hY R) D r‖ ≤
      sameSignCutoffFifthBudget g hY * fifthRegularSurfaceWeight (q r) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hlφ := Real.exp_pos (-2 * R)
  have hcut : ∀ P, (cutoffVolterraSource g hY R) P ≠ 0 → Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  have hi := integrable_kTestProfile_dilation_average q hφ hlφ hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hlφ hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest (cutoffVolterraSource g hY R) (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest (cutoffVolterraSource g hY R) (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest (cutoffVolterraSource g hY R) (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  let C := (Real.pi / 2 * sameSignDilationFifthBudget g hY) * fifthRegularSurfaceWeight (q r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (sameSignDilationFifthBudget_nonneg g hY))
    (fifthRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_cutoffVolterraSource_regular_fifth_bound q g hY hR (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [C, sameSignCutoffFifthBudget]; ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceCutoffTail.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
theorem sameSignSource_cutoff_regular_tail_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y Y' R V D : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D r‖
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U B hB I a hn0)) ≤
      (sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) *
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  apply subband_regular_profile_integral_bound hN U B hB
    (fun r hr => ⟨hV.trans (hBU hr).1, (hBU hr).2⟩) I a hP hn0 hnP _ (div_nonneg hC (by positivity))
  intro r hr
  apply (sameSignCutoffDITestProfile_regular_fifth_bound (operatorCoordinate (bandLaplacian hN U))
    g hY hR hD r (hV.trans (hBU hr).1)).trans
  have hh := mul_le_mul_of_nonneg_left (fifthRegularSurfaceWeight_tail (hBU hr).1) hC
  have hq : (operatorCoordinate (bandLaplacian hN U)) r = (r : ℝ) := rfl
  rw [hq]
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hh

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixed_cutoff_regular_tail_bilinear_bound (U : ℝ)
    {Y Y' R V D : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖Inner.inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) (cutoffVolterraSource g hY R) D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB J b hm0))‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D
  let z := subbandCoefficientVector hN U B hB I a hn0
  let z' := subbandCoefficientVector hN U B hB J b hm0
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hz := surfaceSubband_fixed_band hN U B hB hB0 (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) z hz
  change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (CuspTransport.unitary w hu z) =
    scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) z at hmeasure
  have ha := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU I a hP hn0 hnP
  have hb := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU J b hQ hm0 hmQ
  have ha' : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu z)) ≤
      (sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000 *
        (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [hmeasure]; exact ha
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  have hmul := mul_le_mul ha' hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (CuspTransport.unitary w hu z) z').trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixedCutoffBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y Y' R D : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 (cutoffVolterraSource g hY R) D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 (cutoffVolterraSource g hY R) D‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY R) x ≠ 0 → Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  rw [mixedCutoffBandPairing_sub_eq_tail w hu hv (by linarith) hTU I J a b hn0 hm0 hφ
    (Real.exp_pos _) hcut (by linarith)]
  exact sameSignSource_mixed_cutoff_regular_tail_bilinear_bound w hu hv U g hY hR hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceMixedTwoLimits.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ComplexConjugate


variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixedDiBandPairing_tendsto_of_cutoff_trace
    {Y Y' sourceR : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ sourceR)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR) D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hR0 : 0 < sourceR := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY sourceR) x ≠ 0 → Real.exp (-2 * sourceR) ≤ x ∧ x ≤ Real.exp (2 * sourceR) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR))
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) G L R 1
  · intro j
    exact mixedCutoffBandPairing_tendsto w hu hv (j : ℝ) I J a b hn0 hm0 hφ
      (Real.exp_pos _) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_mixedCutoffBandPairing_uniform_tail w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR hD I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixed_singleton_di_tendsto_of_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y Y' sourceR : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ sourceR) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => Inner.inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) (cutoffVolterraSource g hY sourceR) D)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) (cutoffVolterraSource g hY sourceR))
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := sameSignSource_mixedDiBandPairing_tendsto_of_cutoff_trace w hu hv g hY hR {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [mixedCutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [mixedDiBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceOrdinaryTail.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
theorem sameSignSource_cutoff_regular_tail_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y Y' R V D : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖Inner.inner ℂ (subbandCoefficientVector hN U B hB I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D)
          (subbandCoefficientVector hN U B hB J b hm0))‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU I a hP hn0 hnP
  have hb := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU J b hQ hm0 hmQ
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) _ _ _).trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem sameSignSource_cutoffBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y Y' R D : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖cutoffBandPairing hN U I J a b hn0 hm0 (cutoffVolterraSource g hY R) D -
      cutoffBandPairing hN T I J a b hn0 hm0 (cutoffVolterraSource g hY R) D‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY R) x ≠ 0 → Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  rw [cutoffBandPairing_sub_eq_tail hN (by linarith) hTU I J a b hn0 hm0 hφ
    (Real.exp_pos _) hcut (by linarith)]
  exact sameSignSource_cutoff_regular_tail_bilinear_bound hN U g hY hR hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/MellinFromExc.lean (this project)
section
open MeasureTheory Set
open scoped FourierTransform

namespace BlueMod.CRK

open BlueMod.Exc

namespace MellinFromExc

open BlueMod.Exc.LeafMellin

noncomputable def testW (a ξ : ℝ)
    (hwin : ∀ u, u + a ∈ Ioo (9/10 : ℝ) (41/10) → xlo ≤ Real.exp u ∧ Real.exp u ≤ Xmax) :
    WinTest xlo Xmax where
  profile := prof a ξ
  smooth := prof_contDiff a ξ
  compact := prof_hasCompactSupport a ξ
  window u hu := hwin u (chi_support (left_ne_zero_of_mul hu))

lemma testW_budget_eq (a ξ : ℝ) (hwin) :
    budget (testW a ξ hwin) = ∑ j ∈ Finset.range 7, ∫ u, ‖iteratedDeriv j (prof a ξ) u‖ := rfl

lemma testW_physical (a ξ : ℝ) (hwin) {x : ℝ} (hx : 0 < x) :
    (testW a ξ hwin).physical x = chi (Real.log x + a) * ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ) := by
  simp [WinTest.physical, hx, testW, prof]

lemma window_okW {Z : ℝ} (hZ1 : 1 ≤ Z) (hZ2 : Z < 10000) :
    ∀ u, u + Real.log Z ∈ Ioo (9/10 : ℝ) (41/10) → xlo ≤ Real.exp u ∧ Real.exp u ≤ Xmax := by
  intro u hu
  have hZpos : 0 < Z := by linarith
  have hw : Real.exp (u + Real.log Z) = Z * Real.exp u := by
    rw [Real.exp_add, Real.exp_log hZpos, mul_comm]
  have hlo : 1 ≤ Z * Real.exp u := by
    rw [← hw]; exact Real.one_le_exp (by linarith [hu.1])
  have hhi : Z * Real.exp u ≤ Real.exp (9/2) := by
    rw [← hw]; exact Real.exp_le_exp.2 (lt_trans hu.2 (by norm_num)).le
  have h100 := exp_nine_half_le
  have heu := Real.exp_pos u
  refine ⟨?_, ?_⟩
  · rw [xlo]
    have : Z * Real.exp u < 10000 * Real.exp u := mul_lt_mul_of_pos_right hZ2 heu
    linarith
  · rw [Xmax]
    have : Real.exp u ≤ Z * Real.exp u := le_mul_of_one_le_left heu.le hZ1
    linarith

lemma floor_le_rangeW {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (_hH : 0 < H) (hJ : 0 < J)
    (hZ : Zpar R m H J < 10000) {j : ℕ} (hj1 : J ≤ j) :
    ⌊(5/2 : ℝ) * H⌋₊ ≤ ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (xlo * Real.sqrt R)⌋₊ := by
  apply Nat.floor_le_floor
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR := Real.sqrt_pos.2 hRpos
  have hsmJ : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.2 (by positivity)
  have hC : H * Real.sqrt R < 10000 * Real.sqrt ((m : ℝ) * J) := by
    unfold Zpar at hZ; rwa [div_lt_iff₀ hsmJ] at hZ
  have hs : Real.sqrt ((m : ℝ) * J) ≤ Real.sqrt ((m : ℝ) * j) := Real.sqrt_le_sqrt (by nlinarith)
  have hpi := Real.pi_gt_three
  rw [le_div_iff₀ (by rw [xlo]; positivity), xlo]
  have h1 : (5/2 : ℝ) * H * (1 / 10000 * Real.sqrt R) = (5/2) / 10000 * (H * Real.sqrt R) := by ring
  rw [h1]
  have h2 : (5/2 : ℝ) / 10000 * (H * Real.sqrt R) ≤ (5/2) * Real.sqrt ((m : ℝ) * J) := by
    nlinarith
  have h3 : (5/2 : ℝ) * Real.sqrt ((m : ℝ) * J) ≤ 4 * Real.pi * Real.sqrt ((m : ℝ) * j) :=
    mul_le_mul (by linarith) hs hsmJ.le (by positivity)
  linarith

lemma term_identity_gen {W : ℝ → ℂ} (hW : GoodWeight W) {τ : ℝ} (hFI : Integrable (𝓕 (Fw W τ)))
    (hinv : ∀ v : ℝ, ∫ ξ : ℝ, 𝐞 (ξ * v) • 𝓕 (Fw W τ) ξ = Fw W τ v)
    {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    (φ : ℝ → ℝ → ℂ) (hφ : ∀ ξ x : ℝ, 0 < x →
      φ ξ x = chi (Real.log x + Real.log (Zpar R m H J)) * ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ))
    (s : ℤ) (γ : ℕ → ℂ) {j : ℕ} (hj1 : J ≤ j) (hj2 : (j : ℝ) ≤ 2 * J) (i : ℕ) :
    Integrable (fun ξ : ℝ => 𝓕 (Fw W τ) ξ * ((γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)) *
        gTerm R m s (φ ξ) j i)) ∧
    ((H * Real.sqrt R : ℝ) : ℂ) * ∫ ξ : ℝ, 𝓕 (Fw W τ) ξ *
        ((γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)) *
          gTerm R m s (φ ξ) j i) =
      γ j * tTerm W R m H τ s j i := by
  by_cases hc : (i+1).Coprime R
  swap
  · simp [gTerm, tTerm, hc]
  set a := Real.log (Zpar R m H J) with ha
  set c : ℝ := ((i+1 : ℕ) : ℝ) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hjpos : (0 : ℝ) < j := by linarith
  have hsR := Real.sqrt_pos.2 hRpos
  have hsmj : 0 < Real.sqrt ((m : ℝ) * j) := Real.sqrt_pos.2 (by positivity)
  set x := xarg R m j (i+1) with hx
  have hxdef : x = 4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (c * Real.sqrt R) := rfl
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hajpos : 0 < aj R m H j := by unfold aj; positivity
  have hratio : aj R m H j / x = c / H := by
    rw [hxdef]; unfold aj; field_simp
  have hv : Real.log (aj R m H j) + -Real.log x = Real.log (c / H) := by
    rw [← sub_eq_add_neg, ← Real.log_div hajpos.ne' hxpos.ne', hratio]
  set Sv := S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
  set r : ℂ := (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) with hr
  set K0 : ℂ := γ j * Sv * r * chi (Real.log x + a) with hK0
  have hfun : (fun ξ : ℝ => 𝓕 (Fw W τ) ξ * ((γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)) *
        gTerm R m s (φ ξ) j i)) =
      fun ξ : ℝ => K0 * (𝐞 (ξ * Real.log (c / H)) • 𝓕 (Fw W τ) ξ) := by
    funext ξ
    have hg : gTerm R m s (φ ξ) j i =
        Sv * r * (chi (Real.log x + a) * ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ)) := by
      simp only [gTerm, ite_eq_left hc]
      rw [← hx, hφ ξ x hxpos]
    have hee : ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ) *
        ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ) = ((𝐞 (ξ * Real.log (c / H)) : Circle) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← hv, mul_add, mul_neg]
    rw [hg, Circle.smul_def, smul_eq_mul, ← hee, hK0]
    ring
  have hint : Integrable (fun ξ : ℝ => K0 * (𝐞 (ξ * Real.log (c / H)) • 𝓕 (Fw W τ) ξ)) :=
    (integrable_char_smul hFI _).const_mul K0
  refine ⟨hfun ▸ hint, ?_⟩
  rw [hfun, integral_const_mul, hinv]
  have hcH : 0 < c / H := div_pos hc0 hH
  have hF : Fw W τ (Real.log (c / H)) = ((c / H : ℝ) : ℂ) * W (c / H) * phase (τ * (c / H)) := by
    unfold Fw Pw Ew; rw [Real.exp_log hcH]
  rw [hF]
  simp only [tTerm, ite_eq_left hc]
  rw [← hcdef]
  by_cases hWz : W (c / H) = 0
  · rw [hWz]; ring
  have hsupp := hW.2 (Function.mem_support.2 hWz)
  have hchi : chi (Real.log x + a) = 1 := by
    rw [hxdef, ha]; exact chi_arg_one hR hm hH hJ hj1 hj2 hc0 hsupp.1 hsupp.2
  rw [hK0, hchi, hr]
  have hone : ((H * Real.sqrt R : ℝ) : ℂ) * (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) *
      ((c / H : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : H * Real.sqrt R * (1 / (c * Real.sqrt R)) * (c / H) = 1 := by field_simp
    rw [this, Complex.ofReal_one]
  calc ((H * Real.sqrt R : ℝ) : ℂ) * (γ j * Sv * (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) * 1 *
        (((c / H : ℝ) : ℂ) * W (c / H) * phase (τ * (c / H))))
      = (((H * Real.sqrt R : ℝ) : ℂ) * (((1 : ℝ) / (c * Real.sqrt R) : ℝ) : ℂ) * ((c / H : ℝ) : ℂ)) *
          (γ j * (W (c / H) * phase (τ * (c / H)) * Sv)) := by ring
    _ = γ j * (W (c / H) * phase (τ * (c / H)) * Sv) := by rw [hone, one_mul]

end MellinFromExc

open MellinFromExc BlueMod.Exc.LeafMellin in

theorem crk_mellin' (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ) (B : ℝ),
      Admissible R m H J s → 1 ≤ Zpar R m H J → Zpar R m H J < Z0 → 0 ≤ B →
      (∀ (g : WinTest xlo Xmax) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
          ‖geomSumL R m s J xlo g.physical β‖ ≤ B * budget g) →
      LHS ω R m H J τ s γ ≤ K * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := by
  obtain ⟨KF, hKF, hF⟩ := fourier_core hω
  obtain ⟨Kb, hKb, hb⟩ := prof_budget
  refine ⟨Kb * KF, by positivity, ?_⟩
  intro R m H J τ s γ B hadm hZ1 hZ2 hB hgeo
  obtain ⟨hR, hm, hH, hJ, -⟩ := hadm
  obtain ⟨hFI, hwI, hwB, hinv⟩ := hF τ
  have hH0 : 0 < H := by linarith
  have hJ0 : 0 < J := by linarith
  have hZ2' : Zpar R m H J < 10000 := hZ2
  have hwin := window_okW hZ1 hZ2'
  have hC0 : 0 ≤ H * Real.sqrt R := by positivity
  let g : ℝ → WinTest xlo Xmax := fun ξ => testW (Real.log (Zpar R m H J)) ξ hwin
  let β : ℝ → ℕ → ℂ := fun ξ j => γ j * ((𝐞 (ξ * Real.log (aj R m H j)) : Circle) : ℂ)
  have hβ : ∀ ξ j, ‖β ξ j‖ ≤ 2 * ‖γ j‖ := by
    intro ξ j
    simp only [β, norm_mul, Circle.norm_coe, mul_one]
    linarith [norm_nonneg (γ j)]
  have hgb : ∀ ξ, ‖geomSumL R m s J xlo (g ξ).physical (β ξ)‖ ≤ B * Kb * (1 + |ξ|) ^ 6 := by
    intro ξ
    refine (hgeo (g ξ) (β ξ) (hβ ξ)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [testW_budget_eq]; exact hb _ _) hB
  have hjmem : ∀ j ∈ Jd J, J ≤ (j : ℝ) ∧ (j : ℝ) ≤ 2 * J := by
    intro j hj
    rw [Jd, Finset.mem_Ioc] at hj
    exact ⟨(Nat.lt_of_floor_lt hj.1).le, (Nat.cast_le.2 hj.2).trans (Nat.floor_le (by linarith))⟩
  have hφ : ∀ ξ x : ℝ, 0 < x → (g ξ).physical x =
      chi (Real.log x + Real.log (Zpar R m H J)) * ((𝐞 (-(ξ * Real.log x)) : Circle) : ℂ) :=
    fun ξ x hx => testW_physical _ ξ hwin hx
  have hexp : ∀ ξ, 𝓕 (Fw ω τ) ξ * geomSumL R m s J xlo (g ξ).physical (β ξ) =
      ∑ j ∈ Jd J, ∑ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (xlo * Real.sqrt R)⌋₊,
          𝓕 (Fw ω τ) ξ * (β ξ j * gTerm R m s (g ξ).physical j i) := by
    intro ξ
    rw [geomSumL_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
  have hint : ∀ j ∈ Jd J, ∀ i ∈ Finset.range
        ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (xlo * Real.sqrt R)⌋₊,
      Integrable (fun ξ => 𝓕 (Fw ω τ) ξ * (β ξ j * gTerm R m s (g ξ).physical j i)) :=
    fun j hj i _ => (term_identity_gen hω hFI hinv hR hm hH0 hJ0 (fun ξ => (g ξ).physical) hφ s γ
      (hjmem j hj).1 (hjmem j hj).2 i).1
  have hid : ∑ j ∈ Jd J, γ j * BlueMod.inner ω R m H τ s j =
      ((H * Real.sqrt R : ℝ) : ℂ) * ∫ ξ, 𝓕 (Fw ω τ) ξ * geomSumL R m s J xlo (g ξ).physical (β ξ) := by
    rw [integral_congr_ae (ae_of_all _ hexp),
      integral_finsetSum _ (fun j hj => integrable_finsetSum _ (hint j hj)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum _ (hint j hj), Finset.mul_sum, inner_eq, Finset.mul_sum,
      sum_range_eq_of_vanish (N₀ := ⌊(5/2 : ℝ) * H⌋₊) (Nat.floor_le_ceil _)
        (floor_le_rangeW hR hm hH0 hJ0 hZ2' (hjmem j hj).1)
        (fun i hi => by rw [tTerm_eq_zero hω hH0 s j hi, mul_zero])]
    apply Finset.sum_congr rfl
    intro i _
    exact ((term_identity_gen hω hFI hinv hR hm hH0 hJ0 (fun ξ => (g ξ).physical) hφ s γ
      (hjmem j hj).1 (hjmem j hj).2 i).2).symm
  unfold LHS
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
  have hnorm : ‖∫ ξ, 𝓕 (Fw ω τ) ξ * geomSumL R m s J xlo (g ξ).physical (β ξ)‖ ≤
      ∫ ξ, B * Kb * (‖𝓕 (Fw ω τ) ξ‖ * (1 + |ξ|) ^ 6) := by
    refine norm_integral_le_of_norm_le (hwI.const_mul _) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    calc ‖𝓕 (Fw ω τ) ξ‖ * ‖geomSumL R m s J xlo (g ξ).physical (β ξ)‖
        ≤ ‖𝓕 (Fw ω τ) ξ‖ * (B * Kb * (1 + |ξ|) ^ 6) :=
          mul_le_mul_of_nonneg_left (hgb ξ) (norm_nonneg _)
      _ = B * Kb * (‖𝓕 (Fw ω τ) ξ‖ * (1 + |ξ|) ^ 6) := by ring
  rw [integral_const_mul] at hnorm
  have hBK : 0 ≤ B * Kb := by positivity
  calc H * Real.sqrt R * ‖∫ ξ, 𝓕 (Fw ω τ) ξ * geomSumL R m s J xlo (g ξ).physical (β ξ)‖
      ≤ H * Real.sqrt R * (B * Kb * (KF * (1 + |τ|) ^ 7)) :=
        mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hwB hBK)) hC0
    _ = Kb * KF * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := by ring

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/Mellin.lean (this project)
section
namespace BlueMod.CRK

open BlueMod.Exc

theorem crk_mellin (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ) (B : ℝ),
      Admissible R m H J s → 1 ≤ Zpar R m H J → Zpar R m H J < Z0 → 0 ≤ B →
      (∀ (g : WinTest xlo Xmax) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
          ‖geomSumL R m s J xlo g.physical β‖ ≤ B * budget g) →
      LHS ω R m H J τ s γ ≤ K * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B :=
  crk_mellin' ω hω

end BlueMod.CRK
end

