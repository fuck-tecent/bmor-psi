import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack43
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack44
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack49
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack51
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack52

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 57 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Adapted from Erdos287/KuznetsovRadial/SameSignNeumannPetersson.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open scoped Topology ComplexConjugate
open BlueMod.CRK (WinTest budget)
open Erdos287.BesselTransform (holomorphicTransform)
open BlueMod.SearsW.BesselTransform (holomorphicTransform_upper)


set_option maxHeartbeats 800000 in
def neumannPeterssonWeight {a b : ℝ} (g : WinTest a b) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) / (Real.pi : ℂ) * (-Complex.I) ^ (2 * (k + 1)) *
    holomorphicTransform g.physical (2 * k + 1)

set_option maxHeartbeats 800000 in
lemma norm_neumannPeterssonWeight_le {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    ‖neumannPeterssonWeight g k‖ ≤
      (Real.exp (b ^ 2 / 3) * budget g / Real.pi) * |b| ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) := by
  have hD := BlueMod.CRK.budget_nonneg g
  have hn : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 2 * k + 1)).le
  rw [neumannPeterssonWeight, norm_mul, norm_mul, norm_div, norm_pow,
    Complex.norm_natCast, norm_neg, Complex.norm_I, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (((2 * k + 1 : ℕ) : ℝ) / Real.pi) *
        (Real.exp (b ^ 2 / 3) * budget g * (|b| / 2) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by
      gcongr
      exact holomorphicTransform_upper g _
    _ ≤ ((2 : ℝ) ^ (2 * k + 1) / Real.pi) *
        (Real.exp (b ^ 2 / 3) * budget g * (|b| / 2) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by gcongr
    _ = _ := by
      rw [show |b| ^ (2 * k + 1) = (2 : ℝ) ^ (2 * k + 1) * (|b| / 2) ^ (2 * k + 1) by
        rw [← mul_pow]
        congr 1
        ring]
      ring

set_option maxHeartbeats 800000 in
theorem summable_norm_neumannPeterssonWeight {a b : ℝ} (g : WinTest a b) :
    Summable (fun k : ℕ => ‖neumannPeterssonWeight g k‖) := by
  have hs : Summable (fun n : ℕ => (Real.exp (b ^ 2 / 3) * budget g / Real.pi) * |b| ^ n /
      (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial |b|).mul_left
      (Real.exp (b ^ 2 / 3) * budget g / Real.pi)
  have hh := hs.comp_injective (by
    intro x y h
    change 2 * x + 1 = 2 * y + 1 at h
    omega)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_neumannPeterssonWeight_le g) hh

set_option maxHeartbeats 800000 in
lemma neumannPeterssonWeight_mul_kernel {a b : ℝ} (g : WinTest a b) {N : ℕ}
    (n m k : ℕ) (q : Modulus N) :
    neumannPeterssonWeight g k *
      (kloostermanSum q.val n m * normalizedBesselKernel (2 * (k + 1)) n m q.val) =
      neumannArithmeticTerm g n m k q := by
  have hphase : (-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1)) = 1 := by
    rw [← pow_add, show 2 * (k + 1) + 2 * (k + 1) = 4 * (k + 1) by omega, pow_mul]
    norm_num
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.property.1.ne'
  unfold neumannPeterssonWeight normalizedBesselKernel neumannArithmeticTerm neumannTerm
  rw [hn]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  calc
    _ = (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        (kloostermanSum q.val n m / (q.val : ℂ)) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)
          (4 * (Real.pi : ℂ) * (Real.sqrt ((n : ℝ) * m) : ℂ) / (q.val : ℂ)) *
        ((-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hphase]; ring

set_option maxHeartbeats 800000 in
def neumannHolomorphicSpectrum {a b : ℝ} (g : WinTest a b) (N n m : ℕ) [NeZero N] : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k *
    ∑' i : (nAtiveSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) m))

set_option maxHeartbeats 800000 in
def neumannDiagonal {a b : ℝ} (g : WinTest a b) : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k

set_option maxHeartbeats 800000 in
theorem neumannHolomorphicSpectrum_eq {a b : ℝ} (g : WinTest a b) {N n m : ℕ} [NeZero N]
    (hn : 0 < n) (hm : 0 < m) :
    neumannHolomorphicSpectrum g N n m =
      (if n = m then neumannDiagonal g else 0) +
        ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
          neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  classical
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  have hdiag : Summable (fun k : ℕ => neumannPeterssonWeight g k *
      (if n = m then (1 : ℂ) else 0)) :=
    (summable_norm_neumannPeterssonWeight g).of_norm.mul_right _
  unfold neumannHolomorphicSpectrum
  have he (k : ℕ) := holomorphic_petersson_trace (N := N)
    (by omega : 1 ≤ k + 1) hn hm
  trans ∑' k : ℕ, (neumannPeterssonWeight g k * (if n = m then (1 : ℂ) else 0) +
    ∑' q : Modulus N, neumannArithmeticTerm g n m k q)
  · apply tsum_congr
    intro k
    rw [he k, mul_add]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr (fun q => neumannPeterssonWeight_mul_kernel g n m k q)
  rw [hdiag.tsum_add hs.prod, neumannArithmeticTerm_tsum_comm g n m hm]
  congr 1
  by_cases hnm : n = m <;> simp [hnm, neumannDiagonal]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/SpectralProbe/HolomorphicWeightBudget.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.SpectralProbe

noncomputable section

open BlueMod.CRK (WinTest budget)
open BlueMod.SearsW.KuznetsovRadial (neumannPeterssonWeight norm_neumannPeterssonWeight_le
  summable_norm_neumannPeterssonWeight)


set_option maxHeartbeats 800000 in
lemma neumannPeterssonWeight_geometric {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    ‖neumannPeterssonWeight g k‖ ≤
      (Real.exp (b ^ 2 / 3 + 2 * |b|) * budget g / Real.pi) * (1 / 2 : ℝ) ^ k := by
  have hD := BlueMod.CRK.budget_nonneg g
  have hf := Real.pow_div_factorial_le_exp (2 * |b|) (by positivity) (2 * k + 1)
  have hp : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have h2 : (2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ) ^ (2 * k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hsplit : |b| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
      (2 * |b|) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
    rw [mul_pow]
    calc
      |b| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
          |b| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
            ((2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ) ^ (2 * k + 1)) := by rw [h2, mul_one]
      _ = _ := by ring
  apply (norm_neumannPeterssonWeight_le g k).trans
  calc
    _ = (Real.exp (b ^ 2 / 3) * budget g / Real.pi) *
        ((2 * |b|) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1)) := by
      rw [← hsplit]
      ring
    _ ≤ (Real.exp (b ^ 2 / 3) * budget g / Real.pi) * (Real.exp (2 * |b|) * (1 / 2 : ℝ) ^ k) := by
      gcongr
    _ = _ := by
      rw [Real.exp_add]
      ring

set_option maxHeartbeats 800000 in
lemma tsum_norm_neumannPeterssonWeight_le {a b : ℝ} (g : WinTest a b) :
    (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) ≤ Real.exp (b ^ 2 / 3 + 2 * |b|) * budget g := by
  have hs : Summable (fun k : ℕ =>
      (Real.exp (b ^ 2 / 3 + 2 * |b|) * budget g / Real.pi) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  apply ((summable_norm_neumannPeterssonWeight g).tsum_le_tsum
    (neumannPeterssonWeight_geometric g) hs).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
    show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]
  have hEB : 0 ≤ Real.exp (b ^ 2 / 3 + 2 * |b|) * budget g :=
    mul_nonneg (Real.exp_pos _).le (BlueMod.CRK.budget_nonneg g)
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hEB

end

end BlueMod.SearsW.SpectralProbe
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/BridgeHolo.lean (this project)
section
namespace BlueMod.CRK

open BlueMod.SearsW.KuznetsovRadial (neumannPeterssonWeight summable_norm_neumannPeterssonWeight)
open BlueMod.SearsW.SpectralProbe (tsum_norm_neumannPeterssonWeight_le)


set_option maxHeartbeats 800000 in
noncomputable def crkHoloTerm (R m : ℕ) (s : ℤ) {a b : ℝ} (g : WinTest a b) (j : ℕ) : ℂ :=
  if h : 0 < R ∧ s = 1 then
    if R = 1 then
      haveI : NeZero R := ⟨h.1.ne'⟩
      neumannSpecW (neumannPeterssonWeight g) R m j
    else
      haveI : NeZero (R * 1) := ⟨by have := h.1; omega⟩
      mixedNeumannSpecW (neumannPeterssonWeight g) (Exc.frickeData R) h.1 m j
  else 0

set_option maxHeartbeats 800000 in
noncomputable def crkHolo (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (a b : ℝ) (g : WinTest a b) : ℂ :=
  ∑ j ∈ Jd J, β j * crkHoloTerm R m s g j

set_option maxHeartbeats 800000 in
theorem crkHolo_bound : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (g : WinTest a b) (B : ℝ),
      TracePtW R m s J → 0 ≤ B → (∀ w : ℕ, 1 ≤ w → Exc.specPet R m w ≤ B) →
        ‖crkHolo R m s J β a b g‖ ≤ K * budget g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) *
          Anorm J β := by
  intro a b _ _
  obtain ⟨K1, hK1, h1⟩ := holo_ord_gen
  obtain ⟨K2, hK2, h2⟩ := holo_mixed_gen
  set E : ℝ := Real.exp (b ^ 2 / 3 + 2 * |b|) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨(K1 + K2) * E, by positivity, ?_⟩
  intro R m s J β g B hpt hB hpet
  obtain ⟨hR, hm, hJ, -⟩ := hpt
  have hb := budget_nonneg g
  have hA : 0 ≤ Anorm J β := Real.sqrt_nonneg _
  have hrest : 0 ≤ Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β := by positivity
  have hW := tsum_norm_neumannPeterssonWeight_le g
  have hS := summable_norm_neumannPeterssonWeight g
  by_cases hs : s = 1
  · subst hs
    rcases Nat.lt_or_ge 1 R with hR1 | hR1
    · have hk := h2 (neumannPeterssonWeight g) (E * budget g) R m hR1 J β B hm hJ hB hpet hS hW
      have heq : crkHolo R m 1 J β a b g = ∑ j ∈ Jd J, β j * (haveI : NeZero (R * 1) := ⟨by omega⟩
          mixedNeumannSpecW (neumannPeterssonWeight g) (Exc.frickeData R) (by omega : 0 < R) m j) := by
        unfold crkHolo crkHoloTerm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos ⟨hR, rfl⟩, if_neg (by omega)]
      rw [heq]
      have hr : 0 ≤ Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β := hrest
      calc _ ≤ _ := hk
        _ = K2 * E * budget g * (Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β) := by ring
        _ ≤ (K1 + K2) * E * budget g * (Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β) := by
          gcongr; linarith
        _ = _ := by ring
    · obtain rfl : R = 1 := by omega
      have hk := h1 (neumannPeterssonWeight g) (E * budget g) m J β B hm hJ hB hpet hS hW
      have heq : crkHolo 1 m 1 J β a b g = ∑ j ∈ Jd J, β j * neumannSpecW (neumannPeterssonWeight g) 1 m j := by
        unfold crkHolo crkHoloTerm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos ⟨hR, rfl⟩, if_pos rfl]
      rw [heq, Nat.cast_one]
      have hr : 0 ≤ Real.sqrt (1 + B) * Real.sqrt (1 + J / 1) * Anorm J β := by positivity
      calc _ ≤ _ := hk
        _ = K1 * E * budget g * (Real.sqrt (1 + B) * Real.sqrt (1 + J / 1) * Anorm J β) := by ring
        _ ≤ (K1 + K2) * E * budget g * (Real.sqrt (1 + B) * Real.sqrt (1 + J / 1) * Anorm J β) := by
          gcongr; linarith
        _ = _ := by ring
  · have h0 : crkHolo R m s J β a b g = 0 := by
      unfold crkHolo crkHoloTerm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dif_neg (fun h => hs h.2), mul_zero]
    rw [h0, norm_zero]
    have : 0 ≤ (K1 + K2) * E * budget g * (Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β) := by
      positivity
    linarith

end BlueMod.CRK
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignPhysicalFourier.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
lemma physicalSourceLaplace_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (s : ℝ) :
    physicalSourceLaplace g (-(((2 * Real.pi * s : ℝ) : ℂ)) * Complex.I) =
      (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold physicalSourceLaplace compactLaplaceMoment
  simp only [iteratedDeriv_zero, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change Complex.exp _ * physicalSourceDensity g x = Complex.exp _ * physicalSourceDensity g x
    congr 1
    congr 1
    push_cast
    ring)

set_option maxHeartbeats 800000 in
def negativePhysicalSourceSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv (physicalSourceSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma negativePhysicalSourceSchwartz_apply {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (x : ℝ) :
    negativePhysicalSourceSchwartz g hY x = physicalSourceDensity g (-x) := rfl

set_option maxHeartbeats 800000 in
lemma realAxis_radialSource_even_decomposition {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    realAxisSchwartz (radialHankelSchwartz g hY) =
      physicalSourceSchwartz g hY + negativePhysicalSourceSchwartz g hY := by
  apply SchwartzMap.ext
  intro x
  change radialHankelSchwartz g hY (x : ℂ) = physicalSourceDensity g x + physicalSourceDensity g (-x)
  rw [radialHankelSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hn : ¬0 < -x := not_lt_of_ge (neg_nonpos.mpr hx)
    simp only [physicalSourceDensity, WinTest.physical, ite_eq_right hn, zero_div, add_zero]
  · rw [abs_of_neg hx]
    have hn : ¬0 < x := not_lt_of_ge hx.le
    simp only [physicalSourceDensity, WinTest.physical, ite_eq_right hn, zero_div, zero_add]

set_option maxHeartbeats 800000 in
lemma negativePhysicalSourceSchwartz_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (s : ℝ) :
    (𝓕 (negativePhysicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s =
      (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) (-s) := by
  have hh := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := ℝ))
    (physicalSourceSchwartz g hY : ℝ → ℂ) s
  exact hh

set_option maxHeartbeats 800000 in
lemma physicalDampedCosine_zero_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (s : ℝ) :
    physicalDampedCosine g 0 (2 * Real.pi * s) =
      ((𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s +
        (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) (-s)) / 2 := by
  rw [physicalDampedCosine]
  simp only [Complex.ofReal_zero, zero_add, zero_sub]
  rw [show -Complex.I * (((2 * Real.pi * s : ℝ) : ℂ)) =
    -(((2 * Real.pi * s : ℝ) : ℂ)) * Complex.I by ring, physicalSourceLaplace_fourier g hY]
  rw [show -(-Complex.I) * (((2 * Real.pi * s : ℝ) : ℂ)) =
    -(((2 * Real.pi * (-s) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    physicalSourceLaplace_fourier g hY]

set_option maxHeartbeats 800000 in
theorem realAxis_radialSource_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (s : ℝ) :
    (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY)) : SchwartzMap ℝ ℂ) s =
      2 * physicalCosineSource g (2 * Real.pi * s) := by
  rw [realAxis_radialSource_even_decomposition, FourierTransform.fourier_add]
  simp only [SchwartzMap.add_apply]
  rw [negativePhysicalSourceSchwartz_fourier]
  have hh := physicalDampedCosine_zero_fourier g hY s
  rw [physicalDampedCosine_zero] at hh
  linear_combination -2 * hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCosineSchwartz.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ContDiff


set_option maxHeartbeats 800000 in
def physicalCosineSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  (1 / 2 : ℂ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cosinePhysicalScale
    (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY))))

set_option maxHeartbeats 800000 in
theorem physicalCosineSchwartz_apply {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (q : ℝ) :
    physicalCosineSchwartz g hY q = physicalCosineSource g q := by
  change (1 / 2 : ℂ) * (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY)) : SchwartzMap ℝ ℂ)
    (cosinePhysicalScale q) = _
  rw [cosinePhysicalScale_apply, realAxis_radialSource_fourier,
    show 2 * Real.pi * (q / (2 * Real.pi)) = q by field_simp]
  ring

set_option maxHeartbeats 800000 in
theorem physicalCosineSource_contDiff {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    ContDiff ℝ ∞ (physicalCosineSource g) := by
  have he : (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g :=
    funext (physicalCosineSchwartz_apply g hY)
  rw [← he]
  exact (physicalCosineSchwartz g hY).smooth ⊤

set_option maxHeartbeats 800000 in
theorem integrable_physicalCosineSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Integrable (physicalCosineSource g) := by
  have he : (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g :=
    funext (physicalCosineSchwartz_apply g hY)
  rw [← he]
  exact (physicalCosineSchwartz g hY).integrable

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrderSource.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.BesselTransform (sameSignTransform)
open Erdos287.KuznetsovRadial (schwartzCoshVector integrable_exp_mul_schwartzCoshVector
  integral_eq_positive_pair)


set_option maxHeartbeats 800000 in
def complexOrderSource {a b : ℝ} (g : WinTest a b) (ν : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)

set_option maxHeartbeats 800000 in
lemma integrable_complexOrderSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) := by
  have hh := integrable_exp_mul_schwartzCoshVector (physicalCosineSchwartz g ha) hν
  change Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) *
    physicalCosineSchwartz g ha (Real.cosh u)) at hh
  simpa only [physicalCosineSchwartz_apply] using hh

set_option maxHeartbeats 800000 in
lemma complexOrderSource_eq_cosh {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    complexOrderSource g ν = 2 * ∫ u : ℝ in Ici 0,
      Complex.cosh (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) := by
  have hh := integral_eq_positive_pair (integrable_complexOrderSource g ha hν)
  have he (u : ℝ) : Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) +
      Complex.exp (ν * ((-u : ℝ) : ℂ)) * physicalCosineSource g (Real.cosh (-u)) =
        (2 : ℂ) * (Complex.cosh (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) := by
    rw [Real.cosh_neg, Complex.ofReal_neg, mul_neg, ← add_mul, ← Complex.two_cosh]
    ring
  simp_rw [he] at hh
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem sameSignTransform_eq_neg_complexOrderSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform g.physical t = -complexOrderSource g (2 * Complex.I * t) := by
  have hbound : |(2 * Complex.I * t).re| ≤ 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [sameSignTransform_eq_orderCosine g ha ht hν hs, complexOrderSource_eq_cosh g ha hbound]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignAbelRow.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
def hankelAbelRow {Y Y' : ℝ} (g : WinTest Y Y') (q t : ℝ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 800000 in
lemma radialSource_fourier_scaled_row {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (q t : ℝ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ)
      (((q / (2 * Real.pi) : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((2 * Real.pi : ℝ) : ℂ) * hankelAbelRow g q (2 * Real.pi * t) := by
  rw [radialHankelSchwartz_fourier, positive_scale_complex_norm (by positivity : 0 < 2 * Real.pi)]
  rfl

set_option maxHeartbeats 800000 in
theorem integrable_hankelAbelRow {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (q : ℝ) :
    Integrable (hankelAbelRow g q) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hline := (integrable_schwartz_horizontal_slice (𝓕 (radialHankelSchwartz g hY)) (q / c)).const_mul
    ((c : ℂ)⁻¹)
  have hs : Integrable (fun t : ℝ => hankelAbelRow g q (c * t)) := by
    apply hline.congr
    apply Eventually.of_forall
    intro t
    dsimp only [c]
    rw [radialSource_fourier_scaled_row]
    field_simp
  have hh := hs.comp_mul_left' (inv_ne_zero hc)
  apply hh.congr
  exact Eventually.of_forall (fun t => by
    dsimp only [Function.comp_apply]
    rw [mul_inv_cancel_left₀ hc])

set_option maxHeartbeats 800000 in
theorem physicalCosineSource_eq_hankelAbelRow {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (q : ℝ) :
    2 * physicalCosineSource g q = ∫ t : ℝ, hankelAbelRow g q t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have haxis : 𝓕 (realAxisSchwartz (radialHankelSchwartz g hY) : ℝ → ℂ) (q / c) =
      2 * physicalCosineSource g q := by
    have hh := realAxis_radialSource_fourier g hY (q / c)
    rw [SchwartzMap.fourier_coe] at hh
    rw [show 2 * Real.pi * (q / c) = q by dsimp [c]; field_simp] at hh
    exact hh
  calc
    _ = schwartzComplexMarginal (𝓕 (radialHankelSchwartz g hY)) (q / c) := by
      rw [schwartzComplexMarginal_fourier_slice, haxis]
    _ = ∫ t : ℝ, (c : ℂ) * hankelAbelRow g q (c * t) := by
      unfold schwartzComplexMarginal
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => radialSource_fourier_scaled_row g hY q t)
    _ = _ := by
      rw [integral_const_mul]
      have hh : (∫ t : ℝ, hankelAbelRow g q t) = c • ∫ t : ℝ, hankelAbelRow g q (c * t) := by
        rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
          mul_inv_cancel₀ hc.ne', one_smul]
      rw [Complex.real_smul] at hh
      exact hh.symm

set_option maxHeartbeats 800000 in
lemma hankelAbelRow_neg {Y Y' : ℝ} (g : WinTest Y Y') (q t : ℝ) :
    hankelAbelRow g q (-t) = hankelAbelRow g q t := by simp only [hankelAbelRow, neg_sq]

set_option maxHeartbeats 800000 in
theorem physicalCosineSource_eq_positive_hankelAbelRow {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (q : ℝ) :
    physicalCosineSource g q = ∫ t : ℝ in Ioi 0, hankelAbelRow g q t := by
  have hi := integrable_hankelAbelRow g hY q
  have hn : (∫ t : ℝ in Ioi 0, hankelAbelRow g q (-t)) = ∫ t : ℝ in Iic 0, hankelAbelRow g q t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (hankelAbelRow g q)
  simp only [hankelAbelRow_neg] at hn
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← hn, ← physicalCosineSource_eq_hankelAbelRow g hY q] at hh
  linear_combination -hh / 2

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/DoubleHeight/SourceHankelHalfPlane.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.DoubleHeight

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (complexPositiveScaleEquiv)
open Erdos287.DoubleHeight (radialSchwartz_halfPlanePolar integral_sinh_chart sourceMehlerWeight
  continuous_sourceMehlerWeight norm_sourceMehlerWeight_le_two)
open BlueMod.SearsW.KuznetsovRadial (shiftedHankelFrequency shiftedHankelFrequency_apply hankelSourceTransform
  physicalCosineSource physicalCosineSource_eq_positive_hankelAbelRow hankelAbelRow)


set_option maxHeartbeats 800000 in
def unitHankelShiftSchwartz {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  (2 * Real.pi : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv (1 / (2 * Real.pi)) (by positivity)) (shiftedHankelFrequency g ha)

set_option maxHeartbeats 800000 in
lemma unitHankelShiftSchwartz_apply {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (z : ℂ) :
    unitHankelShiftSchwartz g ha z = hankelSourceTransform g (Real.sqrt (1 + ‖z‖ ^ 2)) := by
  change (2 * Real.pi : ℂ)⁻¹ *
    shiftedHankelFrequency g ha ((1 / (2 * Real.pi) : ℝ) • z) = _
  rw [shiftedHankelFrequency_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hs : 2 * Real.pi * ((1 / (2 * Real.pi)) * ‖z‖) = ‖z‖ := by
    field_simp
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

set_option maxHeartbeats 800000 in
lemma unitHankelShiftSchwartz_real {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (r : ℝ) :
    unitHankelShiftSchwartz g ha r = hankelSourceTransform g (Real.sqrt (1 + r ^ 2)) := by
  rw [unitHankelShiftSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 800000 in
lemma unitHankelShiftSchwartz_norm {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (z : ℂ) :
    unitHankelShiftSchwartz g ha z = unitHankelShiftSchwartz g ha (‖z‖ : ℝ) := by
  rw [unitHankelShiftSchwartz_apply, unitHankelShiftSchwartz_real]

set_option maxHeartbeats 800000 in
theorem sourceHankel_halfPlanePolar {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    (F : ℝ → ℂ) (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ q in Ioi (0 : ℝ), ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
      ∫ θ in (0 : ℝ)..Real.pi, F (q * Real.cos θ)) =
      ∫ x : ℝ, F x * ∫ y in Ioi (0 : ℝ),
        hankelSourceTransform g (Real.sqrt (1 + x ^ 2 + y ^ 2)) := by
  have hp := radialSchwartz_halfPlanePolar (unitHankelShiftSchwartz g ha)
    (unitHankelShiftSchwartz_norm g ha) F hF hbound
  have hn (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simp only [unitHankelShiftSchwartz_real, unitHankelShiftSchwartz_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, hn, ← add_assoc] at hp
  rw [hp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by dsimp only; rw [integral_mul_const]; ring)

set_option maxHeartbeats 800000 in
theorem sourceHankel_mehlerPolar {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {ν : ℂ} (hν : |ν.re| < 1) :
    (∫ q in Ioi (0 : ℝ), ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
      ∫ θ in (0 : ℝ)..Real.pi, sourceMehlerWeight ν (q * Real.cos θ)) =
      ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) := by
  rw [sourceHankel_halfPlanePolar g ha (sourceMehlerWeight ν)
    (continuous_sourceMehlerWeight ν) (norm_sourceMehlerWeight_le_two hν)]
  have hrow (x : ℝ) : (∫ y in Ioi (0 : ℝ),
      hankelSourceTransform g (Real.sqrt (1 + x ^ 2 + y ^ 2))) =
        physicalCosineSource g (Real.cosh (Real.arsinh x)) := by
    rw [Real.cosh_arsinh, physicalCosineSource_eq_positive_hankelAbelRow g ha]
    simp only [hankelAbelRow, Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)]
  simp_rw [hrow]
  rw [integral_sinh_chart]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [sourceMehlerWeight]
  rw [Real.arsinh_sinh, Complex.real_smul]
  have hc : (Real.cosh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  field_simp

end

end BlueMod.SearsW.DoubleHeight
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraSource.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ContDiff
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (hankelShiftRadius integral_hankelShiftRadius integrable_realAxisSchwartz_mul
  radialSchwartz_inverse_real nAtiveJNat radialInverseSource radialShiftedSource radialShiftedSource_eq_sonine)
open Erdos287.DoubleHeight (sameSignVolterraTransform)


set_option maxHeartbeats 800000 in
def shiftedHankelSource {a b : ℝ} (g : WinTest a b) (q : ℝ) : ℂ :=
  hankelSourceTransform g (hankelShiftRadius q)

set_option maxHeartbeats 800000 in
lemma continuous_shiftedHankelSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Continuous (shiftedHankelSource g) :=
  (continuous_hankelSourceTransform g ha).comp (by unfold hankelShiftRadius; fun_prop)

set_option maxHeartbeats 800000 in
lemma integrable_shiftedHankelSource_weight {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ => (q : ℂ) * shiftedHankelSource g q) (Ioi 0) := by
  have hi := (integrable_realAxisSchwartz_mul (shiftedHankelFrequency g ha)).integrableOn
    (s := Ioi (0 : ℝ))
  have he : (fun r : ℝ => (r : ℂ) * shiftedHankelFrequency g ha r) =
      fun r : ℝ => (((2 * Real.pi * r : ℝ) : ℂ) * shiftedHankelSource g (2 * Real.pi * r)) := by
    funext r
    rw [shiftedHankelFrequency_real]
    simp only [shiftedHankelSource, hankelShiftRadius]
    push_cast
    ring
  rw [he] at hi
  have hh := (integrableOn_Ioi_comp_mul_left_iff
    (fun q : ℝ => (q : ℂ) * shiftedHankelSource g q) 0
      (by positivity : 0 < 2 * Real.pi)).mp hi
  simpa only [mul_zero] using hh

set_option maxHeartbeats 800000 in
def sameSignVolterraSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (x : ℝ) : ℂ :=
  (x : ℂ) * (𝓕⁻ (shiftedHankelFrequency g ha) : SchwartzMap ℂ ℂ) x

set_option maxHeartbeats 800000 in
lemma sameSignVolterraSource_contDiff {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    ContDiff ℝ ∞ (sameSignVolterraSource g ha) := by
  exact Complex.ofRealCLM.contDiff.mul
    (((𝓕⁻ (shiftedHankelFrequency g ha) : SchwartzMap ℂ ℂ).smooth ⊤).comp Complex.ofRealCLM.contDiff)

set_option maxHeartbeats 800000 in
lemma sameSignVolterraSource_eq_radialInverseSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (x : ℝ) :
    sameSignVolterraSource g ha x = radialInverseSource (shiftedHankelSource g) x := by
  have hh := radialSchwartz_inverse_real (shiftedHankelFrequency g ha)
    (shiftedHankelFrequency_norm g ha) x
  unfold sameSignVolterraSource
  rw [hh]
  simp_rw [shiftedHankelFrequency_real]
  let K : ℝ → ℂ := fun q => nAtiveJNat 0 (((x * q : ℝ) : ℂ)) * ((q : ℂ) * shiftedHankelSource g q)
  have he : (∫ r : ℝ in Ioi 0, nAtiveJNat 0 (((2 * Real.pi * x * r : ℝ) : ℂ)) *
      ((r : ℂ) * ((2 * Real.pi : ℂ) * hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * r) ^ 2))))) =
        ∫ r : ℝ in Ioi 0, K (2 * Real.pi * r) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only [K, shiftedHankelSource, hankelShiftRadius]
    rw [show x * (2 * Real.pi * r) = 2 * Real.pi * x * r by ring]
    push_cast
    ring
  rw [he]
  have hs := integral_comp_mul_left_Ioi' K 0 (by positivity : 0 < 2 * Real.pi)
  rw [mul_zero] at hs
  have hk : radialInverseSource (shiftedHankelSource g) x = (x : ℂ) * ∫ q : ℝ in Ioi 0, K q := by
    have h1 : radialInverseSource (shiftedHankelSource g) x = (x : ℂ) * ∫ q : ℝ in Ioi 0,
        nAtiveJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * shiftedHankelSource g q) := rfl
    rw [h1]
    refine congrArg (HMul.hMul _) ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q _
    exact congrArg (fun t : ℝ => nAtiveJNat 0 ((t : ℝ) : ℂ) * ((q : ℂ) * shiftedHankelSource g q))
      (mul_comm q x)
  rw [hk, ← hs]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

set_option maxHeartbeats 800000 in
lemma radialShiftedSource_shiftedHankelSource {a b : ℝ} (g : WinTest a b) (x : ℝ) :
    radialShiftedSource (shiftedHankelSource g) x = hankelContinuousComplement g x := by
  have hh := integral_hankelShiftRadius (fun t : ℝ =>
    nAtiveJNat 0 (((x * t : ℝ) : ℂ)) * hankelSourceTransform g t)
  unfold radialShiftedSource hankelContinuousComplement
  refine congrArg (HMul.hMul _) ?_
  calc
    _ = ∫ q : ℝ in Ioi 0, q •
        (nAtiveJNat 0 (((x * hankelShiftRadius q : ℝ) : ℂ)) * hankelSourceTransform g (hankelShiftRadius q)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      simp only [shiftedHankelSource, hankelShiftRadius, Complex.real_smul]
      rw [add_comm (q ^ 2) 1, mul_comm x]
      ring
    _ = ∫ t : ℝ in Ioi 1, t •
        (nAtiveJNat 0 (((x * t : ℝ) : ℂ)) * hankelSourceTransform g t) := hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [Complex.real_smul]
      ring

set_option maxHeartbeats 800000 in
theorem sameSignVolterraTransform_source {a b : ℝ} (g : WinTest a b) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    sameSignVolterraTransform (sameSignVolterraSource g ha) x = g.physical x - neumannProjection g x := by
  have hh := radialShiftedSource_eq_sonine (continuous_shiftedHankelSource g ha)
    (integrable_shiftedHankelSource_weight g ha) hx.le
  simp_rw [← sameSignVolterraSource_eq_radialInverseSource g ha] at hh
  rw [radialShiftedSource_shiftedHankelSource,
    hankelContinuousComplement_eq_physical_sub_neumannProjection g ha hx] at hh
  simpa only [sameSignVolterraTransform, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat] using hh.symm

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraSourceBounds.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (realAxisSchwartz)


set_option maxHeartbeats 800000 in
def sameSignVolterraQuotientSchwartz {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  realAxisSchwartz (𝓕⁻ (shiftedHankelFrequency g ha))

set_option maxHeartbeats 800000 in
def sameSignVolterraSourceSchwartz {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (sameSignVolterraQuotientSchwartz g ha)

set_option maxHeartbeats 800000 in
lemma sameSignVolterraSourceSchwartz_apply {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (x : ℝ) :
    sameSignVolterraSourceSchwartz g ha x = sameSignVolterraSource g ha x := by
  have hh : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.hasTemperateGrowth
  rw [sameSignVolterraSourceSchwartz,
    SchwartzMap.smulLeftCLM_apply hh]
  rfl

set_option maxHeartbeats 800000 in
lemma sameSignVolterraSource_eq_mul_quotient {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (x : ℝ) :
    sameSignVolterraSource g ha x = (x : ℂ) * sameSignVolterraQuotientSchwartz g ha x := rfl

set_option maxHeartbeats 800000 in
theorem norm_sameSignVolterraSource_le_linear {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (x : ℝ) :
    ‖sameSignVolterraSource g ha x‖ ≤
      |x| * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha) := by
  rw [sameSignVolterraSource_eq_mul_quotient, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g ha) x) (abs_nonneg x)

set_option maxHeartbeats 800000 in
theorem norm_pow_mul_sameSignVolterraSource_le {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    (k : ℕ) (x : ℝ) :
    |x| ^ k * ‖sameSignVolterraSource g ha x‖ ≤
      SchwartzMap.seminorm ℂ k 0 (sameSignVolterraSourceSchwartz g ha) := by
  simpa only [Real.norm_eq_abs, sameSignVolterraSourceSchwartz_apply] using
    SchwartzMap.norm_pow_mul_le_seminorm ℂ (sameSignVolterraSourceSchwartz g ha) k x

set_option maxHeartbeats 800000 in
theorem integrable_sameSignVolterraSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Integrable (sameSignVolterraSource g ha) := by
  have hi : Integrable (sameSignVolterraSourceSchwartz g ha) (volume : Measure ℝ) :=
    (sameSignVolterraSourceSchwartz g ha).integrable
  change Integrable (fun x : ℝ => sameSignVolterraSourceSchwartz g ha x) at hi
  simpa only [sameSignVolterraSourceSchwartz_apply] using hi

set_option maxHeartbeats 800000 in
theorem integrable_sameSignVolterraSource_div {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => sameSignVolterraSource g ha x / (x : ℂ)) (Ioi 0) := by
  apply (sameSignVolterraQuotientSchwartz g ha).integrable.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraLaplace.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (integral_radialInverseSource_laplace)


set_option maxHeartbeats 800000 in
def sameSignVolterraLaplace {lo hi : ℝ} (g : WinTest lo hi) (hlo : 0 < lo) (a : ℝ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (Real.exp (-a * p) : ℂ) * (sameSignVolterraSource g hlo p / (p : ℂ))

set_option maxHeartbeats 800000 in
theorem sameSignVolterraLaplace_eq_hankelKernel {lo hi : ℝ} (g : WinTest lo hi) (hlo : 0 < lo)
    {a : ℝ} (ha : 0 < a) :
    sameSignVolterraLaplace g hlo a = ∫ q : ℝ in Ioi 0,
      ((1 / Real.sqrt (a ^ 2 + q ^ 2) : ℝ) : ℂ) * ((q : ℂ) * shiftedHankelSource g q) := by
  simp only [sameSignVolterraLaplace, sameSignVolterraSource_eq_radialInverseSource]
  exact integral_radialInverseSource_laplace (continuous_shiftedHankelSource g hlo)
    (integrable_shiftedHankelSource_weight g hlo) ha

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraWeighted.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)


set_option maxHeartbeats 800000 in
theorem integrable_sameSignVolterraQuotient_rpow {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g ha x‖ * x ^ (-β)) (Ioi 0) := by
  let F := sameSignVolterraQuotientSchwartz g ha
  have hm : AEStronglyMeasurable (fun x : ℝ => ‖F x‖ * x ^ (-β)) :=
    (F.continuous.norm.measurable.mul (measurable_id.pow_const (-β))).aestronglyMeasurable
  have hi0 : IntegrableOn (fun x : ℝ => ‖F x‖ * x ^ (-β)) (Ioo 0 1) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-β)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)
    apply (hp.const_mul (SchwartzMap.seminorm ℂ 0 0 F)).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.1.le _))]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ F x) (Real.rpow_nonneg hx.1.le _)
  have hi1 : IntegrableOn (fun x : ℝ => ‖F x‖ * x ^ (-β)) (Ici 1) := by
    have hF : Integrable (fun x : ℝ => ‖F x‖) (volume : Measure ℝ) := F.integrable.norm
    apply hF.integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    change 1 ≤ x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  have hs : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact lt_of_lt_of_le zero_lt_one (show 1 ≤ x from hx)
    · intro hx
      rcases lt_or_ge x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hs]
  exact hi0.union hi1

set_option maxHeartbeats 800000 in
theorem integrable_sameSignVolterraSource_div_rpow {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraSource g ha x / (x : ℂ)‖ * x ^ (-β)) (Ioi 0) := by
  apply (integrable_sameSignVolterraQuotient_rpow g ha hβ0 hβ).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignPhysicalCutoff.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (physicalLogCutoff norm_physicalLogCutoff_le_one physicalLogCutoff_support
  physicalLogCutoff_contDiff physicalLogCutoff_tendsto watsonCutoff_contDiff)


set_option maxHeartbeats 800000 in
def cutoffVolterraSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (R x : ℝ) : ℂ :=
  physicalLogCutoff R x * sameSignVolterraSource g ha x

set_option maxHeartbeats 800000 in
theorem cutoffVolterraSource_contDiff {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (cutoffVolterraSource g ha R) :=
  (physicalLogCutoff_contDiff hR).mul (sameSignVolterraSource_contDiff g ha)

set_option maxHeartbeats 800000 in
lemma cutoffVolterraSource_support {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {R x : ℝ} (hR : 0 < R) (hx : cutoffVolterraSource g ha R x ≠ 0) :
    Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
  physicalLogCutoff_support hR (mul_ne_zero_iff.mp hx).1

set_option maxHeartbeats 800000 in
lemma norm_cutoffVolterraSource_le {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (R x : ℝ) :
    ‖cutoffVolterraSource g ha R x‖ ≤ ‖sameSignVolterraSource g ha x‖ := by
  rw [cutoffVolterraSource, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R x)

set_option maxHeartbeats 800000 in
theorem cutoffVolterraSource_tendsto {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => cutoffVolterraSource g ha R x) atTop (𝓝 (sameSignVolterraSource g ha x)) := by
  simpa only [one_mul, cutoffVolterraSource] using
    (physicalLogCutoff_tendsto hx).mul_const (sameSignVolterraSource g ha x)

set_option maxHeartbeats 800000 in
theorem integral_cutoffVolterraSource_div_rpow_tendsto {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in Ioi 0,
      ‖cutoffVolterraSource g ha R x / (x : ℂ)‖ * x ^ (-β)) atTop
        (𝓝 (∫ x : ℝ in Ioi 0, ‖sameSignVolterraSource g ha x / (x : ℂ)‖ * x ^ (-β))) := by
  have hi := integrable_sameSignVolterraSource_div_rpow g ha hβ0 hβ
  have hm (R : ℝ) : AEStronglyMeasurable
      (fun x : ℝ => ‖cutoffVolterraSource g ha R x / (x : ℂ)‖ * x ^ (-β)) (volume.restrict (Ioi 0)) := by
    have hχ : Measurable (physicalLogCutoff R) := by
      unfold physicalLogCutoff
      exact Measurable.ite measurableSet_Ioi
        (watsonCutoff_contDiff.continuous.measurable.comp (Real.measurable_log.div_const R)) measurable_const
    exact ((hχ.mul (sameSignVolterraSource_contDiff g ha).continuous.measurable).div
      Complex.continuous_ofReal.measurable).norm.mul (measurable_id.pow_const (-β)) |>.aestronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => ‖sameSignVolterraSource g ha x / (x : ℂ)‖ * x ^ (-β))
    (Eventually.of_forall hm) _ hi _
  · apply Eventually.of_forall
    intro R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _)),
      norm_div, norm_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_cutoffVolterraSource_le g ha R x) (norm_nonneg _))
      (Real.rpow_nonneg hx.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (((cutoffVolterraSource_tendsto g ha hx).div_const (x : ℂ)).norm).mul_const _

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraCutoffBounds.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.HolomorphicPoincare (besselSeries)
open Erdos287.DoubleHeight (sameSignVolterraTransform)
open Erdos287.KuznetsovRadial (norm_volterraBesselKernel_le hasDerivAt_besselSeries)


set_option maxHeartbeats 800000 in
lemma norm_cutoffVolterraSource_bessel_le {a b : ℝ} (g : WinTest a b) (ha : 0 < a)
    (R : ℝ) {x X p : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hp : p ∈ Icc 0 x) :
    ‖cutoffVolterraSource g ha R p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤
      x * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha) *
        Real.exp (X ^ 2 / 4) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hs : ‖cutoffVolterraSource g ha R p‖ ≤ p * C := by
    simpa only [abs_of_nonneg hp.1] using
      (norm_cutoffVolterraSource_le g ha R p).trans
        (norm_sameSignVolterraSource_le_linear g ha p)
  rw [norm_mul]
  exact (mul_le_mul hs (norm_volterraBesselKernel_le hx hxX hp) (norm_nonneg _)
    (mul_nonneg hp.1 hC)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp.2 hC) (Real.exp_pos _).le)

set_option maxHeartbeats 800000 in
theorem norm_sameSignVolterraTransform_cutoffVolterraSource_le {a b : ℝ}
    (g : WinTest a b) (ha : 0 < a) (R : ℝ) {x X : ℝ} (hx : 0 < x) (hxX : x ≤ X) :
    ‖sameSignVolterraTransform (cutoffVolterraSource g ha R) x‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha) * x *
        (1 + X ^ 2 * Real.exp (X ^ 2 / 4)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha)
  let E := Real.exp (X ^ 2 / 4)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hs : ‖cutoffVolterraSource g ha R x‖ ≤ x * C := by
    simpa only [abs_of_pos hx] using
      (norm_cutoffVolterraSource_le g ha R x).trans
        (norm_sameSignVolterraSource_le_linear g ha x)
  have hi : ‖∫ p in (0 : ℝ)..x, cutoffVolterraSource g ha R p *
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤ (x * C * E) * x := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := x) (C := x * C * E) (fun p hp =>
        norm_cutoffVolterraSource_bessel_le g ha R hx.le hxX
          (by rw [uIoc_of_le hx.le] at hp; exact ⟨hp.1.le, hp.2⟩))
    simpa only [sub_zero, abs_of_pos hx] using hb
  have hsq : x ^ 2 ≤ X ^ 2 := by nlinarith [hx.le.trans hxX]
  unfold sameSignVolterraTransform
  calc
    _ ≤ ‖cutoffVolterraSource g ha R x‖ +
        ‖(x / 2 : ℝ) • ∫ p in (0 : ℝ)..x, cutoffVolterraSource g ha R p *
          besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ x * C + (x / 2) * ((x * C * E) * x) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact add_le_add hs (mul_le_mul_of_nonneg_left hi (by positivity))
    _ ≤ x * C + x * ((x * C * E) * x) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith : x / 2 ≤ x)
        (mul_nonneg (mul_nonneg (mul_nonneg hx.le hC) hE) hx.le))
    _ = C * x * (1 + x ^ 2 * E) := by ring
    _ ≤ C * x * (1 + X ^ 2 * E) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq hE)) (mul_nonneg hC hx.le)

set_option maxHeartbeats 800000 in
theorem sameSignVolterraTransform_cutoffVolterraSource_tendsto {a b : ℝ}
    (g : WinTest a b) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => sameSignVolterraTransform (cutoffVolterraSource g ha R) x) atTop
      (𝓝 (g.physical x - neumannProjection g x)) := by
  have hB : Continuous (fun p : ℝ =>
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) := by
    have hF : Continuous (besselSeries 1) :=
      (show Differentiable ℂ (besselSeries 1) from
        fun z => (hasDerivAt_besselSeries 1 z).differentiableAt).continuous
    exact hF.comp (by fun_prop)
  have hi : Tendsto (fun R : ℝ => ∫ p in (0 : ℝ)..x,
      cutoffVolterraSource g ha R p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) atTop
      (𝓝 (∫ p in (0 : ℝ)..x, sameSignVolterraSource g ha p *
        besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ))) := by
    simp only [intervalIntegral.integral_of_le hx.le]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => x * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g ha) *
        Real.exp (x ^ 2 / 4))
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact ((cutoffVolterraSource_contDiff g ha hR).continuous.mul hB).aestronglyMeasurable
    · apply Eventually.of_forall
      intro R
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact norm_cutoffVolterraSource_bessel_le g ha R hx.le le_rfl ⟨hp.1.le, hp.2⟩
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact (cutoffVolterraSource_tendsto g ha hp.1).mul_const _
  have ht := (cutoffVolterraSource_tendsto g ha hx).sub (hi.const_smul (x / 2))
  change Tendsto (fun R : ℝ => sameSignVolterraTransform (cutoffVolterraSource g ha R) x) atTop
    (𝓝 (sameSignVolterraTransform (sameSignVolterraSource g ha) x)) at ht
  rwa [sameSignVolterraTransform_source g ha hx] at ht

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignMixedSourceGeometry.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.HolomorphicPoincare Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
def sameSignVolterraLinearBudget {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (X : ℝ) : ℝ :=
  SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
    (1 + X ^ 2 * Real.exp (X ^ 2 / 4))

set_option maxHeartbeats 800000 in
lemma sameSignVolterraLinearBudget_nonneg {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (X : ℝ) :
    0 ≤ sameSignVolterraLinearBudget g hY X := by
  unfold sameSignVolterraLinearBudget
  have hh := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) (sameSignVolterraQuotientSchwartz g hY)
  positivity

set_option maxHeartbeats 800000 in
theorem mixed_source_geometry_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Tendsto (fun R : ℝ => mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R))) atTop
      (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  let C := sameSignVolterraLinearBudget g hY X
  have hC : 0 ≤ C := sameSignVolterraLinearBudget_nonneg g hY X
  have hlim : Tendsto (fun R : ℝ => ∑' q : MixedModulus u v,
      mixedLinearGeometricTerm n m (sameSignVolterraTransform (cutoffVolterraSource g hY R)) q) atTop
      (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_mixedLinearGeometricMajorant hv n m C)
    · intro q
      exact ((sameSignVolterraTransform_cutoffVolterraSource_tendsto g hY
        (mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q)).const_smul
          (1 / mixedRealModulus q : ℝ)).const_mul _
    · apply Eventually.of_forall
      intro R q
      apply norm_mixedLinearGeometricTerm_le hu hn hm hC
      intro x hx hxX
      convert norm_sameSignVolterraTransform_cutoffVolterraSource_le g hY R hx hxX using 1
      dsimp only [C, sameSignVolterraLinearBudget]
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  symm
  apply mixedPhysicalGeometricSum_eq_tsum_of_zero hu hv hn hm (Real.exp_pos (-2 * R))
  intro x hx hxl
  exact sameSignVolterraTransform_zero_of_small
    (fun p hp => cutoffVolterraSource_support g hY hR hp) hx hxl

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCutoffEulerBudget.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (physicalLogCutoff cutoffMellinSource mellinLogSource)


set_option maxHeartbeats 800000 in
lemma cutoffVolterraSource_exp_eq_mellin {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (R u : ℝ) :
    cutoffVolterraSource g ha R (Real.exp u) =
      cutoffMellinSource (sameSignVolterraQuotientSchwartz g ha) R u := by
  simp only [cutoffVolterraSource, physicalLogCutoff, if_pos (Real.exp_pos u), Real.log_exp,
    sameSignVolterraSource_eq_mul_quotient, cutoffMellinSource, mellinLogSource]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignCutoffRegularDecay.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
lemma oppositeSignTransform_cutoffVolterraSource_eq_log {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (R t : ℝ) :
    oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ) =
      oppositeLogIntegral (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R) t := by
  have hs := integral_comp_exp (fun x : ℝ => BesselTransform.K (2 * Complex.I * (t : ℂ)) x *
    (cutoffVolterraSource g hY R x / (x : ℂ)))
  rw [oppositeSignTransform, ← hs, ← integral_const_mul]
  unfold oppositeLogIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [cutoffVolterraSource_exp_eq_mellin]
  simp only [oppositeSignKernel, Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne']
  <;> ring

set_option maxHeartbeats 800000 in
theorem norm_oppositeSignTransform_cutoffVolterraSource_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ)‖ ≤
      (1024 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)) /
        (1 + |t|) ^ 4 := by
  rw [oppositeSignTransform_cutoffVolterraSource_eq_log]
  exact norm_oppositeLogIntegral_cutoffMellinSource_le _ hR t

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/DoubleHeight/MixedNeumannPetersson.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.DoubleHeight

noncomputable section

open MeasureTheory Set Filter Erdos287.MaassPoincare Erdos287.HolomorphicPoincare Erdos287.HolomorphicSieve
  Erdos287.CuspNormalizer
open scoped Topology ComplexConjugate
open BlueMod.CRK (WinTest)
open Erdos287.BesselTransform (holomorphicTransform)
open BlueMod.SearsW.KuznetsovRadial (neumannTerm neumannProjection neumannPeterssonWeight)


set_option maxHeartbeats 800000 in
lemma neumannPeterssonWeight_mul_mixed_kernel {u v : ℕ} (hu : 0 < u) {a b : ℝ} (g : WinTest a b)
    (n m k : ℕ) (q : MixedModulus u v) :
    neumannPeterssonWeight g k *
      (mixedKloostermanSum q m n * normalizedBesselKernel (2 * (k + 1)) n m (mixedRealModulus q)) =
        mixedNeumannArithmeticTerm g n m k q := by
  have hphase : (-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1)) = 1 := by
    rw [← pow_add, show 2 * (k + 1) + 2 * (k + 1) = 4 * (k + 1) by omega, pow_mul]
    norm_num
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : (mixedRealModulus q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mixedRealModulus_ne_zero hu q)
  unfold neumannPeterssonWeight normalizedBesselKernel mixedNeumannArithmeticTerm neumannTerm
  rw [hn]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  calc
    _ = (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        (mixedKloostermanSum q m n / (mixedRealModulus q : ℂ)) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)
          (4 * (Real.pi : ℂ) * (Real.sqrt ((n : ℝ) * m) : ℂ) / (mixedRealModulus q : ℂ)) *
        ((-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hphase]; ring

set_option maxHeartbeats 800000 in
def mixedNeumannHolomorphicSpectrum {u v : ℕ} [NeZero (u * v)] (A : Data u v) (hu : 0 < u)
    {a b : ℝ} (g : WinTest a b) (n m : ℕ) : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k *
    ∑' i : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient (cuspTranslate A.inverse hu
            ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i)) m))

set_option maxHeartbeats 800000 in
theorem mixedNeumannHolomorphicSpectrum_eq {u v : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) {a b : ℝ} (g : WinTest a b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    mixedNeumannHolomorphicSpectrum A (by omega) g n m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n / (mixedRealModulus q : ℂ) *
        neumannProjection g ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
  have hs := (summable_norm_mixedNeumannArithmeticTerm (by omega : 0 < u) hv g n m hm).of_norm
  unfold mixedNeumannHolomorphicSpectrum
  trans ∑' k : ℕ, ∑' q : MixedModulus u v, mixedNeumannArithmeticTerm g n m k q
  · apply tsum_congr
    intro k
    rw [holomorphic_mixed_petersson_trace A hu hv (by omega : 1 ≤ k + 1) hn hm, ← tsum_mul_left]
    exact tsum_congr (fun q => neumannPeterssonWeight_mul_mixed_kernel (by omega : 0 < u) g n m k q)
  · rw [← hs.tsum_comm]
    apply tsum_congr
    intro q
    rw [neumannProjection, ← tsum_mul_left]
    rfl

end

end BlueMod.SearsW.DoubleHeight
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignMixedNeumannSplit.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.HolomorphicPoincare Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
lemma mixedLinearGeometricTerm_neumann_eq {u v : ℕ} (hu : 0 < u) {Y Y' : ℝ}
    (g : WinTest Y Y') (n m : ℕ) (q : MixedModulus u v) :
    mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q =
      ∑' k : ℕ, DoubleHeight.mixedNeumannArithmeticTerm g n m k q := by
  rw [mixedLinearGeometricTerm, star_mixedKloostermanSum]
  have harg : (mixedPhysicalArgument (n : ℤ) (m : ℤ) q : ℂ) =
      ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, Complex.ofReal_div]
  rw [harg, neumannProjection]
  simp_rw [DoubleHeight.mixedNeumannArithmeticTerm]
  rw [tsum_mul_left]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

set_option maxHeartbeats 800000 in
theorem summable_mixedLinearGeometricTerm_neumann {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y Y' : ℝ} (g : WinTest Y Y') (n m : ℕ) (hm : 0 < m) :
    Summable (fun q : MixedModulus u v => mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q) := by
  have hs := (DoubleHeight.summable_norm_mixedNeumannArithmeticTerm hu hv g n m hm).of_norm
  simpa only [Prod.swap, ← mixedLinearGeometricTerm_neumann_eq hu g n m] using hs.prod_symm.prod

set_option maxHeartbeats 800000 in
lemma summable_mixedLinearGeometricTerm_physical {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : MixedModulus u v => mixedLinearGeometricTerm n m g.physical q) := by
  classical
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  apply summable_of_ne_finset_zero (s := mixedPhysicalModuli hu hv hn0 hm0 hY)
  intro q hq
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q < Y :=
    lt_of_not_ge (fun h => hq ((mem_mixedPhysicalModuli_iff hu hv hn0 hm0 hY q).mpr h))
  have hz : g.physical (mixedPhysicalArgument (n : ℤ) (m : ℤ) q) = 0 := by
    by_contra h
    exact (not_le_of_gt hx) (SpectralProbe.logTest_physical_support g hY h).1
  simp only [mixedLinearGeometricTerm, hz, smul_zero, mul_zero]

set_option maxHeartbeats 800000 in
theorem mixed_neumann_complement_geometry_eq {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v) {Y Y' : ℝ}
    (g : WinTest Y Y') (hY : 0 < Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q) =
      mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (by omega : 0 < u) hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hY g.physical -
        DoubleHeight.mixedNeumannHolomorphicSpectrum w (by omega : 0 < u) g n m := by
  let hu0 : 0 < u := by omega
  have hG := summable_mixedLinearGeometricTerm_physical hu0 hv g hY hn hm
  have hN := summable_mixedLinearGeometricTerm_neumann hu0 hv g n m hm
  have he (q : MixedModulus u v) : mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q =
      mixedLinearGeometricTerm n m g.physical q -
        mixedLinearGeometricTerm n m (fun x => neumannProjection g x) q := by
    simp only [mixedLinearGeometricTerm, smul_sub, mul_sub]
  simp_rw [he]
  rw [hG.tsum_sub hN, DoubleHeight.mixedNeumannHolomorphicSpectrum_eq w hu hv g hn hm]
  congr 1
  · symm
    apply mixedPhysicalGeometricSum_eq_tsum_of_zero hu0 hv hn hm hY
    intro x hx hxl
    by_contra hn
    exact (not_le_of_gt hxl) (SpectralProbe.logTest_physical_support g hY hn).1
  · apply tsum_congr
    intro q
    rw [mixedLinearGeometricTerm, star_mixedKloostermanSum]
    simp only [mixedPhysicalArgument, Int.natAbs_natCast, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one]
    ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignNeumannDiagonal.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest budget)
open Erdos287.KuznetsovRadial (nAtiveJNat)
open BlueMod.SearsW.BesselTransform (besselIntegral holomorphicTransform_eq_logIntegral
  holomorphicTransform_upper)


set_option maxHeartbeats 800000 in
def diagonalLogTest {a b : ℝ} (g : WinTest a b) : WinTest a b where
  profile u := (Real.exp u : ℂ) * g.profile u
  smooth := (Complex.ofRealCLM.contDiff.comp contDiff_id.exp).mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro hh; exact hu (by simp only [hh, mul_zero]))

set_option maxHeartbeats 800000 in
lemma besselIntegral_inverse_diagonal {a b : ℝ} (g : WinTest a b) (ν : ℂ) :
    besselIntegral (inversePhysicalLogTest (diagonalLogTest g)) ν = besselIntegral g ν := by
  unfold besselIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [inversePhysicalLogTest, diagonalLogTest]
  have he : (Real.exp (-u) : ℂ) * (Real.exp u : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [← mul_assoc (Real.exp (-u) : ℂ), he, one_mul]

set_option maxHeartbeats 800000 in
lemma besselIntegral_odd_diagonal_recurrence {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    (2 * ((2 * k + 1 : ℕ) : ℂ)) * besselIntegral g ((2 * k + 1 : ℕ) : ℂ) =
      besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ) +
        besselIntegral (diagonalLogTest g) ((2 * k + 2 : ℕ) : ℂ) := by
  have hh := besselIntegral_order_recurrence (diagonalLogTest g) ((2 * k : ℕ) : ℂ)
  rw [besselIntegral_inverse_diagonal,
    show ((2 * k : ℕ) : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    show ((2 * k : ℕ) : ℂ) + 2 = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring] at hh
  linear_combination -hh

set_option maxHeartbeats 800000 in
def neumannDiagonalTail {a b : ℝ} (g : WinTest a b) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) / (2 * Real.pi : ℂ) *
    besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)

set_option maxHeartbeats 800000 in
lemma neumannPeterssonWeight_eq_tail_sub {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    neumannPeterssonWeight g k = neumannDiagonalTail g k - neumannDiagonalTail g (k + 1) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : (-Complex.I) ^ (2 * (k + 1)) = (-1 : ℂ) ^ (k + 1) := by
    rw [pow_mul]
    norm_num
  have hn : 2 * (k + 1) = 2 * k + 2 := by omega
  have hh := besselIntegral_odd_diagonal_recurrence g k
  unfold neumannPeterssonWeight neumannDiagonalTail
  rw [hp, holomorphicTransform_eq_logIntegral]
  change ((2 * k + 1 : ℕ) : ℂ) / Real.pi * (-1 : ℂ) ^ (k + 1) *
      besselIntegral g ((2 * k + 1 : ℕ) : ℂ) = _
  rw [hn, show (-1 : ℂ) ^ (k + 1 + 1) = -((-1 : ℂ) ^ (k + 1)) by rw [pow_succ]; ring]
  field_simp
  linear_combination hh

set_option maxHeartbeats 800000 in
lemma norm_neumannDiagonalTail_le {a b : ℝ} (g : WinTest a b) (k : ℕ) :
    ‖neumannDiagonalTail g k‖ ≤
      (Real.exp (b ^ 2 / 3) * budget (diagonalLogTest g) / (2 * Real.pi)) *
        ((|b| / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  have hh := holomorphicTransform_upper (diagonalLogTest g) (2 * k)
  rw [holomorphicTransform_eq_logIntegral] at hh
  change ‖besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)‖ ≤ _ at hh
  rw [neumannDiagonalTail, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / (2 * Real.pi))).trans_eq
  ring

set_option maxHeartbeats 800000 in
lemma tendsto_neumannDiagonalTail {a b : ℝ} (g : WinTest a b) :
    Tendsto (neumannDiagonalTail g) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  have h0 : Tendsto (fun k : ℕ => (|b| / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (|b| / 2)).comp h2
  have hh := h0.const_mul (Real.exp (b ^ 2 / 3) * budget (diagonalLogTest g) / (2 * Real.pi))
  simp only [mul_zero] at hh
  exact squeeze_zero_norm (norm_neumannDiagonalTail_le g) hh

set_option maxHeartbeats 800000 in
lemma neumannDiagonal_eq_tail_zero {a b : ℝ} (g : WinTest a b) :
    neumannDiagonal g = neumannDiagonalTail g 0 := by
  have he (N : ℕ) : (∑ k ∈ Finset.range N, neumannPeterssonWeight g k) =
      neumannDiagonalTail g 0 - neumannDiagonalTail g N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, neumannPeterssonWeight_eq_tail_sub]
      ring
  have ht := (summable_norm_neumannPeterssonWeight g).of_norm.hasSum.tendsto_sum_nat
  have hz := (tendsto_const_nhds : Tendsto (fun _ : ℕ => neumannDiagonalTail g 0)
    atTop (𝓝 (neumannDiagonalTail g 0))).sub (tendsto_neumannDiagonalTail g)
  simp only [sub_zero] at hz
  exact tendsto_nhds_unique ht (by simpa only [he] using hz)

set_option maxHeartbeats 800000 in
lemma besselIntegral_diagonal_zero_eq_hankel {a b : ℝ} (g : WinTest a b) :
    besselIntegral (diagonalLogTest g) 0 = hankelSourceTransform g 1 := by
  rw [hankelSourceTransform]
  simp only [Complex.ofReal_one, one_mul]
  rw [← integral_comp_exp (fun x : ℝ => nAtiveJNat 0 x * g.physical x)]
  unfold besselIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [diagonalLogTest]
  rw [WinTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Complex.real_smul]
  simp only [nAtiveJNat, Nat.cast_zero]
  ring

set_option maxHeartbeats 800000 in
theorem neumannDiagonal_eq_hankelSource {a b : ℝ} (g : WinTest a b) :
    neumannDiagonal g = -hankelSourceTransform g 1 / (2 * Real.pi : ℂ) := by
  rw [neumannDiagonal_eq_tail_zero, neumannDiagonalTail]
  norm_num only [zero_add, pow_one, mul_zero, Nat.cast_zero]
  rw [besselIntegral_diagonal_zero_eq_hankel]
  ring

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignVolterraDiagonal.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (radialSchwartz_fourierInv_norm radialSchwartz_fourier_real nAtiveJNat)


set_option maxHeartbeats 800000 in
theorem integral_sameSignVolterraSource {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    (∫ p : ℝ in Ioi 0, sameSignVolterraSource g ha p) = hankelSourceTransform g 1 := by
  have hF := radialSchwartz_fourierInv_norm (shiftedHankelFrequency g ha)
    (shiftedHankelFrequency_norm g ha)
  have hh := radialSchwartz_fourier_real (𝓕⁻ (shiftedHankelFrequency g ha)) hF (0 : ℝ)
  rw [fourier_fourierInv_eq, shiftedHankelFrequency_real] at hh
  have hJ : nAtiveJNat 0 (0 : ℂ) = 1 := by simp [nAtiveJNat, Complex.besselJ_zero]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one,
    Complex.ofReal_zero, zero_mul, hJ, one_mul] at hh
  apply mul_left_cancel₀ (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity) : (2 * Real.pi : ℂ) ≠ 0)
  simpa only [sameSignVolterraSource, Complex.ofReal_mul, Complex.ofReal_ofNat] using hh.symm

set_option maxHeartbeats 800000 in
theorem integral_cutoffVolterraSource_tendsto {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ p : ℝ in Ioi 0, cutoffVolterraSource g ha R p) atTop
      (𝓝 (hankelSourceTransform g 1)) := by
  rw [← integral_sameSignVolterraSource g ha]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ => ‖sameSignVolterraSource g ha p‖)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (cutoffVolterraSource_contDiff g ha hR).continuous.aestronglyMeasurable
  · exact Eventually.of_forall (fun R => Eventually.of_forall (norm_cutoffVolterraSource_le g ha R))
  · exact (integrable_sameSignVolterraSource g ha).norm.integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact cutoffVolterraSource_tendsto g ha hp

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHankelDecay.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
def hankelFourthBudget {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : ℝ :=
  (2 * Real.pi) ^ 3 * (SchwartzMap.seminorm ℂ 4 0) (𝓕 (radialHankelSchwartz g hY))

set_option maxHeartbeats 800000 in
lemma hankelFourthBudget_nonneg {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    0 ≤ hankelFourthBudget g hY := by
  unfold hankelFourthBudget
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_fourth_bound {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {r : ℝ} (hr : 0 < r) : r ^ 4 * ‖hankelSourceTransform g r‖ ≤ hankelFourthBudget g hY := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have he := radialHankelSchwartz_fourier_real g hY (r / c)
  rw [show 2 * Real.pi * (r / c) = r by dsimp [c]; field_simp] at he
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 (radialHankelSchwartz g hY)) 4 ((r / c : ℝ) : ℂ)
  rw [he, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hc)] at hs
  change (r / c) ^ 4 * (c * ‖hankelSourceTransform g r‖) ≤ _ at hs
  calc
    _ = c ^ 3 * ((r / c) ^ 4 * (c * ‖hankelSourceTransform g r‖)) := by field_simp <;> ring
    _ ≤ c ^ 3 * (SchwartzMap.seminorm ℂ 4 0) (𝓕 (radialHankelSchwartz g hY)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := rfl

set_option maxHeartbeats 800000 in
def doubleHankelAbelRow {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + p.1 ^ 2 + p.2 ^ 2))

set_option maxHeartbeats 800000 in
lemma norm_doubleHankelAbelRow_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ}
    (hq : 1 ≤ q) (p : ℝ × ℝ) :
    ‖doubleHankelAbelRow g q p‖ ≤
      hankelFourthBudget g hY / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) := by
  let r := Real.sqrt (q ^ 2 + p.1 ^ 2 + p.2 ^ 2)
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hrs : r ^ 2 = q ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hbase : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 := by nlinarith
  have hprod : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 ^ 2), sq_nonneg (p.2 ^ 2),
      mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]
  have hpow : (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤ r ^ 4 := by
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ 1 + p.1 ^ 2 + p.2 ^ 2) (sq_nonneg r)).mpr hbase
    simpa only [← pow_mul] using hh
  apply (le_div_iff₀ (by positivity : 0 < (1 + p.1 ^ 2) * (1 + p.2 ^ 2))).mpr
  change ‖hankelSourceTransform g r‖ * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤ _
  calc
    _ ≤ ‖hankelSourceTransform g r‖ * r ^ 4 := mul_le_mul_of_nonneg_left (hprod.trans hpow) (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hankelSourceTransform_fourth_bound g hY hr

set_option maxHeartbeats 800000 in
theorem integrable_doubleHankelAbelRow {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (doubleHankelAbelRow g q) (volume.prod volume) := by
  have hc : Continuous (doubleHankelAbelRow g q) :=
    (continuous_hankelSourceTransform g hY).comp (by fun_prop)
  apply ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (hankelFourthBudget g hY)).mono'
    hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    norm_doubleHankelAbelRow_le g hY hq p

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignAbelRadialMass.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
lemma integrable_radialShift_hankelSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun r : ℝ => r • hankelSourceTransform g (Real.sqrt (q ^ 2 + r ^ 2))) (Ioi 0) := by
  apply (integrable_radialSquareShift_iff hq (hankelSourceTransform g)).mpr
  have hh := (integrable_hankelSourceTransform_weight g hY).mono_set (Ioi_subset_Ioi hq.le)
  apply hh.congr
  exact Eventually.of_forall (fun r => by dsimp only; rw [Complex.real_smul])

set_option maxHeartbeats 800000 in
def radialAbelPlane {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) (z : ℂ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + ‖z‖ ^ 2))

set_option maxHeartbeats 800000 in
theorem radialAbelPlane_integral {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    (∫ z : ℂ, radialAbelPlane g q z) =
      (2 * Real.pi : ℝ) • ∫ s : ℝ in Ioi q, s • hankelSourceTransform g s := by
  have hr := integrable_radialShift_hankelSource g hY hq
  have hθ : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo (-Real.pi) Real.pi) := integrableOn_const (by simp)
  have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 • hankelSourceTransform g (Real.sqrt (q ^ 2 + p.1 ^ 2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    apply (hr.mul_prod hθ).congr
    exact Eventually.of_forall (fun p => by simp only [mul_one])
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp only [radialAbelPlane, Complex.norm_polarCoord_symm, sq_abs]
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod _ hp]
  simp only [Prod.fst, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, integral_smul, integral_radialSquareShift hq]

set_option maxHeartbeats 800000 in
def twiceAbelSource {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) : ℂ :=
  ∫ t : ℝ, physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 800000 in
lemma doubleHankelAbelRow_integral_inner {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (q t : ℝ) :
    (∫ u : ℝ, doubleHankelAbelRow g q (t, u)) =
      2 * physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2)) := by
  have hh := physicalCosineSource_eq_hankelAbelRow g hY (Real.sqrt (q ^ 2 + t ^ 2))
  simpa only [doubleHankelAbelRow, Prod.fst, Prod.snd, hankelAbelRow,
    Real.sq_sqrt (show 0 ≤ q ^ 2 + t ^ 2 by positivity), add_assoc] using hh.symm

set_option maxHeartbeats 800000 in
lemma doubleHankelAbelRow_integral {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, doubleHankelAbelRow g q p ∂volume.prod volume) = 2 * twiceAbelSource g q := by
  rw [integral_prod _ (integrable_doubleHankelAbelRow g hY hq)]
  simp_rw [doubleHankelAbelRow_integral_inner g hY q]
  rw [integral_const_mul]
  rfl

set_option maxHeartbeats 800000 in
lemma doubleHankelAbelRow_eq_radialPlane_integral {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) :
    (∫ p : ℝ × ℝ, doubleHankelAbelRow g q p ∂volume.prod volume) = ∫ z : ℂ, radialAbelPlane g q z := by
  have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (radialAbelPlane g q)
  rw [Measure.volume_eq_prod] at hh
  convert hh using 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    dsimp only [doubleHankelAbelRow, radialAbelPlane]
    have hn : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd_symm_apply, pow_two]
    rw [hn]
    congr 1
    congr 1
    ring)

set_option maxHeartbeats 800000 in
theorem twiceAbelSource_eq_hankelTail {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    twiceAbelSource g q = (Real.pi : ℂ) * ∫ s : ℝ in Ioi q, (s : ℂ) * hankelSourceTransform g s := by
  have hh := doubleHankelAbelRow_eq_radialPlane_integral g q
  rw [doubleHankelAbelRow_integral g hY hq, radialAbelPlane_integral g hY (lt_of_lt_of_le zero_lt_one hq)] at hh
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hh
  linear_combination hh / 2

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignAbelInverse.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def hankelTailMass {Y Y' : ℝ} (g : WinTest Y Y') (q : ℝ) : ℂ :=
  ∫ s : ℝ in Ioi q, (s : ℂ) * hankelSourceTransform g s

set_option maxHeartbeats 800000 in
theorem integrable_twiceAbelSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun t : ℝ => physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2))) := by
  have hi := ((integrable_doubleHankelAbelRow g hY hq).integral_prod_left).const_mul ((2 : ℂ)⁻¹)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [doubleHankelAbelRow_integral_inner g hY q t]
    field_simp)

set_option maxHeartbeats 800000 in
theorem hasDerivAt_hankelTailMass {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (hankelTailMass g) (-((q : ℂ) * hankelSourceTransform g q)) q := by
  let F : ℝ → ℂ := fun s => (s : ℂ) * hankelSourceTransform g s
  let b : ℝ := q / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbq : b < q := by dsimp [b]; linarith
  have hF : Continuous F := Complex.continuous_ofReal.mul (continuous_hankelSourceTransform g hY)
  have hi : IntegrableOn F (Ioi b) :=
    (integrable_hankelSourceTransform_weight g hY).mono_set (Ioi_subset_Ioi hb.le)
  have he : hankelTailMass g =ᶠ[𝓝 q] (fun r : ℝ => hankelTailMass g b - ∫ s : ℝ in b..r, F s) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hbq)] with r hr
    have hh := intervalIntegral.integral_Ioi_sub_Ioi hi hr.le
    change hankelTailMass g b - hankelTailMass g r = ∫ s : ℝ in b..r, F s at hh
    linear_combination -hh
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable b q)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  exact (hd.const_sub (hankelTailMass g b)).congr_of_eventuallyEq he

set_option maxHeartbeats 800000 in
theorem hasDerivAt_twiceAbelSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    HasDerivAt (twiceAbelSource g) (-(Real.pi : ℂ) * (q : ℂ) * hankelSourceTransform g q) q := by
  have he : twiceAbelSource g =ᶠ[𝓝 q] (fun r : ℝ => (Real.pi : ℂ) * hankelTailMass g r) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hq)] with r hr
    exact twiceAbelSource_eq_hankelTail g hY hr.le
  have hd := ((hasDerivAt_hankelTailMass g hY (lt_trans zero_lt_one hq)).const_mul (Real.pi : ℂ)).congr_of_eventuallyEq he
  convert! hd using 1
  ring

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_eq_twiceAbel_deriv {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q =
      -(1 / ((Real.pi : ℂ) * (q : ℂ))) * deriv (twiceAbelSource g) q := by
  rw [(hasDerivAt_twiceAbelSource g hY hq).deriv]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignAbelDerivative.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
def physicalCosineDerivativeSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.derivCLM ℂ ℂ (physicalCosineSchwartz g hY)

set_option maxHeartbeats 800000 in
lemma physicalCosineDerivativeSchwartz_apply {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (r : ℝ) :
    physicalCosineDerivativeSchwartz g hY r = deriv (physicalCosineSource g) r := by
  rw [physicalCosineDerivativeSchwartz, SchwartzMap.derivCLM_apply,
    show (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g from
      funext (physicalCosineSchwartz_apply g hY)]

set_option maxHeartbeats 800000 in
def abelRowSourceDerivative {Y Y' : ℝ} (g : WinTest Y Y') (q t : ℝ) : ℂ :=
  (q / Real.sqrt (q ^ 2 + t ^ 2)) • deriv (physicalCosineSource g) (Real.sqrt (q ^ 2 + t ^ 2))

set_option maxHeartbeats 800000 in
lemma hasDerivAt_abelRowSource {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun r : ℝ => physicalCosineSource g (Real.sqrt (r ^ 2 + t ^ 2)))
      (abelRowSourceDerivative g q t) q := by
  have ha : 0 < q ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hd := (((hasDerivAt_id q).pow 2).add_const (t ^ 2)).sqrt ha.ne'
  have hd' : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + t ^ 2)) (q / Real.sqrt (q ^ 2 + t ^ 2)) q := by
    convert! hd using 1
    simp only [id_eq, Pi.pow_apply, pow_one, mul_one]
    ring
  have hF := ((physicalCosineSource_contDiff g hY).differentiable (by simp) (Real.sqrt (q ^ 2 + t ^ 2))).hasDerivAt
  exact hF.scomp q hd'

set_option maxHeartbeats 800000 in
lemma norm_abelRowSourceDerivative_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ‖abelRowSourceDerivative g q t‖ ≤
      realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) / (1 + t ^ 2) := by
  let r := Real.sqrt (q ^ 2 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  have hsq : r ^ 2 = q ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hqr : q ≤ r := by nlinarith [Real.sqrt_nonneg (q ^ 2 + t ^ 2)]
  have hrat : |q / r| ≤ 1 := by
    rw [abs_of_pos (div_pos hq hr)]
    exact (div_le_one hr).mpr hqr
  have hB : 0 ≤ realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) :=
    (add_nonneg) (apply_nonneg _ _) (apply_nonneg _ _)
  rw [abelRowSourceDerivative, norm_smul, Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hrat).trans
  rw [← physicalCosineDerivativeSchwartz_apply g hY]
  apply (norm_realSchwartz_quadratic_le _ r).trans
  exact div_le_div_of_nonneg_left hB (by positivity) (by nlinarith [sq_nonneg q])

set_option maxHeartbeats 800000 in
theorem hasDerivAt_twiceAbelSource_integral {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    Integrable (abelRowSourceDerivative g q) ∧
      HasDerivAt (twiceAbelSource g) (∫ t : ℝ, abelRowSourceDerivative g q t) q := by
  let a : ℝ := (q - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hn : Metric.closedBall q a ∈ 𝓝 q := Metric.closedBall_mem_nhds q ha
  have hpos : ∀ r ∈ Metric.closedBall q a, 0 < r := by
    intro r hr
    have hh : |r - q| ≤ a := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hr
    dsimp only [a] at hh
    linarith [(abs_le.mp hh).1]
  have hb : ∀ᵐ t : ℝ, ∀ r ∈ Metric.closedBall q a,
      ‖abelRowSourceDerivative g r t‖ ≤
        realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) * (1 + t ^ 2)⁻¹ := by
    exact Eventually.of_forall (fun t r hr => by
      simpa only [div_eq_mul_inv] using norm_abelRowSourceDerivative_le g hY (hpos r hr) t)
  have hm : ∀ r : ℝ, AEStronglyMeasurable (fun t : ℝ => physicalCosineSource g (Real.sqrt (r ^ 2 + t ^ 2))) := by
    intro r
    exact ((physicalCosineSource_contDiff g hY).continuous.comp (by fun_prop)).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (abelRowSourceDerivative g q) := by
    have hc : Continuous (abelRowSourceDerivative g q) := by
      unfold abelRowSourceDerivative
      have hd : Continuous (deriv (physicalCosineSource g)) := by
        rw [← show (physicalCosineDerivativeSchwartz g hY : ℝ → ℂ) = deriv (physicalCosineSource g) from
          funext (physicalCosineDerivativeSchwartz_apply g hY)]
        exact (physicalCosineDerivativeSchwartz g hY).continuous
      have hn : ∀ t : ℝ, Real.sqrt (q ^ 2 + t ^ 2) ≠ 0 := by
        intro t
        exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t] : 0 < q ^ 2 + t ^ 2)).ne'
      exact (continuous_const.div (by fun_prop) hn).smul (hd.comp (by fun_prop))
    exact hc.aestronglyMeasurable
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hn (Eventually.of_forall hm)
    (integrable_twiceAbelSource g hY hq.le) hdm hb
    (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall (fun t r hr => hasDerivAt_abelRowSource g hY (hpos r hr) t))

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_abel_derivative_integral {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    -(Real.pi : ℂ) * (q : ℂ) * hankelSourceTransform g q = ∫ t : ℝ, abelRowSourceDerivative g q t :=
  (hasDerivAt_twiceAbelSource g hY hq).unique (hasDerivAt_twiceAbelSource_integral g hY hq).2

end

end BlueMod.SearsW.KuznetsovRadial
end

