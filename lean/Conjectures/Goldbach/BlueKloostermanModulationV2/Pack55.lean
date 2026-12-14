import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack27
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack28
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack32
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack37
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack52
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack53
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack54

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 55 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/SameSignSourceFullStrip.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 700000 in
theorem sameSignVolterraKTransform_eq_nAtiveDI_fullStrip {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ nAtiveSourceOrderStrip) :
    sameSignVolterraKTransform g hY (2 * Complex.I * t) =
      -sameSignTransform g.physical t / (2 * Complex.cosh ((Real.pi : ℂ) * t)) := by
  rw [sameSignVolterraKTransform_eq_orderSource g hY hν]
  have hd := sameSignTransform_eq_neg_complexOrderSource_fullStrip g hY ht hν
  have he : complexOrderSource g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
    linear_combination hd
  rw [he, show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.cos_mul_I]
  ring

set_option maxHeartbeats 700000 in
theorem sameSignVolterraKTransform_eq_exceptional_full {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) :
    sameSignVolterraKTransform g (lt_of_lt_of_le zero_lt_one hY) (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  rcases eq_or_lt_of_le hr with h | h
  · have hz : r = 0 := h.symm
    subst r
    simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Real.cosh_zero, Real.cos_zero,
      Complex.ofReal_one] using sameSignVolterraKTransform_eq_regular g hY 0
  · have ht : (r : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') Complex.I_ne_zero
    have ho : 2 * Complex.I * ((r : ℂ) * Complex.I) = -(((2 * r : ℝ) : ℂ)) := by
      push_cast
      linear_combination (2 * (r : ℂ)) * Complex.I_sq
    have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) ∈ nAtiveSourceOrderStrip := by
      rw [ho]
      change |(-(((2 * r : ℝ) : ℂ))).re| < 1
      rw [Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
      linarith
    have hh := sameSignVolterraKTransform_eq_nAtiveDI_fullStrip g (lt_of_lt_of_le zero_lt_one hY) ht hν
    rw [ho, sameSignVolterraKTransform_neg_order] at hh
    have hd : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
      rw [show (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = (((Real.pi * r : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos]
    simpa only [hd] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignPositiveMultiplier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution BesselTransform
open scoped Topology


set_option maxHeartbeats 900000 in
def sameSignPositiveMultiplier {Y : ℝ} (g : LogTest Y) (e : ℝ) : ℂ :=
  if 1 / 4 ≤ e then
    sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
  else
    sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)

set_option maxHeartbeats 900000 in
theorem sameSignSource_eq_neg_positiveMultiplier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {e : ℝ} (he : 0 < e) :
    2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder e) =
      -sameSignPositiveMultiplier g e := by
  by_cases h : 1 / 4 ≤ e
  · rw [sameSignPositiveMultiplier, if_pos h, spectralOrder_of_ge h]
    have ho : 2 * ((Real.sqrt (e - 1 / 4) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sqrt (e - 1 / 4) : ℂ) := by ring
    rw [ho, sameSignVolterraKTransform_eq_regular g hY]
    ring

  · have hle : e ≤ 1 / 4 := (lt_of_not_ge h).le
    have hs : Real.sqrt (1 / 4 - e) < 1 / 2 := by
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr hle), Real.sqrt_nonneg (1 / 4 - e)]
    rw [sameSignPositiveMultiplier, if_neg h, spectralOrder_of_le hle]
    have ho : 2 * (Real.sqrt (1 / 4 - e) : ℂ) =
        (((2 * Real.sqrt (1 / 4 - e) : ℝ) : ℂ)) := by push_cast; rfl
    rw [ho, sameSignVolterraKTransform_eq_exceptional_full g hY (Real.sqrt_nonneg _) hs]
    ring

section Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 900000 in
lemma spectrumMatrixSpectralIntegral_neg (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℂ) (u v : H) :
    spectrumMatrixSpectralIntegral M hM (fun t => -F t) u v =
      -spectrumMatrixSpectralIntegral M hM F u v := by
  simp only [spectrumMatrixSpectralIntegral, Complex.neg_re, Complex.neg_im, integral_neg,
    polarizedValue]
  push_cast
  ring

set_option maxHeartbeats 900000 in
lemma spectrumMatrixSpectralIntegral_congr_ae_pair (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F G : spectrum ℝ M → ℂ) (u v : H)
    (hu : F =ᵐ[scalarMeasure M hM u] G) (hv : F =ᵐ[scalarMeasure M hM v] G) :
    spectrumMatrixSpectralIntegral M hM F u v = spectrumMatrixSpectralIntegral M hM G u v := by
  have hw (w : H) (hw : w ∈ polarizationVectors u v) :
      (∫ t, (F t).re ∂scalarMeasure M hM w) = (∫ t, (G t).re ∂scalarMeasure M hM w) ∧
      (∫ t, (F t).im ∂scalarMeasure M hM w) = (∫ t, (G t).im ∂scalarMeasure M hM w) := by
    have he := ae_scalarMeasure_polarization M hM u v (fun t => F t = G t) hu hv w hw
    exact ⟨integral_congr_ae (he.mono fun t ht => congrArg Complex.re ht),
      integral_congr_ae (he.mono fun t ht => congrArg Complex.im ht)⟩
  have h₁ := hw (u + v) (by simp [polarizationVectors])
  have h₂ := hw (u - v) (by simp [polarizationVectors])
  have h₃ := hw (u + Complex.I • v) (by simp [polarizationVectors])
  have h₄ := hw (u - Complex.I • v) (by simp [polarizationVectors])
  unfold spectrumMatrixSpectralIntegral polarizedValue
  dsimp only
  rw [h₁.1, h₂.1, h₃.1, h₄.1, h₁.2, h₂.2, h₃.2, h₄.2]

set_option maxHeartbeats 900000 in
theorem sameSignSource_matrix_eq_negativeDI (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u v : H)
    (hu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
    (hv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
    spectrumMatrixSpectralIntegral M hM
      (fun t => 2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder (t : ℝ))) u v =
      spectrumMatrixSpectralIntegral M hM (fun t => -sameSignPositiveMultiplier g (t : ℝ)) u v := by
  apply spectrumMatrixSpectralIntegral_congr_ae_pair
  · filter_upwards [hu] with t ht
    exact sameSignSource_eq_neg_positiveMultiplier g hY ht
  · filter_upwards [hv] with t ht
    exact sameSignSource_eq_neg_positiveMultiplier g hY ht

end Matrix

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrdinaryTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology


set_option maxHeartbeats 1400000 in
def sameSignOrdinaryMaassBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun t => sameSignPositiveMultiplier g (t : ℝ))
    (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))

set_option maxHeartbeats 1400000 in
lemma sameSignOrdinarySourceMatrix_eq_neg {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (fun t => 2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder (t : ℝ)))
      (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
      (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')) =
      -sameSignOrdinaryMaassBandPairing hN U g n m hn hm := by
  have he := sameSignSource_matrix_eq_negativeDI (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) g hY
    (bandRadialCoefficient hN U (m : ℤ) (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U (n : ℤ) (by exact_mod_cast hn.ne'))
    (bandRadialCoefficient_scalar_positive hN U _ _) (bandRadialCoefficient_scalar_positive hN U _ _)
  exact he.trans (spectrumMatrixSpectralIntegral_neg (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) (fun t => sameSignPositiveMultiplier g (t : ℝ)) _ _)

set_option maxHeartbeats 1400000 in
theorem nAtive_sameSign_ordinary_trace {N : ℕ} [NeZero N] (hN : 0 < N)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => neumannHolomorphicSpectrum g N n m -
      sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n m hn hm) atTop
      (𝓝 (ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  have ht := (nAtive_sameSign_ordinary_source_matrix_trace hN hn hm g (zero_lt_one.trans_le hY)).const_add
    (neumannHolomorphicSpectrum g N n m)
  simp_rw [sameSignOrdinarySourceMatrix_eq_neg hN _ g hY n m hn hm] at ht
  rw [ordinary_neumann_complement_geometry_eq g (zero_lt_one.trans_le hY) hn hm] at ht
  have hc (a b : ℂ) : a + (b - a) = b := by ring
  rw [hc] at ht
  simpa only [sub_eq_add_neg] using ht

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/ClassicalDI/Selberg/Geometric.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 1200000 in
lemma truncated_divisor_half_sum {N : ℕ} (S : Finset (Modulus N)) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hcut : ∀ q ∈ S, (q.val : ℝ) ≤ A) :
    (∑ q ∈ S, (q.val.divisors.card : ℝ) * (q.val : ℝ)^(-(1/2 : ℝ))) ≤
      A^(1/2+ε) * (2+ε⁻¹)^2 := by
  let f : ℕ → ℝ := fun q => (q.divisors.card : ℝ) * (q : ℝ)^(-1-ε)
  have hs : Summable f := SinglePrimeMoment.divisor_rpow_summable hε
  have hsn := hs.comp_injective (Subtype.val_injective (p:=fun q : ℕ => 0 < q ∧ N∣q))
  have hterm (q : Modulus N) (hq : q ∈ S) :
      (q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ)) ≤ A^(1/2+ε)*f q.val := by
    have hq0 : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1
    have he : (q.val : ℝ)^(-(1/2 : ℝ)) =
        (q.val : ℝ)^(1/2+ε)*(q.val : ℝ)^(-1-ε) := by
      rw [← Real.rpow_add hq0]
      congr 1
      ring
    rw [he]
    have hp := Real.rpow_le_rpow hq0.le (hcut q hq) (show 0 ≤ 1/2+ε by linarith)
    simpa only [f, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
        (Real.rpow_nonneg hq0.le (-1-ε))
  calc
    _ ≤ ∑ q ∈ S, A^(1/2+ε)*f q.val := Finset.sum_le_sum hterm
    _ = A^(1/2+ε)*∑ q ∈ S, f q.val := (Finset.mul_sum _ _ _).symm
    _ ≤ A^(1/2+ε)*∑' q : Modulus N, f q.val :=
      mul_le_mul_of_nonneg_left (hsn.sum_le_tsum S (fun _ _ => by dsimp [f]; positivity)) (by positivity)
    _ ≤ A^(1/2+ε)*∑' q : ℕ, f q := mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj hs (fun _ => by dsimp [f]; positivity) Subtype.val_injective)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (SinglePrimeMoment.divisor_rpow_tsum_bound hε) (by positivity)

set_option maxHeartbeats 1200000 in
lemma ordinary_geometric_power_bound {N : ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y : ℝ} (hY : 1 ≤ Y) (g : LogTest Y) {B ε : ℝ} (hB : 0 ≤ B)
    (hg : ∀ t, ‖g.profile t‖≤B) (hε : 0 < ε) :
    ‖ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical‖ ≤
      B * Real.sqrt m *
        ((4*Real.pi*Real.sqrt ((n : ℝ)*m)*Real.exp 10)*Y)^(1/2+ε) * (2+ε⁻¹)^2 := by
  let X : ℝ := 4*Real.pi*Real.sqrt ((n : ℝ)*m)
  have hX : 0 < X := by dsimp [X]; positivity
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  let hn0 : (n : ℤ)≠0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ)≠0 := by exact_mod_cast hm.ne'
  let hl := div_pos (Real.exp_pos (-10)) hY0
  let S := ordinaryPhysicalModuli N hn0 hm0 hl
  have hcut (q : Modulus N) (hq : q∈S) : (q.val : ℝ) ≤ (X*Real.exp 10)*Y := by
    have h := (mem_ordinaryPhysicalModuli_iff hn0 hm0 hl q).mp hq
    change Real.exp (-10)/Y ≤ ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q at h
    have he : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q = X/q.val := by
      simp only [ordinaryPhysicalArgument, Int.natAbs_natCast, X]
    rw [he] at h
    have hq0 : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1
    have hc := (div_le_div_iff₀ hY0 hq0).mp h
    have he10 : Real.exp (-10)*Real.exp 10=1 := by rw [← Real.exp_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hc (Real.exp_pos 10).le]
  have hterm (q : Modulus N) (hq : q∈S) :
      ‖star (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
        ((1/(q.val : ℝ) : ℝ) • g.physical (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q))‖ ≤
      B*Real.sqrt m*((q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ))) := by
    have hq0 : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1
    have harg := ordinaryPhysicalArgument_pos hn0 hm0 q
    have hp : ‖g.physical (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q)‖≤B := by
      simpa only [LogTest.physical, if_pos harg] using hg (Real.log (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q))
    have hK := norm_kloostermanSum_le_seed q.val n m hm
    rw [kloostermanSum_eq_project] at hK
    simp only [Int.cast_natCast] at hK
    rw [norm_mul, norm_star, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hq0)]
    apply (mul_le_mul hK (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) (by positivity)).trans_eq
    have he : Real.sqrt q.val/(q.val : ℝ) = (q.val : ℝ)^(-(1/2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (q.val : ℝ)^(1/2 : ℝ)/(q.val : ℝ) = (q.val : ℝ)^(1/2 : ℝ)/(q.val : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
        _ = (q.val : ℝ)^((1/2 : ℝ)-1) := (Real.rpow_sub hq0 _ _).symm
        _ = _ := by norm_num
    calc
      _ = B*Real.sqrt m*((q.val.divisors.card : ℝ)*(Real.sqrt q.val/(q.val : ℝ))) := by ring
      _ = _ := by rw [he]
  unfold ordinaryPhysicalGeometricSum
  simp only [Int.cast_natCast]
  calc
    _ ≤ ∑ q ∈ S, B*Real.sqrt m*((q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ))) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (B*Real.sqrt m)*∑ q ∈ S, (q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (B*Real.sqrt m)*(((X*Real.exp 10)*Y)^(1/2+ε)*(2+ε⁻¹)^2) :=
      mul_le_mul_of_nonneg_left (truncated_divisor_half_sum S (by positivity) hε hcut) (by positivity)
    _ = _ := by dsimp only [X]; ring

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Selberg/PowerComparison.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open Filter
open scoped Topology

lemma power_log_contradiction {a b c C D : ℝ} (ha : 0 < a) (hab : b < a) (hc : 0 < c)
    (h : ∀ᶠ Y : ℝ in atTop, c*Y^a ≤ C*Y^b+D*(1+Real.log (2*Y))) : False := by
  have hp : Tendsto (fun Y : ℝ => Y^b/Y^a) atTop (𝓝 0) := by
    have hh := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [← Real.rpow_sub hY]
    congr 1
    ring
  have hi : Tendsto (fun Y : ℝ => 1/Y^a) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop ha).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    rw [Real.rpow_neg hY,one_div]
  have hl := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hlim : Tendsto (fun Y : ℝ => (C*Y^b+D*(1+Real.log (2*Y)))/Y^a) atTop (𝓝 0) := by
    have hh := (hp.const_mul C).add (((hi.const_mul (1+Real.log 2)).add hl).const_mul D)
    simp only [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) hY.ne']
    ring
  have hh : c ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with Y hY hY0
    have hpY : 0 < Y^a := Real.rpow_pos_of_pos hY0 a
    exact (le_div_iff₀ hpY).mpr hY
  linarith

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Bessel/FixedExceptional.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries

lemma norm_remainderDeriv_le {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hz : -1 + δ ≤ z.re)
    (hw : 2 * ‖w‖ / δ < 1) :
    ‖remainderDeriv w z‖ ≤ δ⁻¹ * ((2 * ‖w‖ / δ) / (1 - 2 * ‖w‖ / δ)) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖w‖ / δ) hw
  have hmaj := (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left δ⁻¹
  have hs : Summable (fun n : ℕ ↦ ‖termDeriv w z (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_termDeriv_le hδ hz w (n+1)) hmaj
  calc
    _ ≤ ∑' n : ℕ, ‖termDeriv w z (n + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, δ⁻¹ * (2 * ‖w‖ / δ) ^ (n + 1) :=
      hs.tsum_le_tsum (fun n ↦ norm_termDeriv_le hδ hz w (n+1)) hmaj
    _ = _ := by
      rw [tsum_mul_left]
      simp_rw [pow_succ, mul_comm _ (2 * ‖w‖ / δ)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw]
      ring

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries Erdos287.BesselOrder Erdos287.BesselTransform
open MeasureTheory Set Filter
open scoped Topology

lemma ratio_le_two_mul {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    q / (1 - q) ≤ 2 * q := by
  apply (div_le_iff₀ (by linarith : 0 < 1-q)).mpr
  nlinarith

lemma fixed_remainder_bounds {a x z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hz : -1 + a ≤ z) (hx : 0 ≤ x) (hsmall : x^2 ≤ a^2 / 1000) :
    |realR x z| ≤ 1 / 4 ∧ |deriv (realR x) z| ≤ 1 / 4 ∧
      HasDerivAt (realR x) (deriv (realR x) z) z := by
  have hδ : 0 < a/2 := by positivity
  have hzδ : -1 + a/2 < (z : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  have hq : 0 ≤ x^2/a := by positivity
  have hqa : x^2/a ≤ a/1000 := (div_le_iff₀ ha).mpr (by nlinarith)
  have hqhalf : x^2/a ≤ 1/2 := by linarith
  have hw : 2 * ‖-((x : ℂ)/2)^2‖ / (a/2) = x^2/a := by
    rw [norm_neg, norm_square_argument hx]
    field_simp
    <;> ring
  have hd := hasDerivAt_remainder hδ (w := -((x : ℂ)/2)^2)
    (by rw [hw]; linarith) hzδ
  have hdr : HasDerivAt (realR x) (remainderDeriv (-((x : ℂ)/2)^2) z).re z := by
    change HasDerivAt (fun y : ℝ ↦ (remainder (-((x : ℂ)/2)^2) (y : ℂ)).re) _ z
    exact hd.real_of_complex
  have hqR : ‖-((x : ℂ)/2)^2‖ / (a/2) = x^2/(2*a) := by
    rw [norm_neg, norm_square_argument hx]
    field_simp
    <;> ring
  have hRratio : x^2/(2*a) ≤ 1/2 := by
    rw [show x^2/(2*a) = (x^2/a)/2 by ring]
    linarith
  have hR := norm_remainder_le hδ hzδ.le (by rw [hqR]; linarith)
  rw [hqR] at hR
  have hRb : |realR x z| ≤ 1/4 := by
    have h := (Complex.abs_re_le_norm (R x z)).trans
      (hR.trans (ratio_le_two_mul (by positivity) hRratio))
    change |realR x z| ≤ 2*(x^2/(2*a)) at h
    have he : 2*(x^2/(2*a)) = x^2/a := by ring
    rw [he] at h
    linarith
  have hD := norm_remainderDeriv_le hδ hzδ.le (by rw [hw]; linarith)
  rw [hw] at hD
  have hDb : |deriv (realR x) z| ≤ 1/4 := by
    rw [hdr.deriv]
    have h := (Complex.abs_re_le_norm _).trans
      (hD.trans (mul_le_mul_of_nonneg_left (ratio_le_two_mul hq hqhalf) (by positivity)))
    have he : (a/2)⁻¹ * (2*(x^2/a)) = 4*x^2/a^2 := by field_simp; ring
    rw [he] at h
    have hh : 4*x^2/a^2 ≤ 1/4 := (div_le_iff₀ (sq_pos_of_pos ha)).mpr (by nlinarith)
    exact h.trans hh
  exact ⟨hRb, hDb, hdr.differentiableAt.hasDerivAt⟩

lemma besselJ_eq_ofReal_full {x z : ℝ} (hx : 0 ≤ x) (hz : -1 < z) :
    Complex.besselJ z x = (J x z : ℂ) := by
  rw [besselJ_eq_prefactor_mul_remainder (by simpa using hz)]
  change ((x : ℂ)/2)^(z : ℂ) / Complex.Gamma ((z : ℂ)+1) * (1+R x z) = _
  rw [R_eq_ofReal]
  have hpow := Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity) z
  push_cast at hpow
  rw [← hpow]
  simp only [J, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]

lemma exp_logJ_fixed {a x z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : -1+a ≤ z)
    (hx : 0 < x) (hsmall : x^2 ≤ a^2/1000) : Real.exp (logJ x z) = J x z := by
  have hR := (fixed_remainder_bounds ha ha1 hz hx.le hsmall).1
  have hRpos : 0 < 1 + realR x z := by have h := (abs_le.mp hR).1; linarith
  rw [logJ, Real.exp_add, Real.exp_sub, logGamma, Real.exp_log
    (Real.Gamma_pos_of_pos (by linarith)), Real.exp_log hRpos]
  rw [J, Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm z (Real.log (x/2))]

lemma hasDerivAt_logJ_fixed {a x z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : -1+a ≤ z)
    (hx : 0 < x) (hsmall : x^2 ≤ a^2/1000) :
    HasDerivAt (logJ x)
      (Real.log (x/2) - psi (z+1) + deriv (realR x) z / (1+realR x z)) z := by
  have hR := fixed_remainder_bounds ha ha1 hz hx.le hsmall
  have hRpos : 0 < 1 + realR x z := by have h := (abs_le.mp hR.1).1; linarith
  have hg := (differentiableAt_logGamma (s:=z+1) (by linarith)).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hl := ((hR.2.2.const_add 1).log hRpos.ne')
  change HasDerivAt (fun y : ℝ ↦ y*Real.log (x/2)-logGamma (y+1)+Real.log (1+realR x y)) _ z
  convert! (((hasDerivAt_id z).mul_const (Real.log (x/2))).sub hg).add hl using 1
  simp [psi]

lemma fixed_J_order_comparison {r x : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) (hx : 0 < x)
    (hsmall : x^2 ≤ (1-2*r)^2/1000)
    (hlog : Real.log (x/2) ≤ -(|psi (1-2*r)|+2)) :
    J x (2*r) ≤ Real.exp (-2*r)*J x (-2*r) := by
  let a := 1-2*r
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hder (z : ℝ) (hz : z ∈ Icc (-2*r) (2*r)) : deriv (logJ x) z ≤ -1/2 := by
    have hza : -1+a ≤ z := by dsimp [a]; linarith [hz.1]
    rw [(hasDerivAt_logJ_fixed ha ha1 hza hx hsmall).deriv]
    have hR := fixed_remainder_bounds ha ha1 hza hx.le hsmall
    have hRpos : 0 < 1+realR x z := by have h := (abs_le.mp hR.1).1; linarith
    have hslope : deriv (realR x) z / (1+realR x z) ≤ 1/2 := by
      apply (div_le_iff₀ hRpos).mpr
      have hl := (abs_le.mp hR.1).1
      have hd := (abs_le.mp hR.2.1).2
      linarith
    have hpsi := monotoneOn_psi (show a ∈ Ioi 0 from ha)
      (show z+1 ∈ Ioi 0 by change 0 < z+1; linarith) (by linarith : a ≤ z+1)
    have hab := neg_abs_le (psi a)
    dsimp [a] at hpsi hab
    linarith
  have hmono : AntitoneOn (fun z : ℝ ↦ logJ x z+z/2) (Icc (-2*r) (2*r)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · intro z hz
      have hz' : -1+a ≤ z := by dsimp [a]; linarith [hz.1]
      exact (((hasDerivAt_logJ_fixed ha ha1 hz' hx hsmall).add
        ((hasDerivAt_id z).div_const 2)).continuousAt).continuousWithinAt
    · intro z hz
      have hz' : -1+a ≤ z := by dsimp [a]; linarith [(interior_subset hz).1]
      exact ((hasDerivAt_logJ_fixed ha ha1 hz' hx hsmall).add
        ((hasDerivAt_id z).div_const 2)).hasDerivWithinAt
    · intro z hz
      have h := hder z (interior_subset hz)
      have hz' : -1+a ≤ z := by dsimp [a]; linarith [(interior_subset hz).1]
      rw [(hasDerivAt_logJ_fixed ha ha1 hz' hx hsmall).deriv] at h
      linarith
  have hh := hmono (show -2*r ∈ Icc (-2*r) (2*r) by constructor <;> linarith)
    (show 2*r ∈ Icc (-2*r) (2*r) by constructor <;> linarith) (by linarith : -2*r ≤ 2*r)
  have he := Real.exp_le_exp.mpr (show logJ x (2*r) ≤ -2*r+logJ x (-2*r) by linarith)
  rw [Real.exp_add, exp_logJ_fixed ha ha1 (by dsimp [a]; linarith) hx hsmall,
    exp_logJ_fixed ha ha1 (by dsimp [a]; linarith) hx hsmall] at he
  exact he

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries Erdos287.BesselOrder Erdos287.BesselTransform
open MeasureTheory Set Filter
open scoped Topology

lemma sin_exceptional_pos_full {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) :
    0 < Real.sin (Real.pi*r) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma cos_exceptional_pos_full {r : ℝ} (hr : 0 ≤ r) (hrhalf : r < 1/2) :
    0 < Real.cos (Real.pi*r) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

lemma sameSignKernel_exceptional_full {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hrhalf : r < 1/2) :
    sameSignKernel ((r : ℂ)*Complex.I) x =
      (-(Real.pi/(2*Real.sin (Real.pi*r)))*(J x (-2*r)-J x (2*r)) : ℝ) := by
  have hord₁ : 2*Complex.I*((r : ℂ)*Complex.I) = ((-2*r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2*Complex.I*((r : ℂ)*Complex.I) = ((2*r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ)*((r : ℂ)*Complex.I)) =
      (Real.sin (Real.pi*r) : ℂ)*Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi*r) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (sin_exceptional_pos_full hr hrhalf).ne'
  have ht0 : (r : ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
  rw [sameSignKernel, if_neg ht0, hord₁, hord₂, hsinh,
    besselJ_eq_ofReal_full hx.le (by linarith : -1 < -2*r),
    besselJ_eq_ofReal_full hx.le (by linarith : -1 < 2*r)]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma fixed_J_order_difference_lower {r x : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) (hx : 0 < x)
    (hsmall : x^2 ≤ (1-2*r)^2/1000)
    (hlog : Real.log (x/2) ≤ -(|psi (1-2*r)|+2)) :
    r*(2/x)^(2*r)/(2*Real.Gamma (1-2*r)) ≤ J x (-2*r)-J x (2*r) := by
  let a := 1-2*r
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hR := (fixed_remainder_bounds ha ha1 (show -1+a ≤ -2*r by dsimp [a]; linarith) hx.le hsmall).1
  have hpow : (x/2)^(-2*r) = (2/x)^(2*r) := by
    rw [show -2*r = -(2*r) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hJ : (2/x)^(2*r)/(2*Real.Gamma a) ≤ J x (-2*r) := by
    rw [J, hpow]
    rw [show -2*r+1 = a by dsimp [a]; ring]
    have hRl := (abs_le.mp hR).1
    have hp := Real.rpow_nonneg (show 0 ≤ 2/x by positivity) (2*r)
    apply (div_le_iff₀ (mul_pos (by norm_num) hG)).mpr
    field_simp [hG.ne']
    have hRl' : -(1/4 : ℝ) ≤ realR x (-(2*r)) := by simpa only [neg_mul] using hRl
    nlinarith
  have hcomp := fixed_J_order_comparison hr hrhalf hx hsmall hlog
  have he : r ≤ 1-Real.exp (-2*r) := by
    have hlin := Real.add_one_le_exp (2*r)
    have hp : 0 < 1+2*r := by linarith
    have hi : Real.exp (-2*r) ≤ 1/(1+2*r) := by
      rw [show -2*r = -(2*r) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hp (by linarith)
    have hq : 1/(1+2*r) ≤ 1-r := (div_le_iff₀ hp).mpr (by nlinarith)
    linarith
  have hp : 0 ≤ (2/x)^(2*r)/(2*Real.Gamma a) := by positivity
  have hm := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 1-Real.exp (-2*r) by linarith)
  have hm' := mul_le_mul_of_nonneg_left he hp
  calc
    r*(2/x)^(2*r)/(2*Real.Gamma a) = ((2/x)^(2*r)/(2*Real.Gamma a))*r := by ring
    _ ≤ ((2/x)^(2*r)/(2*Real.Gamma a))*(1-Real.exp (-2*r)) := hm'
    _ ≤ J x (-2*r)*(1-Real.exp (-2*r)) := hm
    _ ≤ J x (-2*r)-J x (2*r) := by linarith

lemma exists_fixed_kernel_lower {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x, 0 < x → x ≤ x₀ →
      (2/x)^(2*r)/(8*Real.Gamma (1-2*r)) ≤ -(sameSignKernel ((r : ℂ)*Complex.I) x).re := by
  let a := 1-2*r
  let C := |psi a|+2
  let x₀ := min (a/100) (2*Real.exp (-C))
  have ha : 0 < a := by dsimp [a]; linarith
  have hx₀ : 0 < x₀ := lt_min (by positivity) (by positivity)
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx hxx
  have hsmall : x^2 ≤ a^2/1000 := by
    have h := hxx.trans (min_le_left _ _)
    have hs := sq_le_sq₀ hx.le (show 0 ≤ a/100 by positivity) |>.mpr h
    nlinarith
  have hlog : Real.log (x/2) ≤ -C := by
    have h := hxx.trans (min_le_right _ _)
    have hh := Real.log_le_log (show 0 < x/2 by positivity) (show x/2 ≤ Real.exp (-C) by linarith)
    simpa only [Real.log_exp] using hh
  have hdiff := fixed_J_order_difference_lower hr hrhalf hx hsmall hlog
  have hs := sin_exceptional_pos_full hr hrhalf
  have hcoef : 0 < Real.pi/(2*Real.sin (Real.pi*r)) := by positivity
  have hc : (1/2 : ℝ) ≤ Real.pi/(2*Real.sin (Real.pi*r))*r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.sin (Real.pi*r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi*r by positivity)]
  rw [sameSignKernel_exceptional_full hx hr hrhalf, Complex.ofReal_re]
  have hm := mul_le_mul_of_nonneg_left hdiff hcoef.le
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hp := Real.rpow_nonneg (show 0 ≤ 2/x by positivity) (2*r)
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ (2/x)^(2*r)/(2*Real.Gamma a) by positivity)
  change (2/x)^(2*r)/(8*Real.Gamma a) ≤ _
  calc
    (2/x)^(2*r)/(8*Real.Gamma a) = (1/4)*((2/x)^(2*r)/(2*Real.Gamma a)) := by ring
    _ ≤ (1/2)*((2/x)^(2*r)/(2*Real.Gamma a)) := by
      nlinarith [div_nonneg hp (show 0 ≤ 2*Real.Gamma a by positivity)]
    _ ≤ (Real.pi/(2*Real.sin (Real.pi*r)))*r*((2/x)^(2*r)/(2*Real.Gamma a)) := hh
    _ = (Real.pi/(2*Real.sin (Real.pi*r)))*(r*(2/x)^(2*r)/(2*Real.Gamma a)) := by ring
    _ ≤ (Real.pi/(2*Real.sin (Real.pi*r)))*(J x (-2*r)-J x (2*r)) := hm
    _ = _ := by ring

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries Erdos287.BesselOrder Erdos287.BesselTransform
open MeasureTheory Set Filter
open scoped Topology

lemma eventually_source_transform_lower {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y,
      c*Y^(2*r) ≤
        -(Erdos287.BesselTransform.sameSignTransform (sourceLogTest Y hY).physical
          ((r : ℂ)*Complex.I)/(Real.cos (Real.pi*r) : ℂ)).re := by
  obtain ⟨x₀,hx₀,hkernel⟩ := exists_fixed_kernel_lower hr hrhalf
  let c := 1/(8*Real.Gamma (1-2*r))
  have hΓ : 0 < Real.Gamma (1-2*r) := Real.Gamma_pos_of_pos (by linarith)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2/x₀)] with Y hYY
  intro hY
  let g := sourceLogTest Y hY
  have hmass : (∫ u : ℝ, (g.profile u).re)=1 := by
    change (∫ u : ℝ, logDensity (u+Real.log (1000*Y)))=1
    rw [integral_add_right_eq_self, integral_logDensity]
  have hi := integrable_sameSignKernel_nonzero g
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero)
  have hlo : c*Y^(2*r) ≤
      -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re := by
    calc
      _ = ∫ u : ℝ, (c*Y^(2*r))*(g.profile u).re := by rw [integral_const_mul,hmass,mul_one]
      _ ≤ ∫ u : ℝ, -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re := by
        apply integral_mono (g.integrable.re.const_mul _) hi.re.neg
        intro u
        change (c*Y^(2*r))*(g.profile u).re ≤ -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re
        by_cases hu : g.profile u=0
        · simp only [hu,Complex.zero_re,mul_zero,neg_zero,le_refl]
        · have hp : phi Y (Real.exp u)≠0 := by
            simp only [phi,ite_eq_left (Real.exp_pos u),Real.log_exp]
            change logDensity (u+Real.log (1000*Y))≠0
            intro hh
            apply hu
            simp only [g,sourceLogTest,hh,Complex.ofReal_zero]
          have hsupport := phi_support_small hY hp
          have hYx : Y*Real.exp u ≤ 2 := by linarith [hsupport.2.2.2]
          have hxcut : Real.exp u ≤ x₀ := by
            have hY0 : 0 < Y := by linarith
            have hYY' := (div_le_iff₀ hx₀).mp hYY
            nlinarith
          have hk := hkernel (Real.exp u) (Real.exp_pos u) hxcut
          have hpow := Real.rpow_le_rpow (show 0 ≤ Y by linarith)
            ((le_div_iff₀ (Real.exp_pos u)).mpr hYx) (show 0 ≤ 2*r by linarith)
          have hscale : c*Y^(2*r) ≤ (2/Real.exp u)^(2*r)/(8*Real.Gamma (1-2*r)) := by
            dsimp [c]
            simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ 8*Real.Gamma (1-2*r))
          have h := mul_le_mul_of_nonneg_right (hscale.trans hk)
            (logDensity_nonneg (u+Real.log (1000*Y)))
          simpa only [g,sourceLogTest,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
            mul_zero,sub_zero,neg_mul] using h
      _ = _ := by
        rw [integral_neg,sameSignTransform_eq_logIntegral]
        exact congrArg Neg.neg (integral_re hi)
  rw [Complex.div_ofReal_re,← neg_div]
  apply hlo.trans
  apply (le_div_iff₀ (cos_exceptional_pos_full hr.le hrhalf)).mpr
  have hn : 0 ≤ -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re :=
    (by positivity : 0 ≤ c*Y^(2*r)).trans hlo
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi*r)) hn

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Selberg/FullPacket.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open SpectralGap.FullBand BesselTransform
open scoped Topology Classical

set_option maxHeartbeats 1200000 in
abbrev BadIndex {N : ℕ} (hN : 0 < N) :=
  Fin (Module.finrank ℂ (SmallBandCompactness.surfaceBandSpace hN (3/16)))

set_option maxHeartbeats 1200000 in
def badEigenvalue {N : ℕ} (hN : 0 < N) (i : BadIndex hN) : ℝ :=
  eigenvalues hN (by norm_num : (0 : ℝ) ≤ 3/16) (by norm_num : (3/16 : ℝ) < 1/4) i

set_option maxHeartbeats 1200000 in
def badEigenvalueSet {N : ℕ} (hN : 0 < N) : Finset ℝ := Finset.univ.image (badEigenvalue hN)

set_option maxHeartbeats 1200000 in
lemma badEigenvalue_mem {N : ℕ} (hN : 0 < N) (i : BadIndex hN) :
    badEigenvalue hN i ∈ Icc (0 : ℝ) (3/16) :=
  eigenvalues_mem_Icc hN (by norm_num) (by norm_num) i

set_option maxHeartbeats 1200000 in
lemma badPacket_spectral_projection {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (badEigenvalueSet hN : Set ℝ) (Finset.measurableSet _)
      (surfaceSpectralProjection hN (Icc 0 (3/16)) measurableSet_Icc u) =
      surfaceSpectralProjection hN (Icc 0 (3/16)) measurableSet_Icc u := by
  rw [finite_expansion hN (by norm_num) (by norm_num),map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,projection_eigengraph hN (badEigenvalue_mem hN i).1 _
    (eigenbasis_graph hN (by norm_num) (by norm_num) i)]
  have hm : badEigenvalue hN i ∈ (badEigenvalueSet hN : Set ℝ) := by
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [ite_eq_left hm]

set_option maxHeartbeats 1200000 in
lemma badBand_measure_finite_support {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (3/16)), e ∈ (badEigenvalueSet hN : Set ℝ) := by
  let P := surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
  have hsub : Ioo (0 : ℝ) (3/16) ⊆ Icc (0 : ℝ) (3/16) := fun _ he => ⟨he.1.le,he.2.le⟩
  have hfix : surfaceSpectralProjection hN (Icc 0 (3/16)) measurableSet_Icc (P u)=P u := by
    have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
      (surfaceSpectralProjection_inter hN (Icc 0 (3/16)) (Ioo 0 (3/16)) measurableSet_Icc measurableSet_Ioo)
    simpa only [inter_eq_right.mpr hsub,mul_apply_eq_comp,P] using hh.symm
  have hS := badPacket_spectral_projection hN (P u)
  rw [hfix] at hS
  have h := surfaceSpectralMeasure_fixed_projection_ae hN (badEigenvalueSet hN : Set ℝ)
    (Finset.measurableSet _) (P u) hS
  simpa only [P,surfaceSpectralMeasure_projection] using h

set_option maxHeartbeats 1200000 in
lemma eventually_badPacket_multiplier_nonnegative {N : ℕ} (hN : 0 < N) :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re := by
  have hi (i : BadIndex hN) : ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re := by
    by_cases hp : 0 < badEigenvalue hN i
    · let r := Real.sqrt (1/4-badEigenvalue hN i)
      have hmem := badEigenvalue_mem hN i
      have htop := hmem.2
      have hpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hs : r^2=1/4-badEigenvalue hN i := Real.sq_sqrt (by linarith)
      have hhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4-badEigenvalue hN i)]
      obtain ⟨c,hc,he⟩ := ClassicalDI.Bessel.eventually_source_transform_lower hpos hhalf
      filter_upwards [he] with Y hYe
      intro hY _
      rw [sameSignPositiveMultiplier,ite_eq_right (by linarith [hmem.2] : ¬1/4 ≤ badEigenvalue hN i)]
      exact (mul_nonneg hc.le (Real.rpow_nonneg (by linarith : 0 ≤ Y) (2*r))).trans (hYe hY)
    · exact Filter.Eventually.of_forall (fun _ _ hh => False.elim (hp hh))
  have hh := (Filter.eventually_all.mpr hi)
  filter_upwards [hh] with Y hY
  intro hY' i hp
  exact hY i hY' hp

end
end Erdos287.ClassicalDI.Selberg

namespace Erdos287.ClassicalDI.Selberg
set_option maxHeartbeats 1200000 in
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

set_option maxHeartbeats 1200000 in
lemma badBand_multiplier_nonnegative_of_packet {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {Y : ℝ} (hY : 1 ≤ Y)
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re) :
    ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (3/16)),
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  filter_upwards [badBand_measure_finite_support hN u,ae_restrict_mem measurableSet_Ioo] with e he heB
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp he
  rw [← hei]
  exact hpacket i (by rw [hei]; exact heB.1)

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Selberg/NativeIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1200000 in
lemma sameSignPositiveMultiplier_integrable (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : H)
    (hinv : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM u))
    (hpos : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ)) :
    Integrable (fun t : spectrum ℝ M => sameSignPositiveMultiplier g (t : ℝ))
      (scalarMeasure M hM u) := by
  let p := operatorCoordinate M
  let f (j : ℕ) := diTestProfile p (cutoffVolterraSource g (zero_lt_one.trans_le hY) (j : ℝ))
  let F (t : spectrum ℝ M) := 2*sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2*spectralOrder (t : ℝ))
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g (zero_lt_one.trans_le hY))*Real.pi
  have hlim : ∀ᵐ t ∂scalarMeasure M hM u, Tendsto (fun j : ℕ => f j t) atTop (𝓝 (F t)) := by
    filter_upwards [hpos] with t ht
    exact (diTestProfile_cutoffVolterraSource_pointwise p g (zero_lt_one.trans_le hY) t ht).comp
      tendsto_natCast_atTop_atTop
  have hFm : AEStronglyMeasurable F (scalarMeasure M hM u) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (f j).continuous.aestronglyMeasurable) hlim
  have hFb : ∀ᵐ t ∂scalarMeasure M hM u, ‖F t‖ ≤ C*(1+(t : ℝ)⁻¹) := by
    filter_upwards [hpos,hlim] with t ht hlimt
    apply le_of_tendsto hlimt.norm
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact norm_diTestProfile_cutoffVolterraSource p g (zero_lt_one.trans_le hY)
      (by exact_mod_cast (zero_lt_one.trans_le hj) : 0 < (j : ℝ)) t ht
  have hFi : Integrable F (scalarMeasure M hM u) :=
    (((integrable_const (1 : ℝ)).add hinv).const_mul C).mono' hFm hFb
  apply hFi.neg.congr
  filter_upwards [hpos] with t ht
  dsimp only [F,Pi.neg_apply]
  rw [sameSignSource_eq_neg_positiveMultiplier g hY ht,neg_neg]

end Generic

set_option maxHeartbeats 1200000 in
lemma bandRadialCoefficient_nAtive_integrable {N : ℕ} (hN : 0 < N) {U : ℝ} (hU : 0 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (n : ℤ) (hn : n≠0) :
    Integrable (fun e : ℝ => sameSignPositiveMultiplier g e)
      (surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn)) := by
  rw [← surface_band_realScalarMeasure hN U _ (bandRadialCoefficient_projection hN U n hn)
    (bandLaplacian_isSelfAdjoint hN U)]
  delta realScalarMeasure
  apply (MeasurableEmbedding.subtype_coe ((show MeasurableSet (spectrum ℝ (bandLaplacian hN U)) from (spectrum.isClosed _).measurableSet))).integrable_map_iff.mpr
  exact sameSignPositiveMultiplier_integrable _ _ g hY _
    (bandRadialCoefficient_scalar_inverse_moment hN hU n hn)
    (bandRadialCoefficient_scalar_positive hN U n hn)

set_option maxHeartbeats 1200000 in
lemma sameSignOrdinaryMaassBandPairing_re {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) {n : ℕ} (hn : 0 < n) :
    (sameSignOrdinaryMaassBandPairing hN U g n n hn hn).re =
      ∫ e : ℝ, (sameSignPositiveMultiplier g e).re
        ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')) := by
  rw [sameSignOrdinaryMaassBandPairing,spectrumMatrixSpectralIntegral_self_re]
  rw [← surface_band_realScalarMeasure hN U _ (bandRadialCoefficient_projection hN U _ _)
    (bandLaplacian_isSelfAdjoint hN U)]
  delta realScalarMeasure
  exact ((MeasurableEmbedding.subtype_coe ((show MeasurableSet (spectrum ℝ (bandLaplacian hN U)) from (spectrum.isClosed _).measurableSet))).integral_map (fun e : ℝ => (sameSignPositiveMultiplier g e).re)).symm

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Selberg/TraceEstimates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000 in
lemma nAtive_regular_multiplier_bound {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {e : ℝ} (he : 1/4 ≤ e) :
    ‖sameSignPositiveMultiplier g e‖ ≤
      (Real.exp 200*(1+Real.log (2*Y))*derivativeBudget g)*decayingRegularSurfaceWeight e := by
  rw [sameSignPositiveMultiplier,ite_eq_left he,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := div_le_div_of_nonneg_right (sameSignTransform_real_upper g hY
    (t:=Real.sqrt (e-1/4))) (Real.cosh_pos (Real.pi*Real.sqrt (e-1/4))).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  ring

set_option maxHeartbeats 1200000 in
lemma singleton_decaying_regular_mass {N : ℕ} (hN : 0 < N) (U : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ e in Icc (1/4 : ℝ) U, decayingRegularSurfaceWeight e
      ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))) ≤
      Real.exp 301000*(1+(n : ℝ)/N) := by
  let I : Finset ℤ := {(n : ℤ)}
  have hI : ∀ m∈I, m≠0 := by
    intro m hm
    have he : m=(n : ℤ) := Finset.mem_singleton.mp hm
    rw [he]
    exact_mod_cast hn.ne'
  have hb : ∀ m∈I, (m.natAbs : ℝ) ≤ 2*(n : ℝ) := by
    intro m hm
    have he : m=(n : ℤ) := Finset.mem_singleton.mp hm
    rw [he,Int.natAbs_natCast]
    norm_cast
    omega
  have h := fixed_regular_decaying_surface_large_sieve hN U I (fun _=>1) (by exact_mod_cast hn : 0 < (n : ℝ)) hI hb
  simp only [map_one] at h
  rw [bandCoefficientVector_singleton hN U _ (by exact_mod_cast hn.ne') hI] at h
  simpa only [I,Finset.sum_singleton,norm_one,one_pow,mul_one] using h

set_option maxHeartbeats 1200000 in
lemma nAtive_regular_integral_abs_bound {N : ℕ} (hN : 0 < N) {U : ℝ} (hU : 0 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) :
    |∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re
      ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))| ≤
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N) := by
  let μ := surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))
  let C := Real.exp 200*(1+Real.log (2*Y))*derivativeBudget g
  have hC : 0 ≤ C := by dsimp [C]; have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2*Y); have hD := derivativeBudget_nonneg g; positivity
  have hi := (bandRadialCoefficient_nAtive_integrable hN hU g hY (n : ℤ) (by exact_mod_cast hn.ne')).re
  have hiD := integrable_decayingRegularSurfaceWeight μ
  calc
    _ ≤ ∫ e in Icc (1/4 : ℝ) U, |(sameSignPositiveMultiplier g e).re| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ e in Icc (1/4 : ℝ) U, C*decayingRegularSurfaceWeight e ∂μ := by
      apply setIntegral_mono_on hi.abs.integrableOn (hiD.const_mul C).integrableOn measurableSet_Icc
      intro e he
      exact (Complex.abs_re_le_norm _).trans (nAtive_regular_multiplier_bound g hY he.1)
    _ = C*(∫ e in Icc (1/4 : ℝ) U, decayingRegularSurfaceWeight e ∂μ) := integral_const_mul _ _
    _ ≤ C*(Real.exp 301000*(1+(n : ℝ)/N)) :=
      mul_le_mul_of_nonneg_left (singleton_decaying_regular_mass hN U hn) hC
    _ = _ := by
      dsimp [C]
      rw [show Real.exp (301200 : ℝ)=Real.exp 200*Real.exp 301000 by rw [← Real.exp_add]; norm_num]
      ring

set_option maxHeartbeats 1200000 in
lemma nAtive_holomorphic_abs_bound {N : ℕ} [NeZero N] {Y : ℝ} (g : LogTest Y)
    {n : ℕ} (hn : 0 < n) :
    ‖neumannHolomorphicSpectrum g N n n‖ ≤ 400*derivativeBudget g*(1+(n : ℝ)/N) := by
  have h := neumannHolomorphicSpectrum_bilinear_bound (N:=N) g ({n} : Finset ℕ) (fun _=>1) (fun _=>1)
    (by exact_mod_cast hn : 0 < (n : ℝ))
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; exact hn)
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; norm_cast; omega)
  simpa only [Finset.sum_singleton,map_one,mul_one,one_mul,norm_one,one_pow,Real.sqrt_one] using h

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Selberg/TraceLower.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1600000 in
lemma radial_positive_support {N : ℕ} (hN : 0 < N) (U : ℝ) (n : ℤ) (hn : n≠0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn), e ∈ Ioc 0 U := by
  have hb := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 U) measurableSet_Icc _
    (bandRadialCoefficient_projection hN U n hn)
  have hz : ∀ᵐ e ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn), e≠0 := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using
      TauCetiPort.Smooth.bandRadialCoefficient_zero_spectral_mass hN U n hn
  filter_upwards [hb,hz] with e he hn
  exact ⟨lt_of_le_of_ne he.1 (Ne.symm hn),he.2⟩

set_option maxHeartbeats 1600000 in
lemma source_good_exceptional_nonnegative {Y e : ℝ} (hY : 1 ≤ Y)
    (he : e∈Ico (3/16 : ℝ) (1/4)) :
    0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  have hlow := he.1
  have hhigh := he.2
  let r := Real.sqrt (1/4-e)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1/4 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by nlinarith⟩
  have h := ClassicalDI.Bessel.sourceExceptionalWeight_coercive Y hY hr hr'
  rw [ClassicalDI.Bessel.sourceExceptionalWeight_apply Y hY hr hr'] at h
  rw [sameSignPositiveMultiplier,ite_eq_right (not_le_of_gt hhigh)]
  exact (by positivity : 0 ≤ Y^(2*r)/16).trans h

set_option maxHeartbeats 1600000 in
lemma source_exceptional_nonnegative_of_packet {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {Y : ℝ} (hY : 1 ≤ Y)
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re) :
    ∀ᵐ e ∂(surfaceSpectralMeasure hN u).restrict (Ioo 0 (1/4)),
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) e).re := by
  have hB := (ae_restrict_iff' measurableSet_Ioo).mp
    (badBand_multiplier_nonnegative_of_packet hN u hY hpacket)
  filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem measurableSet_Ioo] with e he heExc
  by_cases h : e < 3/16
  · exact he ⟨heExc.1,h⟩
  · exact source_good_exceptional_nonnegative hY ⟨le_of_not_gt h,heExc.2⟩

set_option maxHeartbeats 1600000 in
lemma source_atom_quadratic_lower {N : ℕ} (hN : 0 < N) {U Y lam c r : ℝ}
    (hU : 1/4 ≤ U) (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) (hlam : lam∈Ioo (0 : ℝ) (3/16))
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re)
    (hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re) :
    c*Y^(2*r)*(surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))).real {lam} ≤
      -(sameSignOrdinaryMaassBandPairing hN U (sourceLogTest Y hY) n n hn hn).re +
        Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) := by
  let g := sourceLogTest Y hY
  let z := bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')
  let μ := surfaceSpectralMeasure hN z
  let F : ℝ → ℝ := fun e => -(sameSignPositiveMultiplier g e).re
  have hi : Integrable F μ :=
    (bandRadialCoefficient_nAtive_integrable hN (by linarith) g hY _ (by exact_mod_cast hn.ne')).re.neg
  have hexc := source_exceptional_nonnegative_of_packet hN z hY hpacket
  have hsub : ({lam} : Set ℝ) ⊆ Ioo 0 (1/4) := by
    intro e he
    rw [mem_singleton_iff.mp he]
    exact ⟨hlam.1,by linarith [hlam.2]⟩
  have hAtom : c*Y^(2*r)*μ.real {lam} ≤ ∫ e in Ioo (0 : ℝ) (1/4), F e ∂μ := by
    calc
      _ ≤ F lam*μ.real {lam} := mul_le_mul_of_nonneg_right hlower measureReal_nonneg
      _ = ∫ e in ({lam} : Set ℝ), F e ∂μ := by
        rw [integral_singleton]
        simp only [Measure.real,smul_eq_mul]
        ring
      _ ≤ _ := setIntegral_mono_set hi.integrableOn hexc (Filter.Eventually.of_forall (fun _ he => hsub he))
  have hpartition : (∫ e, F e ∂μ) =
      (∫ e in Ioo (0 : ℝ) (1/4), F e ∂μ)+(∫ e in Icc (1/4 : ℝ) U, F e ∂μ) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) (1/4)) (Icc (1/4 : ℝ) U) := by
      apply disjoint_left.mpr
      intro e he hR
      exact (not_le_of_gt he.2) hR.1
    have hunion : Ioo (0 : ℝ) (1/4) ∪ Icc (1/4 : ℝ) U = Ioc 0 U := by
      ext e
      constructor
      · rintro (he|he)
        · exact ⟨he.1,he.2.le.trans hU⟩
        · exact ⟨by linarith [he.1],he.2⟩
      · intro he
        by_cases h : e < 1/4
        · exact Or.inl ⟨he.1,h⟩
        · exact Or.inr ⟨le_of_not_gt h,he.2⟩
    rw [← setIntegral_union hdisj measurableSet_Icc hi.integrableOn hi.integrableOn,hunion]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [radial_positive_support hN U (n : ℤ) (by exact_mod_cast hn.ne')] with e he
    exact (indicator_of_mem he F).symm
  have hR := nAtive_regular_integral_abs_bound hN (U:=U) (by linarith) g hY hn
  have hR' : -(∫ e in Icc (1/4 : ℝ) U, F e ∂μ) ≤
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N) := by
    rw [show (∫ e in Icc (1/4 : ℝ) U, F e ∂μ) =
      -(∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re ∂μ) from integral_neg _]
    have h := le_abs_self (∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re ∂μ)
    simpa only [neg_neg] using h.trans hR
  rw [sameSignOrdinaryMaassBandPairing_re]
  have htotal : -(∫ e, (sameSignPositiveMultiplier g e).re ∂μ) = ∫ e, F e ∂μ := (integral_neg _).symm
  change c*Y^(2*r)*μ.real {lam} ≤ -(∫ e, (sameSignPositiveMultiplier g e).re ∂μ)+_
  rw [htotal,hpartition]
  linarith

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Selberg/RadialExclusion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology

set_option maxHeartbeats 1600000 in
lemma source_profile_norm_le (Y : ℝ) (hY : 1 ≤ Y) (u : ℝ) :
    ‖(sourceLogTest Y hY).profile u‖ ≤ 68 := by
  simpa only [sourceLogTest,Complex.norm_real,Real.norm_eq_abs,iteratedDeriv_zero,Nat.zero_add,pow_one] using
    BesselOrder.logDensity_derivative_bound 0 (by omega) (u+Real.log (1000*Y))

set_option maxHeartbeats 1600000 in
lemma source_atom_geometric_lower {N : ℕ} [NeZero N] (hN : 0 < N)
    {Y lam c r : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) (hlam : lam∈Ioo (0 : ℝ) (3/16))
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re)
    (hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re) :
    c*Y^(2*r)*(surfaceSpectralMeasure hN (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam} ≤
      ‖ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(n : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (sourceLogTest Y hY).physical‖ +
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) +
        400*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) := by
  let g := sourceLogTest Y hY
  let R := Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N)
  let H := 400*derivativeBudget g*(1+(n : ℝ)/N)
  let G := ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(n : ℤ)) N
    (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical
  have ht := (nAtive_sameSign_ordinary_trace hN hn hn g hY)
  have hlim : Tendsto (fun j : ℕ =>
      (neumannHolomorphicSpectrum g N n n-sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n n hn hn).re+R+H)
      atTop (𝓝 (G.re+R+H)) :=
    (((Complex.continuous_re.tendsto _).comp ht).add_const R).add_const H
  have hlimBound : c*Y^(2*r)*(surfaceSpectralMeasure hN
      (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam} ≤ G.re+R+H := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ha := source_atom_quadratic_lower hN (by linarith : (1/4 : ℝ) ≤ j) hY hn hlam hpacket hlower
    rw [radial_atom_mass_nested hN (by linarith : (3/16 : ℝ) ≤ j)
      ⟨hlam.1.le,hlam.2.le⟩ (n : ℤ) (by exact_mod_cast hn.ne')] at ha
    have hH := (neg_le_abs (neumannHolomorphicSpectrum g N n n).re).trans
      ((Complex.abs_re_le_norm _).trans (nAtive_holomorphic_abs_bound g hn))
    simp only [Complex.sub_re]
    change _ ≤ -(sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n n hn hn).re+R at ha
    change -(neumannHolomorphicSpectrum g N n n).re ≤ H at hH
    linarith
  exact hlimBound.trans (by have h := Complex.re_le_norm G; linarith)

set_option maxHeartbeats 1600000 in
lemma source_error_budget {N n : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 1 ≤ Y) :
    Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) +
      400*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) ≤
      ((Real.exp 301200+400)*10000000000000*(1+(n : ℝ)/N))*(1+Real.log (2*Y)) := by
  let D := derivativeBudget (sourceLogTest Y hY)
  let L := 1+Real.log (2*Y)
  have hD : 0 ≤ D := derivativeBudget_nonneg _
  have hL : 1 ≤ L := by have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2*Y); dsimp [L]; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hDb := sourceLogTest_derivativeBudget Y hY
  calc
    _ ≤ Real.exp 301200*L*D*(1+(n : ℝ)/N)+400*L*D*(1+(n : ℝ)/N) := by
      gcongr
      linarith [hL]
    _ = (Real.exp 301200+400)*D*(1+(n : ℝ)/N)*L := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
lemma positive_radial_small_atom_mass_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam∈Ioo (0 : ℝ) (3/16)) :
    (surfaceSpectralMeasure hN (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam}=0 := by
  let w := (surfaceSpectralMeasure hN (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam}
  apply le_antisymm _ measureReal_nonneg
  by_contra hw
  have hwpos : 0 < w := lt_of_not_ge hw
  let r := Real.sqrt (1/4-lam)
  have hlamlo := hlam.1
  have hlamhi := hlam.2
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r^2=1/4-lam := Real.sq_sqrt (by linarith)
  have hrhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4-lam)]
  have hrquarter : 1/4 < r := by nlinarith [Real.sqrt_nonneg (1/4-lam)]
  obtain ⟨c,hc,hcY⟩ := ClassicalDI.Bessel.eventually_source_transform_lower hrpos hrhalf
  let ε := r-1/4
  have hε : 0 < ε := sub_pos.mpr hrquarter
  let A := 4*Real.pi*Real.sqrt ((n : ℝ)*n)*Real.exp 10
  let C := 68*Real.sqrt n*A^(1/2+ε)*(2+ε⁻¹)^2
  let D := (Real.exp 301200+400)*10000000000000*(1+(n : ℝ)/N)
  have hgrowth : ∀ᶠ Y : ℝ in atTop, (c*w)*Y^(2*r) ≤ C*Y^(1/2+ε)+D*(1+Real.log (2*Y)) := by
    filter_upwards [hcY,eventually_badPacket_multiplier_nonnegative hN,eventually_ge_atTop (1 : ℝ)] with Y hcY hpY hY
    have hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re := by
      rw [sameSignPositiveMultiplier,ite_eq_right (by linarith : ¬1/4 ≤ lam)]
      exact hcY hY
    have hs := source_atom_geometric_lower hN hY hn hlam (hpY hY) hlower
    have hgeom := ordinary_geometric_power_bound (N:=N) hn hn hY (sourceLogTest Y hY)
      (by norm_num : (0 : ℝ) ≤ 68) (source_profile_norm_le Y hY) hε
    have hA : 0 ≤ A := by dsimp [A]; positivity
    rw [Real.mul_rpow hA (by linarith : 0 ≤ Y)] at hgeom
    have he := source_error_budget (n:=n) hN hY
    change _ ≤ (68*Real.sqrt n)*(A^(1/2+ε)*Y^(1/2+ε))*(2+ε⁻¹)^2 at hgeom
    change _ ≤ D*(1+Real.log (2*Y)) at he
    change c*Y^(2*r)*w ≤ _ at hs
    calc
      (c*w)*Y^(2*r) = c*Y^(2*r)*w := by ring
      _ ≤ _ := hs
      _ ≤ C*Y^(1/2+ε)+D*(1+Real.log (2*Y)) := by
        have hh := add_le_add hgeom he
        dsimp [C]
        linarith
  exact power_log_contradiction (by linarith : 0 < 2*r) (by dsimp [ε]; linarith : 1/2+ε < 2*r)
    (mul_pos hc hwpos) hgrowth

set_option maxHeartbeats 1600000 in
lemma positive_radial_small_atom_projection_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam∈Ioo (0 : ℝ) (3/16)) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))=0 := by
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [surfaceSpectralProjection_norm_sq,positive_radial_small_atom_mass_zero hN hn hlam]

set_option maxHeartbeats 1600000 in
lemma positive_radial_badBand_projection_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))=0 := by
  apply projection_zero_of_atoms hN (by norm_num : (0 : ℝ) ≤ 3/16) (by norm_num : (3/16 : ℝ) < 1/4)
    _ measurableSet_Ioo (fun _ he => ⟨he.1.le,he.2.le⟩)
  intro lam hlam
  exact positive_radial_small_atom_projection_zero hN hn hlam

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/Selberg/Gap.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe SpectralResolution
open MaassPoincare.Conjugation
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1600000 in
lemma surface_projection_commute {N : ℕ} (hN : 0 < N) (B C : Set ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN C hC u) =
      surfaceSpectralProjection hN C hC (surfaceSpectralProjection hN B hB u) := by
  change (surfaceSpectralProjection hN B hB*surfaceSpectralProjection hN C hC) u =
    (surfaceSpectralProjection hN C hC*surfaceSpectralProjection hN B hB) u
  rw [← surfaceSpectralProjection_inter,← surfaceSpectralProjection_inter]
  simp only [inter_comm]

set_option maxHeartbeats 1600000 in
lemma positive_radial_badBand_projection_zero_all_bands {N : ℕ} [NeZero N] (hN : 0 < N)
    (U : ℝ) {n : ℕ} (hn : 0 < n) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))=0 := by
  have hzero := positive_radial_badBand_projection_zero hN hn
  have hsub : Ioo (0 : ℝ) (3/16) ⊆ Icc (0 : ℝ) (3/16) := fun _ h => ⟨h.1.le,h.2.le⟩
  rcases le_total (3/16 : ℝ) U with hTU|hUT
  · have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) =>
        A (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')))
      (surfaceSpectralProjection_inter hN (Ioo 0 (3/16)) (Icc 0 (3/16)) measurableSet_Ioo measurableSet_Icc)
    simp only [inter_eq_left.mpr hsub,mul_apply_eq_comp,
      bandRadialCoefficient_nested hN hTU (n : ℤ) (by exact_mod_cast hn.ne'),hzero] at hh
    exact hh
  · rw [← bandRadialCoefficient_nested hN hUT (n : ℤ) (by exact_mod_cast hn.ne'),
      surface_projection_commute hN (Ioo 0 (3/16)) (Icc 0 U) measurableSet_Ioo measurableSet_Icc,
      hzero,map_zero]

set_option maxHeartbeats 1600000 in
lemma positive_integer_radial_badBand_projection_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    (U : ℝ) (n : ℤ) (hn : 0 < n) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN U n hn.ne')=0 := by
  lift n to ℕ using hn.le
  exact positive_radial_badBand_projection_zero_all_bands hN U (by exact_mod_cast hn)

set_option maxHeartbeats 1600000 in
theorem bandRadialCoefficient_badBand_projection_eq_zero {N : ℕ} (hN : 0 < N)
    (U : ℝ) (n : ℤ) (hn : n≠0) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN U n hn)=0 := by
  letI : NeZero N := ⟨hN.ne'⟩
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have h := bandRadialCoefficient_conjugate hN U (-n) (neg_ne_zero.mpr hn)
    have h' : bandRadialCoefficient hN U n hn = conjugate (bandRadialCoefficient hN U (-n) (neg_ne_zero.mpr hn)) := by
      simpa only [neg_neg] using h
    rw [h',surfaceSpectralProjection_conjugate,
      positive_integer_radial_badBand_projection_zero hN U (-n) (neg_pos.mpr hneg)]
    exact conjugate_zero
  · exact positive_integer_radial_badBand_projection_zero hN U n hpos

set_option maxHeartbeats 1600000 in
theorem surface_eigengraph_selberg {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℂ 2 (quotientArea N)) (hu : u≠0)
    (hg : (u,(lam : ℂ) • u)∈(surfaceLaplacian hN).graph) : 3/16 ≤ lam := by
  by_contra h
  apply hu
  exact bad_eigengraph_eq_zero_of_radial hN ⟨hlam,lt_of_not_ge h⟩ u hg
    (fun n hn => bandRadialCoefficient_badBand_projection_eq_zero hN (3/16) n hn)

set_option maxHeartbeats 1600000 in
theorem surface_badBand_projection_eq_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo u=0 := by
  apply projection_zero_of_atoms hN (by norm_num : (0 : ℝ) ≤ 3/16) (by norm_num : (3/16 : ℝ) < 1/4)
    _ measurableSet_Ioo (fun _ he => ⟨he.1.le,he.2.le⟩) u
  intro lam hlam
  by_contra hu
  have h := surface_eigengraph_selberg hN hlam.1 _ hu
    (SpectralGap.surfaceSpectralProjection_singleton_graph hN lam u)
  linarith [hlam.2]

set_option maxHeartbeats 1600000 in
lemma surfaceMeasure_null_of_projection_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (B : Set ℝ) (hB : MeasurableSet B)
    (hu : surfaceSpectralProjection hN B hB u=0) : surfaceSpectralMeasure hN u B=0 := by
  have hh := surfaceSpectralProjection_inner hN B hB u
  rw [hu,inner_zero_right] at hh
  have hr : (surfaceSpectralMeasure hN u).real B=0 := Complex.ofReal_injective hh.symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr

set_option maxHeartbeats 1600000 in
lemma bandCoefficientVector_zero_atom {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n∈I,n≠0) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandCoefficientVector hN U I a hn0)=0 := by
  simp only [bandCoefficientVector,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro n hn
  rw [TauCetiPort.Smooth.zero_projection_bandRadialCoefficient,smul_zero]

set_option maxHeartbeats 1600000 in
theorem bandCoefficientVector_surface_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n∈I,n≠0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0), e∈Icc (3/16) T := by
  let z := bandCoefficientVector hN T I a hn0
  have hzero : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e∉({0} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using surfaceMeasure_null_of_projection_zero hN z {0}
      (measurableSet_singleton 0) (bandCoefficientVector_zero_atom hN T I a hn0)
  have hbad : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e∉Ioo (0 : ℝ) (3/16) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using surfaceMeasure_null_of_projection_zero hN z _ measurableSet_Ioo
      (surface_badBand_projection_eq_zero hN z)
  have hband := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 T) measurableSet_Icc z
    (bandCoefficientVector_projection hN T I a hn0)
  filter_upwards [hzero,hbad,hband] with e he hgap heT
  have he0 : e≠0 := by simpa only [mem_singleton_iff] using he
  have hep : 0 < e := lt_of_le_of_ne heT.1 (Ne.symm he0)
  exact ⟨le_of_not_gt (fun h => hgap ⟨hep,h⟩),heT.2⟩

set_option maxHeartbeats 1600000 in
theorem bandCoefficientVector_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n∈I,n≠0) :
    ∀ᵐ e : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T)
      (bandLaplacian_isSelfAdjoint hN T) (bandCoefficientVector hN T I a hn0), (e : ℝ)∈Icc (3/16) T := by
  have hs : ∀ᵐ e ∂realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandCoefficientVector hN T I a hn0), e∈Icc (3/16) T := by
    have he : realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandCoefficientVector hN T I a hn0) =
        surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0) :=
      surface_band_realScalarMeasure hN T _ (bandCoefficientVector_projection hN T I a hn0)
        (bandLaplacian_isSelfAdjoint hN T)
    rw [he]
    exact bandCoefficientVector_surface_selberg_support hN T I a hn0
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hs

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/ClassicalDI/CorrectedBound/Profile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform


set_option maxHeartbeats 1200000 in
def clippedExceptionalParameter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) : C(spectrum ℝ R, Icc (0 : ℝ) (1 / 4)) :=
  ⟨fun r => ⟨min (1 / 4) (Real.sqrt (1 / 4 - r.val)),
    ⟨le_min (by norm_num) (Real.sqrt_nonneg _), min_le_left _ _⟩⟩, by fun_prop⟩

set_option maxHeartbeats 1200000 in
def sameSignExceptionalProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  ⟨fun r => sameSignTransform g.physical
      (((clippedExceptionalParameter (bandLaplacian hN T) r).val : ℂ) * Complex.I) /
    (Real.cos (Real.pi * (clippedExceptionalParameter (bandLaplacian hN T) r).val) : ℂ),
    ((Bessel.continuous_sameSignTransform_exceptional g hY).comp
      (clippedExceptionalParameter (bandLaplacian hN T)).continuous).div (by fun_prop)
        (fun r => Complex.ofReal_ne_zero.mpr (ne_of_gt
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
            (Bessel.exceptional_cos_half
              (clippedExceptionalParameter (bandLaplacian hN T) r).property.1
              (clippedExceptionalParameter (bandLaplacian hN T) r).property.2))))⟩

set_option maxHeartbeats 1200000 in
theorem sameSignExceptionalProfile_apply {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ∈ Selberg.exceptionalSpectralBand) :
    sameSignExceptionalProfile hN T g hY r =
      sameSignTransform g.physical ((Real.sqrt (1 / 4 - r.val) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) := by
  simp only [sameSignExceptionalProfile, ContinuousMap.coe_mk, clippedExceptionalParameter,
    min_eq_right (Selberg.exceptionalSpectralBand_parameter hr).2]

set_option maxHeartbeats 1200000 in
theorem sameSignExceptionalProfile_upper {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN T))
    (hr : r.val ∈ Selberg.exceptionalSpectralBand) :
    ‖sameSignExceptionalProfile hN T g hY r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := Selberg.exceptionalSpectralBand_parameter hr
  have hc := Bessel.exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖sameSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := sameSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero,
        one_pow, div_one, Real.rpow_zero, mul_one] using hh
    · exact Bessel.sameSignTransform_exceptional_upper g hY
        (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [sameSignExceptionalProfile_apply hN T g hY r hr, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

set_option maxHeartbeats 1200000 in
theorem oppositeRegularProfile_exceptional_upper {N : ℕ} (hN : 0 < N) (T : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN T)) (hr : r.val ∈ Selberg.exceptionalSpectralBand) :
    ‖oppositeRegularProfile hN T g r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := Selberg.exceptionalSpectralBand_parameter hr
  have hc := Bessel.exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖oppositeSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := oppositeSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero,
        one_pow, div_one, Real.rpow_zero, mul_one] using hh
    · exact Bessel.oppositeSignTransform_exceptional_upper g hY
        (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [SpectralProbe.oppositeRegularProfile_exceptional_apply hN T g (by linarith)
    r hr.2 hc0.ne', norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedMaassBand.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology


set_option maxHeartbeats 1200000 in
def sameSignMixedMaassBandPairing {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
    (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
    (fun t => sameSignPositiveMultiplier g (t : ℝ))
    (CuspTransport.unitary w hu
      (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
    (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne'))

set_option maxHeartbeats 1200000 in
lemma sameSignMixedSourceMatrix_eq_neg {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (fun t => 2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder (t : ℝ)))
      (CuspTransport.unitary w hu
        (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
      (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne')) =
      -sameSignMixedMaassBandPairing w hu hv U g n m hn hm := by
  let hN := Nat.mul_pos hu hv
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ := bandRadialCoefficient_scalar_positive hN U (m : ℤ) hm0
  have h₂ := bandRadialCoefficient_scalar_positive hN U (n : ℤ) hn0
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U)
    _ (bandRadialCoefficient_projection hN U (m : ℤ) hm0)
  change scalarMeasure (bandLaplacian hN U) _
      (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0)) =
    scalarMeasure (bandLaplacian hN U) _ (bandRadialCoefficient hN U (m : ℤ) hm0) at hmeasure
  have hpos : ∀ᵐ t : spectrum ℝ (bandLaplacian hN U)
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0)), 0 < (t : ℝ) := by
    rw [hmeasure]
    exact h₁
  have he := sameSignSource_matrix_eq_negativeDI (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) g hY
    (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0))
    (bandRadialCoefficient hN U (n : ℤ) hn0) hpos h₂
  exact he.trans (spectrumMatrixSpectralIntegral_neg (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) (fun t => sameSignPositiveMultiplier g (t : ℝ)) _ _)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedMatrixTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
theorem nAtive_sameSign_mixed_source_matrix_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => spectrumMatrixSpectralIntegral
      (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (by exact_mod_cast hm.ne')))
      (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (by exact_mod_cast hn.ne')))
      atTop (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  classical
  let hu0 : 0 < u := by omega
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnI : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hn0
  have hmI : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hm0
  have hnP : (0 : ℝ) < n := by exact_mod_cast hn
  have hmP : (0 : ℝ) < m := by exact_mod_cast hm
  have hboundn : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have hboundm : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have ht := sameSignSource_mixedMatrixPairing_tendsto_of_source_trace w hu0 hv g hY
    {(m : ℤ)} {(n : ℤ)} (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn
    (fun R : ℝ => mixedPhysicalGeometricSum hu0 hv hn0 hm0 (Real.exp_pos (-2 * R))
      (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q)
    (fun R hR => by
      simpa only [mixedDiBandPairing, map_one,
        bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
        bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using
          nAtiveDI_mixed_sameSign_source_cutoff_trace w hu hv
            (by exact_mod_cast hn : (0 : ℤ) < n) (by exact_mod_cast hm : (0 : ℤ) < m) g hY hR)
    (mixed_source_geometry_tendsto hu0 hv hn hm g hY)
  simpa only [sameSignSourceMixedMatrixPairing, map_one,
    bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
    bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using ht

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMixedTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare
  SpectralResolution SpectralProbe BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
theorem nAtive_sameSign_mixed_trace {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => mixedNeumannHolomorphicSpectrum w (by omega : 0 < u) g n m -
      sameSignMixedMaassBandPairing w (by omega : 0 < u) hv (j : ℝ) g n m hn hm) atTop
      (𝓝 (mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (by omega : 0 < u) hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
          (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical)) := by
  let hu0 : 0 < u := by omega
  have ht := (nAtive_sameSign_mixed_source_matrix_trace w hu hv hn hm g
    (zero_lt_one.trans_le hY)).const_add (mixedNeumannHolomorphicSpectrum w hu0 g n m)
  simp_rw [sameSignMixedSourceMatrix_eq_neg w hu0 hv _ g hY n m hn hm] at ht
  rw [mixed_neumann_complement_geometry_eq w hu hv g (zero_lt_one.trans_le hY) hn hm] at ht
  have hc (a b : ℂ) : a + (b - a) = b := by ring
  rw [hc] at ht
  simpa only [sub_eq_add_neg] using ht

end

end Erdos287.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainBridgeHol.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory Set Sieve
open scoped ComplexConjugate

theorem bHolPerWeight : HolPerWeight specModel := by
  refine ⟨1000, by norm_num, ?_⟩
  intro R P k I a hR hP hI
  have hl2 : 0 ≤ l2 I a := Finset.sum_nonneg fun _ _ => by positivity
  change repoHol R I a k ≤ _
  unfold repoHol
  split_ifs with h
  · obtain ⟨hR0, hk2, -⟩ := h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    haveI : NeZero R := ⟨hR0.ne'⟩
    have hinj : Set.InjOn Int.toNat (I : Set ℤ) := by
      intro x hx y hy hxy
      have h1 := (hI x hx).1
      have h2 := (hI y hy).1
      omega
    have hsum : ∀ f : ℕ → ℂ, ∑ n ∈ I, a n * f n.toNat = ∑ n ∈ I.image Int.toNat, a (n : ℤ) * f n := by
      intro f
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Int.toNat_of_nonneg (hI x hx).1.le]
    have hl2J : l2 I a = ∑ n ∈ I.image Int.toNat, ‖a (n : ℤ)‖ ^ 2 := by
      unfold l2
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Int.toNat_of_nonneg (hI x hx).1.le]
    have hJpos : ∀ n ∈ I.image Int.toNat, 0 < n := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      have := (hI x hx).1
      omega
    have hJP : ∀ n ∈ I.image Int.toNat, (n : ℝ) ≤ 2 * P := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      have h2 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
        have h3 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (hI x hx).1.le
        exact_mod_cast h3
      rw [h2]
      exact (hI x hx).2
    have key := Erdos287.HolomorphicPoincare.fixed_holomorphic_full_spectrum (N := R) (k := k')
      (I.image Int.toNat) (fun n => a (n : ℤ)) hP hJpos hJP
    have hfac : ((k' + 2 - 1 : ℕ) : ℝ) * ((k' + 2 - 2).factorial : ℝ) = ((k' + 1).factorial : ℝ) := by
      rw [show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega, Nat.factorial_succ,
        Nat.cast_mul]
    have htsum : (∑' i : (Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (k' + 2)).index,
        ‖∑ n ∈ I, a n * Erdos287.HolomorphicPoincare.spectralCoefficient
          ((Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (k' + 2)).forms i) n.toNat‖ ^ 2) =
        ∑' i : (Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (k' + 2)).index,
          ‖∑ n ∈ I.image Int.toNat, a (n : ℤ) * Erdos287.HolomorphicSieve.normalizedCoefficient
            ((Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (k' + 2)).forms i) n‖ ^ 2 := by
      refine tsum_congr fun i => ?_
      rw [hsum]
      simp only [Erdos287.HolomorphicPoincare.spectralCoefficient_eq_normalizedCoefficient]
    rw [hfac, htsum, hl2J]
    refine key.trans ?_
    have hS : 0 ≤ ∑ n ∈ I.image Int.toNat, ‖a (n : ℤ)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hPR : 0 ≤ 1 + P / R := by positivity
    have h1 : (1000 : ℝ) * ((k' + 2 : ℕ) : ℝ) ≤ 1000 * (((k' + 2 : ℕ) : ℝ) + 1) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hPR) hS
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity)) hl2

lemma repoHol_single (R m w : ℕ) (hR : 0 < R) (hm : 0 < m) (hw : 1 ≤ w) :
    repoHol R {(m : ℤ)} one (2 * w) = ((2 * w - 1 : ℕ) : ℝ) * Exc.specPet R m w := by
  haveI : NeZero R := ⟨hR.ne'⟩
  unfold repoHol Exc.specPet
  rw [dif_pos (show 0 < R ∧ 2 ≤ 2 * w ∧ Even (2 * w) from ⟨hR, by omega, even_two_mul w⟩), dif_pos hR]
  simp only [Finset.sum_singleton, one, one_mul, Int.toNat_natCast]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have he := Erdos287.HolomorphicPoincare.spectralCoefficient_normalization
    ((Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (2 * w)).forms i) hm hm
    ((2 * w - 2).factorial : ℝ)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Complex.mul_conj', Complex.mul_conj', div_self hm0, Real.one_rpow] at he
  have he' : ((2 * w - 2).factorial : ℝ) *
      ‖Erdos287.HolomorphicPoincare.spectralCoefficient
        ((Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (2 * w)).forms i) m‖ ^ 2 =
      Exc.repoPetScale w m *
        ‖Erdos287.HolomorphicSieve.qCoefficient
          ((Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R (2 * w)).forms i) m‖ ^ 2 := by
    unfold Exc.repoPetScale
    apply Complex.ofReal_injective
    push_cast at he ⊢
    linear_combination he
  rw [mul_assoc, he']

theorem bHolPerWeightFixed : HolPerWeightFixed specModel := by
  intro δ hδ
  obtain ⟨K, hK, hb⟩ := Exc.fixedIndexHolo Exc.repoSpecData Exc.b_petDiag δ hδ
  refine ⟨K, hK, ?_⟩
  intro R m k hR hm
  have hF0 : 0 ≤ ((R : ℝ) * m) ^ δ * (1 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) := by positivity
  change repoHol R {(m : ℤ)} one k ≤ _
  by_cases h : 0 < R ∧ 2 ≤ k ∧ Even k
  · obtain ⟨-, hk2, hke⟩ := h
    obtain ⟨w, rfl⟩ := hke.two_dvd
    have hw : 1 ≤ w := by omega
    rw [repoHol_single R m w hR hm hw]
    obtain ⟨hp0, hle⟩ := hb R m w hR hm hw
    change 0 ≤ Exc.specPet R m w at hp0
    change Exc.specPet R m w ≤
      K * (((R : ℝ) * m) ^ δ * (1 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R)) at hle
    have hc : ((2 * w - 1 : ℕ) : ℝ) ≤ ((2 * w : ℕ) : ℝ) + 1 := by
      have : 2 * w - 1 ≤ 2 * w := Nat.sub_le _ _
      have : ((2 * w - 1 : ℕ) : ℝ) ≤ ((2 * w : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc ((2 * w - 1 : ℕ) : ℝ) * Exc.specPet R m w
        ≤ (((2 * w : ℕ) : ℝ) + 1) *
            (K * (((R : ℝ) * m) ^ δ * (1 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R))) :=
          mul_le_mul hc hle hp0 (by positivity)
      _ = _ := by ring
  · unfold repoHol
    rw [dif_neg h]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK.le (by positivity)) (by positivity)) (by positivity)

lemma traceB {N w : ℕ} [NeZero N] (B : Erdos287.HolomorphicPoincare.NativeSpectralBasis N (2 * w))
    (hw : 1 ≤ w) (I : Finset ℤ) (a : ℤ → ℂ) (hI : ∀ n ∈ I, 0 < n) :
    ((2 * w - 2).factorial : ℂ) * ∑' i : B.index,
      (((‖∑ n ∈ I, a n * Erdos287.HolomorphicPoincare.spectralCoefficient (B.forms i) n.toNat‖ ^ 2 : ℝ))
        : ℂ) =
      ((l2 I a : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I ^ (2 * w) * ∑ m ∈ I, ∑ n ∈ I,
        a m * star (a n) *
        ∑' c : ℕ, if 0 < c ∧ N ∣ c then
          klS m n c / (c : ℂ) *
            Complex.besselJ ((2 * w - 1 : ℕ) : ℂ) ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)
        else 0 := by
  have hpos : ∀ n ∈ I, 0 < n.toNat := fun n hn => by have := hI n hn; omega
  have hcastZ : ∀ n ∈ I, ((n.toNat : ℕ) : ℤ) = n := fun n hn => Int.toNat_of_nonneg (hI n hn).le
  have hcast : ∀ n ∈ I, ((n.toNat : ℕ) : ℝ) = (n : ℝ) := fun n hn => by
    have h3 := hcastZ n hn
    exact_mod_cast h3

  have hA : ∀ i : B.index, ((2 * w - 2).factorial : ℂ) *
      (((‖∑ n ∈ I, a n * Erdos287.HolomorphicPoincare.spectralCoefficient (B.forms i) n.toNat‖ ^ 2 : ℝ))
        : ℂ) =
      ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * (((2 * w - 2).factorial : ℂ) *
        (Erdos287.HolomorphicPoincare.spectralCoefficient (B.forms i) m.toNat *
          conj (Erdos287.HolomorphicPoincare.spectralCoefficient (B.forms i) n.toNat))) := by
    intro i
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul]
    simp only [starRingEnd_apply]
    ring
  have hsum := hasSum_sum fun m (hm : m ∈ I) => hasSum_sum fun n (hn : n ∈ I) =>
    (B.hasSum_normalized_petersson_trace hw (hpos m hm) (hpos n hn)).mul_left (a m * star (a n))
  rw [← tsum_mul_left, tsum_congr hA, hsum.tsum_eq]

  have hX : ∀ m ∈ I, ∀ n ∈ I, (∑' q : Erdos287.MaassPoincare.Modulus N,
      Erdos287.MaassPoincare.kloostermanSum q.val ((m.toNat : ℕ) : ℤ) ((n.toNat : ℕ) : ℤ) *
        Erdos287.HolomorphicPoincare.normalizedBesselKernel (2 * w) ((m.toNat : ℕ) : ℝ)
          ((n.toNat : ℕ) : ℝ) ((q.val : ℕ) : ℝ)) =
      2 * (Real.pi : ℂ) * Complex.I ^ (2 * w) * ∑' c : ℕ, if 0 < c ∧ N ∣ c then
          klS m n c / (c : ℂ) *
            Complex.besselJ ((2 * w - 1 : ℕ) : ℂ) ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)
        else 0 := by
    intro m hm n hn
    rw [hcastZ m hm, hcastZ n hn, hcast m hm, hcast n hn]
    have hpt : ∀ q : Erdos287.MaassPoincare.Modulus N,
        Erdos287.MaassPoincare.kloostermanSum q.val m n *
          Erdos287.HolomorphicPoincare.normalizedBesselKernel (2 * w) (m : ℝ) (n : ℝ) ((q.val : ℕ) : ℝ) =
        2 * (Real.pi : ℂ) * Complex.I ^ (2 * w) *
          (fun c : ℕ => klS m n c / (c : ℂ) *
            Complex.besselJ ((2 * w - 1 : ℕ) : ℂ)
              ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)) q.val := by
      intro q
      have hK : Erdos287.MaassPoincare.kloostermanSum q.val m n = klS m n q.val := by
        unfold klS
        rw [dif_neg q.property.1.ne']
        rfl
      rw [hK]
      unfold Erdos287.HolomorphicPoincare.normalizedBesselKernel
      rw [Even.neg_pow (even_two_mul w)]
      have h2 : ((2 * Real.pi / ((q.val : ℕ) : ℝ) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) / ((q.val : ℕ) : ℂ) := by
        push_cast
        ring
      rw [h2]
      ring
    rw [tsum_congr hpt, tsum_mul_left]
    congr 1
    refine (tsum_subtype {c : ℕ | 0 < c ∧ N ∣ c} (fun c : ℕ => klS m n c / (c : ℂ) *
      Complex.besselJ ((2 * w - 1 : ℕ) : ℂ)
        ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ))).trans ?_
    refine tsum_congr fun c => ?_
    by_cases hc : 0 < c ∧ N ∣ c
    · rw [Set.indicator_of_mem (show c ∈ {c : ℕ | 0 < c ∧ N ∣ c} from hc), if_pos hc]
    · rw [Set.indicator_of_notMem (show c ∉ {c : ℕ | 0 < c ∧ N ∣ c} from hc), if_neg hc]
  have hδ : ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * (if m.toNat = n.toNat then (1 : ℂ) else 0) =
      ((l2 I a : ℝ) : ℂ) := by
    unfold l2
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, mul_one]
      exact Complex.mul_conj' (a m)
    · intro n hn hnm
      rw [if_neg, mul_zero]
      intro h
      apply hnm
      have h1 := hcastZ m hm
      have h2 := hcastZ n hn
      rw [← h1, ← h2, h]
    · intro h
      exact absurd hm h
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hδ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hX m hm n hn]
  ring

lemma repoHol_petersson (M : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (w : ℕ) (hM : 0 < M) (hw : 1 ≤ w)
    (hI : ∀ n ∈ I, 0 < n) :
    ((repoHol M I a (2 * w) : ℝ) : ℂ) = ((2 * w - 1 : ℕ) : ℂ) * (((l2 I a : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I ^ (2 * w) * ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) *
        ∑' c : ℕ, if 0 < c ∧ M ∣ c then
          klS m n c / (c : ℂ) *
            Complex.besselJ ((2 * w - 1 : ℕ) : ℂ) ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)
        else 0) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  rw [← traceB (Erdos287.HolomorphicPoincare.nAtiveSpectralBasis M (2 * w)) hw I a hI]
  unfold repoHol
  rw [dif_pos (show 0 < M ∧ 2 ≤ 2 * w ∧ Even (2 * w) from ⟨hM, by omega, even_two_mul w⟩)]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Complex.ofReal_tsum, mul_assoc]

noncomputable def gTerm (w : ℝ → ℝ) (K M : ℕ) (m n : ℤ) (k c : ℕ) : ℂ :=
  if 0 < c ∧ M ∣ c then
    klS m n c / (c : ℂ) *
      (if Even k ∧ 2 ≤ k then
        ((k - 1 : ℕ) : ℂ) * ((w ((k : ℝ) / K) : ℝ) : ℂ) * Complex.I ^ k *
          Complex.besselJ ((k - 1 : ℕ) : ℂ) ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)
      else 0)
  else 0

lemma gTerm_sum (w : ℝ → ℝ) (K M : ℕ) (m n : ℤ) (c : ℕ) :
    ∑ k ∈ Finset.range (3 * K + 1), gTerm w K M m n k c =
      if 0 < c ∧ M ∣ c then
        klS m n c / (c : ℂ) * psiK w K (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c)
      else 0 := by
  unfold gTerm psiK
  by_cases hc : 0 < c ∧ M ∣ c
  · simp only [if_pos hc]
    rw [Finset.mul_sum]
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma sumBes (M : ℕ) (m n : ℤ) (X : ℝ) (hX : 0 ≤ X) (ν : ℕ) (hν : 2 ≤ ν) (A : ℂ) :
    Summable (fun c : ℕ => if 0 < c ∧ M ∣ c then
      klS m n c / (c : ℂ) * (A * Complex.besselJ (ν : ℂ) ((X / c : ℝ) : ℂ)) else 0) := by
  set B : ℝ := ‖A‖ * ((X / 2) ^ ν / (ν.factorial : ℝ) * Real.exp ((X / 2) ^ 2 / ((ν : ℝ) + 1)))
    with hB
  refine Summable.of_norm_bounded (summable_inv_sq.mul_left B) fun c => ?_
  split_ifs with hc
  · have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc.1
    have hcpos : (0 : ℝ) < c := by linarith
    have hk : ‖klS m n c / (c : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_one_of_le₀ (norm_klS_le m n c) hcpos.le
    have hJ := PLBessel.norm_besselJ_natCast_le ν ((X / c : ℝ) : ℂ)
    have hz : ‖((X / c : ℝ) : ℂ)‖ = X / c := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hz] at hJ
    have hu0 : 0 ≤ 1 / (c : ℝ) := by positivity
    have hu1 : 1 / (c : ℝ) ≤ 1 := by rw [div_le_one hcpos]; exact hc1
    have hxc : X / c / 2 = (X / 2) * (1 / c) := by ring
    have h1 : (X / c / 2) ^ ν ≤ (X / 2) ^ ν * (1 / (c : ℝ)) ^ 2 := by
      rw [hxc, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0 hu1 hν) (by positivity)
    have h3 : X / c / 2 ≤ X / 2 := by
      rw [hxc]
      exact mul_le_of_le_one_right (by positivity) hu1
    have h2 : Real.exp ((X / c / 2) ^ 2 / ((ν : ℝ) + 1)) ≤ Real.exp ((X / 2) ^ 2 / ((ν : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity) h3 2
    have hf : (0 : ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
    have hJ2 : ‖Complex.besselJ (ν : ℂ) ((X / c : ℝ) : ℂ)‖ ≤
        (X / 2) ^ ν / (ν.factorial : ℝ) * Real.exp ((X / 2) ^ 2 / ((ν : ℝ) + 1)) *
          (1 / (c : ℝ)) ^ 2 := by
      refine hJ.trans ?_
      calc (X / c / 2) ^ ν / (ν.factorial : ℝ) * Real.exp ((X / c / 2) ^ 2 / ((ν : ℝ) + 1))
          ≤ (X / 2) ^ ν * (1 / (c : ℝ)) ^ 2 / (ν.factorial : ℝ) *
              Real.exp ((X / 2) ^ 2 / ((ν : ℝ) + 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 hf.le) h2 (by positivity) (by positivity)
        _ = _ := by ring
    rw [norm_mul, norm_mul]
    calc ‖klS m n c / (c : ℂ)‖ * (‖A‖ * ‖Complex.besselJ (ν : ℂ) ((X / c : ℝ) : ℂ)‖)
        ≤ 1 * (‖A‖ * ((X / 2) ^ ν / (ν.factorial : ℝ) * Real.exp ((X / 2) ^ 2 / ((ν : ℝ) + 1)) *
            (1 / (c : ℝ)) ^ 2)) :=
          mul_le_mul hk (mul_le_mul_of_nonneg_left hJ2 (norm_nonneg _)) (by positivity) zero_le_one
      _ = B * (1 / (c : ℝ)) ^ 2 := by rw [hB]; ring
  · rw [norm_zero]
    exact mul_nonneg (by rw [hB]; positivity) (by positivity)

lemma gTerm_summable (w : ℝ → ℝ) (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2)) (K M : ℕ)
    (hK : 5 ≤ K) (m n : ℤ) (k : ℕ) : Summable (gTerm w K M m n k) := by
  by_cases hk : Even k ∧ 2 ≤ k
  · by_cases hk2 : k = 2
    · subst hk2
      have hw0 : w (((2 : ℕ) : ℝ) / K) = 0 := by
        by_contra h
        have h1 := (hsupp (Function.mem_support.mpr h)).1
        have hK5 : (5 : ℝ) ≤ K := by exact_mod_cast hK
        have hKpos : (0 : ℝ) < K := by linarith
        rw [le_div_iff₀ hKpos] at h1
        push_cast at h1
        linarith
      have h0 : gTerm w K M m n 2 = fun _ => 0 := by
        funext c
        simp only [gTerm, hw0, Complex.ofReal_zero, mul_zero, zero_mul, ite_self]
      rw [h0]
      exact summable_zero
    · have h0 : gTerm w K M m n k = fun c : ℕ => if 0 < c ∧ M ∣ c then
          klS m n c / (c : ℂ) * ((((k - 1 : ℕ) : ℂ) * ((w ((k : ℝ) / K) : ℝ) : ℂ) * Complex.I ^ k) *
            Complex.besselJ ((k - 1 : ℕ) : ℂ)
              ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)) else 0 := by
        funext c
        simp only [gTerm, if_pos hk]
      rw [h0]
      have hk4 : 2 ≤ k - 1 := by
        obtain ⟨r, hr⟩ := hk.1
        omega
      exact sumBes M m n _ (by positivity) (k - 1) hk4 _
  · have h0 : gTerm w K M m n k = fun _ => 0 := by
      funext c
      simp only [gTerm, if_neg hk, mul_zero, ite_self]
    rw [h0]
    exact summable_zero

lemma hol_k_id (w : ℝ → ℝ) (M : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (K : ℕ) (hM : 0 < M)
    (hI : ∀ n ∈ I, 0 < n) (k : ℕ) :
    (((w ((k : ℝ) / K) * repoHol M I a k : ℝ)) : ℂ) =
      ((((if Even k ∧ 2 ≤ k then ((k - 1 : ℕ) : ℝ) * w ((k : ℝ) / K) else 0) * l2 I a : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * ∑' c : ℕ, gTerm w K M m n k c := by
  by_cases hk : Even k ∧ 2 ≤ k
  · obtain ⟨w', rfl⟩ := hk.1.two_dvd
    have hw1 : 1 ≤ w' := by omega
    have hP := repoHol_petersson M I a w' hM hw1 hI
    have hT : ∀ m n : ℤ, ∑' c : ℕ, gTerm w K M m n (2 * w') c =
        (((2 * w' - 1 : ℕ) : ℂ) * ((w (((2 * w' : ℕ) : ℝ) / K) : ℝ) : ℂ) * Complex.I ^ (2 * w')) *
          ∑' c : ℕ, if 0 < c ∧ M ∣ c then
            klS m n c / (c : ℂ) *
              Complex.besselJ ((2 * w' - 1 : ℕ) : ℂ)
                ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)
          else 0 := by
      intro m n
      rw [← tsum_mul_left]
      refine tsum_congr fun c => ?_
      unfold gTerm
      rw [if_pos hk]
      split_ifs <;> ring
    have hS : ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * ∑' c : ℕ, gTerm w K M m n (2 * w') c =
        (((2 * w' - 1 : ℕ) : ℂ) * ((w (((2 * w' : ℕ) : ℝ) / K) : ℝ) : ℂ) * Complex.I ^ (2 * w')) *
          ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) *
            ∑' c : ℕ, if 0 < c ∧ M ∣ c then
              klS m n c / (c : ℂ) *
                Complex.besselJ ((2 * w' - 1 : ℕ) : ℂ)
                  ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ)
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hT]
      ring
    rw [hS, if_pos hk]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hP]
    ring
  · have h0 : repoHol M I a k = 0 := by
      unfold repoHol
      rw [dif_neg]
      rintro ⟨-, h2, he⟩
      exact hk ⟨he, h2⟩
    have hg : ∀ m n : ℤ, ∑' c : ℕ, gTerm w K M m n k c = 0 := by
      intro m n
      simp only [gTerm, if_neg hk, mul_zero, ite_self, tsum_zero]
    simp only [h0, hg, if_neg hk, mul_zero, zero_mul, Complex.ofReal_zero, Finset.sum_const_zero,
      (add_zero)]

theorem bHolPeterssonCoherent : HolPeterssonCoherent specModel := by
  intro w hsupp M I a K hM hK hI
  change ∑ k ∈ Finset.range (3 * K + 1), w ((k : ℝ) / K) * repoHol M I a k = _
  have hC : (((∑ k ∈ Finset.range (3 * K + 1), w ((k : ℝ) / K) * repoHol M I a k : ℝ)) : ℂ) =
      ((Dw w K * l2 I a : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) *
          ∑' c : ℕ, if 0 < c ∧ M ∣ c then
            klS m n c / (c : ℂ) * psiK w K (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c)
          else 0 := by
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun k _ => hol_k_id w M I a K hM hI k]
    rw [Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    refine congrArg (fun z : ℂ => 2 * (Real.pi : ℂ) * z) ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum,
      ← Summable.tsum_finsetSum (s := Finset.range (3 * K + 1))
        (fun k _ => gTerm_summable w hsupp K M hK m n k)]
    congr 1
    exact tsum_congr fun c => gTerm_sum w K M m n c
  calc ∑ k ∈ Finset.range (3 * K + 1), w ((k : ℝ) / K) * repoHol M I a k
      = ((((∑ k ∈ Finset.range (3 * K + 1), w ((k : ℝ) / K) * repoHol M I a k : ℝ)) : ℂ)).re :=
        (Complex.ofReal_re _).symm
    _ = _ := by rw [hC, Complex.add_re, Complex.ofReal_re]

end BlueMod.FI
end

