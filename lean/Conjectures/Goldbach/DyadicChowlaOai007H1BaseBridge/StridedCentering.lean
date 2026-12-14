import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedSpectral
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai38
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai39

/-!
Uniform 2^s-strided rough-shift and centering assembly for l = 1, b = 0, E = {2}.
Adapts the quantitative centering pipeline of OpenAI Family 007 (openai/math commit
231fff3d, Apache License 2.0) to use the strided short exponential sum hypothesis
in place of MRT short-interval input, keeping all constants independent of s.
-/

namespace DyadicChowlaOai007
namespace TwoPointCorrelations

open Finset Filter MeasureTheory
open scoped Classical

/-- The uniform 2^s-strided short exponential sum hypothesis at exponent A. -/
def StridedExpHypothesis (A : ℕ) (C_exp L₀ : ℝ) : Prop :=
  ∀ (X L Y : ℝ) (D s : ℕ), L₀ ≤ L → L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) →
    Real.exp (L ^ A) ≤ X → X / 2 ≤ Y → Y ≤ X * Real.exp (200 * L) →
    Real.exp (L ^ ((199 : ℝ) / 200)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ Real.exp (2 * L) →
    ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) → ∀ (θ : ℝ),
    Finset.sum (Finset.Icc 1 ⌊Y⌋₊) (fun v : ℕ =>
      ‖Finset.sum (Finset.Icc 1 D) (fun m : ℕ =>
        ((ArithmeticFunction.liouville (v + 2 ^ s * m) : ℤ) : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (m : ℝ) : ℝ) : ℂ) * Complex.I))‖) ≤
      C_exp * Y * (D : ℝ) * L ^ (-((31 : ℝ) / 100))

/-- Normalized Liouville progression correlation mean. -/
noncomputable def progressionLiouvilleMean (h l b : ℕ) [NeZero l] (X : ℝ) : ℂ :=
  positivePrefix (fun n => progressionSequence liouville l (b : ZMod l) n * liouville (n + h))
    ⌊X⌋₊ / (X : ℂ)

/-- Raw weighted uncut numerical bin. -/
noncomputable def canonicalRawBin (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    canonicalUncutPrefix h l b E W L (numericalBinEligible L η j) ⌊T⌋₊

/-- Strided forward window Fourier polynomial `∑_{1 ≤ m ≤ D} f(v + h m) e(m θ)`. -/
noncomputable def stridedForwardWindowPolynomial (f : ℕ → ℂ) (h D v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial (Icc 1 D) (fun m => (m : ℤ)) (fun m => f (v + h * m))

/-- Strided backward window Fourier polynomial `∑_{1 ≤ a ≤ Q} g(v + h a) e(-a θ)`. -/
noncomputable def stridedBackwardWindowPolynomial (g : ℕ → ℂ) (h Q v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  fourierPolynomial (Icc 1 Q) (fun a => -(a : ℤ)) (fun a => g (v + h * a))

lemma continuous_stridedForwardWindowPolynomial (f : ℕ → ℂ) (h D v : ℕ) :
    Continuous (stridedForwardWindowPolynomial f h D v) :=
  continuous_fourierPolynomial _ _ _

lemma continuous_stridedBackwardWindowPolynomial (g : ℕ → ℂ) (h Q v : ℕ) :
    Continuous (stridedBackwardWindowPolynomial g h Q v) :=
  continuous_fourierPolynomial _ _ _

lemma norm_stridedBackwardWindowPolynomial_le (g : ℕ → ℂ) (hg : OneBounded g)
    (h Q v : ℕ) (hh : 0 < h) (θ : AddCircle (1 : ℝ)) :
    ‖stridedBackwardWindowPolynomial g h Q v θ‖ ≤ Q := by
  apply (norm_fourierPolynomial_le _ _ _ θ).trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 Q, (1 : ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      exact hg _ (Nat.add_pos_right v (Nat.mul_pos hh ha1))
    _ = _ := by simp

lemma integral_stridedForwardWindowPolynomial_sq_le (f : ℕ → ℂ) (hf : OneBounded f)
    (h D v : ℕ) (hh : 0 < h) :
    (∫ θ, ‖stridedForwardWindowPolynomial f h D v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ D := by
  have hi : Set.InjOn (fun m : ℕ => (m : ℤ)) (Icc 1 D) := by
    intro a _ b _ he
    change (a : ℤ) = (b : ℤ) at he
    exact_mod_cast he
  have hb : ∀ m ∈ Icc 1 D, ‖f (v + h * m)‖ ≤ 1 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    exact hf _ (Nat.add_pos_right v (Nat.mul_pos hh hm1))
  simpa only [stridedForwardWindowPolynomial, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using integral_fourierPolynomial_sq_le_card (Icc 1 D)
      (fun m : ℕ => (m : ℤ)) (fun m => f (v + h * m)) hi hb

lemma integral_stridedBackwardWindowPolynomial_sq_le (g : ℕ → ℂ) (hg : OneBounded g)
    (h Q v : ℕ) (hh : 0 < h) :
    (∫ θ, ‖stridedBackwardWindowPolynomial g h Q v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ Q := by
  have hi : Set.InjOn (fun a : ℕ => -(a : ℤ)) (Icc 1 Q) := by
    intro a _ b _ he
    exact_mod_cast neg_injective he
  have hb : ∀ a ∈ Icc 1 Q, ‖g (v + h * a)‖ ≤ 1 := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    exact hg _ (Nat.add_pos_right v (Nat.mul_pos hh ha1))
  simpa only [stridedBackwardWindowPolynomial, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using integral_fourierPolynomial_sq_le_card (Icc 1 Q)
      (fun a : ℕ => -(a : ℤ)) (fun a => g (v + h * a)) hi hb

lemma stridedForwardWindowPolynomial_liouville_at_real (h D v : ℕ) (θ : ℝ) :
    stridedForwardWindowPolynomial liouville h D v (θ : AddCircle (1 : ℝ)) =
      ∑ m ∈ Icc 1 D,
        ((ArithmeticFunction.liouville (v + h * m) : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * θ * (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold stridedForwardWindowPolynomial fourierPolynomial
  apply sum_congr rfl
  intro m _
  rw [fourier_nat_at_real, additiveCharacter]
  rfl

lemma sum_range_succ_eq_sum_Icc_real (f : ℕ → ℝ) (Y : ℕ) :
    (∑ v ∈ range Y, f (v + 1)) = ∑ v ∈ Icc 1 Y, f v := by
  apply sum_bij (fun v _ => v + 1)
  · intro v hv
    simp only [mem_range] at hv
    simp only [mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro v hv
    simp only [mem_Icc] at hv
    refine ⟨v - 1, ?_, by omega⟩
    simp only [mem_range]
    omega
  · intro _ _
    rfl

theorem strided_rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ) (h D v : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughFourierPolynomial Z 1 θ * stridedForwardWindowPolynomial f h D v θ *
      stridedBackwardWindowPolynomial g h (3 * D) v θ ∂AddCircle.haarAddCircle) =
      ∑ z ∈ Z, (z : ℂ)⁻¹ * ∑ m ∈ Icc 1 D, f (v + h * m) * g (v + h * m + h * z) := by
  unfold roughFourierPolynomial stridedForwardWindowPolynomial stridedBackwardWindowPolynomial
  simp_rw [fourierPolynomial_mul]
  rw [integral_fourierPolynomial]
  simp only [sum_product]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmD : m ≤ D := (mem_Icc.mp hm).2
  have ha : m + z ∈ Icc 1 (3 * D) := by
    simp only [mem_Icc]
    have hzD := hZ z hz
    omega
  rw [sum_eq_single (m + z)]
  · have he : ((1 : ℕ) : ℤ) * (z : ℤ) + (m : ℤ) + -((m + z : ℕ) : ℤ) = 0 := by
      push_cast
      ring
    rw [ite_eq_left he]
    rw [show v + h * (m + z) = v + h * m + h * z by ring]
    ring
  · intro a _ hne
    have he : ¬(((1 : ℕ) : ℤ) * (z : ℤ) + (m : ℤ) + -(a : ℤ) = 0) := by
      intro hh
      apply hne
      exact_mod_cast (show (a : ℤ) = (m : ℤ) + (z : ℤ) by push_cast at hh; linarith)
    exact ite_eq_right he
  · exact fun hnot => False.elim (hnot ha)

theorem summed_strided_rough_shift_convolution (f g : ℕ → ℂ) (Z : Finset ℕ) (h D Y : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z 1 θ * stridedForwardWindowPolynomial f h D (v + 1) θ *
        stridedBackwardWindowPolynomial g h (3 * D) (v + 1) θ ∂AddCircle.haarAddCircle) =
      ∑ m ∈ Icc 1 D, ∑ v ∈ range Y, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + h * m) * g (v + 1 + h * m + h * z)) := by
  simp_rw [strided_rough_shift_convolution f g Z h D _ hZ, mul_sum]
  calc
    _ = ∑ v ∈ range Y, ∑ m ∈ Icc 1 D, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + h * m) * g (v + 1 + h * m + h * z)) := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = _ := sum_comm

lemma stridedTranslated_roughShiftProfile_eq (f g : ℕ → ℂ) (Z : Finset ℕ) (h D Y : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    stridedTranslatedPrefixAverage (roughShiftProfile f g Z h) h Y D =
      (D : ℂ)⁻¹ * ∑ v ∈ range Y, ∫ θ,
        roughFourierPolynomial Z 1 θ * stridedForwardWindowPolynomial f h D (v + 1) θ *
          stridedBackwardWindowPolynomial g h (3 * D) (v + 1) θ ∂AddCircle.haarAddCircle := by
  unfold stridedTranslatedPrefixAverage
  congr 1
  calc
    _ = ∑ m ∈ Icc 1 D,
        positivePrefix (fun n => roughShiftProfile f g Z h (n + h * m)) Y := by
      simpa only [Nat.zero_add] using (sum_Icc_shift
        (fun m => positivePrefix (fun n => roughShiftProfile f g Z h (n + h * m)) Y) 0 D).symm
    _ = _ := by
      rw [summed_strided_rough_shift_convolution f g Z h D Y hZ]
      rfl

lemma strided_window_energy_sum_bound (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (h D Q Y : ℕ) (hh : 0 < h) :
    (∑ v ∈ range Y,
      Real.sqrt (∫ θ, ‖stridedForwardWindowPolynomial f h D (v + 1) θ‖ ^ 2
        ∂AddCircle.haarAddCircle) *
      Real.sqrt (∫ θ, ‖stridedBackwardWindowPolynomial g h Q (v + 1) θ‖ ^ 2
        ∂AddCircle.haarAddCircle)) ≤ (Y : ℝ) * (Real.sqrt D * Real.sqrt Q) := by
  calc
    _ ≤ ∑ _v ∈ range Y, Real.sqrt (D : ℝ) * Real.sqrt Q := by
      apply sum_le_sum
      intro v _
      exact mul_le_mul
        (Real.sqrt_le_sqrt (integral_stridedForwardWindowPolynomial_sq_le f hf h D (v + 1) hh))
        (Real.sqrt_le_sqrt (integral_stridedBackwardWindowPolynomial_sq_le g hg h Q (v + 1) hh))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp

theorem strided_rough_convolution_sum_bound (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (Z : Finset ℕ) (h D Y : ℕ) (hh : 0 < h)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖roughFourierPolynomial Z 1 θ‖ ≤ U)
    (hV : (∫ θ, ‖roughFourierPolynomial Z 1 θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖stridedForwardWindowPolynomial f h D (v + 1) θ‖) ≤ K) :
    ‖∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z 1 θ * stridedForwardWindowPolynomial f h D (v + 1) θ *
        stridedBackwardWindowPolynomial g h (3 * D) (v + 1) θ ∂AddCircle.haarAddCircle‖ ≤
      ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt (3 * (D : ℝ)))) +
        (U * (3 * (D : ℝ)) * K / ε ^ 4) * V := by
  have hreg := fourier_region_bound (range Y) (roughFourierPolynomial Z 1)
    (fun v => stridedForwardWindowPolynomial f h D (v + 1))
    (fun v => stridedBackwardWindowPolynomial g h (3 * D) (v + 1))
    (continuous_fourierPolynomial _ _ _)
    (fun v _ => continuous_stridedForwardWindowPolynomial f h D (v + 1))
    (fun v _ => continuous_stridedBackwardWindowPolynomial g h (3 * D) (v + 1))
    ε U (3 * (D : ℝ)) K hε hU (by positivity) hK hB
    (fun v _ θ => by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        norm_stridedBackwardWindowPolynomial_le g hg h (3 * D) (v + 1) hh θ) hF
  apply hreg.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        strided_window_energy_sum_bound f g hf hg h D (3 * D) Y hh) hε.le)
    (mul_le_mul_of_nonneg_left hV (by positivity))

lemma normalized_stridedTranslated_roughShift_bound (f g : ℕ → ℂ) (Z : Finset ℕ)
    (h D Y : ℕ) (hD : 0 < D) (hY : 0 < Y) (hZ : ∀ z ∈ Z, z ≤ 2 * D) (B : ℝ)
    (hconv : ‖∑ v ∈ range Y, ∫ θ,
      roughFourierPolynomial Z 1 θ * stridedForwardWindowPolynomial f h D (v + 1) θ *
        stridedBackwardWindowPolynomial g h (3 * D) (v + 1) θ ∂AddCircle.haarAddCircle‖ ≤ B) :
    ‖stridedTranslatedPrefixAverage (roughShiftProfile f g Z h) h Y D / (Y : ℂ)‖ ≤
      B / ((Y : ℝ) * D) := by
  rw [stridedTranslated_roughShiftProfile_eq f g Z h D Y hZ, norm_div, norm_mul,
    norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ = ‖∑ v ∈ range Y, ∫ θ,
          roughFourierPolynomial Z 1 θ * stridedForwardWindowPolynomial f h D (v + 1) θ *
            stridedBackwardWindowPolynomial g h (3 * D) (v + 1) θ ∂AddCircle.haarAddCircle‖ /
          ((Y : ℝ) * D) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hconv (mul_pos hYr hDr).le

theorem strided_rough_shift_average_bound (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (Z : Finset ℕ) (h D Y : ℕ) (hh : 0 < h) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖roughFourierPolynomial Z 1 θ‖ ≤ U)
    (hV : (∫ θ, ‖roughFourierPolynomial Z 1 θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖stridedForwardWindowPolynomial f h D (v + 1) θ‖) ≤ K) :
    ‖roughShiftAverage f g Z h Y‖ ≤
      2 * ((h * D : ℕ) : ℝ) / Y * (∑ z ∈ Z, (z : ℝ)⁻¹) +
      (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt (3 * (D : ℝ)))) +
        (U * (3 * (D : ℝ)) * K / ε ^ 4) * V) / ((Y : ℝ) * D) := by
  let u := roughShiftProfile f g Z h
  have he := norm_normalized_strided_translation_error u h Y D hY hD
    (∑ z ∈ Z, (z : ℝ)⁻¹) (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
    (fun n hn => norm_roughShiftProfile_le f g hf hg Z h n hn)
  have hc := normalized_stridedTranslated_roughShift_bound f g Z h D Y hD hY hZ _
    (strided_rough_convolution_sum_bound f g hf hg Z h D Y hh ε U V K hε hU hK hB hV hF)
  calc
    _ = ‖stridedTranslatedPrefixAverage u h Y D / (Y : ℂ) -
        (stridedTranslatedPrefixAverage u h Y D - positivePrefix u Y) / (Y : ℂ)‖ := by
      congr 1
      dsimp [roughShiftAverage, u]
      ring
    _ ≤ ‖stridedTranslatedPrefixAverage u h Y D / (Y : ℂ)‖ +
        ‖(stridedTranslatedPrefixAverage u h Y D - positivePrefix u Y) / (Y : ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add hc he

lemma strided_high_term_bound (D Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (L U V K : ℝ) (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K) :
    (((U * L ^ (-99 / 100 : ℝ)) * (3 * (D : ℝ)) *
      (K * (Y : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) /
      (L ^ (-21 / 20 : ℝ)) ^ 4) * (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))) /
      ((Y : ℝ) * (D : ℝ)) ≤
      (3 * U * V * K) * L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hε : L ^ (-21 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLp _).ne'
  have hpow : L ^ (-99 / 100 : ℝ) * L ^ (-((31 : ℝ) / 100)) * L ^ (-99 / 25 : ℝ) /
      (L ^ (-21 / 20 : ℝ)) ^ 4 = L ^ (-53 / 50 : ℝ) := by
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_natCast,
      ← Real.rpow_mul hLp.le, ← Real.rpow_sub hLp]
    congr 1
    norm_num
  have hle : L ^ (-53 / 50 : ℝ) ≤ L ^ (-21 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have heq : (((U * L ^ (-99 / 100 : ℝ)) * (3 * (D : ℝ)) *
      (K * (Y : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) /
      (L ^ (-21 / 20 : ℝ)) ^ 4) * (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))) /
      ((Y : ℝ) * (D : ℝ)) =
      (3 * U * V * K) *
        (L ^ (-99 / 100 : ℝ) * L ^ (-((31 : ℝ) / 100)) * L ^ (-99 / 25 : ℝ) /
          (L ^ (-21 / 20 : ℝ)) ^ 4) := by
    field_simp
  rw [heq, hpow]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

lemma strided_endpoint_exp_le (L : ℝ) (hL : 1 ≤ L) :
    8 * Real.exp (-103 * L) ≤ L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hLsq : L ^ (21 / 20 : ℝ) ≤ L ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hexp30 : 30 * L ≤ Real.exp (30 * L) := by
    linarith [Real.add_one_le_exp (30 * L)]
  have hexp90 : (30 * L) ^ 3 ≤ Real.exp (90 * L) := by
    have hcube := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 30 * L) hexp30 3
    calc
      (30 * L) ^ 3 ≤ Real.exp (30 * L) ^ 3 := hcube
      _ = Real.exp ((3 : ℕ) * (30 * L)) := (Real.exp_nat_mul _ 3).symm
      _ = Real.exp (90 * L) := by congr 1; push_cast; ring
  have hexp103 : 8 * L ^ (21 / 20 : ℝ) ≤ Real.exp (103 * L) := by
    calc
      8 * L ^ (21 / 20 : ℝ) ≤ 8 * L ^ (2 : ℝ) := by gcongr
      _ = 8 * L ^ 2 := by rw [Real.rpow_ofNat]
      _ ≤ (30 * L) ^ 3 := by nlinarith [sq_nonneg L]
      _ ≤ Real.exp (90 * L) := hexp90
      _ ≤ Real.exp (103 * L) := Real.exp_le_exp.mpr (by linarith)
  have hprod : 8 * Real.exp (-103 * L) * L ^ (21 / 20 : ℝ) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hexp103 (Real.exp_pos (-103 * L)).le
    have hcancel : Real.exp (-103 * L) * Real.exp (103 * L) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show Real.exp (-103 * L) * (8 * L ^ (21 / 20 : ℝ)) =
      8 * Real.exp (-103 * L) * L ^ (21 / 20 : ℝ) by ring]
  have hrpos : 0 < L ^ (21 / 20 : ℝ) := Real.rpow_pos_of_pos hLp _
  have hinv : L ^ (-21 / 20 : ℝ) = (L ^ (21 / 20 : ℝ))⁻¹ := by
    rw [show (-21 / 20 : ℝ) = -(21 / 20 : ℝ) by ring, Real.rpow_neg hLp.le]
  rw [hinv, ← one_div, le_div_iff₀ hrpos]
  exact hprod

lemma rough_reciprocal_sum_le_one (Z : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D) :
    (∑ z ∈ Z, (z : ℝ)⁻¹) ≤ 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hcard : Z.card ≤ D := by
    have ht := card_le_card (show Z ⊆ Ico D (D + D) from
      fun z hz => mem_Ico.mpr (hZ z hz))
    simpa using ht
  calc
    _ ≤ ∑ _z ∈ Z, (D : ℝ)⁻¹ := by
      apply sum_le_sum
      intro z hz
      exact inv_anti₀ hDr (by exact_mod_cast (hZ z hz).1)
    _ = Z.card / (D : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast hcard)

lemma residueScaledRoughProfile_mod_one (Z : Finset ℕ) (h : ℕ) :
    residueScaledRoughProfile 1 (0 : ZMod 1) Z h = roughShiftProfile liouville liouville Z h := by
  funext n
  unfold residueScaledRoughProfile roughShiftProfile
  apply sum_congr rfl
  intro z _
  simp only [zero_mul, progressionSequence_mod_one]

/-- Uniform 2^s-strided rough-shift average bound from `StridedExpHypothesis`. -/
theorem strided_rough_real_bin (hM : PrimeReciprocalInput) (A : ℕ) (hA : 1000 ≤ A)
    (C_exp L₀ : ℝ) (hCexp : 0 < C_exp) (hL₀ : 100 ≤ L₀)
    (hExp : StridedExpHypothesis A C_exp L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (X Y_real M τ : ℝ) (s : ℕ),
      L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) →
      Real.exp (L ^ A) ≤ X →
      X / 2 ≤ Y_real → Y_real ≤ X * Real.exp (200 * L) →
      ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
      0 < τ → τ < 2 →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖roughShiftAverage liouville liouville Z (2 ^ s) ⌊Y_real⌋₊‖ ≤
        C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨U, V, hU, hV, hFourier⟩ := hM.rough_fourier
  let C := 4 + 6 * U * V * C_exp
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hFourier, eventually_ge_atTop (max L₀ 10)] with L hFourierL hLmax
  have hL₀L : L₀ ≤ L := (le_max_left _ _).trans hLmax
  have hL10 : 10 ≤ L := (le_max_right _ _).trans hLmax
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  intro X Y_real M τ s hLeq hXexp hYlo hYhi hs hτ hτtwo Z hZ
  by_cases hz : Z.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hz
    have hzdata := hZ z₀ hz₀
    have hzm : 0 < τ * M := (Real.exp_pos _).trans_le (hzdata.2.2.1.trans hzdata.2.1)
    have hMpos : 0 < M := by
      rcases mul_pos_iff.mp hzm with hpos | hneg
      · exact hpos.2
      · linarith [hneg.1]
    let D := Nat.ceil M
    have hMceil : M ≤ (D : ℝ) := Nat.le_ceil M
    have hceil_z₀ : (D : ℝ) ≤ z₀ := by exact_mod_cast Nat.ceil_le.mpr hzdata.1
    have hDlo : (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D := by
      nlinarith [hzdata.2.1, hzdata.2.2.1]
    have hDlo' : Real.exp (L ^ ((199 : ℝ) / 200)) / 2 ≤ (D : ℝ) := by linarith
    have hDhi : (D : ℝ) ≤ Real.exp (2 * L) := hceil_z₀.trans hzdata.2.2.2.1
    have hDp : (0 : ℝ) < D := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp _).trans_le hDlo
    have hDN : 0 < D := by exact_mod_cast hDp
    have hLA : 4 ≤ L ^ A := by
      have hpow := le_self_pow₀ hL₁ (show A ≠ 0 by omega)
      linarith
    have hX4 : 4 ≤ X := by
      have he4 : (4 : ℝ) ≤ Real.exp (L ^ A) := by
        linarith [Real.add_one_le_exp (L ^ A)]
      exact he4.trans hXexp
    have hXpos : 0 < X := by linarith
    have hY2 : 2 ≤ Y_real := by linarith
    have hYfloor_half : Y_real / 2 ≤ (⌊Y_real⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one Y_real
      linarith
    have hYfloor_pos_r : (0 : ℝ) < (⌊Y_real⌋₊ : ℝ) := by linarith
    have hYN : 0 < ⌊Y_real⌋₊ := by exact_mod_cast hYfloor_pos_r
    have hYreal_le : Y_real ≤ 2 * (⌊Y_real⌋₊ : ℝ) := by linarith
    have hZ_sieve : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z := by
      intro z hz'
      have hzD : D ≤ z := Nat.ceil_le.mpr (hZ z hz').1
      have hzupper : (z : ℝ) < 2 * (D : ℝ) := by nlinarith [(hZ z hz').2.1]
      have hzupperNat : z < D + D := by
        have ht : z < 2 * D := by exact_mod_cast hzupper
        omega
      exact ⟨hzD, hzupperNat, (hZ z hz').2.2.2.2⟩
    obtain ⟨hB, hFourth⟩ := hFourierL D 1 hDlo Nat.zero_lt_one Z hZ_sieve
    have hF : ∀ θ : AddCircle (1 : ℝ),
        (∑ v ∈ range ⌊Y_real⌋₊,
          ‖stridedForwardWindowPolynomial liouville (2 ^ s) D (v + 1) θ‖) ≤
          (2 * C_exp) * (⌊Y_real⌋₊ : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100)) := by
      intro θ
      obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hsum_eq :
          (∑ v ∈ range ⌊Y_real⌋₊,
            ‖stridedForwardWindowPolynomial liouville (2 ^ s) D (v + 1) (α : AddCircle (1 : ℝ))‖) =
          Finset.sum (Finset.Icc 1 ⌊Y_real⌋₊) (fun v : ℕ =>
            ‖Finset.sum (Finset.Icc 1 D) (fun m : ℕ =>
              ((ArithmeticFunction.liouville (v + 2 ^ s * m) : ℤ) : ℂ) *
              Complex.exp (((2 * Real.pi * α * (m : ℝ) : ℝ) : ℂ) * Complex.I))‖) := by
        rw [sum_range_succ_eq_sum_Icc_real
          (fun v => ‖stridedForwardWindowPolynomial liouville (2 ^ s) D v (α : AddCircle (1 : ℝ))‖)]
        apply sum_congr rfl
        intro v _
        rw [stridedForwardWindowPolynomial_liouville_at_real]
      rw [hsum_eq]
      have hexpBound := hExp X L Y_real D s hL₀L hLeq hXexp hYlo hYhi hDlo' hDhi hs α
      apply hexpBound.trans
      have hnonneg : 0 ≤ C_exp * (D : ℝ) * L ^ (-((31 : ℝ) / 100)) := by positivity
      calc
        C_exp * Y_real * (D : ℝ) * L ^ (-((31 : ℝ) / 100)) =
            Y_real * (C_exp * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) := by ring
        _ ≤ (2 * (⌊Y_real⌋₊ : ℝ)) * (C_exp * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) :=
            mul_le_mul_of_nonneg_right hYreal_le hnonneg
        _ = _ := by ring
    have hεpos : 0 < L ^ (-21 / 20 : ℝ) := Real.rpow_pos_of_pos hLp _
    have havg := strided_rough_shift_average_bound liouville liouville
      liouville_oneBounded liouville_oneBounded Z (2 ^ s) D ⌊Y_real⌋₊
      (Nat.pow_pos (by norm_num)) hDN hYN
      (fun z hz' => by have := (hZ_sieve z hz').2.1; omega)
      (L ^ (-21 / 20 : ℝ)) (U * L ^ (-99 / 100 : ℝ))
      (V / (D : ℝ) * L ^ (-99 / 25 : ℝ))
      ((2 * C_exp) * (⌊Y_real⌋₊ : ℝ) * (D : ℝ) * L ^ (-((31 : ℝ) / 100)))
      hεpos (by positivity) (by positivity) hB hFourth hF
    have hend : 2 * ((2 ^ s * D : ℕ) : ℝ) / (⌊Y_real⌋₊ : ℝ) * (∑ z ∈ Z, (z : ℝ)⁻¹) ≤
        L ^ (-21 / 20 : ℝ) := by
      have hmass := rough_reciprocal_sum_le_one Z D hDN
        (fun z hz' => ⟨(hZ_sieve z hz').1, (hZ_sieve z hz').2.1⟩)
      have hnum : ((2 ^ s * D : ℕ) : ℝ) ≤ X * Real.exp (-103 * L) := by
        rw [Nat.cast_mul]
        calc
          ((2 ^ s : ℕ) : ℝ) * (D : ℝ) ≤ (X * Real.exp (-105 * L)) * Real.exp (2 * L) :=
            mul_le_mul hs hDhi (Nat.cast_nonneg _) (by positivity)
          _ = X * (Real.exp (-105 * L) * Real.exp (2 * L)) := by ring
          _ = X * Real.exp (-103 * L) := by rw [← Real.exp_add]; congr 2; ring
      have hden : X / 4 ≤ (⌊Y_real⌋₊ : ℝ) := by linarith
      have hdiv : ((2 ^ s * D : ℕ) : ℝ) / (⌊Y_real⌋₊ : ℝ) ≤ 4 * Real.exp (-103 * L) := by
        calc
          ((2 ^ s * D : ℕ) : ℝ) / (⌊Y_real⌋₊ : ℝ) ≤ (X * Real.exp (-103 * L)) / (X / 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 4 * Real.exp (-103 * L) := by field_simp
      calc
        2 * ((2 ^ s * D : ℕ) : ℝ) / (⌊Y_real⌋₊ : ℝ) * (∑ z ∈ Z, (z : ℝ)⁻¹) =
            2 * (((2 ^ s * D : ℕ) : ℝ) / (⌊Y_real⌋₊ : ℝ)) * (∑ z ∈ Z, (z : ℝ)⁻¹) := by ring
        _ ≤ 2 * (4 * Real.exp (-103 * L)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hmass
              (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) (by positivity)
        _ = 8 * Real.exp (-103 * L) := by ring
        _ ≤ L ^ (-21 / 20 : ℝ) := strided_endpoint_exp_le L hL₁
    have hlow : (L ^ (-21 / 20 : ℝ) * ((⌊Y_real⌋₊ : ℝ) * (Real.sqrt D * Real.sqrt (3 * (D : ℝ))))) /
        ((⌊Y_real⌋₊ : ℝ) * D) ≤ 3 * L ^ (-21 / 20 : ℝ) := by
      have hr := rough_low_term_bound D 1 ⌊Y_real⌋₊ hDN hYN (L ^ (-21 / 20 : ℝ)) hεpos.le
      simpa only [Nat.cast_one, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using hr
    have hhigh := strided_high_term_bound D ⌊Y_real⌋₊ hDN hYN L U V (2 * C_exp) hL₁
      hU.le hV.le (by positivity)
    apply havg.trans
    rw [add_div]
    dsimp only [C]
    linarith
  · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hz
    subst Z
    simp only [roughShiftAverage, roughShiftProfile, sum_empty, positivePrefix, sum_const_zero,
      zero_div, norm_zero]
    exact mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg hLp.le _)

/-- Uniform 2^s-strided subset tuple bin estimate for `l = 1`, `b = 0`. -/
theorem strided_partial_tuple_bin (hM : PrimeReciprocalInput) (A : ℕ) (hA : 1000 ≤ A)
    (C_exp L₀ : ℝ) (hCexp : 0 < C_exp) (hL₀ : 100 ≤ L₀)
    (hExp : StridedExpHypothesis A C_exp L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      ∀ (I : Finset (Fin J)) (q s : ℕ) (X T η : ℝ) (j : ℤ),
      0 < q →
      L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) →
      Real.exp (L ^ A) ≤ X →
      0 < η → η < Real.log 2 →
      j ∈ paddingBinIndices L η →
      T = X * Real.exp ((j : ℝ) * η) →
      ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ y : (i : {i // i ∉ I}) → P i, ∀ z ∈ primeTupleSlice P I,
        eligible ((∏ i, (y i).val) * z) q →
          Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp η * (Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ))) ∧
          Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖positivePrefix (tuplePartialProfile P I q eligible 1 (0 : ZMod 1) (2 ^ s)) ⌊T⌋₊ /
          (⌊T⌋₊ : ℂ)‖ ≤
        (C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
  obtain ⟨C, hC, hb⟩ := strided_rough_real_bin hM A hA C_exp L₀ hCexp hL₀ hExp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (10 : ℝ)] with L hb hL10
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  intro J P hp hd I q s X T η j hq hLeq hXexp hη hηlog hj hT hs eligible hZ
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hXexp
  have hXone : 1 ≤ X := (Real.one_le_exp (by positivity)).trans hXexp
  have hTge : X ≤ T := by
    rw [hT]
    exact bin_cutoff_ge L η X hη hXpos.le j hj
  have hTone : 1 ≤ T := hXone.trans hTge
  have hTN : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr hTone
  have hunit : ∀ y : (i : {i // i ∉ I}) → P i,
      IsUnit ((q * ∏ i, (y i).val : ℕ) : ZMod 1) := by
    intro y
    rw [Subsingleton.elim ((q * ∏ i, (y i).val : ℕ) : ZMod 1) 1]
    exact isUnit_one
  rw [tuplePartialProfile_prefix P hp hd I q hq eligible 1 (0 : ZMod 1) (2 ^ s) ⌊T⌋₊ hunit]
  have hu (y : (i : {i // i ∉ I}) → P i) : 0 < q * ∏ i, (y i).val :=
    Nat.mul_pos hq (prod_pos fun i _ => (hp i _ (y i).property).pos)
  have hτ : 0 < Real.exp η := Real.exp_pos η
  have hτtwo : Real.exp η < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hηlog
  have hYbound (y : (i : {i // i ∉ I}) → P i) :
      ‖positivePrefix (residueScaledRoughProfile 1 (0 : ZMod 1)
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) (2 ^ s))
          (⌊T⌋₊ / (q * ∏ i, (y i).val)) /
        ((⌊T⌋₊ / (q * ∏ i, (y i).val) : ℕ) : ℂ)‖ ≤ C * L ^ (-21 / 20 : ℝ) := by
    let u := q * ∏ i, (y i).val
    let Z := (primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)
    change ‖positivePrefix (residueScaledRoughProfile 1 (0 : ZMod 1) Z (2 ^ s)) (⌊T⌋₊ / u) /
        ((⌊T⌋₊ / u : ℕ) : ℂ)‖ ≤ C * L ^ (-21 / 20 : ℝ)
    rw [residueScaledRoughProfile_mod_one]
    change ‖roughShiftAverage liouville liouville Z (2 ^ s) (⌊T⌋₊ / u)‖ ≤ C * L ^ (-21 / 20 : ℝ)
    by_cases hZne : Z.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hZne
      have hz₀' := hZ y z₀ (mem_filter.mp hz₀).1 (mem_filter.mp hz₀).2
      let M := Real.exp ((j : ℝ) * η) / (q * ∏ i, ((y i).val : ℝ))
      have hu_eq : (u : ℝ) = (q : ℝ) * ∏ i, ((y i).val : ℝ) := by
        dsimp only [u]; push_cast; rfl
      have hMpos : 0 < M := div_pos (Real.exp_pos _) (by rw [← hu_eq]; exact_mod_cast hu y)
      have hMhalf : (1 / 2 : ℝ) ≤ M := by
        have he1 : (1 : ℝ) ≤ Real.exp (L ^ (199 / 200 : ℝ)) :=
          Real.one_le_exp (Real.rpow_nonneg hLp.le _)
        have hzle : (1 : ℝ) ≤ Real.exp η * M := he1.trans (hz₀'.2.2.1.trans hz₀'.2.1)
        nlinarith
      have hYeq : T / (u : ℝ) = X * M := by
        rw [hT, hu_eq]; dsimp only [M]; ring
      have hYlo : X / 2 ≤ T / (u : ℝ) := by
        rw [hYeq]
        nlinarith
      have hYhi : T / (u : ℝ) ≤ X * Real.exp (200 * L) := by
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu y
        have hjhi : (j : ℝ) * η ≤ 100 * L := ((mem_paddingBinIndices_iff L η j hη).mp hj).2
        calc
          T / (u : ℝ) ≤ T / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hu1
          _ = X * Real.exp ((j : ℝ) * η) := by rw [div_one, hT]
          _ ≤ X * Real.exp (200 * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hXpos.le
      have hfloor_eq : ⌊T⌋₊ / u = ⌊T / (u : ℝ)⌋₊ := (Nat.floor_div_natCast T u).symm
      rw [hfloor_eq]
      exact hb X (T / (u : ℝ)) M (Real.exp η) s hLeq hXexp hYlo hYhi hs hτ hτtwo Z
        (fun z hz => hZ y z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hZne
      rw [he]
      simp only [roughShiftAverage, roughShiftProfile, sum_empty, positivePrefix, sum_const_zero,
        zero_div, norm_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg hLp.le _)
  have he := indexed_rescaled_prefix_bound
    (fun y : (i : {i // i ∉ I}) → P i => q * ∏ i, (y i).val)
    (fun y => residueScaledRoughProfile 1 (0 : ZMod 1)
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) (2 ^ s))
    ⌊T⌋₊ (C * L ^ (-21 / 20 : ℝ)) hTN (by positivity) hu hYbound
  simpa only [Nat.cast_mul, Nat.cast_prod, retained_tuple_reciprocal_sum] using he

/-- Uniform 2^s-strided non-raw bin estimate for `E = {2}`, `l = 1`, `b = 0`. -/
theorem strided_canonical_nonraw_bin (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (A : ℕ) (hA : 1000 ≤ A)
    (W : ℝ) (hW : 1 ≤ W) (C_exp L₀ : ℝ) (hCexp : 0 < C_exp) (hL₀ : 100 ≤ L₀)
    (hExp : StridedExpHypothesis A C_exp L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ({2} : Finset ℕ) (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply ({2} : Finset ℕ) L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) → Real.exp (L ^ A) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (j : ℤ), j ∈ paddingBinIndices L η →
      ∀ (s : ℕ), ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → actualPaddingBin η (Real.log d) j q) →
      ‖tupleNonrawBin P R actualPaddingCoefficient eligible 1 (0 : ZMod 1) (2 ^ s)
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hquant⟩ := strided_partial_tuple_bin hM A hA C_exp L₀ hCexp hL₀ hExp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hquant, hP.eventually_canonical_tuple_slices ({2} : Finset ℕ) W hW,
    hP.eventually_actual_pool_masses ({2} : Finset ℕ) W hW,
    eventually_ge_atTop (1000 : ℝ)] with L hquant hs hm hL
  dsimp only
  let E : Finset ℕ := {2}
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  have hLp : 0 < L := by linarith
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg hLp.le _) (by linarith)
  have hmass : ∀ i, 1 ≤ primeHarmonicMass (P i) := fun i => (hm.2.1 i).1
  intro X hLeq hX η hη hηlog j hj s hs_bound eligible helig
  let T := X * Real.exp ((j : ℝ) * η)
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hXone : 1 ≤ X := (Real.one_le_exp (by positivity)).trans hX
  have hTone : 1 ≤ T := hXone.trans (bin_cutoff_ge L η X hη hXpos.le j hj)
  have hqprime (q : ℕ) (hq : q ∈ R) : q ∈ retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqb (q : ℕ) (hq : q ∈ R) : 0 < q :=
    retainedPrimeDivisor_pos Q (fun _ hp => paddingPrimeSupply_prime hp) (hqprime q hq)
  have hbound (q : ℕ) (hq : q ∈ R)
      (I : Finset (Fin J)) (hI : I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty) :
      ‖positivePrefix (tuplePartialProfile P I q eligible 1 (0 : ZMod 1) (2 ^ s)) ⌊T⌋₊ /
          (⌊T⌋₊ : ℂ)‖ ≤
        (C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
    apply hquant J P hp hd I q s X T η j (hqb q hq) hLeq hX hη hηlog hj rfl hs_bound eligible
    intro y z hz he
    have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzp := primeTupleSlice_pos P I hp hz
    have hwin := partial_bin_window q _ z (hqb q hq) htp hzp η j (helig _ _ he)
    have hr := hs.2 I (mem_filter.mp hI).2 z hz
    exact ⟨by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.1,
      by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.2, hr.1, hr.2.1, hr.2.2⟩
  have hb := partial_centering_sum_bound P hp hd hmass R actualPaddingCoefficient
    (fun _ _ => by unfold actualPaddingCoefficient; positivity)
    (fun q hq i p hp => paddingPrimeDivisor_coprime_centered E _ W L J (hqprime q hq) i hp)
    eligible 1 (0 : ZMod 1) (2 ^ s) ⌊T⌋₊ (C * L ^ (-21 / 20 : ℝ)) (by positivity) hbound
  have hS : (∑ q ∈ R, actualPaddingCoefficient q / (q : ℝ)) ≤ paddingTiltNormalizer Q := by
    rw [paddingTiltNormalizer_eq_divisor_sum Q (fun _ hp => paddingPrimeSupply_prime hp)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
      unfold actualPaddingCoefficient; positivity)
  apply (tupleNonrawBin_real_denominator P R actualPaddingCoefficient eligible 1 (0 : ZMod 1)
    (2 ^ s) T hTone).trans
  apply hb.trans
  gcongr
  exact prod_nonneg fun i _ => zero_le_one.trans (hmass i)

/-- Uniform 2^s-strided sum of non-raw bins over `paddingBinIndices L η`. -/
theorem strided_canonical_centering_bins (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (A : ℕ) (hA : 1000 ≤ A)
    (W : ℝ) (hW : 1 ≤ W) (C_exp L₀ : ℝ) (hCexp : 0 < C_exp) (hL₀ : 100 ≤ L₀)
    (hExp : StridedExpHypothesis A C_exp L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ({2} : Finset ℕ) (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply ({2} : Finset ℕ) L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) → Real.exp (L ^ A) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (s : ℕ), ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
      ∀ (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∑ j ∈ paddingBinIndices L η,
        ‖tupleNonrawBin P R actualPaddingCoefficient (eligible j) 1 (0 : ZMod 1) (2 ^ s)
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hb⟩ := strided_canonical_nonraw_bin hP hM A hA W hW C_exp L₀ hCexp hL₀ hExp
  refine ⟨101 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  dsimp only
  intro X hLeq hX η hη hηlog s hs eligible helig
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hηone : η ≤ 1 := hηlog.le.trans hlog.le
  apply bin_partial_error_sum_bound L η C _ _ _ hL hη hηone hC.le
    (paddingTiltNormalizer_pos _).le (prod_nonneg fun i _ => by unfold primeHarmonicMass; positivity)
  intro j hj
  exact hb X hLeq hX η hη hηlog j hj s hs (eligible j) (helig j)

/-- Uniform 2^s-strided centering assembly for `E = {2}`, `l = 1`, `b = 0`. -/
theorem strided_centering_assembly (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (A : ℕ) (hA : 1000 ≤ A)
    (W : ℝ) (hW : 1 ≤ W) (C_exp L₀ : ℝ) (hCexp : 0 < C_exp) (hL₀ : 100 ≤ L₀)
    (hExp : StridedExpHypothesis A C_exp L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ _hL : 1 ≤ L,
      ∀ X : ℝ, L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) → Real.exp (L ^ A) ≤ X →
      ∀ η : ℝ, 0 < η → η < Real.log 2 → ∀ s : ℕ,
      ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ({2} : Finset ℕ) (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply ({2} : Finset ℕ) L
      let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
      ‖(∑ j ∈ paddingBinIndices L η, canonicalRawBin (2 ^ s) 1 0 {2} W L η X j) -
          (S₀ : ℂ) * progressionLiouvilleMean (2 ^ s) 1 0 X‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q *
          (∏ i, primeHarmonicMass (P i)) + S₀ * (2 * η + 1 / X) := by
  obtain ⟨C, hC, hb⟩ := strided_canonical_centering_bins hP hM A hA W hW C_exp L₀ hCexp hL₀ hExp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro hL X hLeq hX η hη hηlog s hs
  dsimp only
  let E : Finset ℕ := {2}
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let S₀ := totalPaddingBinMass D Q L η
  let bins := paddingBinIndices L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let F := progressionLiouvilleMean (2 ^ s) 1 0 X
  let raw := fun j => canonicalRawBin (2 ^ s) 1 0 E W L η X j
  let full := fun j => fullNumericalBin D R L η j 1 (0 : ZMod 1) (2 ^ s) (T j)
  let err := fun j => tupleNonrawBin P R actualPaddingCoefficient (numericalBinEligible L η j)
    1 (0 : ZMod 1) (2 ^ s) (T j)
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hq : ∀ p ∈ Q, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hR : ∀ q ∈ R, 0 < q := fun q hq' =>
    retainedPrimeDivisor_pos Q hq (mem_filter.mp hq').1
  have hD : ∀ d ∈ D, 0 < d := by
    intro d hd'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    exact prod_pos fun i _ => (hp i _ (x i).property).pos
  have hunit : ∀ d ∈ D, ∀ q ∈ R, IsUnit ((q * d : ℕ) : ZMod 1) := by
    intro d _ q _
    rw [Subsingleton.elim ((q * d : ℕ) : ZMod 1) 1]
    exact isUnit_one
  have hident (j : ℤ) : raw j - full j = err j := by
    dsimp only [raw, full, err, canonicalRawBin, canonicalUncutPrefix]
    simpa only [Nat.cast_zero] using
      weighted_uncut_sub_full_bin P hp hd R hR L η j (2 ^ s) 1 0
        (Nat.pow_pos (by norm_num)) (T j)
  have hsum : (∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j) = ∑ j ∈ bins, err j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => hident j)
  have he := hb X hLeq hX η hη hηlog s hs (numericalBinEligible L η)
    (fun j d q he => numericalBinEligible_bin L η j d q he)
  have hf := fullNumericalBins_error D Q hD hq L η X hL
    ((Real.exp_pos _).trans_le hX) hη.le 1 (0 : ZMod 1) (2 ^ s) hunit
  have hf' : ‖(∑ j ∈ bins, full j) - (S₀ : ℂ) * F‖ ≤ S₀ * (2 * η + 1 / X) := by
    simpa only [F, progressionLiouvilleMean, Nat.cast_zero] using hf
  change ‖(∑ j ∈ bins, raw j) - (S₀ : ℂ) * F‖ ≤ _
  have ht := norm_add_le ((∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j))
    ((∑ j ∈ bins, full j) - (S₀ : ℂ) * F)
  rw [sub_add_sub_cancel, hsum] at ht
  exact ht.trans (add_le_add ((norm_sum_le _ _).trans he) hf')

/-! Arithmetic assembly helpers from OpenAI Family 007 FinalCorrelationBound. -/

lemma quantitative_deletion_small (L W C : ℝ) (J : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hC : 0 ≤ C)
    (hJ : 60 * (J : ℝ) ≤ Real.log L)
    (hr : Real.exp (-L ^ (9 / 10 : ℝ)) ≤ Real.exp (-(J : ℝ))) :
    (2 : ℝ) ^ J * (C / Real.exp (4 * J) + L ^ (-100 : ℝ) +
      Real.exp (-2 * W * J)) + 2 * Real.exp (-L ^ (9 / 10 : ℝ)) ≤
        (C + 4) * Real.exp (-(J : ℝ)) := by
  obtain ⟨_, hk, hl, hw⟩ := quantitative_small_terms L W J hL hW hJ
  have hc := mul_le_mul_of_nonneg_left hk hC
  have he : (2 : ℝ) ^ J * (C / Real.exp (4 * J)) =
      C * ((2 : ℝ) ^ J * Real.exp (-4 * (J : ℝ))) := by
    rw [show (4 : ℝ) * J = -(-4 * (J : ℝ)) by ring, Real.exp_neg]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  rw [← he] at hc
  nlinarith

lemma reciprocal_cutoff_saving (L W X : ℝ) (A : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hA : A ≠ 0)
    (hX : Real.exp (L ^ A) ≤ X) :
    1 / X ≤ Real.exp (-(primeSupplyCount W L : ℝ)) := by
  have hJ := primeSupplyCount_le_log W L hW hL
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : L ≤ L ^ A := le_self_pow₀ hL hA
  calc
    1 / X ≤ 1 / Real.exp (L ^ A) := one_div_le_one_div_of_le (Real.exp_pos _) hX
    _ = Real.exp (-(L ^ A)) := by rw [Real.exp_neg, one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma correlation_normalized_bound (raw retained F : ℂ)
    (S₀ M η Cret Cdel Ccenter Xinv : ℝ)
    (hS : 0 < S₀) (_hM : 0 ≤ M) (hη : 0 ≤ η)
    (_hretC : 0 ≤ Cret) (hdelC : 0 ≤ Cdel) (hcenterC : 0 ≤ Ccenter)
    (hmass : M / 2 ≤ S₀) (hX : Xinv ≤ η)
    (hret : ‖retained‖ / S₀ ≤ Cret * η)
    (hdel : ‖raw - retained‖ ≤ 2 * M * ((Cdel + 4) * η))
    (hcenter : ‖raw - (S₀ : ℂ) * F‖ ≤
      Ccenter * η * M + S₀ * (2 * η + Xinv)) :
    ‖F‖ ≤ (Cret + 4 * Cdel + 2 * Ccenter + 19) * η := by
  have hr := (div_le_iff₀ hS).mp hret
  have hmc : Ccenter * η * M ≤ 2 * Ccenter * η * S₀ := by
    have hx := mul_le_mul_of_nonneg_left (show M ≤ 2 * S₀ by linarith)
      (mul_nonneg hcenterC hη)
    nlinarith
  have hmd : 2 * M * ((Cdel + 4) * η) ≤
      4 * (Cdel + 4) * η * S₀ := by
    have hx := mul_le_mul_of_nonneg_left (show M ≤ 2 * S₀ by linarith)
      (show 0 ≤ 2 * ((Cdel + 4) * η) by positivity)
    nlinarith
  have ht : ‖(S₀ : ℂ) * F‖ ≤
      ‖raw - (S₀ : ℂ) * F‖ + ‖raw - retained‖ + ‖retained‖ := by
    calc
      _ = ‖raw - (raw - (S₀ : ℂ) * F)‖ := by congr 1; ring
      _ ≤ ‖raw‖ + ‖raw - (S₀ : ℂ) * F‖ := norm_sub_le _ _
      _ ≤ (‖raw - retained‖ + ‖retained‖) + ‖raw - (S₀ : ℂ) * F‖ := by
        gcongr
        calc
          ‖raw‖ = ‖(raw - retained) + retained‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS] at ht
  have hxe := mul_le_mul_of_nonneg_left hX hS.le
  have hf : S₀ * ‖F‖ ≤ S₀ * ((Cret + 4 * Cdel + 2 * Ccenter + 19) * η) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hS).mp hf

end TwoPointCorrelations
end DyadicChowlaOai007
