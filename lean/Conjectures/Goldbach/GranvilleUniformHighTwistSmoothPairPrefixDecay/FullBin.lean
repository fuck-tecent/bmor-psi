import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringDefs
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai38

/-!
Adapted from OpenAI math Family 007 (openai/math commit 231fff3d,
Apache License 2.0), via DyadicChowlaOai007H1BaseBridge.Oai38,
sections MBoundsLiouvilleDivisorExtraction through MBoundsFullNumericalBins.
The pair is now arbitrary, with dilation required only in the selected bins.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset
open scoped Classical

noncomputable def partialPairProfile (f g : ℕ → ℂ) (u : ℕ) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  natDivisibilityIndicator u n * ∑ z ∈ Z, (z : ℂ)⁻¹ * (f n * g (n + h * (u * z)))

lemma partialPairProfile_prefix (f g : ℕ → ℂ) (u : ℕ) (Z : Finset ℕ) (h X : ℕ) (hu : 0 < u)
    (hdil : ∀ m n : ℕ, 0 < m → 0 < n → f (u*m) * g (u*n) = f m * g n) :
    positivePrefix (partialPairProfile f g u Z h) X =
      positivePrefix (roughShiftProfile f g Z h) (X / u) := by
  unfold partialPairProfile
  rw [divisibility_positivePrefix _ u X hu]
  refine sum_congr rfl fun v _ => ?_
  refine sum_congr rfl fun z _ => ?_
  rw [show u * (v + 1) + h * (u * z) = u * (v + 1 + h * z) by ring,
    hdil _ _ (by omega) (by omega)]

noncomputable def fullPairProfile (f g : ℕ → ℂ) (u h n : ℕ) : ℂ :=
  natDivisibilityIndicator u n * (f n * g (n + h * u))

lemma fullPairProfile_prefix (f g : ℕ → ℂ) (u h N : ℕ) (hu : 0 < u)
    (hdil : ∀ m n : ℕ, 0 < m → 0 < n → f (u*m) * g (u*n) = f m * g n) :
    positivePrefix (fullPairProfile f g u h) N =
      positivePrefix (fun n => f n * g (n + h)) (N / u) := by
  unfold fullPairProfile
  rw [divisibility_positivePrefix _ u N hu]
  refine sum_congr rfl fun v _ => ?_
  dsimp only
  rw [show u * (v + 1) + h * u = u * (v + 1 + h) by ring,
    hdil _ _ (by omega) (by omega)]

lemma bin_product_bound {d q : ℕ} {L η : ℝ} {j : ℤ}
    (hd : 0 < d) (hq : 0 < q) (hL : 1 ≤ L) (hη : 0 < η) (hηone : η ≤ 1)
    (hj : j ∈ paddingBinIndices L η) (he : actualPaddingBin η (Real.log d) j q) :
    ((q * d : ℕ) : ℝ) ≤ Real.exp (102 * L) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Nat.cast_mul, ← Real.log_le_iff_le_exp (mul_pos hq' hd'),
    Real.log_mul hq'.ne' hd'.ne']
  linarith only [he.2, ((mem_paddingBinIndices_iff L η j hη).mp hj).2, hηone, hL]

private lemma pairBounded (f g : ℕ → ℂ) (h : ℕ) (hf : OneBounded f) (hg : OneBounded g) :
    OneBounded (fun n => f n * g (n + h)) := by
  intro n hn
  rw [norm_mul]
  exact (mul_le_mul (hf n hn) (hg _ (by omega)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma fullPairProfile_real_prefix (f g : ℕ → ℂ) (u h : ℕ) (hu : 0 < u)
    (hdil : ∀ m n : ℕ, 0 < m → 0 < n → f (u*m) * g (u*n) = f m * g n)
    (T : ℝ) (hT : 0 < T) :
    positivePrefix (fullPairProfile f g u h) ⌊T⌋₊ / (T : ℂ) =
      (1 / (u : ℂ)) * smoothMean f g h (T / u) := by
  rw [fullPairProfile_prefix f g u h _ hu hdil, smoothMean, Nat.floor_div_natCast]
  push_cast
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

private lemma fullPairProfile_bin_error (f g : ℕ → ℂ) (u h : ℕ) (hu : 0 < u)
    (hf : OneBounded f) (hg : OneBounded g)
    (hdil : ∀ m n : ℕ, 0 < m → 0 < n → f (u*m) * g (u*n) = f m * g n)
    (X T η : ℝ) (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : X * Real.exp (-η) ≤ T / u) (hhi : T / u ≤ X) :
    ‖positivePrefix (fullPairProfile f g u h) ⌊T⌋₊ / (T : ℂ) -
      (1 / (u : ℂ)) * smoothMean f g h X‖ ≤ (1 / (u : ℝ)) * (2 * η + 1 / X) := by
  have hY : 0 < T / u := (mul_pos hX (Real.exp_pos _)).trans_le hlo
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hT : 0 < T := by
    rcases div_pos_iff.mp hY with hp | hn
    · exact hp.1
    · linarith [hn.2]
  rw [fullPairProfile_real_prefix f g u h hu hdil T hT, ← mul_sub, norm_mul]
  have hc := real_prefix_log_bin _ (pairBounded f g h hf hg) X (T / u) η hX hη hlo hhi
  simpa only [smoothMean, norm_div, norm_one, Complex.norm_natCast] using
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))

noncomputable def fullNumericalBin (D R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (f g : ℕ → ℂ) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ e ∈ numericalBinPairs D R L η j, (actualPaddingCoefficient e.2 : ℂ) *
    (positivePrefix (fullPairProfile f g (e.2 * e.1) h) ⌊T⌋₊ / (T : ℂ))

private lemma one_bin (D R : Finset ℕ) (L η X : ℝ)
    (hL : 1 ≤ L) (hX : 0 < X) (hη : 0 < η) (hηone : η ≤ 1) (j : ℤ)
    (hj : j ∈ paddingBinIndices L η)
    (f g : ℕ → ℂ) (h : ℕ) (hf : OneBounded f) (hg : OneBounded g) (hdil : Dilation f g L) :
    ‖fullNumericalBin D R L η j f g h (X * Real.exp ((j : ℝ) * η)) -
      (numericalBinHarmonicMass D R L η j : ℂ) * smoothMean f g h X‖ ≤
      numericalBinHarmonicMass D R L η j * (2 * η + 1 / X) := by
  let T := X * Real.exp ((j : ℝ) * η)
  have he : fullNumericalBin D R L η j f g h T -
      (numericalBinHarmonicMass D R L η j : ℂ) * smoothMean f g h X =
      ∑ e ∈ numericalBinPairs D R L η j, (actualPaddingCoefficient e.2 : ℂ) *
        (positivePrefix (fullPairProfile f g (e.2 * e.1) h) ⌊T⌋₊ / (T : ℂ) -
          (1 / ((e.2 * e.1 : ℕ) : ℂ)) * smoothMean f g h X) := by
    unfold fullNumericalBin numericalBinHarmonicMass
    rw [Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Nat.mul_comm e.1 e.2]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [numericalBinHarmonicMass, sum_mul]
  refine sum_le_sum fun e he' => ?_
  have hpair : numericalBinEligible L η j e.1 e.2 := (mem_filter.mp he').2
  have hu := Nat.mul_pos hpair.2.1 hpair.1
  have hub := bin_product_bound hpair.1 hpair.2.1 hL hη hηone hj hpair.2.2.2
  have hb := actualPaddingBin_cutoff e.1 e.2 hpair.1 hpair.2.1 η X hX j hpair.2.2.2
  rw [Nat.mul_comm e.1 e.2] at hb
  have hc := fullPairProfile_bin_error f g _ h hu hf hg (hdil _ hu hub)
    X T η hX hη.le hb.1 hb.2
  have hw := actualPaddingCoefficient_nonneg e.2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left hc hw).trans_eq ?_
  rw [Nat.mul_comm e.1 e.2]
  ring

theorem fullNumericalBins_error (D Q : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hQ : ∀ p ∈ Q, p.Prime)
    (L η X : ℝ) (hL : 1 ≤ L) (hX : 0 < X) (hη : 0 < η) (hηone : η ≤ 1)
    (f g : ℕ → ℂ) (h : ℕ) (hf : OneBounded f) (hg : OneBounded g) (hdil : Dilation f g L) :
    ‖(∑ j ∈ paddingBinIndices L η,
        fullNumericalBin D (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊) L η j f g h
          (X * Real.exp ((j : ℝ) * η))) -
      (totalPaddingBinMass D Q L η : ℂ) * smoothMean f g h X‖ ≤
      totalPaddingBinMass D Q L η * (2 * η + 1 / X) := by
  rw [← numericalBinHarmonicMass_total D Q hD hQ L η hL, Complex.ofReal_sum,
    sum_mul, ← sum_sub_distrib, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
    one_bin D _ L η X hL hX hη hηone j hj f g h hf hg hdil)

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
