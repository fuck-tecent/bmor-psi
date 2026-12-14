import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.TraceFoundation
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.LargeIntervals
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.TraceBounds
import Mathlib.Tactic.FieldSimp

section

namespace KloostermanProof

open Finset

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- Positive-phase Fourier transform with counting measure on the prime field. -/
noncomputable def threeStepPositiveFourier (W : ZMod p → ℂ) (r : ZMod p) : ℂ :=
  ∑ c : ZMod p, W c * ZMod.stdAddChar (r * c)

theorem threeStepPositiveFourier_zero (W : ZMod p → ℂ) :
    threeStepPositiveFourier W 0 = ∑ c : ZMod p, W c := by
  simp [threeStepPositiveFourier]

theorem threeStepPositiveFourier_eq_dft_neg (W : ZMod p → ℂ) (r : ZMod p) :
    threeStepPositiveFourier W r = ZMod.dft W (-r) := by
  simp [threeStepPositiveFourier, ZMod.dft_apply, smul_eq_mul, mul_comm]

theorem threeStepPositiveFourier_parseval (W : ZMod p → ℂ) :
    (∑ r : ZMod p, ‖threeStepPositiveFourier W r‖ ^ 2) =
      (p : ℝ) * ∑ r : ZMod p, ‖W r‖ ^ 2 := by
  simp_rw [threeStepPositiveFourier_eq_dft_neg]
  calc
    _ = ∑ r : ZMod p, ‖ZMod.dft W r‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    _ = _ := parsevalDFTEnergy W

private def threeStepLowerRightWords (Y : Finset (ZMod p)) : Finset ((ZMod p × ZMod p) × ZMod p) :=
  (Y ×ˢ Y) ×ˢ univ

/-- The lower-right coordinate of the three-step word, with outer entries `bd.1,bd.2`. -/
def threeStepLowerRight (bd : ZMod p × ZMod p) (c : ZMod p) : ZMod p :=
  (threeStepCoords (bd.1, c, bd.2)).1

/-- Weighted pushforward along the lower-right coordinate of the three-step matrix. -/
noncomputable def threeStepLowerRightMass (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (s : ZMod p) : ℂ :=
  ∑ w ∈ (threeStepLowerRightWords Y).filter (fun w => threeStepLowerRight w.1 w.2 = s),
    u w.1.1 * v w.1.2 * W w.2

theorem threeStepLowerRightMass_fourier (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (r : ZMod p) :
    threeStepPositiveFourier (threeStepLowerRightMass Y u v W) r =
      ∑ b ∈ Y, ∑ d ∈ Y, u b * v d * ZMod.stdAddChar (-r * (b+d)) *
        threeStepPositiveFourier W (r*b*d) := by
  let T := threeStepLowerRightWords Y
  let D (w : (ZMod p × ZMod p) × ZMod p) := threeStepLowerRight w.1 w.2
  let B (w : (ZMod p × ZMod p) × ZMod p) := u w.1.1 * v w.1.2 * W w.2
  have hterm (b c d : ZMod p) :
      r * threeStepLowerRight (b,d) c = -r * (b+d) + (r*b*d)*c := by
    change r * (b*c*d-b-d) = _
    ring
  calc
    _ = ∑ s : ZMod p, ∑ w ∈ T.filter (fun w => D w = s),
          B w * ZMod.stdAddChar (r * D w) := by
      unfold threeStepPositiveFourier threeStepLowerRightMass
      refine sum_congr rfl (fun s _ => ?_)
      rw [sum_mul]
      refine sum_congr rfl (fun w hw => ?_)
      have h : threeStepLowerRight w.1 w.2 = s := (mem_filter.mp hw).2
      dsimp only [D, B]
      rw [h]
    _ = ∑ w ∈ T, B w * ZMod.stdAddChar (r * D w) :=
      sum_fiberwise_of_maps_to (g := D) (fun _ _ => mem_univ _) _
    _ = _ := by
      simp only [T, threeStepLowerRightWords, Finset.sum_product, D, B, threeStepPositiveFourier]
      refine sum_congr rfl (fun b _ => sum_congr rfl (fun d _ => ?_))
      rw [mul_sum]
      refine sum_congr rfl (fun c _ => ?_)
      rw [hterm, AddChar.map_add_eq_mul]
      ring

/-- The exact product fiber of the two outer variables, in the order `(b,d)`. -/
def threeStepFrequencyProductFiber (Y : Finset (ZMod p)) (t : ZMod p) :
    Finset (ZMod p × ZMod p) :=
  (Y ×ˢ Y).filter (fun bd => bd.1 * bd.2 = t)

omit [NeZero p] in
theorem threeStepFrequencyProductFiber_zero_card_le (Y : Finset (ZMod p)) :
    (threeStepFrequencyProductFiber Y 0).card ≤ 2 * Y.card := by
  let L := ({0} : Finset (ZMod p)) ×ˢ Y
  let R := Y ×ˢ ({0} : Finset (ZMod p))
  have hsub : threeStepFrequencyProductFiber Y 0 ⊆ L ∪ R := by
    rintro ⟨b,d⟩ hw
    obtain ⟨hY, hz⟩ := mem_filter.mp hw
    obtain ⟨hb, hd⟩ := mem_product.mp hY
    change b*d = 0 at hz
    rcases mul_eq_zero.mp hz with h | h
    · subst b
      exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, hd⟩)
    · subst d
      exact mem_union_right _ (mem_product.mpr ⟨hb, mem_singleton_self _⟩)
  exact (card_le_card hsub).trans ((card_union_le L R).trans (by simp [L, R, two_mul]))

omit [Fact p.Prime] in
private theorem threeStepFrequency_char_norm (t : ZMod p) : ‖ZMod.stdAddChar t‖ = 1 := by
  change ‖(ZMod.toCircle t : ℂ)‖ = 1
  exact Circle.norm_coe _

private theorem threeStepFrequency_norm_fourier_le (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (r : ZMod p) :
    ‖threeStepPositiveFourier (threeStepLowerRightMass Y u v W) r‖ ≤
      ∑ t : ZMod p, ((threeStepFrequencyProductFiber Y t).card : ℝ) *
        ‖threeStepPositiveFourier W (r*t)‖ := by
  let T := Y ×ˢ Y
  let F (t : ZMod p) := ‖threeStepPositiveFourier W (r*t)‖
  have hphase (bd : ZMod p × ZMod p) :
      r * bd.1 * bd.2 = r * (bd.1*bd.2) := mul_assoc _ _ _
  calc
    _ = ‖∑ bd ∈ T, u bd.1 * v bd.2 * ZMod.stdAddChar (-r * (bd.1+bd.2)) *
        threeStepPositiveFourier W (r*bd.1*bd.2)‖ := by
      exact congrArg norm (by
        rw [threeStepLowerRightMass_fourier, show T = Y ×ˢ Y from rfl, Finset.sum_product])
    _ ≤ ∑ bd ∈ T, F (bd.1*bd.2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun bd hbd => ?_))
      obtain ⟨hb, hd⟩ := mem_product.mp hbd
      rw [hphase, norm_mul, norm_mul, norm_mul, threeStepFrequency_char_norm, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hu _ hb)).trans (hv _ hd))
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' (g := fun bd : ZMod p × ZMod p => bd.1*bd.2)
        (fun _ _ => mem_univ _) F]
      refine sum_congr rfl (fun t _ => ?_)
      rw [sum_const, nsmul_eq_mul]
      rfl

/-- Uniform nonzero-frequency bound from the small nonzero product fibers
and the Fourier mass of the middle weight. -/
theorem threeStepLowerRightMass_fourier_norm_le (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (K H : ℝ)
    (hK : ∀ t ≠ 0, ((threeStepFrequencyProductFiber Y t).card : ℝ) ≤ K)
    (hW : (∑ r : ZMod p, ‖threeStepPositiveFourier W r‖) ≤ (p : ℝ))
    (hH : ‖threeStepPositiveFourier W 0‖ ≤ H) (r : ZMod p) (hr : r ≠ 0) :
    ‖threeStepPositiveFourier (threeStepLowerRightMass Y u v W) r‖ ≤
      (p : ℝ)*K+2*H*(Y.card : ℝ) := by
  let F (t : ZMod p) := ‖threeStepPositiveFourier W (r*t)‖
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK 1 one_ne_zero)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hzero : ((threeStepFrequencyProductFiber Y 0).card : ℝ) ≤ 2*(Y.card : ℝ) := by
    exact_mod_cast threeStepFrequencyProductFiber_zero_card_le Y
  have hsum : (∑ t : ZMod p, F t) ≤ (p : ℝ) := by
    exact (Fintype.sum_equiv (Equiv.mulLeft₀ r hr) F
      (fun r => ‖threeStepPositiveFourier W r‖) (fun _ => rfl)).le.trans hW
  calc
    _ ≤ ∑ t : ZMod p, ((threeStepFrequencyProductFiber Y t).card : ℝ) * F t :=
      threeStepFrequency_norm_fourier_le Y u v W hu hv r
    _ ≤ ∑ t : ZMod p, (K * F t + (if t=0 then 2*H*(Y.card : ℝ) else 0)) := by
      refine sum_le_sum (fun t _ => ?_)
      by_cases ht : t = 0
      · subst t
        have hF0 : F 0 ≤ H := by simpa [F] using hH
        rw [ite_eq_left rfl]
        have hmul := mul_le_mul hzero hF0 (norm_nonneg _) (by positivity : 0 ≤ 2*(Y.card : ℝ))
        refine hmul.trans ?_
        rw [show (2 : ℝ)*(Y.card : ℝ)*H = 2*H*(Y.card : ℝ) by ring]
        exact le_add_of_nonneg_left (mul_nonneg hK0 (norm_nonneg _))
      · rw [ite_eq_right ht, add_zero]
        exact mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)
    _ = K * (∑ t : ZMod p, F t) + 2*H*(Y.card : ℝ) := by
      rw [sum_add_distrib, ← mul_sum]
      simp
    _ ≤ _ := by
      rw [mul_comm (p : ℝ) K]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum hK0) (le_refl _)

theorem threeStepLowerRightMass_fourier_zero_norm_le (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (H : ℝ)
    (hH : ‖threeStepPositiveFourier W 0‖ ≤ H) :
    ‖threeStepPositiveFourier (threeStepLowerRightMass Y u v W) 0‖ ≤ (Y.card : ℝ)^2*H := by
  rw [threeStepLowerRightMass_fourier]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
  calc
    _ ≤ ∑ b ∈ Y, ∑ d ∈ Y, H := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun b hb => ?_))
      refine (norm_sum_le _ _).trans (sum_le_sum (fun d hd => ?_))
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hu _ hb)).trans (hv _ hd))).trans hH
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- The zero mode contributes its squared mass divided by the field size.
All nonzero modes are bounded by the same product-fiber estimate. -/
theorem threeStepLowerRightMass_energy_le (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (K H A₃ : ℝ)
    (hK : ∀ t ≠ 0, ((threeStepFrequencyProductFiber Y t).card : ℝ) ≤ K)
    (hW : (∑ r : ZMod p, ‖threeStepPositiveFourier W r‖) ≤ (p : ℝ))
    (hH : ‖threeStepPositiveFourier W 0‖ ≤ H)
    (hA : ‖∑ s : ZMod p, threeStepLowerRightMass Y u v W s‖ ≤ A₃) :
    (∑ s : ZMod p, ‖threeStepLowerRightMass Y u v W s‖ ^ 2) ≤
      A₃^2/(p : ℝ)+((p : ℝ)*K+2*H*(Y.card : ℝ))^2 := by
  let m := threeStepLowerRightMass Y u v W
  let Q := (p : ℝ)*K+2*H*(Y.card : ℝ)
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hterm (r : ZMod p) :
      ‖threeStepPositiveFourier m r‖^2 ≤ Q^2 + (if r=0 then A₃^2 else 0) := by
    by_cases hr : r = 0
    · subst r
      have hA' : ‖threeStepPositiveFourier m 0‖ ≤ A₃ := by
        simpa only [threeStepPositiveFourier_zero] using hA
      rw [ite_eq_left rfl]
      exact (pow_le_pow_left₀ (norm_nonneg _) hA' 2).trans (le_add_of_nonneg_left (sq_nonneg Q))
    · rw [ite_eq_right hr, add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (threeStepLowerRightMass_fourier_norm_le Y u v W hu hv K H hK hW hH r hr) 2
  have hSq : (∑ r : ZMod p, ‖threeStepPositiveFourier m r‖^2) ≤ (p : ℝ)*Q^2+A₃^2 := by
    refine (sum_le_sum (fun r _ => hterm r)).trans_eq ?_
    rw [sum_add_distrib]
    simp [ZMod.card]
  calc
    (∑ s : ZMod p, ‖m s‖^2) ≤ ((p : ℝ)*Q^2+A₃^2)/(p : ℝ) := by
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm, ← threeStepPositiveFourier_parseval]
      exact hSq
    _ = _ := by
      change ((p : ℝ)*Q^2+A₃^2)/(p : ℝ) = A₃^2/(p : ℝ)+Q^2
      field_simp [ne_of_gt hp]
      ring

theorem threeStepLowerRightMass_energy_le_of_middle_mass (Y : Finset (ZMod p)) (u v W : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (K H : ℝ)
    (hK : ∀ t ≠ 0, ((threeStepFrequencyProductFiber Y t).card : ℝ) ≤ K)
    (hW : (∑ r : ZMod p, ‖threeStepPositiveFourier W r‖) ≤ (p : ℝ))
    (hH : ‖threeStepPositiveFourier W 0‖ ≤ H) :
    (∑ s : ZMod p, ‖threeStepLowerRightMass Y u v W s‖ ^ 2) ≤
      ((Y.card : ℝ)^2*H)^2/(p : ℝ)+((p : ℝ)*K+2*H*(Y.card : ℝ))^2 :=
  threeStepLowerRightMass_energy_le Y u v W hu hv K H _ hK hW hH
    (by simpa only [threeStepPositiveFourier_zero] using
      threeStepLowerRightMass_fourier_zero_norm_le Y u v W hu hv H hH)

end KloostermanProof

end

section

namespace KloostermanProof

open scoped Pointwise
open Finset
open KloostermanMoment (fibreWeight)

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- The actual difference multiplicity divided by the size of the original window. -/
noncomputable def normalizedDifferenceWeight (B : Finset (ZMod p)) (t : ZMod p) : ℂ :=
  (fibreWeight B t : ℂ) / (B.card : ℂ)

noncomputable def windowPositiveCharacterSum (B : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ b ∈ B, ZMod.stdAddChar (r*b)

private theorem differenceWeight_char_star (t : ZMod p) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change (star (ZMod.toCircle t : ℂ)) = (ZMod.toCircle (-t) : ℂ)
  rw [Complex.star_def, (ZMod.toCircle (N := p)).map_neg_eq_inv, Circle.coe_inv_eq_conj]

omit [NeZero p] in
theorem normalizedDifferenceWeight_eq_zero_of_not_mem (B : Finset (ZMod p)) {t : ZMod p}
    (ht : t ∉ B-B) :
    normalizedDifferenceWeight B t = 0 := by
  simp [normalizedDifferenceWeight, (KloostermanMoment.fibreWeight_eq_zero_iff B t).mpr ht]

omit [NeZero p] in
theorem normalizedDifferenceWeight_norm_le_one (B : Finset (ZMod p))
    (hB : B.Nonempty) (t : ZMod p) : ‖normalizedDifferenceWeight B t‖ ≤ 1 := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
  rw [normalizedDifferenceWeight, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact (div_le_one hcard).mpr (by exact_mod_cast KloostermanMoment.fibreWeight_le_card B t)

/-- The transform of normalized difference weights is a nonnegative squared modulus. -/
theorem normalizedDifferenceWeight_fourier (B : Finset (ZMod p)) (r : ZMod p) :
    threeStepPositiveFourier (normalizedDifferenceWeight B) r =
      ((‖windowPositiveCharacterSum B r‖ ^ 2 : ℝ) : ℂ) / (B.card : ℂ) := by
  have hzero (t : ZMod p) (ht : t ∉ B-B) :
      (fibreWeight B t : ℂ) * ZMod.stdAddChar (r*t) = 0 := by
    simp [(KloostermanMoment.fibreWeight_eq_zero_iff B t).mpr ht]
  calc
    _ = (∑ t : ZMod p, (fibreWeight B t : ℂ) * ZMod.stdAddChar (r*t)) / (B.card : ℂ) := by
      simp only [threeStepPositiveFourier, normalizedDifferenceWeight, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl (fun t _ => by ring)
    _ = (∑ t ∈ B-B, (fibreWeight B t : ℂ) * ZMod.stdAddChar (r*t)) / (B.card : ℂ) := by
      rw [(sum_subset (subset_univ (B-B)) (fun t _ ht => hzero t ht)).symm]
    _ = (∑ ab ∈ B ×ˢ B, ZMod.stdAddChar (r*(ab.1-ab.2))) / (B.card : ℂ) := by
      congr 1
      exact (KloostermanMoment.sum_difference_pairs B
        (fun t : ZMod p => ZMod.stdAddChar (r*t))).symm
    _ = (windowPositiveCharacterSum B r * star (windowPositiveCharacterSum B r)) / (B.card : ℂ) := by
      congr 1
      simp only [windowPositiveCharacterSum, Finset.sum_product, star_sum, sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, differenceWeight_char_star]
    _ = _ := by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

theorem normalizedDifferenceWeight_fourier_norm (B : Finset (ZMod p)) (r : ZMod p) :
    ‖threeStepPositiveFourier (normalizedDifferenceWeight B) r‖ =
      ‖windowPositiveCharacterSum B r‖ ^ 2 / (B.card : ℝ) := by
  rw [normalizedDifferenceWeight_fourier, norm_div, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

theorem windowPositiveCharacterSum_energy (B : Finset (ZMod p)) :
    (∑ r : ZMod p, ‖windowPositiveCharacterSum B r‖ ^ 2) = (p : ℝ) * (B.card : ℝ) := by
  let I (b : ZMod p) : ℂ := if b ∈ B then 1 else 0
  have hF (r : ZMod p) : threeStepPositiveFourier I r = windowPositiveCharacterSum B r := by
    simp only [threeStepPositiveFourier, I, windowPositiveCharacterSum, ite_mul, one_mul,
      zero_mul]
    rw [← sum_filter]
    simp
  have hI : (∑ b : ZMod p, ‖I b‖^2) = (B.card : ℝ) := by
    have hterm (b : ZMod p) : ‖I b‖^2 = if b ∈ B then (1 : ℝ) else 0 := by
      by_cases hb : b ∈ B <;> simp [I, hb]
    simp_rw [hterm]
    rw [← sum_filter]
    simp
  simpa only [hF, hI] using threeStepPositiveFourier_parseval I

theorem normalizedDifferenceWeight_fourier_l1 (B : Finset (ZMod p)) (hB : B.Nonempty) :
    (∑ r : ZMod p, ‖threeStepPositiveFourier (normalizedDifferenceWeight B) r‖) = (p : ℝ) := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos.mpr hB))
  simp_rw [normalizedDifferenceWeight_fourier_norm]
  rw [← sum_div, windowPositiveCharacterSum_energy, mul_div_cancel_right₀ _ hcard]

theorem normalizedDifferenceWeight_fourier_norm_zero (B : Finset (ZMod p)) (hB : B.Nonempty) :
    ‖threeStepPositiveFourier (normalizedDifferenceWeight B) 0‖ = (B.card : ℝ) := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos.mpr hB))
  rw [normalizedDifferenceWeight_fourier_norm]
  simp only [windowPositiveCharacterSum, zero_mul, AddChar.map_zero_eq_one, sum_const, nsmul_eq_mul,
    mul_one, Complex.norm_natCast]
  rw [pow_two, mul_div_cancel_right₀ _ hcard]

theorem threeStepLowerRightMass_differenceWeight_fourier_norm_le
    (Y B : Finset (ZMod p)) (hB : B.Nonempty) (u v : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (K : ℝ)
    (hK : ∀ t ≠ 0, ((threeStepFrequencyProductFiber Y t).card : ℝ) ≤ K)
    (r : ZMod p) (hr : r ≠ 0) :
    ‖threeStepPositiveFourier (threeStepLowerRightMass Y u v (normalizedDifferenceWeight B)) r‖ ≤
      (p : ℝ)*K+2*(B.card : ℝ)*(Y.card : ℝ) :=
  threeStepLowerRightMass_fourier_norm_le Y u v (normalizedDifferenceWeight B) hu hv K
    (B.card : ℝ) hK (normalizedDifferenceWeight_fourier_l1 B hB).le
    (normalizedDifferenceWeight_fourier_norm_zero B hB).le r hr

/-- Three-step lower-right energy for actual normalized difference weights. -/
theorem threeStepLowerRightMass_differenceWeight_energy_le
    (Y B : Finset (ZMod p)) (hB : B.Nonempty) (u v : ZMod p → ℂ)
    (hu : ∀ b ∈ Y, ‖u b‖ ≤ 1) (hv : ∀ d ∈ Y, ‖v d‖ ≤ 1) (K : ℝ)
    (hK : ∀ t ≠ 0, ((threeStepFrequencyProductFiber Y t).card : ℝ) ≤ K) :
    (∑ s : ZMod p, ‖threeStepLowerRightMass Y u v (normalizedDifferenceWeight B) s‖ ^ 2) ≤
      ((Y.card : ℝ)^2*(B.card : ℝ))^2/(p : ℝ)+((p : ℝ)*K+2*(B.card : ℝ)*(Y.card : ℝ))^2 :=
  threeStepLowerRightMass_energy_le_of_middle_mass Y u v (normalizedDifferenceWeight B)
    hu hv K (B.card : ℝ) hK (normalizedDifferenceWeight_fourier_l1 B hB).le
    (normalizedDifferenceWeight_fourier_norm_zero B hB).le

end KloostermanProof

end

section

namespace KloostermanProof

open Finset
open KloostermanMoment (fibreWeight)

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- Fourier inversion in the positive-phase convention used for the weights. -/
theorem threeStepPositiveFourier_inversion_mul (F : ZMod p → ℂ) (z : ZMod p) :
    (p : ℂ) * F z = ∑ a : ZMod p, threeStepPositiveFourier F a * ZMod.stdAddChar (-a*z) := by
  have hfun : threeStepPositiveFourier F = fun a => ZMod.dft F (-a) :=
    funext (threeStepPositiveFourier_eq_dft_neg F)
  have h : ZMod.dft (threeStepPositiveFourier F) z = (p : ℂ) * F z := by
    rw [hfun, ZMod.dft_comp_neg, ZMod.dft_dft]
    simp only [neg_neg, smul_eq_mul]
  calc
    _ = ZMod.dft (threeStepPositiveFourier F) z := h.symm
    _ = _ := by
      rw [ZMod.dft_apply]
      refine sum_congr rfl (fun a _ => ?_)
      rw [smul_eq_mul, neg_mul]
      exact mul_comm _ _

/-- The reciprocal incidence with complex weights. -/
noncomputable def smoothedReciprocalIncidence (F G : ZMod p → ℂ) (r k : ZMod p) : ℂ :=
  ∑ x ∈ (univ.erase 0 : Finset (ZMod p)), G x * F (r/x-k)

/-- The phases from the two Fourier inversions give a genuine two-frequency Kloosterman sum. -/
noncomputable def reciprocalIncidenceFrequency (r k a b : ZMod p) : ℂ :=
  ZMod.stdAddChar (a*k) * twoFrequency (-b) (-a*r)

theorem reciprocalIncidenceFrequency_eq_sum (r k a b : ZMod p) :
    reciprocalIncidenceFrequency r k a b =
      ∑ x ∈ (univ.erase 0 : Finset (ZMod p)),
        ZMod.stdAddChar (-b*x) * ZMod.stdAddChar (-a*(r/x-k)) := by
  have hne : (univ.filter (fun x : ZMod p => x ≠ 0)) = univ.erase 0 := by
    ext x
    simp
  rw [reciprocalIncidenceFrequency, twoFrequency, hne, mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  rw [div_eq_mul_inv]
  ring

theorem reciprocalIncidenceFrequency_zero (r k : ZMod p) :
    reciprocalIncidenceFrequency r k 0 0 = (p : ℂ)-1 := by
  rw [reciprocalIncidenceFrequency_eq_sum]
  simp only [neg_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]
  apply eq_sub_iff_add_eq.mpr
  have hsum : (∑ x ∈ (univ.erase 0 : Finset (ZMod p)), (1 : ℂ)) + 1 =
      ∑ x : ZMod p, (1 : ℂ) :=
    sum_erase_add _ _ (mem_univ _)
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, ZMod.card] using hsum

private theorem reciprocalIncidenceFrequency_norm (r k a b : ZMod p) (hr : r ≠ 0) :
    ‖reciprocalIncidenceFrequency r k a b‖ ≤
      2*Real.sqrt (p : ℝ)+(if a=0 ∧ b=0 then (p : ℝ) else 0) := by
  by_cases hz : a=0 ∧ b=0
  · obtain ⟨rfl,rfl⟩ := hz
    rw [reciprocalIncidenceFrequency_zero, ite_eq_left ⟨rfl,rfl⟩]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hn : ‖(p : ℂ)-1‖ = (p : ℝ)-1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp1)]
    rw [hn]
    linarith only [Real.sqrt_nonneg (p : ℝ)]
  · rw [ite_eq_right hz, add_zero, reciprocalIncidenceFrequency, norm_mul]
    have hchar : ‖ZMod.stdAddChar (a*k)‖ = 1 := Circle.norm_coe _
    rw [hchar, one_mul]
    refine twoFrequency_weil _ _ ?_
    by_cases hb : b=0
    · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr (fun ha => hz ⟨ha,hb⟩)) hr)
    · exact Or.inl (neg_ne_zero.mpr hb)

theorem smoothedReciprocalIncidence_fourier (F G : ZMod p → ℂ) (r k : ZMod p) :
    (p : ℂ)^2 * smoothedReciprocalIncidence F G r k =
      ∑ a : ZMod p, ∑ b : ZMod p,
        (threeStepPositiveFourier F a * threeStepPositiveFourier G b) *
          reciprocalIncidenceFrequency r k a b := by
  let X := (univ : Finset (ZMod p)).erase 0
  let f := threeStepPositiveFourier F
  let g := threeStepPositiveFourier G
  let A (x a : ZMod p) := ZMod.stdAddChar (-a*(r/x-k))
  let C (x b : ZMod p) := ZMod.stdAddChar (-b*x)
  have hpoint (x : ZMod p) : (p : ℂ)^2 * (G x * F (r/x-k)) =
      ∑ a : ZMod p, ∑ b : ZMod p, (f a*g b) * (C x b*A x a) := by
    calc
      _ = ((p : ℂ)*F (r/x-k))*((p : ℂ)*G x) := by ring
      _ = (∑ a : ZMod p, f a*A x a) * (∑ b : ZMod p, g b*C x b) := by
        rw [threeStepPositiveFourier_inversion_mul F, threeStepPositiveFourier_inversion_mul G]
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl (fun a _ => ?_)
        rw [mul_sum]
        exact sum_congr rfl (fun b _ => by ring)
  change (p : ℂ)^2 * (∑ x ∈ X, G x * F (r/x-k)) = _
  rw [mul_sum]
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [reciprocalIncidenceFrequency_eq_sum, mul_sum]

/-- The incidence norm bound, keeping the two zero-mode masses explicit. -/
theorem smoothedReciprocalIncidence_norm_le (F G : ZMod p → ℂ) (r k : ZMod p) (hr : r ≠ 0)
    (hF : (∑ a : ZMod p, ‖threeStepPositiveFourier F a‖) ≤ (p : ℝ))
    (hG : (∑ b : ZMod p, ‖threeStepPositiveFourier G b‖) ≤ (p : ℝ)) :
    ‖smoothedReciprocalIncidence F G r k‖ ≤
      ‖threeStepPositiveFourier F 0‖*‖threeStepPositiveFourier G 0‖/(p : ℝ)+2*Real.sqrt (p : ℝ) := by
  let f (a : ZMod p) := ‖threeStepPositiveFourier F a‖
  let g (b : ZMod p) := ‖threeStepPositiveFourier G b‖
  let C := smoothedReciprocalIncidence F G r k
  let E := 2*Real.sqrt (p : ℝ)
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hmass : (∑ a : ZMod p, f a)*(∑ b : ZMod p, g b) ≤ (p : ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul hF hG (sum_nonneg (fun _ _ => norm_nonneg _)) hp.le
  have hsum :
      (∑ a : ZMod p, ∑ b : ZMod p, f a*g b*(E+(if a=0 ∧ b=0 then (p : ℝ) else 0))) =
      E*((∑ a : ZMod p, f a)*(∑ b : ZMod p, g b))+(p : ℝ)*f 0*g 0 := by
    have hterm (a b : ZMod p) :
        f a*g b*(E+(if a=0 ∧ b=0 then (p : ℝ) else 0)) =
          (E*f a)*g b+(if a=0 then if b=0 then (p : ℝ)*f 0*g 0 else 0 else 0) := by
      by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb] <;> ring
    simp_rw [hterm, sum_add_distrib]
    congr 1
    · simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum]
      ring
    · have hb (a : ZMod p) :
          (∑ b : ZMod p, if a=0 then if b=0 then (p : ℝ)*f 0*g 0 else 0 else 0) =
            if a=0 then (p : ℝ)*f 0*g 0 else 0 := by
        by_cases ha : a=0 <;> simp [ha]
      simp [hb]
  have hscaled : (p : ℝ)^2 * ‖C‖ ≤
      (p : ℝ)*f 0*g 0+E*(p : ℝ)^2 := by
    calc
      _ = ‖(p : ℂ)^2 * C‖ := by rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = ‖∑ a : ZMod p, ∑ b : ZMod p,
          (threeStepPositiveFourier F a*threeStepPositiveFourier G b)*reciprocalIncidenceFrequency r k a b‖ := by
        rw [show C = smoothedReciprocalIncidence F G r k from rfl, smoothedReciprocalIncidence_fourier]
      _ ≤ ∑ a : ZMod p, ∑ b : ZMod p, f a*g b*(E+(if a=0 ∧ b=0 then (p : ℝ) else 0)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum (fun a _ => ?_))
        refine (norm_sum_le _ _).trans (sum_le_sum (fun b _ => ?_))
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (reciprocalIncidenceFrequency_norm r k a b hr)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := hsum
      _ ≤ _ := by
        rw [add_comm (E*((∑ a : ZMod p, f a)*(∑ b : ZMod p, g b)))]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hmass hE)
  calc
    ‖C‖ ≤ ((p : ℝ)*f 0*g 0+E*(p : ℝ)^2)/(p : ℝ)^2 := by
      apply (le_div_iff₀ (pow_pos hp 2)).mpr
      simpa only [mul_comm ‖C‖] using hscaled
    _ = _ := by
      change ((p : ℝ)*f 0*g 0+E*(p : ℝ)^2)/(p : ℝ)^2 =
        f 0*g 0/(p : ℝ)+E
      field_simp [ne_of_gt hp]

/-- The normalized difference weight viewed as a real function. -/
noncomputable def realNormalizedDifferenceWeight (B : Finset (ZMod p)) (t : ZMod p) : ℝ :=
  (fibreWeight B t : ℝ) / (B.card : ℝ)

omit [NeZero p] in
theorem realNormalizedDifferenceWeight_nonneg (B : Finset (ZMod p)) (t : ZMod p) :
    0 ≤ realNormalizedDifferenceWeight B t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [NeZero p] in
theorem ofReal_realNormalizedDifferenceWeight (B : Finset (ZMod p)) (t : ZMod p) :
    (realNormalizedDifferenceWeight B t : ℂ) = normalizedDifferenceWeight B t := by
  simp [realNormalizedDifferenceWeight, normalizedDifferenceWeight]

/-- Uniform reciprocal incidence of two actual smoothed difference windows. -/
theorem normalizedDifferenceWeight_reciprocalIncidence_le
    (B E : Finset (ZMod p)) (hB : B.Nonempty) (hE : E.Nonempty) (r k : ZMod p) (hr : r ≠ 0) :
    (∑ x ∈ (univ.erase 0 : Finset (ZMod p)),
        realNormalizedDifferenceWeight E x * realNormalizedDifferenceWeight B (r/x-k)) ≤
      (B.card : ℝ)*(E.card : ℝ)/(p : ℝ)+2*Real.sqrt (p : ℝ) := by
  let S := ∑ x ∈ (univ.erase 0 : Finset (ZMod p)),
    realNormalizedDifferenceWeight E x * realNormalizedDifferenceWeight B (r/x-k)
  have hcast : (S : ℂ) = smoothedReciprocalIncidence
      (normalizedDifferenceWeight B) (normalizedDifferenceWeight E) r k := by
    simp only [S, smoothedReciprocalIncidence, Complex.ofReal_sum, Complex.ofReal_mul,
      ofReal_realNormalizedDifferenceWeight]
  calc
    S ≤ |S| := le_abs_self _
    _ = ‖smoothedReciprocalIncidence (normalizedDifferenceWeight B)
        (normalizedDifferenceWeight E) r k‖ := by rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      simpa only [normalizedDifferenceWeight_fourier_norm_zero B hB,
        normalizedDifferenceWeight_fourier_norm_zero E hE] using
        smoothedReciprocalIncidence_norm_le (normalizedDifferenceWeight B)
          (normalizedDifferenceWeight E) r k hr
          (normalizedDifferenceWeight_fourier_l1 B hB).le
          (normalizedDifferenceWeight_fourier_l1 E hE).le

end KloostermanProof

end

section

namespace KloostermanProof

open scoped ComplexConjugate

private def rowNonzero (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter fun y : ZMod q => y ≠ 0

private theorem rowCharStar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [(ZMod.toCircle (N := q)).map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem rowSumMul {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (c : ZMod q) (hc : c ≠ 0) (f : ZMod q → ℂ) :
    (∑ y ∈ rowNonzero q, f (y * c)) = ∑ y ∈ rowNonzero q, f y := by
  refine Finset.sum_equiv (Equiv.mulRight₀ c hc) ?_ (fun _ _ => rfl)
  intro y
  change y ∈ rowNonzero q ↔ y * c ∈ rowNonzero q
  simp [rowNonzero, mul_eq_zero, hc]

/-- In a product of two rows, replace the second nonzero variable by its ratio to the first. -/
theorem twoFrequency_row_product {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u n : ZMod q) :
    twoFrequency s n * star (twoFrequency u n) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod q => z ≠ 0),
        twoFrequency (s - u * z) (n * (1 - z⁻¹)) := by
  calc
    _ = ∑ x ∈ rowNonzero q, ∑ y ∈ rowNonzero q,
        ZMod.stdAddChar (s * x + n * x⁻¹ - (u * y + n * y⁻¹)) := by
      unfold twoFrequency
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [rowCharStar, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
    _ = ∑ x ∈ rowNonzero q, ∑ z ∈ rowNonzero q,
        ZMod.stdAddChar (s * x + n * x⁻¹ - (u * (z * x) + n * (z * x)⁻¹)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact (rowSumMul x (Finset.mem_filter.mp hx).2 (fun y =>
        ZMod.stdAddChar (s * x + n * x⁻¹ - (u * y + n * y⁻¹)))).symm
    _ = ∑ x ∈ rowNonzero q, ∑ z ∈ rowNonzero q,
        ZMod.stdAddChar ((s - u * z) * x + (n * (1 - z⁻¹)) * x⁻¹) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      congr 1
      rw [mul_inv_rev]
      ring
    _ = _ := Finset.sum_comm

/-- Transfer a nonzero scalar from the second frequency to the first. -/
theorem twoFrequency_mul_arguments {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (a b c : ZMod q) (hc : c ≠ 0) :
    twoFrequency a (b * c) = twoFrequency (a * c) b := by
  symm
  calc
    _ = ∑ x ∈ rowNonzero q, ZMod.stdAddChar (a * (x * c) + (b * c) * (x * c)⁻¹) := by
      unfold twoFrequency
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [mul_inv_rev]
      have hb : (b * c) * (c⁻¹ * x⁻¹) = b * x⁻¹ := by
        rw [← mul_assoc, mul_assoc b c c⁻¹, mul_inv_cancel₀ hc, mul_one]
      rw [hb]
      ring
    _ = _ := rowSumMul c hc (fun x => ZMod.stdAddChar (a * x + (b * c) * x⁻¹))

private theorem rowCharSum {q : ℕ} [NeZero q] (a : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (a * x)) = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, ZMod.card]
  · simpa [ha] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ha))

/-- Complete additive-character sum after omitting the zero residue. -/
theorem twoFrequency_right_zero {q : ℕ} [NeZero q] (a : ZMod q) :
    twoFrequency a 0 = (if a = 0 then (q : ℂ) else 0) - 1 := by
  have hNZ : rowNonzero q = Finset.univ.erase 0 := by
    ext x
    simp [rowNonzero]
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (ZMod q))
    (fun x => ZMod.stdAddChar (a * x)) (Finset.mem_univ (0 : ZMod q))
  simp only [mul_zero, AddChar.map_zero_eq_one] at hsum
  unfold twoFrequency
  simp only [zero_mul, add_zero]
  change (∑ x ∈ rowNonzero q, ZMod.stdAddChar (a * x)) =
    (if a = 0 then (q : ℂ) else 0) - 1
  rw [hNZ, ← rowCharSum]
  exact eq_sub_of_add_eq hsum

theorem twoFrequency_zero_left_of_ne_zero {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (n : ZMod q) (hn : n ≠ 0) :
    twoFrequency 0 n = -1 := by
  have hreindex : (∑ x ∈ rowNonzero q, ZMod.stdAddChar (n * x)) =
      ∑ x ∈ rowNonzero q, ZMod.stdAddChar (n * x⁻¹) := by
    refine Finset.sum_equiv (Equiv.inv (ZMod q)) ?_ ?_
    · intro x
      change x ∈ rowNonzero q ↔ x⁻¹ ∈ rowNonzero q
      simp [rowNonzero]
    · intro x _
      change ZMod.stdAddChar (n * x) = ZMod.stdAddChar (n * (x⁻¹)⁻¹)
      rw [inv_inv]
  have heq : twoFrequency 0 n = twoFrequency n 0 := by
    unfold twoFrequency
    simpa only [rowNonzero, zero_mul, zero_add, add_zero] using hreindex.symm
  simp [heq, twoFrequency_right_zero, hn]

/-- Put the nonzero second frequency back in the standard position; the modulus is added
exactly when the first frequencies agree, due to the z = 1 summand. -/
theorem twoFrequency_row_product_sub {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s u n : ZMod q) (hn : n ≠ 0) :
    twoFrequency s n * star (twoFrequency u n) -
      (∑ z ∈ Finset.univ.filter (fun z : ZMod q => z ≠ 0),
        twoFrequency (s + u - u * z - s / z) n) =
      if s = u then (q : ℂ) else 0 := by
  rw [twoFrequency_row_product, ← Finset.sum_sub_distrib]
  change (∑ z ∈ rowNonzero q,
    (twoFrequency (s - u * z) (n * (1 - z⁻¹)) -
      twoFrequency (s + u - u * z - s / z) n)) = _
  calc
    _ = ∑ z ∈ rowNonzero q, if z = 1 then (if s = u then (q : ℂ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases hz1 : z = 1
      · subst z
        have hfreq : s + u - u * 1 - s / 1 = 0 := by simp
        have hfreq' : n * (1 - (1 : ZMod q)⁻¹) = 0 := by simp
        rw [hfreq, hfreq', mul_one, twoFrequency_right_zero,
          twoFrequency_zero_left_of_ne_zero n hn]
        simp only [sub_eq_zero, ite_true]
        ring
      · have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
        have hc : 1 - z⁻¹ ≠ 0 := by
          intro h
          have hinv : z⁻¹ = 1 := (sub_eq_zero.mp h).symm
          exact hz1 (by simpa only [inv_inv, inv_one] using congrArg Inv.inv hinv)
        have hphase : (s - u * z) * (1 - z⁻¹) = s + u - u * z - s / z := by
          rw [div_eq_mul_inv]
          linear_combination u * (inv_mul_cancel₀ hz0 : z⁻¹ * z = 1)
        rw [ite_eq_right hz1, twoFrequency_mul_arguments _ _ _ hc, hphase, sub_self]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      simp [rowNonzero]

end KloostermanProof

end

section

open scoped Pointwise
open Finset
open KloostermanProof

namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

/-- The nonnegative coefficients in the positive-phase Fourier synthesis of the
normalized difference weight. -/
noncomputable def affineDifferenceSpectrum (U : Finset (ZMod p)) (h : ZMod p) : ℝ :=
  ‖windowPositiveCharacterSum U (-h)‖^2 / (U.card : ℝ) / (p : ℝ)

theorem affineDifferenceSpectrum_nonneg (U : Finset (ZMod p)) (h : ZMod p) :
    0 ≤ affineDifferenceSpectrum U h := by
  unfold affineDifferenceSpectrum
  positivity

private theorem affineDifferenceSpectrum_eq_norm (U : Finset (ZMod p)) (h : ZMod p) :
    affineDifferenceSpectrum U h =
      ‖threeStepPositiveFourier (normalizedDifferenceWeight U) (-h)‖ / (p : ℝ) := by
  rw [normalizedDifferenceWeight_fourier_norm, affineDifferenceSpectrum]

theorem affineDifferenceSpectrum_sum (U : Finset (ZMod p)) (hU : U.Nonempty) :
    (∑ h : ZMod p, affineDifferenceSpectrum U h) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp_rw [affineDifferenceSpectrum_eq_norm]
  rw [← sum_div, show (∑ h : ZMod p,
      ‖threeStepPositiveFourier (normalizedDifferenceWeight U) (-h)‖) = (p : ℝ) from
    (Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)).trans
      (normalizedDifferenceWeight_fourier_l1 U hU), div_self hp]

theorem affineDifferenceSpectrum_le (U : Finset (ZMod p)) (hU : U.Nonempty) (h : ZMod p) :
    affineDifferenceSpectrum U h ≤ (U.card : ℝ)/(p : ℝ) := by
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hU)
  have hsum : ‖windowPositiveCharacterSum U (-h)‖ ≤ (U.card : ℝ) := by
    unfold windowPositiveCharacterSum
    calc
      _ ≤ ∑ u ∈ U, ‖ZMod.stdAddChar (-h*u)‖ := norm_sum_le _ _
      _ = _ := by
        have hchar (u : ZMod p) : ‖ZMod.stdAddChar (-h*u)‖ = 1 := Circle.norm_coe _
        simp only [hchar, sum_const, nsmul_eq_mul, mul_one]
  unfold affineDifferenceSpectrum
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (div_le_iff₀ hUpos).mpr
  simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hsum 2

theorem affineDifferenceSpectrum_zero (U : Finset (ZMod p)) (hU : U.Nonempty) :
    affineDifferenceSpectrum U 0 = (U.card : ℝ)/(p : ℝ) := by
  rw [affineDifferenceSpectrum_eq_norm, neg_zero, normalizedDifferenceWeight_fourier_norm_zero U hU]

theorem normalizedDifferenceWeight_eq_affineDifferenceSpectrum (U : Finset (ZMod p))
    (d : ZMod p) :
    normalizedDifferenceWeight U d =
      ∑ h : ZMod p, (affineDifferenceSpectrum U h : ℂ) * ZMod.stdAddChar (h*d) := by
  let F := threeStepPositiveFourier (normalizedDifferenceWeight U)
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hμ (h : ZMod p) : (affineDifferenceSpectrum U h : ℂ) = F (-h) / (p : ℂ) := by
    simp only [affineDifferenceSpectrum, F, normalizedDifferenceWeight_fourier,
      Complex.ofReal_div, Complex.ofReal_natCast]
  calc
    _ = (∑ h : ZMod p, F h * ZMod.stdAddChar (-h*d)) / (p : ℂ) := by
      apply (eq_div_iff hp).mpr
      rw [mul_comm]
      exact threeStepPositiveFourier_inversion_mul (normalizedDifferenceWeight U) d
    _ = (∑ h : ZMod p, F (-h) * ZMod.stdAddChar (h*d)) / (p : ℂ) := by
      apply congrArg (fun z : ℂ => z / (p : ℂ))
      refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ ?_
      intro h
      change F h * ZMod.stdAddChar (-h*d) = F (-(-h)) * ZMod.stdAddChar (-h*d)
      rw [neg_neg]
    _ = _ := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun h _ => ?_
      rw [hμ, div_eq_mul_inv]
      ring

private def affineDualDifferenceFactors (h2 : (2 : ZMod p) ≠ 0) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun z := ((z.1-z.2)/2, (z.1+z.2)/2)
  invFun w := (w.1+w.2, w.2-w.1)
  left_inv z := by ext <;> dsimp <;> field_simp [h2] <;> ring
  right_inv w := by ext <;> dsimp <;> field_simp [h2] <;> ring

/-- The additive Fourier coefficient of the discriminant character is a
two-frequency Kloosterman sum with square first argument, including at zero. -/
theorem discriminantChar_fourier_eq_twoFrequency (hp : p ≠ 2) (r : ZMod p) :
    (∑ t : ZMod p, (discriminantChar p t : ℂ) * ZMod.stdAddChar (r*t)) =
      twoFrequency (r^2) 1 := by
  by_cases hr : r = 0
  · subst r
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), twoFrequency_zero_left_of_ne_zero 1 one_ne_zero]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, ← Int.cast_sum,
      discriminantChar_sum hp, Int.cast_neg, Int.cast_one]
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  let ψ (t : ZMod p) := ZMod.stdAddChar (r*t)
  have hroots (t : ZMod p) :
      (((univ : Finset (ZMod p)).filter (fun z => z^2=t^2-4)).card : ℤ) =
        1 + discriminantChar p t := by
    rw [add_comm (1 : ℤ)]
    simpa [discriminantChar, Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hchar (t^2-4)
  have hrow (t : ZMod p) :
      (∑ z : ZMod p, if z^2=t^2-4 then ψ t else 0) =
        ψ t + (discriminantChar p t : ℂ)*ψ t := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcast := congrArg (fun j : ℤ => (j : ℂ)) (hroots t)
    push_cast at hcast
    rw [hcast, add_mul, one_mul]
  have hfactor :
      (∑ t : ZMod p, ∑ z : ZMod p, if z^2=t^2-4 then ψ t else 0) =
      ∑ u : ZMod p, ∑ v : ZMod p, if u*v=1 then ψ (u+v) else 0 := by
    rw [← Fintype.sum_prod_type' (fun (t z : ZMod p) => if z^2=t^2-4 then ψ t else 0),
      ← Fintype.sum_prod_type' (fun (u v : ZMod p) => if u*v=1 then ψ (u+v) else 0)]
    refine Fintype.sum_equiv (affineDualDifferenceFactors h2) _ _ ?_
    rintro ⟨t,z⟩
    change (if z^2=t^2-4 then ψ t else 0) =
      if ((t-z)/2)*((t+z)/2)=1 then ψ ((t-z)/2+(t+z)/2) else 0
    have hdiff : (t-z)/2+(t+z)/2=t := by field_simp [h2]; ring
    rw [hdiff]
    apply if_congr _ rfl rfl
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2)]
    constructor <;> intro hz <;> linear_combination -hz
  have hnz (u : ZMod p) :
      (∑ v : ZMod p, if u*v=1 then ψ (u+v) else 0) =
        if u ≠ 0 then ψ (u+u⁻¹) else 0 := by
    by_cases hu : u = 0
    · simp [hu]
    · have hv (v : ZMod p) : u*v=1 ↔ v=u⁻¹ := by
        rw [← one_div, eq_div_iff hu, mul_comm v u]
      simp_rw [hv]
      simp [hu]
  have hK : (∑ t : ZMod p, ∑ z : ZMod p, if z^2=t^2-4 then ψ t else 0) =
      twoFrequency r r := by
    rw [hfactor]
    simp_rw [hnz, ← sum_filter]
    simp only [twoFrequency, ψ, mul_add]
  have hψ : (∑ t : ZMod p, ψ t) = 0 := by
    simpa only [ψ, AddChar.mulShift_apply] using (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hr))
  simp_rw [hrow, sum_add_distrib] at hK
  rw [hψ, zero_add] at hK
  rw [hK]
  simpa only [one_mul, pow_two] using twoFrequency_mul_arguments r 1 r hr

/-- The affine discriminant character averaged against the normalized difference
multiplicity on the original window. -/
noncomputable def affineDiscriminantWindow (U : Finset (ZMod p)) (x y : ZMod p) : ℝ :=
  ∑ d ∈ U-U, realNormalizedDifferenceWeight U d * (discriminantChar p (x*d+y) : ℝ)

private theorem affineDiscriminant_complete_frequency (hp : p ≠ 2) (x y h : ZMod p)
    (hx : x ≠ 0) :
    (∑ d : ZMod p, ZMod.stdAddChar (h*d) * (discriminantChar p (x*d+y) : ℂ)) =
      twoFrequency ((x⁻¹)^2 * h^2) 1 * ZMod.stdAddChar (-h*x⁻¹*y) := by
  let e := (Equiv.mulLeft₀ x hx).trans (Equiv.addRight y)
  have he (d : ZMod p) : e d = x*d+y := rfl
  calc
    _ = ∑ d : ZMod p, (discriminantChar p (e d) : ℂ) *
        ZMod.stdAddChar ((h*x⁻¹)*(e d)) * ZMod.stdAddChar (-h*x⁻¹*y) := by
      refine sum_congr rfl fun d _ => ?_
      rw [he, mul_assoc, ← AddChar.map_add_eq_mul]
      have hphase : (h*x⁻¹)*(x*d+y) + -h*x⁻¹*y = h*d := by
        field_simp [hx]
        ring
      rw [hphase, mul_comm]
    _ = (∑ t : ZMod p, (discriminantChar p t : ℂ) *
        ZMod.stdAddChar ((h*x⁻¹)*t)) * ZMod.stdAddChar (-h*x⁻¹*y) := by
      rw [sum_mul]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [discriminantChar_fourier_eq_twoFrequency hp (h*x⁻¹), mul_pow, mul_comm (h^2)]

/-- The affine difference-window average has an exact spectral expansion on
every nonzero slope. -/
theorem affineDiscriminantWindow_eq_spectral (hp : p ≠ 2) (U : Finset (ZMod p))
    (x y : ZMod p) (hx : x ≠ 0) :
    (affineDiscriminantWindow U x y : ℂ) =
      ∑ h : ZMod p, (affineDifferenceSpectrum U h : ℂ) *
        twoFrequency ((x⁻¹)^2 * h^2) 1 * ZMod.stdAddChar (-h*x⁻¹*y) := by
  have hcast : (affineDiscriminantWindow U x y : ℂ) =
      ∑ d : ZMod p, normalizedDifferenceWeight U d * (discriminantChar p (x*d+y) : ℂ) := by
    unfold affineDiscriminantWindow
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, ofReal_realNormalizedDifferenceWeight,
      Complex.ofReal_intCast]
    refine sum_subset (subset_univ _) fun d _ hd => ?_
    rw [normalizedDifferenceWeight_eq_zero_of_not_mem U hd, zero_mul]
  rw [hcast]
  simp_rw [normalizedDifferenceWeight_eq_affineDifferenceSpectrum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum, affineDiscriminant_complete_frequency hp x y h hx]
  simp only [mul_assoc]

end KloostermanMoment

end

section

open Finset KloostermanWindow KloostermanProof
namespace KloostermanMoment
theorem cubic_full_row {p : ℕ} [NeZero p] [Fact p.Prime] (a : ZMod p) (ha : a≠0)
    (N : ℕ) (hN : 1 ≤ N) (hNp : N ≤ p) (α β : ℕ → ℂ)
    (hα : ∀ m∈Icc 1 p, ‖α m‖≤1) (hβ : ∀ n∈Icc 1 N, ‖β n‖≤1)
    (s : ℝ) (hs : (p:ℝ)^s ≤ N) :
    ‖rawSum a p N α β‖ ≤ 2*(p:ℝ)*N*(p:ℝ)^(1/2-s/4) := by
  have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr (NeZero.pos p)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have h := long_interval_bound a ha p N (Fact.out : p.Prime).one_le hN
    le_rfl hNp α β hα hβ
  change ‖rawSum a p N α β‖≤2*(p:ℝ)*Real.sqrt ((p:ℝ)*N) at h
  have hb : (p:ℝ)^2 ≤ (N:ℝ)^2*(p:ℝ)^(2-s) := by
    calc
      _ = (p:ℝ)^s*(p:ℝ)^(2-s) := by
        rw [←Real.rpow_add hp0,show s+(2-s)=2 by ring,Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hs.trans (by nlinarith)) (by positivity)
  refine h.trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ)≠0)).mp
  have he : ((p:ℝ)^(1/2-s/4))^4=(p:ℝ)^(2-s) := by
    rw [←Real.rpow_mul_natCast hp0.le]
    congr 1
    push_cast
    ring
  rw [mul_pow,mul_pow _ ((p:ℝ)^(1/2-s/4)),he,show Real.sqrt ((p:ℝ)*N)^4=((p:ℝ)*N)^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
  calc
    _ = (16*(p:ℝ)^4*(N:ℝ)^2)*(p:ℝ)^2 := by ring
    _ ≤ (16*(p:ℝ)^4*(N:ℝ)^2)*((N:ℝ)^2*(p:ℝ)^(2-s)) := by gcongr
    _ = _ := by ring

variable {p : ℕ} [NeZero p] [Fact p.Prime]
noncomputable def linearKernel (v a : ZMod p) := twoFrequency (v*a) 1
end KloostermanMoment

end

section

open Finset KloostermanProof KloostermanWindow

namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

private theorem wedge_orth (c : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar (c*m)) = if c = 0 then (p : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero, mul_comm] using
    AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar p)

private theorem wedge_char_star (c : ZMod p) :
    star (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
  rw [AddChar.map_neg_eq_conj]
  rfl

set_option maxHeartbeats 800000 in
private theorem wedge_complete (h v w : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar (h*m) * (twoFrequency m v * star (twoFrequency m w))) =
      (p : ℂ) * ∑ x ∈ (univ : Finset (ZMod p)).erase 0,
        if x+h ≠ 0 then ZMod.stdAddChar (v*x⁻¹-w*(x+h)⁻¹) else 0 := by
  let S := (univ : Finset (ZMod p)).erase 0
  have hS : (univ : Finset (ZMod p)).filter (fun x => x ≠ 0) = S := by
    ext x
    simp [S]
  let F (m x y : ZMod p) :=
    ZMod.stdAddChar ((h+x-y)*m) * ZMod.stdAddChar (v*x⁻¹-w*y⁻¹)
  calc
    _ = ∑ m : ZMod p, ∑ x ∈ S, ∑ y ∈ S, F m x y := by
      refine sum_congr rfl fun m _ => ?_
      simp only [twoFrequency, hS, star_sum, wedge_char_star]
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      dsimp [F]
      rw [show -(m*y+w*y⁻¹) = -(m*y)+ -(w*y⁻¹) by ring,
        show (h+x-y)*m = h*m+m*x+ -(m*y) by ring,
        sub_eq_add_neg]
      simp only [AddChar.map_add_eq_mul]
      ring
    _ = ∑ x ∈ S, ∑ m : ZMod p, ∑ y ∈ S, F m x y := sum_comm
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ m : ZMod p, F m x y := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp_rw [F, ← sum_mul, wedge_orth, sub_eq_zero, ite_mul, zero_mul, sum_ite_eq]
      simp [S, add_comm h x]

theorem wedge_zero (v w : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar ((0 : ZMod p)*m) *
      (twoFrequency m v * star (twoFrequency m w))) =
      (p : ℂ) * ((if v=w then (p : ℂ) else 0)-1) := by
  let S := (univ : Finset (ZMod p)).erase 0
  rw [wedge_complete]
  congr 1
  calc
    _ = ∑ x ∈ S, ZMod.stdAddChar ((v-w)*x⁻¹) := by
      refine sum_congr rfl fun x hx => ?_
      have hx0 := (mem_erase.mp hx).1
      simp only [add_zero, ite_eq_left hx0, sub_mul]
    _ = ∑ x ∈ S, ZMod.stdAddChar ((v-w)*x) := by
      refine sum_equiv (Equiv.inv (ZMod p)) (fun x => by simp [S]) ?_
      intro x _
      rfl
    _ = _ := by
      have hfull : (∑ x : ZMod p, ZMod.stdAddChar ((v-w)*x)) =
          1 + ∑ x ∈ S, ZMod.stdAddChar ((v-w)*x) := by
        simpa only [S, mul_zero, AddChar.map_zero_eq_one] using
          (add_sum_erase univ (fun x : ZMod p => ZMod.stdAddChar ((v-w)*x))
            (mem_univ (0 : ZMod p))).symm
      simp only [wedge_orth, sub_eq_zero] at hfull
      linear_combination -hfull

set_option maxHeartbeats 800000 in
theorem wedge_nonzero (h v w : ZMod p) (hh : h ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (∑ m : ZMod p, ZMod.stdAddChar (h*m) * (twoFrequency m v * star (twoFrequency m w))) =
      (p : ℂ) * (ZMod.stdAddChar (-(v+w)/h) * linearKernel (v/h^2) w - 1) := by
  let S := (univ : Finset (ZMod p)).erase 0
  let D := S.filter (fun x => x+h ≠ 0)
  let R := S.erase 1
  let f (x : ZMod p) := (x+h)/x
  let g (t : ZMod p) := h/(t-1)
  let W (t : ZMod p) := ZMod.stdAddChar (-(v+w)/h) * ZMod.stdAddChar ((v/h)*t+(w/h)*t⁻¹)
  have hD (x : ZMod p) : x ∈ D ↔ x ≠ 0 ∧ x+h ≠ 0 := by simp [D, S]
  have hR (t : ZMod p) : t ∈ R ↔ t ≠ 0 ∧ t ≠ 1 := by simp [R, S, and_comm]
  have hf_sub (x : ZMod p) (hx0 : x ≠ 0) : f x - 1 = h/x := by
    dsimp [f]
    field_simp
    ring
  have hg_add (t : ZMod p) (ht1 : t ≠ 1) : g t + h = h*t/(t-1) := by
    have ht : t-1 ≠ 0 := sub_ne_zero.mpr ht1
    dsimp [g]
    field_simp
    ring
  have hf (x : ZMod p) (hx : x ∈ D) : f x ∈ R := by
    obtain ⟨hx0, hxh⟩ := (hD x).mp hx
    apply (hR _).mpr
    refine ⟨div_ne_zero hxh hx0, ?_⟩
    rw [← sub_ne_zero, hf_sub x hx0]
    exact div_ne_zero hh hx0
  have hg (t : ZMod p) (ht : t ∈ R) : g t ∈ D := by
    obtain ⟨ht0, ht1⟩ := (hR t).mp ht
    have ht' : t-1 ≠ 0 := sub_ne_zero.mpr ht1
    apply (hD _).mpr
    refine ⟨div_ne_zero hh ht', ?_⟩
    rw [hg_add t ht1]
    exact div_ne_zero (mul_ne_zero hh ht0) ht'
  have hgf (x : ZMod p) (hx : x ∈ D) : g (f x) = x := by
    have hx0 := ((hD x).mp hx).1
    dsimp only [g]
    rw [hf_sub x hx0]
    field_simp
  have hfg (t : ZMod p) (ht : t ∈ R) : f (g t) = t := by
    have ht1 := ((hR t).mp ht).2
    have ht' : t-1 ≠ 0 := sub_ne_zero.mpr ht1
    dsimp only [f]
    rw [hg_add t ht1]
    dsimp only [g]
    field_simp
  have hphase (x : ZMod p) (hx : x ∈ D) :
      v*x⁻¹ - w*(x+h)⁻¹ = -(v+w)/h + ((v/h)*f x+(w/h)*(f x)⁻¹) := by
    obtain ⟨hx0, hxh⟩ := (hD x).mp hx
    dsimp [f]
    field_simp
    ring
  have hscale : twoFrequency (v/h) (w/h) = linearKernel (v/h^2) w := by
    have hd := right_ne_zero_of_mul (mul_ne_zero (div_ne_zero hv hh) (div_ne_zero hw hh))
    change kernel (v/h) (w/h) = kernel ((v/h^2)*w) 1
    rw [show (v/h^2)*w = (v/h)*(w/h) by field_simp, kernel_scale _ _ _ hd, one_mul]
  have hW1 : W 1 = 1 := by
    dsimp [W]
    rw [← AddChar.map_add_eq_mul,
      show -(v+w)/h + ((v/h)*1+(w/h)*1⁻¹) = 0 by simp only [inv_one, mul_one]; ring,
      AddChar.map_zero_eq_one]
  have hfull : ZMod.stdAddChar (-(v+w)/h) * linearKernel (v/h^2) w = 1 + ∑ t ∈ R, W t := by
    rw [← hscale, twoFrequency, mul_sum]
    have hS : (univ : Finset (ZMod p)).filter (fun x => x ≠ 0) = S := by
      ext x
      simp [S]
    rw [hS]
    change (∑ t ∈ S, W t) = 1 + ∑ t ∈ R, W t
    have h1 : (1 : ZMod p) ∈ S := by simp [S]
    simpa only [R, hW1] using (add_sum_erase S W h1).symm
  rw [wedge_complete, hfull]
  congr 1
  calc
    _ = ∑ x ∈ D, ZMod.stdAddChar (v*x⁻¹-w*(x+h)⁻¹) := (sum_filter ..).symm
    _ = ∑ t ∈ R, W t := by
      refine sum_nbij' f g hf hg hgf hfg fun x hx => ?_
      rw [hphase x hx, AddChar.map_add_eq_mul]
    _ = _ := by ring

end KloostermanMoment

open scoped ComplexConjugate Pointwise
open Finset KloostermanProof KloostermanWindow

namespace KloostermanMoment
variable {p : ℕ} [NeZero p] [Fact p.Prime]

private theorem wedge_spectrum_lower (S : Finset (ZMod p)) (L K : ℕ) (r : ZMod p)
    (hL : 0 < L) (hK : 0 < K) (hcard : S.card = L)
    (hlen : (p : ℝ)/(8*K) ≤ L) (hprofile : (L : ℝ)/2 ≤ ‖windowProfile S r‖) :
    (1 : ℝ)/K ≤ 32*affineDifferenceSpectrum S r := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hchar (x : ZMod p) : ZMod.stdAddChar (-x) = star (ZMod.stdAddChar x) := by
    change ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x)
    exact AddChar.map_neg_eq_conj _ _
  have hneg : windowPositiveCharacterSum S (-r) = star (windowProfile S r) := by
    simp only [windowPositiveCharacterSum, windowProfile, neg_mul, hchar, star_sum]
  have hspec : (L : ℝ)/(4*p) ≤ affineDifferenceSpectrum S r := by
    rw [affineDifferenceSpectrum, hneg, norm_star, hcard]
    calc
      _ = (((L : ℝ)/2)^2/(L : ℝ))/(p : ℝ) := by
        field_simp [hL₀.ne', hp.ne']
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hprofile 2) hL₀.le) hp.le
  calc
    _ = (8/(p : ℝ))*((p : ℝ)/(8*K)) := by field_simp [hp.ne', hK₀.ne']
    _ ≤ (8/(p : ℝ))*L := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 32*((L : ℝ)/(4*p)) := by
      field_simp [hp.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hspec (by norm_num)


private theorem wedge_synthesis (S : Finset (ZMod p)) (r : ZMod p) :
    (affineDifferenceSpectrum S r : ℂ)*(p : ℂ) =
      ∑ d ∈ S-S, normalizedDifferenceWeight S d*ZMod.stdAddChar (r*d) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hchar (t : ZMod p) : ZMod.stdAddChar (-t) = star (ZMod.stdAddChar t) := by
    change ZMod.stdAddChar (-t) = conj (ZMod.stdAddChar t)
    exact AddChar.map_neg_eq_conj _ _
  have hwindow : windowPositiveCharacterSum S (-r) = star (windowPositiveCharacterSum S r) := by
    simp only [windowPositiveCharacterSum, neg_mul, hchar, star_sum]
  calc
    _ = ((‖windowPositiveCharacterSum S (-r)‖^2 : ℝ) : ℂ)/(S.card : ℂ) := by
      simp only [affineDifferenceSpectrum, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hp]
    _ = threeStepPositiveFourier (normalizedDifferenceWeight S) r := by
      rw [hwindow, norm_star, normalizedDifferenceWeight_fourier]
    _ = ∑ d : ZMod p, normalizedDifferenceWeight S d * ZMod.stdAddChar (r*d) := rfl
    _ = _ := by
      rw [← sum_subset (subset_univ (S-S)) (fun d _ hd ↦ by
        rw [normalizedDifferenceWeight_eq_zero_of_not_mem S hd, zero_mul])]



noncomputable def wedgeTrace (F : ZMod p → ℂ) (h : ZMod p) :=
  (∑ m, ZMod.stdAddChar (h*m) * (F m * star (F m))) / (p : ℂ)

private theorem wedge_smooth (U : Finset (ZMod p)) (hU : U.Nonempty) (F : ZMod p → ℂ) :
    ∑ m, affineDifferenceSpectrum U m * ‖F m‖^2 ≤
      ‖wedgeTrace F 0‖ + ∑ h ∈ (U-U).erase 0, ‖wedgeTrace F h‖ := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hs (m : ZMod p) : ((‖F m‖ ^ 2 : ℝ) : ℂ) = F m * star (F m) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have h : ((∑ m, affineDifferenceSpectrum U m * ‖F m‖^2 : ℝ) : ℂ) =
      ∑ d ∈ U-U, normalizedDifferenceWeight U d * wedgeTrace F d := by
    simp only [wedgeTrace, Complex.ofReal_sum, Complex.ofReal_mul, hs, ← mul_div_assoc, mul_sum,
      ← sum_div]
    rw [sum_comm (s := U-U), sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [eq_div_iff hp, mul_right_comm, wedge_synthesis, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_comm m d, mul_assoc]
  have hz : (0 : ZMod p) ∈ U-U := by
    obtain ⟨x, hx⟩ := hU
    exact mem_sub.mpr ⟨x, hx, x, hx, sub_self x⟩
  rw [add_sum_erase _ (fun d => ‖wedgeTrace F d‖) hz]
  calc
    _ ≤ ‖((∑ m, affineDifferenceSpectrum U m * ‖F m‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := by
      rw [h]
      refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (normalizedDifferenceWeight_norm_le_one U hU d)

noncomputable def wedgeRows (a : ZMod p) (I : Finset (ZMod p)) (b : ZMod p → ℂ) (m : ZMod p) :=
  ∑ i ∈ I, b i * twoFrequency m (a*i)

/-- Remove the long arbitrary coefficient by Cauchy, then use a compactly
supported Fourier majorant for its interval. -/
theorem wedge_long (a : ZMod p) (M N : ℕ) (α β : ℕ → ℂ)
    (ha : a ≠ 0) (hM : 0 < M) (hMp : M < p) (hNp : N < p)
    (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) :
    let U := fourStepWindow p (smoothingLength p M)
    let F := wedgeRows a (windowE p N) (fun j => β (posRep j))
    ‖rawSum a M N α β‖ ^ 2 ≤ 32 * (M : ℝ)^2 *
      (‖wedgeTrace F 0‖ + ∑ h ∈ (U-U).erase 0, ‖wedgeTrace F h‖) := by
  let U := fourStepWindow p (smoothingLength p M)
  let F := wedgeRows a (windowE p N) (fun j => β (posRep j))
  let I := windowE p M
  have hI : I.card = M := card_windowE hMp.le
  have hU : U.card = smoothingLength p M :=
    fourStepWindow_card (smoothingLength_le_modulus p M (Fact.out : p.Prime).two_le hM)
  have hu : U.Nonempty := card_pos.mp (hU.symm ▸ smoothingLength_pos p M : 0 < U.card)
  have hrow (m : ZMod p) (hm : m ∈ I) : (1 : ℝ) ≤ (32*M)*affineDifferenceSpectrum U m := by
    have hr := wedge_spectrum_lower U (smoothingLength p M) M m (smoothingLength_pos p M) hM hU
      (smoothingLength_lower p M hM) (rawRowProfile_lower hM hm)
    rw [mul_right_comm]
    exact (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mp hr
  have hraw : rawSum a M N α β = ∑ m ∈ I, α (posRep m) * F m := by
    rw [rawSum_eq_dilated_windowE ha M N hMp.le hNp]
    refine sum_congr rfl fun m _ => ?_
    rw [rawColumnWindow, sum_image (mul_right_injective₀ ha).injOn]
    unfold F wedgeRows
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_assoc a⁻¹ a, inv_mul_cancel₀ ha, one_mul, mul_assoc]
    rfl
  have hb : ‖rawSum a M N α β‖ ≤ ∑ m ∈ I, ‖F m‖ := by
    rw [hraw]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (rawRowWeight_norm_le_one hMp.le hα hm)
  calc
    _ ≤ (∑ m ∈ I, ‖F m‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ ≤ (I.card:ℝ) * ∑ m ∈ I, ‖F m‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (M:ℝ) * ∑ m, (32*M)*(affineDifferenceSpectrum U m * ‖F m‖^2) := by
      rw [hI]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (b := ∑ m ∈ I, (32*M)*(affineDifferenceSpectrum U m * ‖F m‖^2)) ?_ ?_
      · refine sum_le_sum fun m hm => ?_
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (hrow _ hm)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun m _ _ =>
        mul_nonneg (by positivity) (mul_nonneg (affineDifferenceSpectrum_nonneg U m) (sq_nonneg _)))
    _ = 32 * (M:ℝ)^2 * ∑ m, affineDifferenceSpectrum U m * ‖F m‖^2 := by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (wedge_smooth U hu F) (by positivity)

end KloostermanMoment

end
