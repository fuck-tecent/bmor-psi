import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBoxes

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.MajorMethod

lemma product_error {v w a b e : ℂ} {E : ℝ}
    (hv : ‖v - a‖ ≤ E) (hw : ‖w - b‖ ≤ E) (he : ‖e‖ = 1) :
    ‖v ^ 2 * w * e - a ^ 2 * b * e‖ ≤ E * (2 * ‖v‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hE := (norm_nonneg _).trans hv
  rw [← sub_mul, norm_mul, he, mul_one]
  rw [show v ^ 2 * w - a ^ 2 * b = v ^ 2 * (w - b) + (v - a) * (v + a) * b by ring]
  calc
    _ ≤ ‖v ^ 2 * (w - b)‖ + ‖(v - a) * (v + a) * b‖ := norm_add_le _ _
    _ ≤ ‖v‖ ^ 2 * E + E * (‖v‖ + ‖a‖) * ‖b‖ := by
      simp only [norm_mul, norm_pow]
      gcongr
      exact norm_add_le _ _
    _ = E * (‖v‖ ^ 2 + (‖v‖ + ‖a‖) * ‖b‖) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hE
      nlinarith only [sq_nonneg (‖v‖ - ‖b‖), sq_nonneg (‖a‖ - ‖b‖),
        sq_nonneg ‖v‖, sq_nonneg ‖a‖]

lemma sum_product_error {ι : Type} (H : Finset ι) (v w a b e : ι → ℂ) {E D : ℝ}
    (hE : 0 ≤ E)
    (hv : ∀ i ∈ H, ‖v i - a i‖ ≤ E) (hw : ∀ i ∈ H, ‖w i - b i‖ ≤ E)
    (he : ∀ i ∈ H, ‖e i‖ = 1)
    (hv2 : ∑ i ∈ H, ‖v i‖ ^ 2 ≤ D)
    (ha2 : ∑ i ∈ H, ‖a i‖ ^ 2 ≤ D)
    (hb2 : ∑ i ∈ H, ‖b i‖ ^ 2 ≤ D) :
    ‖(∑ i ∈ H, v i ^ 2 * w i * e i) - ∑ i ∈ H, a i ^ 2 * b i * e i‖ ≤
      4 * E * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ H, ‖v i ^ 2 * w i * e i - a i ^ 2 * b i * e i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ H, E * (2 * ‖v i‖ ^ 2 + ‖a i‖ ^ 2 + ‖b i‖ ^ 2) :=
      Finset.sum_le_sum fun i hi => product_error (hv i hi) (hw i hi) (he i hi)
    _ ≤ E * (4 * D) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hv2, ha2, hb2]) hE
    _ = _ := by ring

lemma sum_minor_bound {ι : Type} (H : Finset ι) (v w e : ι → ℂ) {E D : ℝ}
    (hE : 0 ≤ E)
    (hw : ∀ i ∈ H, ‖w i‖ ≤ E)
    (he : ∀ i ∈ H, ‖e i‖ = 1)
    (hv2 : ∑ i ∈ H, ‖v i‖ ^ 2 ≤ D) :
    ‖∑ i ∈ H, v i ^ 2 * w i * e i‖ ≤ E * D := by
  calc
    _ ≤ ∑ i ∈ H, ‖v i ^ 2 * w i * e i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ H, E * ‖v i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_mul, norm_pow, he i hi, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hv2 hE

lemma scaled_square_sum {ι : Type} {H T : Finset ι} (f : ι → ℂ) {a : ℂ} {κ D : ℝ}
    (hsub : H ⊆ T) (ha : ‖a‖ ≤ κ) (hf : ∑ i ∈ T, ‖f i‖ ^ 2 ≤ D) :
    ∑ i ∈ H, ‖a * f i‖ ^ 2 ≤ κ ^ 2 * D := by
  calc
    _ ≤ ∑ i ∈ H, κ ^ 2 * ‖f i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg ‖f i‖)).trans hf

variable {K : Type} [Field K] [NumberField K]

def PrimePowerBound (K : Type) [Field K] [NumberField K] (c : ℤ) : Prop :=
  ∀ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ t : Fr K, ‖pSum c X t - vSum c X t‖ ≤ skipBound K B X

lemma eventually_log_ge (R : ℝ) :
    ∀ᶠ X : ℕ in atTop, R ≤ Real.log (X : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R)

lemma scale_le {A X : ℕ} (hL : 1 ≤ Real.log (X : ℝ)) :
    (scale A X : ℝ) ≤ (Real.log (X : ℝ)) ^ A :=
  Nat.floor_le (pow_nonneg (zero_le_one.trans hL) A)

lemma scale_pos {A X : ℕ} (hL : 1 ≤ Real.log (X : ℝ)) :
    0 < scale A X := by
  apply Nat.succ_le_iff.mp
  apply Nat.le_floor
  simpa only [Nat.succ_eq_add_one, zero_add, Nat.cast_one] using one_le_pow₀ (n := A) hL

lemma skip_nonneg (K : Type) [Field K] [NumberField K] (B : ℕ) {X : ℕ}
    (hL : 1 ≤ Real.log (X : ℝ)) : 0 ≤ skipBound K B X :=
  div_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hL) B)

lemma scale_separated (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, 2 * (scale A X : ℝ) ^ 3 < (X : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((A * 3 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_log_ge 1,
    eventually_ge_atTop 1] with X hX hL hpos
  have hp : (0 : ℝ) < X := by exact_mod_cast hpos
  change ‖Real.log (X : ℝ) ^ ((A * 3 : ℕ) : ℝ)‖ ≤ 1 / 4 * ‖(X : ℝ) ^ (1 : ℝ)‖ at hX
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hL) _), pow_mul] at hX
  linarith only [hX, hp, pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_le (A := A) hL) 3]

lemma scale_skip (K : Type) [Field K] [NumberField K] (A D : ℕ) {X : ℕ}
    (hL : 1 ≤ Real.log (X : ℝ)) :
    (scale A X : ℝ) ^ D * skipBound K (A * D + 4) X ≤ skipBound K 4 X := by
  have hpos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hL
  calc
    _ ≤ (Real.log (X : ℝ) ^ A) ^ D * skipBound K (A * D + 4) X :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_le hL) D) (skip_nonneg K _ hL)
    _ = _ := by
      unfold skipBound
      rw [pow_add, pow_mul]
      field_simp

lemma eventual_small_error (K : Type) [Field K] [NumberField K] (C : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 0 < P →
      10 * skipBound K 4 X *
          (C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2) <
        δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 := by
  filter_upwards [eventually_log_ge 1, eventually_log_ge (10 * C / δ + 1),
    eventually_ge_atTop 1] with X hL hlarge hX
  intro P hP
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hL' := zero_lt_one.trans_le hL
  have hcoef : 10 * C / Real.log (X : ℝ) ^ 2 < δ := by
    rw [div_lt_iff₀ (sq_pos_of_pos hL'), mul_comm δ]
    apply (div_lt_iff₀ hδ).mp
    nlinarith only [hlarge, hL]
  calc
    _ = (10 * C / Real.log (X : ℝ) ^ 2) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 := by
      unfold skipBound
      field_simp
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcoef (by positivity)) (by positivity)

lemma minor_for_primes {c : ℤ} (hm : MinorEstimate K c) (hp : PrimePowerBound K c) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ t : Fr K,
      ¬ major (scale A X) X t → ‖pSum c X t‖ ≤ 2 * skipBound K 4 X := by
  obtain ⟨A, hA⟩ := hm 4
  refine ⟨A + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [hA, hp 4, eventually_log_ge 1] with X hv hvp hL
  intro t ht
  have hsmall : ¬ major (scale A X) X t := by
    rintro ⟨r, hr, hq, hw⟩
    have hle : scale A X ≤ scale (A + 1) X :=
      Nat.floor_mono (pow_le_pow_right₀ hL (Nat.le_succ A))
    exact ht ⟨r, hr, hq.trans hle, hw.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _))⟩
  calc
    _ = ‖(pSum c X t - vSum c X t) + vSum c X t‖ := by rw [sub_add_cancel]
    _ ≤ ‖pSum c X t - vSum c X t‖ + ‖vSum c X t‖ := norm_add_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hvp t) (hv t hsmall)

end CMGold.MajorMethod
end
