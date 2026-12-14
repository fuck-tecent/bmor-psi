import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMOrthogonality
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem primes_of_pSum_pos (c : ℤ) (z : 𝓞 K) :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      0 < (∑ t ∈ tors K P, (pSum c X t)^2 * pSum (-2*c) X t * wave t (-z)).re →
      ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ht z))] with X hX hz
  intro P hP h
  by_contra hno
  have hzero (x y : 𝓞 K) :
      (pwt x * bump c X x) * (pwt y * bump c X y) *
        (pwt (z - (x + y)) * bump (-2 * c) X (z - (x + y))) = 0 := by
    by_cases hx : Prime x
    · by_cases hy : Prime y
      · have hw : ¬ Prime (z - (x + y)) := fun hw =>
          hno ⟨x, y, z - (x + y), hx, hy, hw, add_sub_cancel _ _⟩
        simp [pwt, hw]
      · simp [pwt, hy]
    · simp [pwt, hx]
  unfold pSum at h
  rw [expSum_triple hX hP pwt c z hz] at h
  simp only [hzero, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero, Complex.zero_re,
    lt_self_iff_false] at h

theorem card_box_le_volume (K : Type) [Field K] [NumberField K] (c : ℤ) {X : ℕ}
    (hX : 0 < X) : ((box K c X).card : ℝ) ≤ 3 ^ deg K * (X : ℝ) ^ deg K := by
  rw [card_box, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * X + 1 ≤ 3 * X) (deg K)

theorem expSum_parseval_le {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (f : 𝓞 K → ℝ) (c : ℤ) {B : ℝ} (hB : ∀ x ∈ box K c X, |f x| ≤ B) :
    (∑ t ∈ tors K P, ‖expSum f c X t‖ ^ 2) ≤
      3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * B ^ 2 := by
  rw [expSum_parseval (by omega : 2 * X < P)]
  have hsum :
      (∑ x ∈ box K c X, (f x * bump c X x) ^ 2) ≤ ((box K c X).card : ℝ) * B ^ 2 := by
    have hterm (x : 𝓞 K) (hx : x ∈ box K c X) : (f x * bump c X x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (bump_nonneg c X x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bump_le_one c X x)).trans (hB x hx)
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have h := hsum.trans (mul_le_mul_of_nonneg_right (card_box_le_volume K c hX) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (P : ℝ) ^ deg K)).trans (by ring_nf; exact le_rfl)

theorem uSum_parseval_le {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (K : Type) [Field K] [NumberField K] (c : ℤ) :
    (∑ t ∈ tors K P, ‖uSum c X t‖ ^ 2) ≤
      3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K := by
  simpa only [uSum, one_pow, mul_one] using
    expSum_parseval_le hX hP (fun _ : 𝓞 K => (1 : ℝ)) c (B := 1) (by simp)

theorem uSum_parseval_bound (K : Type) [Field K] [NumberField K] (c : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖uSum c X t‖^2) ≤
        C * (P : ℝ)^deg K * (X : ℝ)^deg K := by
  refine ⟨3 ^ deg K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with X hX P hP
  exact uSum_parseval_le hX hP K c

theorem pwt_box_bound (K : Type) [Field K] [NumberField K] (c : ℤ) :
    ∀ᶠ X : ℕ in atTop, ∀ x ∈ box K c X, |pwt x| ≤ 2 * (deg K : ℝ) * Real.log X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (geoConst K * (1 + |(c : ℝ)| * ht (1 : 𝓞 K))))] with X hX x hx
  have hlog := Real.log_natCast_nonneg X
  unfold pwt
  split
  · rename_i hp
    have hpos : (0 : ℝ) < nrm x := by
      exact_mod_cast Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hp.ne_zero)
    have hnorm : (nrm x : ℝ) ≤ ((X : ℝ) ^ 2) ^ deg K := by
      refine (nrm_le_ht x).trans (pow_le_pow_left₀
        (mul_nonneg (geoConst_pos K).le (ht_nonneg _)) ?_ _)
      rw [sq]
      have hb := mul_le_mul_of_nonneg_left (ht_le_of_mem_box hx) (geoConst_pos K).le
      rw [← mul_assoc] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg X))
    have h := Real.log_le_log hpos hnorm
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    linarith
  · rw [abs_zero]
    positivity

theorem pSum_parseval_bound (K : Type) [Field K] [NumberField K] (c : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖pSum c X t‖^2) ≤
        C * (P : ℝ)^deg K * (X : ℝ)^deg K * (Real.log (X : ℝ))^2 := by
  have hd : (0 : ℝ) < deg K := Nat.cast_pos.mpr (deg_pos K)
  refine ⟨3 ^ deg K * (2 * (deg K : ℝ)) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, pwt_box_bound K c] with X hX hB P hP
  exact (expSum_parseval_le hX hP pwt c hB).trans (by ring_nf; exact le_rfl)

end CMGold
end
