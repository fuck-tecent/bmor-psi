import Conjectures.Goldbach.Ogp12ErdosDistinct.FourthMoment

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

lemma rat_numerator (r : ℚ) : (r.den : ℝ) * r = r.num := by
  exact_mod_cast r.den_mul_eq_num

lemma rat_denominator {r : ℚ} {d : ℕ} (hd : 0 < d) {a : ℤ}
    (he : (d : ℝ) * r = a) : r.den ∣ d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h : r = Rat.divInt a d := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast]
    exact (eq_div_iff hd').mpr ((mul_comm _ _).trans he)
  rw [h]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

lemma rational_lock {r : ℚ} {d : ℕ} {a : ℤ}
    (he : |(d : ℝ) * r - a| * r.den < 1) : (d : ℝ) * r = a := by
  have h : |(d : ℤ) * r.num - a * r.den| < 1 := by
    have he' : |((d : ℝ) * r - a) * r.den| < 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den)]; exact he
    rw [sub_mul, mul_assoc, mul_comm (r : ℝ), rat_numerator] at he'
    exact_mod_cast he'
  have he' : (d : ℝ) * r.num - a * r.den = 0 := by exact_mod_cast Int.abs_lt_one_iff.mp h
  apply mul_right_cancel₀ (show (r.den : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr r.den_ne_zero)
  rw [mul_assoc, mul_comm (r : ℝ), rat_numerator]; exact sub_eq_zero.mp he'

def slopeGood (H : ℕ) (D t : ℝ) (r : ℚ) : Prop :=
  ∃ g : ℕ, 1 ≤ g ∧ g ≤ H ∧ ∃ p : ℤ, |t * (r.den * (g : ℝ)) - p| ≤ 2 * D * (r.den * (g : ℝ))

lemma slope_of_repeat {H : ℕ} {D t b : ℝ} (hd : 0 ≤ D) {i j : ℤ} (hij : i < j)
    (hg : j - i ≤ (H : ℤ)) {r s : ℚ} (he : r.den = s.den)
    (hi : |t * i + b - r| ≤ D) (hj : |t * j + b - s| ≤ D) : slopeGood H D t r := by
  refine ⟨(j - i).toNat, by omega, by omega, s.num - r.num, ?_⟩
  have hg' : ((j - i).toNat : ℝ) = (j : ℝ) - i := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - i)
  have hj' : (r.den : ℝ) * s = s.num := he.symm ▸ rat_numerator s
  have hgap : (1 : ℝ) ≤ (j : ℝ) - i := by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
  rw [hg', Int.cast_sub, ← hj', ← rat_numerator r,
    show t * (r.den * ((j : ℝ) - i)) - (r.den * (s : ℝ) - r.den * (r : ℝ)) =
      ((t * j + b - s) - (t * i + b - r)) * r.den by ring, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den)]
  have h := (abs_sub _ _).trans (add_le_add hj hi)
  rw [← two_mul] at h
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hgap) (by positivity)

lemma affine_det_bound {D H t b : ℝ} (_hd : 0 ≤ D) {i j k r s u : ℝ}
    (hij : |j - i| ≤ H) (hjk : |j - k| ≤ H) (hki : |k - i| ≤ H)
    (hi : |t * i + b - r| ≤ D) (hj : |t * j + b - s| ≤ D) (hk : |t * k + b - u| ≤ D) :
    |(j - i) * u - ((j - k) * r + (k - i) * s)| ≤ 3 * H * D := by
  have hh := (abs_nonneg _).trans hij
  rw [show (j - i) * u - ((j - k) * r + (k - i) * s) =
    (j - k) * (t * i + b - r) + (k - i) * (t * j + b - s) - (j - i) * (t * k + b - u) by ring]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  exact (add_le_add (add_le_add (mul_le_mul hjk hi (abs_nonneg _) hh)
    (mul_le_mul hki hj (abs_nonneg _) hh)) (mul_le_mul hij hk (abs_nonneg _) hh)).trans_eq (by ring)

theorem shared_denominator {R H : ℕ} {D t b : ℝ} (hd : 0 ≤ D)
    (hsmall : 3 * (H : ℝ) * D * R ^ 3 < 1) {i j k : ℤ} (hij : i < j)
    (h₁ : |j - i| ≤ (H : ℤ)) (h₂ : |j - k| ≤ (H : ℤ)) (h₃ : |k - i| ≤ (H : ℤ))
    {r s u : ℚ} (hr : r.den ≤ R) (hs : s.den ≤ R) (hu : u.den ≤ R)
    (hi : |t * i + b - r| ≤ D) (hj : |t * j + b - s| ≤ D) (hk : |t * k + b - u| ≤ D) :
    u.den ∣ (j - i).toNat * r.den * s.den := by
  let d := (j - i).toNat * r.den * s.den
  let a := (j - k) * r.num * s.den + (k - i) * s.num * r.den
  have hp : 0 < (j - i).toNat := by omega
  have hdet := affine_det_bound (H := H) hd (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃) hi hj hk
  have he : (d : ℝ) * u - a =
      (((j : ℝ) - i) * u - ((j - k : ℝ) * r + (k - i : ℝ) * s)) * r.den * s.den := by
    have hcast : ((j - i).toNat : ℝ) = (j : ℝ) - i := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - i)
    unfold d a; push_cast
    rw [hcast, ← rat_numerator r, ← rat_numerator s]; ring
  apply rat_denominator (d := d) (a := a) (Nat.mul_pos (Nat.mul_pos hp r.den_pos) s.den_pos)
  apply rational_lock
  rw [he, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.den)]
  refine lt_of_le_of_lt ?_ hsmall
  rw [show 3 * (H : ℝ) * D * R ^ 3 = 3 * H * D * R * R * R by ring]
  gcongr

theorem bad_segment {ι : Type*} (S : Finset ι) (x : ι → ℤ) (r : ι → ℚ)
    {R H T : ℕ} {D t b : ℝ} (hd : 0 ≤ D) (hsmall : 3 * (H : ℝ) * D * R ^ 3 < 1)
    (ht : 1 ≤ T) (hdiv : ∀ n : ℕ, 0 < n → n ≤ H * R * R → n.divisors.card ≤ T)
    (hx : Set.InjOn x S) (hg : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ (H : ℤ))
    (hr : ∀ i ∈ S, (r i).den ≤ R) (he : ∀ i ∈ S, |t * x i + b - r i| ≤ D)
    (hbad : ∀ i ∈ S, ¬ slopeGood H D t (r i)) : S.card ≤ T := by
  rcases le_or_gt S.card 1 with hl | hl
  · exact hl.trans ht
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ S, x i < x j := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hl
    rcases lt_or_gt_of_ne (mt (hx hi hj) hij) with h | h
    · exact ⟨i, hi, j, hj, h⟩
    · exact ⟨j, hj, i, hi, h⟩
  let d := (x j - x i).toNat * (r i).den * (r j).den
  have hp : 0 < d := Nat.mul_pos (Nat.mul_pos (by omega) (r i).den_pos) (r j).den_pos
  have hd' : d ≤ H * R * R := by
    have h := (le_abs_self _).trans (hg j hj i hi)
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (hr i hi)) (hr j hj)
  refine le_trans (card_le_card_of_injOn (fun w => (r w).den) ?_ ?_) (hdiv d hp hd')
  · intro k hk
    exact Nat.mem_divisors.mpr ⟨shared_denominator hd hsmall hij (hg j hj i hi) (hg j hj k hk)
      (hg k hk i hi) (hr i hi) (hr j hj) (hr k hk) (he i hi) (he j hj) (he k hk), hp.ne'⟩
  · intro v hv w hw h
    rcases lt_trichotomy (x v) (x w) with h' | h' | h'
    · exact (hbad v hv (slope_of_repeat hd h' ((le_abs_self _).trans (hg w hw v hv)) h
        (he v hv) (he w hw))).elim
    · exact hx hv hw h'
    · exact (hbad w hw (slope_of_repeat hd h' ((le_abs_self _).trans (hg v hv w hw)) h.symm
        (he w hw) (he v hv))).elim

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
