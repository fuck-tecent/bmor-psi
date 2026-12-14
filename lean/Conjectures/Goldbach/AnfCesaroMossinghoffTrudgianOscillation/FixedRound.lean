import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
## Bounds for a clipped, rounded accumulator

An exact signed numerator is represented as the difference of two natural
numbers.  Natural subtraction before a right shift clips the represented value
to the lower endpoint.  Projection onto the resulting half-line cannot increase
the error from a target within the representable range.  The same observation
works for the Euclidean norm when applied to both coordinates.
-/

namespace CesOsc.Fixed

/-- Subtract two unsigned accumulators and discard the low `k` bits. -/
def cut (k p n : ℕ) : ℕ := Nat.shiftRight (Nat.sub p n) k

/-- Exact result before clipping and rounding. -/
noncomputable def raw (k o p n : ℕ) : ℝ :=
  (((p : ℝ) - n) / S k - o) / S k

/-- The endpoint of the represented half-line. -/
noncomputable def lo (k o : ℕ) : ℝ := -(o : ℝ) / S k

theorem lo_le_neg_one {k o : ℕ} (ho : S k ≤ o) : lo k o ≤ -1 := by
  rw [lo, neg_div, neg_le_neg_iff, one_le_div (cast_S_pos k)]
  exact_mod_cast ho

theorem cut_bound (k o p n : ℕ) :
    |max (lo k o) (raw k o p n) - v k o (cut k p n)| ≤ 1 / (S k : ℝ) := by
  have hs := cast_S_pos k
  have h : max (lo k o) (raw k o p n) =
      ((((p - n : ℕ) : ℝ) / S k - o) / S k) := by
    unfold lo raw
    rcases le_total n p with he | he
    · rw [Nat.cast_sub he, max_eq_right]
      exact div_le_div_of_nonneg_right
        (neg_le_sub_iff_le_add.mpr (by
          have hp : (n : ℝ) ≤ p := by exact_mod_cast he
          linarith only [div_nonneg (sub_nonneg.mpr hp) hs.le])) hs.le
    · rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, zero_div, zero_sub, max_eq_left]
      apply div_le_div_of_nonneg_right _ hs.le
      have hp : (p : ℝ) ≤ n := by exact_mod_cast he
      linarith only [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hs.le]
  rw [h, v, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (floor_bound k (p - n)).le hs.le

theorem abs_sub_clip_le {a x : ℝ} (hx : a ≤ x) (y : ℝ) :
    |x - max a y| ≤ |x - y| := by
  rcases le_total a y with hy | hy
  · rw [max_eq_right hy]
  · rw [max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    exact sub_le_sub_left hy x

theorem cut_approx {k o p n : ℕ} {x y e : ℝ} (hx : lo k o ≤ x)
    (hy : y = raw k o p n) (he : |x - y| ≤ e) :
    |x - v k o (cut k p n)| ≤ e + 1 / (S k : ℝ) := by
  subst y
  exact (abs_sub_le x (max (lo k o) (raw k o p n)) _).trans
    (add_le_add ((abs_sub_clip_le hx _).trans he) (cut_bound k o p n))

noncomputable def clip (a : ℝ) (w : ℂ) : ℂ := ⟨max a w.re, max a w.im⟩

theorem norm_sub_clip_le {a : ℝ} {z : ℂ} (hz₁ : a ≤ z.re) (hz₂ : a ≤ z.im) (w : ℂ) :
    ‖z - clip a w‖ ≤ ‖z - w‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simp only [Complex.sub_re, Complex.sub_im, clip]
  exact add_le_add (sq_le_sq.mpr (abs_sub_clip_le hz₁ _))
    (sq_le_sq.mpr (abs_sub_clip_le hz₂ _))

theorem cut_pair_approx {k o p n q m : ℕ} {z w : ℂ} {e : ℝ}
    (ho : S k ≤ o) (hz : ‖z‖ ≤ 1) (hr : w.re = raw k o p n)
    (hi : w.im = raw k o q m) (he : ‖z - w‖ ≤ e) :
    ‖z - cv k o (cut k p n, cut k q m)‖ ≤ e + 2 / (S k : ℝ) := by
  have hr' : lo k o ≤ z.re := (lo_le_neg_one ho).trans
    (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  have hi' : lo k o ≤ z.im := (lo_le_neg_one ho).trans
    (abs_le.mp ((Complex.abs_im_le_norm z).trans hz)).1
  have ht := dist_triangle z (clip (lo k o) w) (cv k o (cut k p n, cut k q m))
  simp only [dist_eq_norm] at ht
  refine ht.trans
    (add_le_add ((norm_sub_clip_le hr' hi' w).trans he) ?_)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im, clip, cv_re, cv_im, hr, hi]
  convert add_le_add (cut_bound k o p n) (cut_bound k o q m) using 1
  ring

end CesOsc.Fixed
