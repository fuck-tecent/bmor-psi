import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedRound

/-!
## Fixed-point products in the complex unit disc

Each output is rounded once after the full signed numerator has been
formed. The inputs need not belong to the unit disc, only their exact
targets do. This avoids an extra hypothesis on the size of an
approximation close to the boundary.
-/

namespace CesOsc.Fixed

/-- Product of two biased pairs with the same scale and bias. -/
def cmul (k o : ℕ) (x y : Pair) : Pair :=
  let a := Nat.add x.1 y.1
  let b := Nat.add x.2 y.2
  (cut k (Nat.add (Nat.mul x.1 y.1) (Nat.mul o (Nat.add b (S k))))
      (Nat.add (Nat.mul x.2 y.2) (Nat.mul o a)),
   cut k (Nat.add (Nat.add (Nat.mul x.1 y.2) (Nat.mul x.2 y.1))
      (Nat.mul o (Nat.add (Nat.add o o) (S k)))) (Nat.mul o (Nat.add a b)))

/-- Scale a biased pair by an unbiased nonnegative fixed-point number. -/
def smul (k o y : ℕ) (x : Pair) : Pair :=
  let a := Nat.mul o (S k)
  let b := Nat.mul o y
  (cut k (Nat.add (Nat.mul x.1 y) a) b, cut k (Nat.add (Nat.mul x.2 y) a) b)

theorem product_approx {z w x y : ℂ} {e f : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : ‖z - x‖ ≤ e) (hy : ‖w - y‖ ≤ f) :
    ‖z * w - x * y‖ ≤ e + f + e * f := by
  have he := (norm_nonneg _).trans hx
  have hx' : ‖x‖ ≤ 1 + e := by
    simpa using (norm_sub_le z (z - x)).trans (add_le_add hz hx)
  calc
    _ = ‖(z - x) * w + x * (w - y)‖ := by congr 1; ring
    _ ≤ ‖(z - x) * w‖ + ‖x * (w - y)‖ := norm_add_le _ _
    _ ≤ e * 1 + (1 + e) * f := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hx hw (norm_nonneg _) he)
        (mul_le_mul hx' hy (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem cast_mul (p q : ℕ) :
    (Nat.mul p q : ℝ) = (p : ℝ) * q := Nat.cast_mul p q

private theorem cast_add (p q : ℕ) :
    (Nat.add p q : ℝ) = (p : ℝ) + q := Nat.cast_add p q

theorem cmul_bound_tight {k o : ℕ} {x y : Pair} {z w : ℂ} {e f : ℝ}
    (ho : S k ≤ o) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hx : ‖z - cv k o x‖ ≤ e) (hy : ‖w - cv k o y‖ ≤ f) :
    ‖z * w - cv k o (cmul k o x y)‖ ≤ e + f + e * f + 2 / (S k : ℝ) := by
  have hn : ‖z * w‖ ≤ 1 := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hz hw (norm_nonneg _) zero_le_one
  have hs := cast_S_pos k
  unfold cmul
  refine cut_pair_approx ho hn ?_ ?_ (product_approx hz hw hx hy)
  · simp only [Complex.mul_re, cv_re, cv_im, v, raw, cast_mul, cast_add]
    field_simp
    ring
  · simp only [Complex.mul_im, cv_re, cv_im, v, raw, cast_mul, cast_add]
    field_simp
    ring

theorem cmul_bound {k o : ℕ} {x y : Pair} {z w : ℂ} {e f : ℝ}
    (ho : S k ≤ o) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hx : ‖z - cv k o x‖ ≤ e) (hy : ‖w - cv k o y‖ ≤ f) :
    ‖z * w - cv k o (cmul k o x y)‖ ≤ 2 * (e + f + e * f + 1 / (S k : ℝ)) := by
  have he := (norm_nonneg _).trans hx
  have hf := (norm_nonneg _).trans hy
  apply (cmul_bound_tight ho hz hw hx hy).trans
  simp only [div_eq_mul_inv, one_mul]
  linarith only [he, hf, mul_nonneg he hf]

theorem smul_bound_tight {k o y : ℕ} {x : Pair} {z : ℂ} {w e f : ℝ}
    (ho : S k ≤ o) (hz : ‖z‖ ≤ 1) (hw : |w| ≤ 1)
    (hx : ‖z - cv k o x‖ ≤ e) (hy : |w - v k 0 y| ≤ f) :
    ‖(w : ℂ) * z - cv k o (smul k o y x)‖ ≤ e + f + e * f + 2 / (S k : ℝ) := by
  have hw' : ‖(w : ℂ)‖ ≤ 1 := by simpa using hw
  have hy' : ‖(w : ℂ) - (v k 0 y : ℂ)‖ ≤ f := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hy
  have hn : ‖z * (w : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hz hw' (norm_nonneg _) zero_le_one
  have hs := cast_S_pos k
  rw [mul_comm (w : ℂ)]
  unfold smul
  refine cut_pair_approx ho hn ?_ ?_ (product_approx hz hw' hx hy')
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, cv_re, cv_im,
      v, raw, cast_mul, cast_add, Nat.cast_zero]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cv_re, cv_im,
      v, raw, cast_mul, cast_add, Nat.cast_zero]
    field_simp
    ring

theorem smul_bound {k o y : ℕ} {x : Pair} {z : ℂ} {w e f : ℝ}
    (ho : S k ≤ o) (hz : ‖z‖ ≤ 1) (hw : |w| ≤ 1)
    (hx : ‖z - cv k o x‖ ≤ e) (hy : |w - v k 0 y| ≤ f) :
    ‖(w : ℂ) * z - cv k o (smul k o y x)‖ ≤ 2 * (e + f + e * f + 1 / (S k : ℝ)) := by
  have he := (norm_nonneg _).trans hx
  have hf := (abs_nonneg _).trans hy
  apply (smul_bound_tight ho hz hw hx hy).trans
  simp only [div_eq_mul_inv, one_mul]
  linarith only [he, hf, mul_nonneg he hf]

end CesOsc.Fixed
