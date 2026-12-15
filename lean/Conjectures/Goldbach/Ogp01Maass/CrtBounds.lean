import Conjectures.Goldbach.Ogp01Maass.CrtTransport

noncomputable section
namespace MaassReduction.Harcos.Crt
open Finset
open scoped ComplexConjugate

variable {N q d : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
  {J L : ℝ} {z w : ℂ}

lemma im_add_real (x : ℝ) (z : ℂ) (N : ℕ) : (z + N*(x:ℂ)).im = z.im := by simp

lemma horo_bound (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (hw : 0 < w.im) (N : ℕ) (x : ℝ) : ‖horocycle N f w x‖ ≤ J :=
  hj _ (negative_inverse_pos (by rwa [im_add_real]))

lemma horo_lip (hJ : 0 < J) (hL : 0 < L) (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (hl : ∀ z : ℂ, 0 < z.im → ∀ t : ℝ, ‖f (-1/(z+t))-f (-1/z)‖ ≤ L * |t| / z.im)
    (hq : 0 < q) (hw : 0 < w.im) (hz : 0 < z.im) (N : ℕ) (x y : ℝ)
    (ht : |x-y|/w.im ≤ (d:ℝ)^2/q * (1/(cuspZero q 1 0 z).im)) :
    ‖horocycle N f w x - horocycle N f w y‖ ≤
      Real.sqrt (2*J*L*N)*d/Real.sqrt q * cost q 1 z := by
  have hc := cuspZero_pos 0 hq one_pos hz
  have h₀ := (norm_sub_le _ _).trans (add_le_add (horo_bound hj hw N x) (horo_bound hj hw N y))
  have h₁ : ‖horocycle N f w x - horocycle N f w y‖ ≤ L*N * (|x-y|/w.im) := by
    have h := hl (w + N*(y:ℂ)) (by rwa [im_add_real]) ((N:ℝ)*(x-y))
    rw [im_add_real, abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub,
      show w + N*(y:ℂ)+N*((x:ℂ)-y) = w+N*(x:ℂ) by ring] at h
    exact h.trans_eq (by ring)
  unfold cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  exact (mul_le_mul h₀ (h₁.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma im_scale (hq : 0 < q) (hd : 0 < d) (z : ℂ) :
    (cuspZero q 1 0 z).im = (d:ℝ)^2 * (cuspZero (q*d) 1 0 z).im := by
  simp only [cuspZero_eq, inverted_im, Nat.cast_mul, Nat.cast_one,one_mul]
  rw [mul_pow,← div_div]
  field_simp

lemma weighted_bound (_hJ : 0 < J) (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (hw : 0 < w.im) (N : ℕ) (x : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖u * horocycle N f w x‖ ≤ J := by
  rw [norm_mul]
  exact (mul_le_mul hu (horo_bound hj hw N x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma product_bound (χ : DirichletCharacter ℂ N) (hJ : 0 < J)
    (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (hq : 0 < q) (hd : 0 < d) (hz : 0 < z.im) (hw : 0 < w.im) (x : ℝ) :
    ‖product χ f q d z w x‖ ≤ J^2 := by
  rw [product,norm_mul,Complex.norm_conj,sq J]
  exact mul_le_mul (weighted_bound hJ hj (cuspZero_pos _ (mul_pos hq hd) one_pos hz)
    _ _ (χ.norm_le_one _)) (weighted_bound hJ hj (cuspZero_pos _ hq one_pos hw)
    _ _ (χ.norm_le_one _)) (norm_nonneg _) hJ.le

lemma product_diff {u v x y s t : ℂ} {A B : ℝ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hy : ‖y‖ ≤ J) (hs : ‖s‖ ≤ J)
    (hA : ‖x-y‖ ≤ A) (hB : ‖s-t‖ ≤ B) :
    ‖u*x*conj (v*s) - u*y*conj (v*t)‖ ≤ J*(A+B) := by
  rw [show u*x*conj (v*s) - u*y*conj (v*t) =
    (u*conj v)*((x-y)*conj s + y*conj (s-t)) by rw [map_mul,map_mul,map_sub]; ring,
    norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul hu hv (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _))).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact (add_le_add (mul_le_mul hA hs (norm_nonneg _) ((norm_nonneg _).trans hA))
    (mul_le_mul hy hB (norm_nonneg _) ((norm_nonneg _).trans hs))).trans_eq (by ring)

set_option maxHeartbeats 600000 in
lemma product_lip (χ : DirichletCharacter ℂ N) (hJ : 0 < J) (hL : 0 < L)
    (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (hl : ∀ z : ℂ, 0 < z.im → ∀ t : ℝ, ‖f (-1/(z+t))-f (-1/z)‖ ≤ L * |t| / z.im)
    (hq : 0 < q) (hd : 0 < d) (hz : 0 < z.im) (hw : 0 < w.im)
    (x y : ℝ) (ht : |x-y| ≤ 1/(q:ℝ)) :
    ‖product χ f q d z w x - product χ f q d z w y‖ ≤
      (J * Real.sqrt (2*J*L*N))*d/Real.sqrt q * (cost q 1 z + cost q 1 w) := by
  have hz1 := cuspZero_pos 0 (mul_pos hq hd) one_pos hz
  have hw1 := cuspZero_pos 0 hq one_pos hw
  have he1 : |x-y|/(cuspZero (q*d) 1 0 z).im ≤ (d:ℝ)^2/q * (1/(cuspZero q 1 0 z).im) := by
    rw [im_scale hq hd z]
    exact (div_le_div_of_nonneg_right ht hz1.le).trans_eq (by field_simp)
  have he2 : |(d:ℝ)^2*x-d^2*y|/(cuspZero q 1 0 w).im ≤
      (d:ℝ)^2/q * (1/(cuspZero q 1 0 w).im) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      hw1.le).trans_eq (by ring)
  exact (product_diff (χ.norm_le_one _) (χ.norm_le_one _) (horo_bound hj hz1 N y)
    (horo_bound hj hw1 N _) (horo_lip hJ hL hj hl hq hz1 hz N x y he1)
    (horo_lip hJ hL hj hl hq hw1 hw N _ _ he2)).trans_eq (by ring)

lemma product_period (H : Form χ f a) (hq : 0 < q) (hd : 0 < d)
    (hz : 0 < z.im) (hw : 0 < w.im) :
    Function.Periodic (product χ f q d z w) 1 := by
  intro x
  have h1 := horocycle_periodic H (cuspZero_pos 0 (mul_pos hq hd) one_pos hz)
  have h2 := (horocycle_periodic H (cuspZero_pos 0 hq one_pos hw)).nat_mul (d^2)
  rw [Nat.cast_pow,mul_one] at h2
  rw [product,product,h1 x,mul_add,mul_one,h2]

end MaassReduction.Harcos.Crt
end
