import Mathlib
open Real
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

lemma norm_cancel {X M H v u z : ℝ} (s : ℕ) (hx : 0 < X) (hm : 0 ≤ M) (hmx : M ≤ X)
    (hh : 0 < H) (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : v*X ≤ H) (h₂ : v*X ≤ z)
    (h₃ : z^2 ≤ (1/H)^s * (u * (M * (3*M)^(s+1)))) :
    v^(s+2) ≤ u * 3^(s+1) := by
  have h : (v*X)^2 * H^s ≤ u * (M * (3*M)^(s+1)) := by
    apply (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h₂ 2).trans h₃)
      (show 0 ≤ H^s by positivity)).trans
    rw [div_pow,one_pow]
    exact le_of_eq (by field_simp)
  apply le_of_mul_le_mul_right _ (show 0 < X^(s+2) by positivity)
  calc
    _ = (v*X)^2 * (v*X)^s := by rw [← mul_pow, pow_add, mul_comm]
    _ ≤ (v*X)^2 * H^s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
    _ ≤ _ := h
    _ ≤ u * (X * (3*X)^(s+1)) := by gcongr
    _ = _ := by rw [mul_pow,pow_succ X (s+1)]; ring

lemma exp_cost {ρ Y X R a b t C c m n : ℝ} {s d : ℕ} (hr : 0 < ρ)
    (hy : 0 < Y) (hx : 0 < X) (hR : 0 < R) (hd : 1 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hC : 0 < C) (hc : 0 < c)
    (hn : 0 ≤ m) (hlog : m ≤ 2*(1 + log X)) (hxy : X ≤ R*Y^d)
    (hm : m ≤ n + 4*R)
    (he : ρ ≤ Y^(-t) ∨ (a*ρ^b)^(s+2) ≤ C*exp (-c*n)*3^(s+1)) :
    ρ ≤ exp (max (t / (2*d) * (2*(1 + log R)))
      ((log C + c*(4*R) + (↑(s+1:ℕ):ℝ)*log 3 - (↑(s+2:ℕ):ℝ)*log a) /
      ((↑(s+2:ℕ):ℝ)*b))) *
      exp (-(min (t/(2*d)) (c/((↑(s+2:ℕ):ℝ)*b))) * m) := by
  have hd' : (0:ℝ) < d := by positivity
  rw [← exp_add, ← log_le_iff_le_exp hr]
  rcases he with h|h
  · have hyx := log_le_log hx hxy
    rw [log_mul hR.ne' (by positivity),log_pow] at hyx
    have hr' := log_le_log hr h
    rw [log_rpow hy] at hr'
    refine le_trans ?_ (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hn))
    have hl : m ≤ 2*(1 + log R) + (2*d:ℝ)*log Y := by linarith
    have h' := mul_le_mul_of_nonneg_left hl (show 0 ≤ t/(2*d) by positivity)
    rw [mul_add,← mul_assoc (t/(2*d)) (2*d:ℝ),div_mul_cancel₀ _ (by positivity)] at h'
    linarith
  · have hr' := log_le_log (by positivity) h
    rw [log_pow,log_mul ha.ne' (by positivity),log_rpow hr,
      log_mul (by positivity) (by positivity),log_mul hC.ne' (by positivity),log_exp,log_pow] at hr'
    refine le_trans ?_ (add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hn))
    rw [← neg_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ (by positivity)]
    linarith only [hr',mul_le_mul_of_nonneg_left hm hc.le]

end Conjectures.Goldbach.Ogp07.Peluse.Varied
