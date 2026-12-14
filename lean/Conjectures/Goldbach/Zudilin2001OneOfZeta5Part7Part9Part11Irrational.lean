import Mathlib
import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.FwE

theorem zudilin_zre_aux (k : ℕ) (hk : 1 < k) :
    (riemannZeta (k : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ k) := by
  have hk' : 1 < ((k : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast hk
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hk']
  have hfun : (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (k : ℂ)) =
      fun n : ℕ => (((1 : ℝ) / ((n + 1 : ℝ) ^ k) : ℝ) : ℂ) := by
    funext n
    rw [Complex.cpow_natCast]
    push_cast
    ring
  rw [hfun, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem Conjectures.Goldbach.Zudilin2001OneOfZeta5Part7Part9Part11Irrational : (letI := Classical.propDecidable;
Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 5)) ∨
Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 7)) ∨
Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 9)) ∨
Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 11))) := by
  have H := PolylogZudilin.finite_window
  have h5 := zudilin_zre_aux 5 (by norm_num)
  have h7 := zudilin_zre_aux 7 (by norm_num)
  have h9 := zudilin_zre_aux 9 (by norm_num)
  have h11 := zudilin_zre_aux 11 (by norm_num)
  push_cast at h5 h7 h9 h11
  rw [h5, h7, h9, h11] at H
  exact H
