import Mathlib

namespace FourMass
noncomputable section

def anchor (n : ℕ) : ℝ := if n=0 then 0 else 1-(n:ℝ)^(-79/32:ℝ)
def coeff (x : ℝ) (n : ℕ) := Real.sqrt n * ArithmeticFunction.vonMangoldt n *
  anchor n * Real.exp (-(n:ℝ)/x)

lemma anchor_bounds (n : ℕ) : 0 ≤ anchor n ∧ anchor n ≤ 1 := by
  by_cases hn : n=0
  · simp [anchor, hn]
  have h := Real.rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ n by exact_mod_cast Nat.pos_of_ne_zero hn) (show (-79/32:ℝ) ≤ 0 by norm_num)
  simp only [anchor, if_neg hn]
  constructor <;> linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-79/32:ℝ)]

lemma coeff_nonneg (x : ℝ) (n : ℕ) : 0 ≤ coeff x n :=
  mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (anchor_bounds n).1) (Real.exp_pos _).le

lemma coeff_summable {x : ℝ} (hx : 0 < x) : Summable (coeff x) := by
  have hg := Real.summable_pow_mul_exp_neg_nat_mul 2 (inv_pos.mpr hx)
  apply hg.of_nonneg_of_le (coeff_nonneg x)
  intro n
  by_cases hn : n=0
  · simp [coeff, hn]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : Real.sqrt n ≤ (n:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n:ℝ), sq_nonneg ((n:ℝ)-1)]
  have hl := (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans (Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)))
  unfold coeff
  rw [show -(n:ℝ)/x = -x⁻¹*n by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ Real.sqrt n * ArithmeticFunction.vonMangoldt n := mul_le_of_le_one_right
      (mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (anchor_bounds n).2
    _ ≤ (n:ℝ)*n := mul_le_mul hs (by linarith) ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ = _ := by ring

end
end FourMass
