import Conjectures.Goldbach.KcShiftThm115RTupleAverage.LocalRoots

open Finset

namespace KcShiftTuple

noncomputable def tupleFactor {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (p : ℕ) : ℝ :=
  if p.Prime then (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1)) *
    (1 - 1 / (p : ℝ)) ^ (-(r : ℝ)) else 1

private theorem power_remainder (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (1-x)^n - (1-n*x) ∧
    (1-x)^n - (1-n*x) ≤ (n : ℝ)^2*x^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : (1-x)^(n+1) - (1-((n+1 : ℕ) : ℝ)*x) =
        ((1-x)^n - (1-n*x)) * (1-x) + n*x^2 := by rw [pow_succ]; push_cast; ring
    rw [hid]
    have h₁ := mul_nonneg ih.1 (sub_nonneg.mpr hx1)
    have h₂ := mul_le_of_le_one_right ih.1 (show 1-x ≤ 1 by linarith)
    push_cast
    constructor
    · positivity
    · nlinarith [ih.2, mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sq_nonneg x)]

private theorem factor_formula {r p : ℕ} (hp : p.Prime) (N : ℤ) (a : Fin r → ℕ) :
    tupleFactor N a p = (1 - ((roots N a p).card + 1 : ℝ) * (1 / (p : ℝ))) /
      (1 - 1 / (p : ℝ)) ^ (r+1) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : 0 < (p : ℝ) := by linarith
  have h₁ : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one h0).mpr h)
  simp only [tupleFactor, hp, ↓reduceIte]
  rw [Real.rpow_neg h₁.le, Real.rpow_natCast, pow_succ]
  field_simp [sub_ne_zero.mpr h.ne', h₁.ne']
  ring

theorem root_count_le {r p : ℕ} (hp : p.Prime) (N : ℤ) (a : Fin r → ℕ)
    (hN : ¬ (p : ℤ) ∣ N) : (roots N a p).card ≤ r := by
  have : Fact p.Prime := ⟨hp⟩
  rw [roots_eq_image N a hN]
  exact card_image_le.trans ((card_filter_le _ _).trans_eq (by simp))

/-- For good primes the linear term cancels. At all other primes the extra
error is at most r/p times the same uniform bound on the denominator. -/
theorem tuple_factor_bound {r p : ℕ} (hp : p.Prime) (N : ℤ) (a : Fin r → ℕ)
    (hc : (roots N a p).card ≤ r) :
    |tupleFactor N a p - 1| ≤ (2 : ℝ) ^ (r+1) *
      ((((r : ℝ)+1)^2) / (p : ℝ)^2 + ((r : ℝ) - (roots N a p).card) / p) := by
  let x := 1 / (p : ℝ)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx2 : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hden : 0 < (1-x)^(r+1) := pow_pos (by linarith) _
  let v := ((roots N a p).card : ℝ)
  have hv : v ≤ r := by dsimp [v]; exact_mod_cast hc
  have hrem := power_remainder (r+1) hx (by linarith)
  push_cast at hrem
  have hn : |(1-(v+1)*x) - (1-x)^(r+1)| ≤ ((r:ℝ)+1)^2*x^2 + (r-v)*x := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hv) hx,
      mul_nonneg (sq_nonneg ((r : ℝ)+1)) (sq_nonneg x)]
  have hlow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : 1/2 ≤ 1-x) (r+1)
  have hinv : ((1-x)^(r+1))⁻¹ ≤ (2 : ℝ)^(r+1) := by
    have h := one_div_le_one_div_of_le (pow_pos (by norm_num : (0 : ℝ) < 1/2) (r+1)) hlow
    simpa [one_div] using h
  rw [factor_formula hp]
  change |(1-(v+1)*x) / (1-x)^(r+1) - 1| ≤ _
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_eq_mul_inv]
  have hprod := mul_le_mul hn hinv (inv_nonneg.mpr hden.le)
    (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hv) hx))
  refine hprod.trans_eq ?_
  dsimp [x, v]
  ring

end KcShiftTuple
