import Conjectures.Goldbach.PcSphericalMobiusParity.SphPatch

open Finset SpherePC Real
noncomputable section
namespace CheckDD

variable {b h r : ℕ}

theorem price (hb : 100 ≤ b) (hr : 15000 ≤ 2*r) (hr' : 2*r ≤ 20000) (h : ℕ) :
    (2:ℝ)^h * cost r b h (gain b h) ≤ exp (-(h:ℝ)) := by
  let X : ℝ := (↑(b^h:ℕ):ℝ)
  have hx : 1 ≤ X := by
    unfold X; exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ b) (n := h))
  have hn : 0 < X := by linarith
  have h1 : 2*(r*b)+1 ≤ b^4 := by
    have h2 : 100^3 ≤ b^3 := Nat.pow_le_pow_left hb 3
    rw [pow_succ]
    nlinarith only [hb,hr',Nat.mul_le_mul_right b h2,Nat.mul_le_mul_right b hr']
  have h2 : (((2*(r*b)+1)^h:ℕ):ℝ) ≤ X^(4:ℝ) := by
    rw [show (4:ℝ) = (↑(4:ℕ)) by norm_num,rpow_natCast]
    unfold X
    exact_mod_cast (Nat.pow_le_pow_left h1 h).trans_eq (by rw [← pow_mul,mul_comm,pow_mul])
  have h3 : (gain b h * gain b h)^r ≤ X^(-5:ℝ) := by
    unfold gain
    rw [← sq,← pow_mul,← rpow_mul_natCast (by positivity : 0 ≤ (↑(b^h:ℕ):ℝ))]
    apply rpow_le_rpow_of_exponent_le hx
    have hr : (15000:ℝ) ≤ ↑(2*r:ℕ) := by exact_mod_cast hr
    linarith
  have hc : cost r b h (gain b h) ≤ X⁻¹ := by
    refine (mul_le_mul h2 h3 (pow_nonneg (mul_self_nonneg _) _) (by positivity)).trans_eq ?_
    rw [← rpow_add hn,show (4:ℝ)+ -5 = -1 by norm_num,rpow_neg_one]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [exp_neg,show exp (h:ℝ) = exp 1 ^ h by rw [← exp_nat_mul,mul_one],← inv_pow]
  unfold X
  rw [Nat.cast_pow,← inv_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  linarith [Real.exp_one_lt_d9]

end CheckDD
