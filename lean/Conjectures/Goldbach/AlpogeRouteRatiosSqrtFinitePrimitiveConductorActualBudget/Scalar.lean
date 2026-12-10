import Mathlib
namespace FiniteActualBudget
noncomputable section
abbrev cap : ℝ := 8*500000000*(1/480)*2525^2

def A (a b x : ℝ) : ℝ :=
  let k : ℝ := 5/4
  a/k + (5*a+b)*(x/k+1/k^2) +
    (4*a+5*b)*(x^2/k+2*x/k^2+2/k^3) +
    4*b*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)

theorem local_est {q : ℝ} (hq : 3 ≤ q) (hq' : q ≤ 24) :
    let η : ℝ := 1/32
    let m := 3/(2*η)-1
    let a := 2+5*(3/2-η)+m*(4+Real.log (2*q)/2)
    let b := m/4
    8*Real.exp 20*(20:ℝ)^(-2-2*η)*q*Real.exp (-(5/4:ℝ)*0)*A a b 0*A a b 0 ≤ cap*q := by
  intro η m a b
  have hq0 : 0 < q := by linarith
  have hlog0 := Real.log_nonneg (show 1 ≤ 2*q by linarith)
  have hlog : Real.log (2*q) ≤ 39/10 := by
    have h24 : (48:ℝ)^10 ≤ Real.exp 39 := by
      calc
        _ ≤ (271/100:ℝ)^39 := by norm_num
        _ ≤ (Real.exp 1)^39 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = _ := by norm_num [← Real.exp_nat_mul]
    have hh := (Real.log_le_iff_le_exp (by norm_num : 0 < (48:ℝ)^10)).2 h24
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith only [hh,Real.log_le_log (by positivity : 0 < 2*q) (by linarith : 2*q ≤ 48)]
  have hab : 0 ≤ A a b 0 ∧ A a b 0 ≤ 2525 := by
    dsimp only [A,a,b,m,η]
    generalize hvar : Real.log (2*q) = l at hlog hlog0 ⊢
    constructor <;> ring_nf <;> linarith only [hlog,hlog0]
  have hpow : (20:ℝ)^(-2-2*η) ≤ 1/480 := by
    have hroot : (6/5:ℝ) ≤ (20:ℝ)^(1/16:ℝ) := by
      rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    rw [show (-2-2*η:ℝ) = -((2:ℝ)+1/16) by norm_num [η],Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num : (0:ℝ)<20)]
    norm_num only [Real.rpow_ofNat, Nat.reducePow]
    calc
      _ ≤ (480:ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).2 (by linarith only [hroot])
      _ = _ := by norm_num
  have hexp : Real.exp 20 ≤ 500000000 := by
    calc
      _ = (Real.exp 1)^20 := by norm_num [← Real.exp_nat_mul]
      _ ≤ (272/100:ℝ)^20 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  simp only [mul_zero,Real.exp_zero,mul_one]
  calc
    _ ≤ 8*500000000*(1/480)*q*2525*2525 := by
      obtain ⟨h0,h1⟩ := hab
      gcongr
    _ = _ := by dsimp only [cap]; ring

theorem normalize {x t s : ℝ} (hx : 4000000000000000000 ≤ x) (ht : 0 < t)
    (hr : x/t ≤ 8*x^(1/160:ℝ)) (hs : s ≤ cap*227) :
    x^(1/16:ℝ)/(t*(2*Real.pi)^2)*s ≤ 1/80 := by
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hfloor : (205000000000000000:ℝ) ≤ x^(149/160:ℝ) := by
    calc
      _ ≤ ((4000000000000000000:ℝ)^27)^(1/29:ℝ) := by
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
        norm_num
      _ ≤ (x^27)^(1/29:ℝ) := Real.rpow_le_rpow (by positivity)
        (pow_le_pow_left₀ (by norm_num) hx _) (by norm_num)
      _ = x^((27:ℝ)*(1/29)) := by rw [← Real.rpow_natCast_mul hx0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hpi : 38 ≤ (2*Real.pi)^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-3.1)]
  calc
    _ ≤ x^(1/16:ℝ)/(t*(2*Real.pi)^2)*(cap*227) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ((x/t)*x^(1/16-1:ℝ))*(cap*227)/(2*Real.pi)^2 := by
      rw [Real.rpow_sub hx0,Real.rpow_one]; field_simp <;> ring
    _ ≤ ((8*x^(1/160:ℝ))*x^(1/16-1:ℝ))*(cap*227)/38 := by gcongr
    _ = (8*(cap*227)/38)/x^(149/160:ℝ) := by
      rw [mul_assoc 8,← Real.rpow_add hx0,show (1/160:ℝ)+(1/16-1) = -(149/160) by norm_num,
        Real.rpow_neg hx0.le]; ring
    _ ≤ _ := (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).2 (by dsimp only [cap]; linarith only [hfloor])
end
end FiniteActualBudget

