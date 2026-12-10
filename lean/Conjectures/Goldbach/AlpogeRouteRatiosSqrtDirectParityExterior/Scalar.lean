import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitLogDerivativeTail.PolyTail
namespace SqrtDirectExterior

private theorem tail_est (t : ℝ) (ht : 0 ≤ t) :
    BLogTail.tailA (5/4) 1 t ≤ 16*(1+t)^2 := by
  unfold BLogTail.tailA BLogTail.poly
  ring_nf
  nlinarith only [ht,sq_nonneg t]

theorem small_tail {q η : ℝ} (hq : 3 ≤ q) (he : 0 < η) :
    let T := 30*Real.log (2*q)+60
    (16*(Real.exp 20*(20:ℝ)^(-2-2*η))/η^3)*
      (8*Real.exp (-(5/4:ℝ)*T)*BLogTail.tailA (5/4) 1 0*BLogTail.tailA (5/4) 1 T)
      ≤ (2:ℝ)^(-94:ℝ)/(q^2*η^3) := by
  intro T
  let R := 2*q
  have hq0 : 0<q := by linarith
  have hR : 6 ≤ R := by dsimp only [R]; linarith
  have hr0 : 0<R := by linarith
  have ht : 0 ≤ T := by change 0 ≤ 30*Real.log R+60; linarith only [Real.log_nonneg (show 1≤R by linarith)]
  have hT : 1+T ≤ 64*R := by change 1+(30*Real.log R+60) ≤ _; linarith only [Real.log_le_sub_one_of_pos hr0,hR]
  have h0 : BLogTail.tailA (5/4) 1 0 ≤ 16 := by norm_num [BLogTail.tailA,BLogTail.poly]
  have ha0 : 0 ≤ BLogTail.tailA (5/4) 1 0 := by norm_num [BLogTail.tailA,BLogTail.poly]
  have hapos : 0 ≤ BLogTail.tailA (5/4) 1 T := by unfold BLogTail.tailA BLogTail.poly; positivity
  have ht' := (tail_est T ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hT 2) (by norm_num))
  have hdec := ShortCutDecay.bound R (show 1≤R by linarith)
  change Real.exp (-(5/4:ℝ)*T) ≤ 1/((2:ℝ)^108*R^37) at hdec
  have hexp : Real.exp 20 ≤ (2:ℝ)^32 := by
    calc
      _ = (Real.exp 1)^20 := by norm_num [← Real.exp_nat_mul]
      _ ≤ (3:ℝ)^20 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
      _ ≤ _ := by norm_num
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 20)
    (show -2-2*η ≤ 0 by linarith)
  calc
    _ ≤ (16*((2:ℝ)^32*1)/η^3)*(8*(1/((2:ℝ)^108*R^37))*16*(16*(64*R)^2)) := by gcongr
    _ = (2:ℝ)^59*R^2/((2:ℝ)^108*R^37*η^3) := by ring
    _ ≤ _ := by
      have hp : (2:ℝ)^45 ≤ R^33 := (by norm_num : (2:ℝ)^45 ≤ (6:ℝ)^33).trans
        (pow_le_pow_left₀ (by norm_num) hR _)
      have hqr : q^2 ≤ R^2 := pow_le_pow_left₀ hq0.le (show q≤R by dsimp only [R]; linarith) 2
      have h := mul_le_mul hp hqr (sq_nonneg q) (pow_nonneg hr0.le 33)
      rw [show (2:ℝ)^(-94:ℝ) = 1/(2:ℝ)^94 by norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)],div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        _ = ((2:ℝ)^108*R^2*η^3)*((2:ℝ)^45*q^2) := by ring
        _ ≤ ((2:ℝ)^108*R^2*η^3)*(R^33*R^2) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
end SqrtDirectExterior
