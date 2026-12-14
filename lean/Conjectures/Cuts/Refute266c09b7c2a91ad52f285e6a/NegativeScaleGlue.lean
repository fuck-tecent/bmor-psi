import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
namespace SignedArcs

theorem negative_scale_glue (L X T J d j : ℝ) (Q k : ℕ) (hk : 1000 ≤ k)
    (hL : 1 < L) (hQ : 3 ≤ Q) (hcut : (Q : ℝ) ≤ L^1000)
    (hX : 0 ≤ X) (hd : 0 < d) (hj : 0 < j) (hJ : j ≤ J)
    (hT : T ≤ -d / (Real.log ((3*(Q : ℝ)/8) ^ (1/(k : ℝ))))^k) :
    X*J*T ≤ -(j*d*X)/(Real.log L)^k := by
  let y := (3*(Q : ℝ)/8) ^ (1/(k : ℝ))
  have hQr : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hy : 1 < y := by
    apply Real.one_lt_rpow (by linarith only [hQr]) (by positivity)
  have hyl : y ≤ L := by
    have hh : 3*(Q : ℝ)/8 ≤ L^k := calc
      _ ≤ (Q : ℝ) := by linarith only [hQr]
      _ ≤ L^1000 := hcut
      _ ≤ _ := pow_le_pow_right₀ hL.le hk
    unfold y
    apply (Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ (1/(k : ℝ)))).trans_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
    rw [show (k : ℝ)*(1/(k : ℝ)) = 1 by exact mul_one_div_cancel hk0.ne', Real.rpow_one]
  have hlog := Real.log_le_log (zero_lt_one.trans hy) hyl
  have hd1 : 0 < (Real.log y)^k := by positivity [Real.log_pos hy]
  have hd2 : 0 < (Real.log L)^k := by positivity [Real.log_pos hL]
  have hD : (Real.log y)^k ≤ (Real.log L)^k :=
    pow_le_pow_left₀ (Real.log_pos hy).le hlog _
  have ht : T ≤ -d/(Real.log L)^k := hT.trans
    ((div_le_div_iff₀ hd1 hd2).2 (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr hd.le)))
  have ht0 : T ≤ 0 := ht.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hd2.le)
  calc
    X*J*T = X*(J*T) := by ring
    _ ≤ X*(j*T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right hJ ht0) hX
    _ ≤ X*(j*(-d/(Real.log L)^k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hj.le) hX
    _ = _ := by ring

end SignedArcs
