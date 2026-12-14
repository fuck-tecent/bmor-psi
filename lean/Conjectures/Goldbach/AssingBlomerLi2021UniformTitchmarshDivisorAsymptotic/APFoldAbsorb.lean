import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldBound
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APRanges

/-! Uniform power saving for the geometric estimate. The exponent 0.251 for the short variable leaves room for the common derivative and divisor costs. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


variable {x N W A T G P R Q : ℝ}

private theorem high_root {u : ℝ} (hw : 0 < W)
    (h : u^4 * W^120000 ≤ 1) : u ≤ 1 / W^30000 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_pow,← pow_mul,one_pow]
  exact h

private theorem low_root {u : ℝ} (hw : 0 < W)
    (h : u^2 * W^60000 ≤ 1) : u ≤ 1 / W^30000 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_pow,← pow_mul,one_pow]
  exact h

private theorem first_loss (hx : 0 < x) (hn : 0 < N) (hw : 1 ≤ W)
    (ha : A^2 * x ≤ N^3 * W^3000) (hbox : N^3 * W^200000 ≤ x) :
    A^2 * W^60000 ≤ 1 := by
  apply le_of_mul_le_mul_right _ hx
  rw [one_mul, mul_right_comm]
  calc
    _ ≤ N^3 * W^3000 * W^60000 := by gcongr
    _ ≤ N^3 * W^200000 := by
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide)) (by positivity)
    _ ≤ _ := hbox

private theorem second_loss (hx : 0 < x) (hn : 0 < N) (hw : 100 ≤ W)
    (ha : A^2 * x ≤ N^3 * W^3000) (hbox : N^3 * W^200000 ≤ x)
    (hT : 0 < T) (hG : 0 ≤ G) (hP : 0 < P)
    (hp : N^2 ≤ 100 * P) (htg : T * G ≤ x*N*W^40) :
    (A * Real.sqrt (Real.sqrt T * Real.sqrt G / P))^4 * W^120000 ≤ 1 := by
  have hw1 : 1 ≤ W := by linarith
  have hb : 0 ≤ W := by linarith
  have hp' : 0 < N^2 / 100 := by positivity
  have he : (Real.sqrt (Real.sqrt T * Real.sqrt G / P))^4 = T * G / P^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),div_pow,mul_pow,
      Real.sq_sqrt hT.le,Real.sq_sqrt hG]
  rw [mul_pow,he]
  apply le_of_mul_le_mul_right _ (show 0 < x^2 * P^2 by positivity)
  rw [one_mul]
  calc
    _ = (A^2*x)^2 * (T*G) * W^120000 := by field_simp
    _ ≤ (N^3*W^3000)^2 * (x*N*W^40) * W^120000 := by gcongr
    _ = (N^3*W^126040) * x * (N^2/100)^2 * 100^2 := by ring
    _ ≤ (N^3*W^126040) * x * P^2 * W^2 := by
      have h := (div_le_iff₀ (by norm_num : (0:ℝ)<100)).mpr (hp.trans_eq (mul_comm _ _))
      gcongr
    _ = (N^3*W^126042) * x * P^2 := by ring
    _ ≤ (N^3*W^200000) * x * P^2 := by gcongr; norm_num
    _ ≤ x*x*P^2 := by gcongr
    _ = x^2 * P^2 := by rw [sq x]

theorem absorb (hx : 0 < x) (hn : 0 < N) (hw : 100 ≤ W)
    (ha : A^2 * x ≤ N^3 * W^3000) (hbox : N^3 * W^200000 ≤ x)
    (hT : 0 < T) (hG : 0 ≤ G) (hP : 0 < P)
    (hp : N^2 ≤ 100 * P) (htg : T * G ≤ x*N*W^40) :
    A * (1 + Real.sqrt (Real.sqrt T * Real.sqrt G / P)) ≤ 1 / W^20000 := by
  have hwp : 0 < W := by linarith
  have hw1 : 1 ≤ W := by linarith
  rw [mul_add,mul_one]
  refine (add_le_add (low_root hwp (first_loss hx hn hw1 ha hbox))
    (high_root hwp (second_loss hx hn hw ha hbox hT hG hP hp htg))).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ W * W^20000 := by gcongr; linarith
    _ ≤ W^30000 := by rw [← pow_succ']; exact pow_le_pow_right₀ hw1 (by decide)

theorem first_price (hx : 0 < x) (hn : 0 < N) (hw : 1 ≤ W)
    (hr : 0 < R) (hq : 0 < Q) (hQ : Real.sqrt x ≤ Q * W) (hR : R ≤ N * W^10) :
    (Real.sqrt R / Q * (N*W^1000))^2 * x ≤ N^3 * W^3000 := by
  have hw' : 0 < W := lt_of_lt_of_le zero_lt_one hw
  have hsq : x ≤ (Q*W)^2 := (Real.sq_sqrt hx.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg x) hQ 2)
  calc
    _ ≤ (Real.sqrt R / Q * (N*W^1000))^2 * (Q*W)^2 := by gcongr
    _ = R * N^2 * W^2002 := by
      rw [mul_pow,div_pow,Real.sq_sqrt hr.le]
      field_simp
    _ ≤ (N*W^10) * N^2 * W^2002 := by gcongr
    _ = N^3 * W^2012 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide)) (by positivity)

theorem box_pow {x M N : ℕ} (h : Box x M N) :
    (N:ℝ)^3 * (L x ^ 10000)^200000 ≤ (x:ℝ) := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x from Nat.le_trans (by decide) h.hx)
  have hp : (0:ℝ) < x := zero_lt_one.trans_le hx
  rw [← pow_mul,l_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h.nhi 3) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact (Real.rpow_le_rpow_of_exponent_le hx
    (show (0.251:ℝ)*(↑(3:ℕ)) + 0.0000000001 * (↑((10000:ℕ) * 200000)) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one _)

end TDAP.Fold
end
