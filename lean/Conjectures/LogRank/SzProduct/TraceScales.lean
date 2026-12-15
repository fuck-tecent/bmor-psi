import Conjectures.LogRank.SzProduct.TraceReady
import Conjectures.LogRank.SzProduct.GramAll

/- Explicit uniform bounds on the scales in Lemmas 3.10 and 3.13. -/
namespace SZC.Trace
open Real
noncomputable section
variable {n d : ℕ} {k : ℝ}

lemma one_le_log2n (hn : 3 ≤ n) : 1 ≤ Real.log (2*(n:ℝ)) := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [h, Real.exp_one_lt_d9])

private lemma depth_upper (hn : 3 ≤ n) :
    (depth n:ℝ) ≤ 2 * Real.log (2*(n:ℝ)) := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < n) (by linarith : (n:ℝ) ≤ 2*n)
  linarith only [h,depth_le n,one_le_log2n hn]

lemma height_upper (hn : 3 ≤ n) :
    (height n:ℝ) ≤ 252 * Real.log (2*(n:ℝ))^2 := by
  let u := Real.log (2*(n:ℝ))
  have h : 1 ≤ u := one_le_log2n hn
  have hu : (depth n:ℝ) ≤ 2*u := depth_upper hn
  have ha : (depth n:ℝ)+1 ≤ 3*u := by linarith only [h,hu]
  have hb : 2*((depth n:ℝ)+1)+1 ≤ 7*u := by linarith only [h,ha]
  unfold height
  push_cast
  refine le_trans (b := 12 * (7*u) * (3*u)) ?_ ?_
  · gcongr
  · unfold u; exact le_of_eq (by ring)

lemma scale_upper (hn : 3 ≤ n) (hk : 1 ≤ k) :
    scale n k ≤ 33000*k*Real.log (2*(n:ℝ))^2 := by
  have hu := one_le_pow₀ (n:=2) (one_le_log2n hn)
  have hh : 2*(height n:ℝ)+1 ≤ 515 * Real.log (2*(n:ℝ))^2 := by
    linarith only [height_upper hn,hu]
  have hk' : 0 < k := zero_lt_one.trans_le hk
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 64*k by positivity)).trans
    (by linarith only [show 0 ≤ k * Real.log (2*(n:ℝ))^2 by positivity])

lemma fee_upper (hn : 3 ≤ n) (hk : 1 ≤ k) :
    fee n k ≤ 18*k*Real.log (2*(n:ℝ))^2 := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ)+2 ≤ 2*n := by linarith
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  have hlog' := Real.log_le_log (by positivity) ht
  have hk' : 4+4*k ≤ 8*k := by linarith
  have hu := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (n:=2) (one_le_log2n hn))
  have he := depth_upper hn
  have hb := one_le_log2n hn
  unfold fee
  refine le_trans (b := 2 + 2 * Real.log (2*(n:ℝ)) * (8*k) * Real.log (2*(n:ℝ))) ?_ ?_
  · gcongr
  · linarith only [hu]

lemma levels_upper (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1) :
    (Gram.levels d:ℝ) ≤ 8*Real.log (2*(n:ℝ)) := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (d:ℝ) ≤ 2*n := by exact_mod_cast (show d ≤ 2*n by omega)
  have hx : (2:ℝ)^Gram.levels d ≤ (2*(n:ℝ))^4 := by
    calc
      _ ≤ 8*(d:ℝ) := (Gram.levels_upper hd).le
      _ ≤ (2*(n:ℝ))^3 * (2*(n:ℝ)) := by
        rw [show (8:ℝ) = 2^3 by norm_num]
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
          (by linarith only [h] : (2:ℝ) ≤ 2*n) 3) he (by positivity) (by positivity)
      _ = _ := by ring
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow,Real.log_pow] at hl
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  norm_num at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) (Gram.levels d))]

lemma logCap_upper (hn : 3 ≤ n) (hd : 0 < d) (hle : d ≤ n+1) :
    Gram.logCap d (Gram.levels d) ≤ 37*Real.log (2*(n:ℝ)) := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (d:ℝ) ≤ 2*n := by exact_mod_cast (show d ≤ 2*n by omega)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  have hc := Gram.cut_pos hd (Gram.levels d)
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr hc.le) (Gram.cut_inv hd) 2
  rw [inv_pow] at hh
  have hx : 1 + (Gram.cut d (Gram.levels d) ^ 2)⁻¹ * 4 ≤ (2*(n:ℝ))^37 := by
    calc
      _ ≤ 2^29 * (d:ℝ)^8 := by
        linarith only [hh, one_le_pow₀ (n:=8) hd1]
      _ ≤ (2*(n:ℝ))^29 * (2*(n:ℝ))^8 := by
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
          (by linarith only [h] : (2:ℝ) ≤ 2*n) 29) (pow_le_pow_left₀ (by positivity) he 8)
          (by positivity) (by positivity)
      _ = _ := by ring
  refine (Real.log_le_log (by positivity) hx).trans_eq ?_
  rw [Real.log_pow]
  norm_num

end
end SZC.Trace
