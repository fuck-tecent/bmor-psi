import Mathlib

/- The normalised entropy estimates of Section 7 of the TF050 author note.
Weighted AM-GM at x and 1 supplies the quadratic bound on the full interval,
including the endpoint where the smaller restored mass vanishes. -/
namespace TF47

theorem entropy_amgm {a b k A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (he : a+b=k) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A^a*B^b ≤ ((a/2*A+b/2*B)/(k/2))^k := by
  have hw : a/k+b/k=1 := by rw [←add_div,he,div_self hk.ne']
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg ha hk.le)
    (div_nonneg hb hk.le) hA hB hw
  have hs := Real.rpow_le_rpow (by positivity) h hk.le
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hA,←Real.rpow_mul hB,
    div_mul_cancel₀ _ hk.ne',div_mul_cancel₀ _ hk.ne'] at hs
  convert hs using 2
  field_simp

theorem power_support {k x : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 2) (hx : 0 ≤ x) :
    x^k ≤ x+(k-1)*x*(x-1) := by
  have h1 : 0 ≤ k-1 := by linarith
  have h2 : 0 ≤ 2-k := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted h1 h2 hx zero_le_one (by ring)
  rw [Real.one_rpow,mul_one,mul_one] at h
  have ht := mul_le_mul_of_nonneg_right h hx
  have hpow : x^(k-1)*x=x^k := by
    conv_lhs => rhs; rw [←Real.rpow_one x]
    rw [←Real.rpow_add_of_nonneg hx h1 zero_le_one,sub_add_cancel]
  rw [hpow] at ht
  exact ht.trans_eq (by ring)

theorem entropy_scalar {k t : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+t)^k+(1-t)^k-2 ≤ 2*(k-1)*t^2 := by
  have hp := power_support hk hk' (show 0≤1+t by linarith)
  have hm := power_support hk hk' (show 0≤1-t by linarith)
  linarith

theorem entropy_price {C k M H P Q J X : ℝ}
    (hc : 0 ≤ C) (hk : 1 ≤ k) (hk' : k ≤ 2) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hP : P+Q=k) (hQ : 0 ≤ Q)
    (hd : 0 ≤ P-Q) (hb : P-Q ≤ H*M)
    (h : 2*C+2*X ≤ C*(P/(k/2))^k+C*(Q/(k/2))^k)
    (hC : C*(k-1) ≤ J) :
    X ≤ J*H^2*M^2 := by
  have hkp := zero_lt_one.trans_le hk
  let t := (P-Q)/k
  have ht : 0 ≤ t := div_nonneg hd hkp.le
  have ht' : t ≤ 1 := (div_le_one hkp).mpr (by linarith)
  have htM : t ≤ H*M := (div_le_iff₀ hkp).mpr (hb.trans (le_mul_of_one_le_right (by positivity) hk))
  have h1 : P/(k/2)=1+t := by unfold t; field_simp; linarith
  have h2 : Q/(k/2)=1-t := by unfold t; field_simp; linarith
  rw [h1,h2] at h
  have hv := mul_le_mul_of_nonneg_left (entropy_scalar hk hk' ht ht') hc
  calc
    X ≤ C*(k-1)*t^2 := by linarith
    _ ≤ J*(H*M)^2 := mul_le_mul hC (pow_le_pow_left₀ ht htM 2) (sq_nonneg _) hJ
    _ = _ := by ring

end TF47
