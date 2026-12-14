import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsSide

/-!
# Moving the upper and lower corners of a prime box

SPDX-License-Identifier: Apache-2.0
Only the position of a single witness triple in the middle range is needed.
The constants account for all three side lengths before the sieve is used.
-/
noncomputable section
namespace ChenMass.Bins

private theorem cube_le {K : ℝ} (hk : 1 ≤ K) :
    (1 + K⁻¹)^3 ≤ 1 + 7*K⁻¹ := by
  have hk' := zero_lt_one.trans_le hk
  have ha : 0 ≤ K⁻¹ := by positivity
  have hb : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  linarith [mul_le_mul_of_nonneg_left hb ha,
    mul_le_mul_of_nonneg_left hb (sq_nonneg K⁻¹)]

private theorem upper_corner {x y z p q r K : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h₁ : x ≤ (1+K⁻¹)*p) (h₂ : y ≤ (1+K⁻¹)*q) (h₃ : z ≤ (1+K⁻¹)*r)
    (hk : 1 ≤ K) :
    x*y*z ≤ (1+7*K⁻¹)*(p*q*r) := by
  have hk' := zero_lt_one.trans_le hk
  calc
    _ ≤ (1+K⁻¹)*p*((1+K⁻¹)*q)*((1+K⁻¹)*r) := by gcongr
    _ = (1+K⁻¹)^3 * (p*q*r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cube_le hk) (by positivity)

private theorem lower_corner {x y z p q r : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h₁ : p ≤ 5/4*x) (h₂ : q ≤ 5/4*y) (h₃ : r ≤ 5/4*z) :
    p*q*r ≤ 2*x*y*z := by
  calc
    _ ≤ 5/4*x*(5/4*y)*(5/4*z) := by gcongr
    _ = (5/4)^3*(x*y*z) := by ring
    _ ≤ 2*(x*y*z) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

variable {k N D E F X Y Z : ℕ} {a b c : ℝ} {v : Triple}
    (h : Good k N) (hm : Middle N (denom k) v)
    (h₁ : SideOK k a D X v.1) (h₂ : SideOK k b E Y v.2.1) (h₃ : SideOK k c F Z v.2.2)

include h hm h₁ h₂ h₃

theorem box_gap (hv : v ∈ pool N) : X*Y*Z < N ∧
    (N:ℝ)^(19/100:ℝ) < ((N - X*Y*Z : ℕ):ℝ) := by
  have hk := h.dpos
  have hu : (X:ℝ)*Y*Z ≤ (1+7*(denom k:ℝ)⁻¹)*(value v:ℝ) := by
    rw [value,Nat.cast_mul,Nat.cast_mul]
    exact upper_corner (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) h₁.close h₂.close h₃.close
      (by linarith [h.den16])
  have hvN : (value v:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show value v < N from (Finset.mem_filter.mp hv).2.2.2.2.2.2.2.2).le
  have hmid : (value v:ℝ)*(denom k:ℝ)+8*N < (N:ℝ)*denom k := by exact_mod_cast hm.2
  have hleft : (value v:ℝ)+8*N/(denom k:ℝ) < (N:ℝ) := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hk]
    linarith only [hmid]
  have htop : (X:ℝ)*Y*Z + N/(denom k:ℝ) < (N:ℝ) := by
    rw [div_eq_mul_inv] at hleft ⊢
    linarith only [hu,hleft,mul_le_mul_of_nonneg_right hvN (inv_nonneg.mpr hk.le)]
  have hN : ((X*Y*Z:ℕ):ℝ) + (N:ℝ)^(19/100:ℝ) < N := by
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [h.gap_lower,htop]
  have hi : X*Y*Z < N := by
    have lt : ((X*Y*Z:ℕ):ℝ) < N := by linarith only [hN,Real.rpow_pos_of_pos h.npos (19/100)]
    exact_mod_cast lt
  refine ⟨hi,?_⟩
  rw [Nat.cast_sub hi.le]
  linarith only [hN]

theorem box_thick : height k ≤ 4*(D:ℝ)*E*F*R k^6 := by
  have hl : (value v:ℝ) ≤ 2*(D:ℝ)*E*F := by
    rw [value,Nat.cast_mul,Nat.cast_mul]
    exact lower_corner (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) h₁.p_le h₂.p_le h₃.p_le
  have hm' : (N:ℝ) < (value v:ℝ)*denom k := by exact_mod_cast hm.1
  calc
    _ ≤ 2*(N:ℝ) := h.height_le
    _ ≤ 2*((value v:ℝ)*denom k) := by gcongr
    _ ≤ 2*((2*(D:ℝ)*E*F)*R k^6) := by gcongr; exact h.den_le
    _ = _ := by ring

end ChenMass.Bins
end
