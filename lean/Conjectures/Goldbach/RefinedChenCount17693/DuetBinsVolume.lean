import Conjectures.Goldbach.RefinedChenCount17693.DuetBinsCut

/-!
# The two corners of a clipped rectangle

SPDX-License-Identifier: Apache-2.0
The two-coordinate analogue uses the same buffer of eight units of N/K.
Here three units suffice for the displacement of the upper corner.
-/
noncomputable section
namespace DuetMass.Bins
open ChenMass.Bins (Good SideOK R denom height)

variable {k N D E X Y : ℕ} {a b : ℝ} {v : ℕ × ℕ}

private theorem corner_upper (h : Good k N)
    (h₁ : SideOK k a D X v.1) (h₂ : SideOK k b E Y v.2) :
    (X:ℝ)*Y ≤ (1+7*(denom k:ℝ)⁻¹)*(value v:ℝ) := by
  let z : ℝ := (denom k:ℝ)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr h.dpos.le
  have h1 : z ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.den16])
  rw [value,Nat.cast_mul]
  calc
    _ ≤ (1+z)*v.1*((1+z)*v.2) := mul_le_mul h₁.close h₂.close (by positivity) (by positivity)
    _ = (1+z)^2*((v.1:ℝ)*v.2) := by ring
    _ ≤ (1+7*z)*((v.1:ℝ)*v.2) := mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_left h1 hz]) (by positivity)

private theorem corner_lower (h₁ : SideOK k a D X v.1) (h₂ : SideOK k b E Y v.2) :
    (value v:ℝ) ≤ 2*(D:ℝ)*E := by
  rw [value,Nat.cast_mul]
  calc
    _ ≤ 5/4*(D:ℝ)*(5/4*(E:ℝ)) := mul_le_mul h₁.p_le h₂.p_le (by positivity) (by positivity)
    _ = (5/4)^2*((D:ℝ)*E) := by ring
    _ ≤ 2*((D:ℝ)*E) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

variable (h : Good k N) (hm : Middle N (denom k) v)
    (h₁ : SideOK k a D X v.1) (h₂ : SideOK k b E Y v.2)

include h hm h₁ h₂

theorem box_gap (hv : v ∈ pool N) : X*Y < N ∧
    (N:ℝ)^(19/100:ℝ) < ((N - X*Y : ℕ):ℝ) := by
  have hk := h.dpos
  have hu := corner_upper (v := v) h h₁ h₂
  have hvN : (value v:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show value v < N from (Finset.mem_filter.mp hv).2.2.2.2.2).le
  have hmid : (value v:ℝ)*(denom k:ℝ)+8*N < (N:ℝ)*denom k := by exact_mod_cast hm.2
  have hleft : (value v:ℝ)+8*N/(denom k:ℝ) < (N:ℝ) := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hk]
    linarith only [hmid]
  have htop : (X:ℝ)*Y + N/(denom k:ℝ) < (N:ℝ) := by
    rw [div_eq_mul_inv] at hleft ⊢
    linarith only [hu,hleft,mul_le_mul_of_nonneg_right hvN (inv_nonneg.mpr hk.le)]
  have hN : ((X*Y:ℕ):ℝ) + (N:ℝ)^(19/100:ℝ) < N := by
    rw [Nat.cast_mul]
    linarith only [h.gap_lower,htop]
  have hi : X*Y < N := by
    have lt : ((X*Y:ℕ):ℝ) < N := by linarith only [hN,Real.rpow_pos_of_pos h.npos (19/100)]
    exact_mod_cast lt
  refine ⟨hi,?_⟩
  rw [Nat.cast_sub hi.le]
  linarith only [hN]

theorem box_thick : height k ≤ 4*(D:ℝ)*E*R k^6 := by
  have hl := corner_lower (v := v) h₁ h₂
  have hm' : (N:ℝ) < (value v:ℝ)*denom k := by exact_mod_cast hm.1
  calc
    _ ≤ 2*(N:ℝ) := h.height_le
    _ ≤ 2*((value v:ℝ)*denom k) := by gcongr
    _ ≤ 2*((2*(D:ℝ)*E)*R k^6) := by gcongr; exact h.den_le
    _ = _ := by ring

end DuetMass.Bins
end
