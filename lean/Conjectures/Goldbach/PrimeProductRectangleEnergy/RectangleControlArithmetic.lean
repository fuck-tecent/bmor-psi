import Mathlib

namespace RectangleControlArithmetic


theorem extraction_coefficients
    {u L k t b s m : ℝ}
    (hu : 0 ≤ u) (hL : 1 ≤ L) (hk : 0 < k) (ht : 0 < t) (hm : 0 < m)
    (hkb : k ≤ b) (hts : t ≤ s)
    (hscore : u*b^2 ≤ 8*L*k^3*s)
    (hlink : k*s ≤ 2*L*m*t)
    (hsq : m*t^2 ≤ s*b^2) :
    u*L*s^2*b^2 ≤ 64*L^5*m^3*t^3 ∧
    u*s ≤ 64*L^4*m^2*t ∧
    u*b ≤ 32*L^3*m^2*t := by
  have hb : 0 < b := hk.trans_le hkb
  have hs : 0 < s := ht.trans_le hts
  have hL0 : 0 ≤ L := by linarith
  have hc : u*s^2*b^2 ≤ 64*L^4*m^3*t^3 := by
    calc
      _ = (u*b^2)*s^2 := by ring
      _ ≤ (8*L*k^3*s)*s^2 := mul_le_mul_of_nonneg_right hscore (sq_nonneg _)
      _ = 8*L*(k*s)^3 := by ring
      _ ≤ 8*L*(2*L*m*t)^3 := by gcongr
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · calc
      _ = L*(u*s^2*b^2) := by ring
      _ ≤ L*(64*L^4*m^3*t^3) := mul_le_mul_of_nonneg_left hc hL0
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ (show 0 < m*t^2 by positivity)
    calc
      _ ≤ (u*s)*(s*b^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = u*s^2*b^2 := by ring
      _ ≤ _ := hc
      _ = (64*L^4*m^2*t)*(m*t^2) := by ring
  · have hkb' : u*b ≤ 8*L*k^2*s := by
      apply le_of_mul_le_mul_right _ hk
      calc
        _ ≤ (u*b)*b := mul_le_mul_of_nonneg_left hkb (by positivity)
        _ = u*b^2 := by ring
        _ ≤ _ := hscore
        _ = (8*L*k^2*s)*k := by ring
    have hs' : (u*b)*s ≤ 32*L^3*m^2*t^2 := by
      calc
        _ ≤ (8*L*k^2*s)*s := mul_le_mul_of_nonneg_right hkb' hs.le
        _ = 8*L*(k*s)^2 := by ring
        _ ≤ 8*L*(2*L*m*t)^2 := by gcongr
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ hs
    calc
      _ ≤ _ := hs'
      _ = (32*L^3*m^2*t)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hts (by positivity)

theorem one_level
    {u L k t b s m y l n F : ℝ}
    (hu : 0 ≤ u) (hL : 1 ≤ L) (hk : 0 < k) (ht : 0 < t) (hm : 0 < m)
    (hy : 0 < y) (hl : 0 < l) (hn : 0 < n)
    (hkb : k ≤ b) (hts : t ≤ s)
    (hscore : u*b^2 ≤ 8*L*k^3*s)
    (hlink : k*s ≤ 2*L*m*t)
    (hsq : m*t^2 ≤ s*b^2)
    (hweight : F ≤ 8*L*n*l^3) (hfirst : n*l ≤ m*y) (hly : l ≤ y) (hlm : l ≤ m)
    (hinc : t*l*n ≤ 3*(s*n*b*y)^((2:ℝ)/3)+s*n+b*y) :
    u*F ≤ 500000*L^5*m^3*y^2 := by
  have hb : 0 < b := hk.trans_le hkb
  have hs : 0 < s := ht.trans_le hts
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hI,hII,hIII⟩ := extraction_coefficients hu hL hk ht hm hkb hts hscore hlink hsq
  have hf : u*F ≤ 8*(u*L)*n*l^3 := by
    calc
      _ ≤ u*(8*L*n*l^3) := mul_le_mul_of_nonneg_left hweight hu
      _ = _ := by ring
  by_cases ha : t*l*n ≤ 9*(s*n*b*y)^((2:ℝ)/3)
  · have ha3 := pow_le_pow_left₀ (by positivity : 0 ≤ t*l*n) ha 3
    have hpow : ((s*n*b*y)^((2:ℝ)/3))^3=(s*n*b*y)^2 := by
      rw [←Real.rpow_mul_natCast (by positivity)]
      norm_num [Real.rpow_ofNat]
    have hr : (9*(s*n*b*y)^((2:ℝ)/3))^3 = (9:ℝ)^3*(s*n*b*y)^2 := by
      rw [mul_pow,hpow]
    rw [hr] at ha3
    have hp : t^3*l^3*n ≤ 729*s^2*b^2*y^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
      calc
        _ = (t*l*n)^3 := by ring
        _ ≤ 9^3*(s*n*b*y)^2 := ha3
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (show 0 < t^3 by positivity)
    calc
      _ ≤ (8*(u*L)*n*l^3)*t^3 := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = (8*(u*L))*(t^3*l^3*n) := by ring
      _ ≤ (8*(u*L))*(729*s^2*b^2*y^2) := by gcongr
      _ = (8*729:ℝ)*(u*L*s^2*b^2)*y^2 := by ring
      _ ≤ (8*729:ℝ)*(64*L^5*m^3*t^3)*y^2 := by gcongr
      _ = (373248:ℝ)*L^5*m^3*y^2*t^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  · by_cases hd : t*l*n ≤ 3*s*n
    · have hs' : t*l ≤ 3*s := by
        apply le_of_mul_le_mul_right _ hn
        linarith only [hd]
      have h2 : n*l^2 ≤ m*y^2 := by
        calc
          _ = (n*l)*l := by ring
          _ ≤ (m*y)*y := by gcongr
          _ = _ := by ring
      apply le_of_mul_le_mul_right _ ht
      calc
        _ ≤ (8*(u*L)*n*l^3)*t := mul_le_mul_of_nonneg_right hf ht.le
        _ = (8*(u*L))*(t*l)*(n*l^2) := by ring
        _ ≤ (8*(u*L))*(3*s)*(m*y^2) := by gcongr
        _ = (24:ℝ)*L*(u*s)*m*y^2 := by ring
        _ ≤ (24:ℝ)*L*(64*L^4*m^2*t)*m*y^2 := by gcongr
        _ = (1536:ℝ)*L^5*m^3*y^2*t := by ring
        _ ≤ _ := by gcongr; norm_num
    · have hlast : t*l*n ≤ 3*b*y := by
        linarith only [hinc, lt_of_not_ge ha, lt_of_not_ge hd]
      have h2 : l^2 ≤ m*y := by
        calc
          _ = l*l := by ring
          _ ≤ m*y := by gcongr
      have hLin : L^4 ≤ L^5 := by
        calc
          _ = L^4*1 := by simp
          _ ≤ L^4*L := mul_le_mul_of_nonneg_left hL (by positivity)
          _ = _ := by ring
      apply le_of_mul_le_mul_right _ ht
      calc
        _ ≤ (8*(u*L)*n*l^3)*t := mul_le_mul_of_nonneg_right hf ht.le
        _ = (8*(u*L))*(t*l*n)*l^2 := by ring
        _ ≤ (8*(u*L))*(3*b*y)*(m*y) := by gcongr
        _ = (24:ℝ)*L*(u*b)*m*y^2 := by ring
        _ ≤ (24:ℝ)*L*(32*L^3*m^2*t)*m*y^2 := by gcongr
        _ = (768:ℝ)*L^4*m^3*y^2*t := by ring
        _ ≤ (768:ℝ)*L^5*m^3*y^2*t := by gcongr
        _ ≤ _ := by gcongr; norm_num

end RectangleControlArithmetic
