import Conjectures.Goldbach.PrimeProductRectangleEnergy.SharpStAggregation

namespace RectangleProjectionAlgebra
open RectangleSharp Finset

theorem root_scale {a b M : ℝ}
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ M^2) (h2 : b ≤ M^2) :
    root3 (a*b) ≤ M*root3 M := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg hM (root3_nonneg hM))
  rw [root3_cube (mul_nonneg ha hb),mul_pow,root3_cube hM]
  calc
    _ ≤ M^2*M^2 := mul_le_mul h1 h2 hb (sq_nonneg _)
    _ = _ := by ring

theorem pinned_ratio_scale {a b d₁ d₂ M L : ℝ}
    (hM : 0 ≤ M) (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h1 : d₁*a ≤ 500000*L^5*M^5) (h2 : d₂*b ≤ 500000*L^5*M^5) :
    root3 d₁*root3 d₂*root3 (a*b) ≤ 500000*L^4*M^3*root3 M := by
  have hL0 : 0≤L := by linarith
  have hR := root3_nonneg hM
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,mul_pow,root3_cube (mul_nonneg ha hb),root3_cube hd₁,root3_cube hd₂,
    mul_pow,root3_cube hM]
  calc
    _ = (d₁*a)*(d₂*b) := by ring
    _ ≤ (500000*L^5*M^5)*(500000*L^5*M^5) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (500000:ℝ)^2*L^10*M^10 := by ring
    _ ≤ (500000:ℝ)^3*L^12*M^10 := by
      have hLg : L^10≤L^12 := pow_le_pow_right₀ hL (by norm_num)
      gcongr <;> norm_num
    _ = _ := by ring

theorem per_pin {a b d₁ d₂ M L L₀ e : ℝ}
    (hM : 0 ≤ M) (hL : 1 ≤ L) (hL₀ : 0 ≤ L₀) (hLL : L₀ ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M^2) (hbM : b ≤ M^2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h1 : d₁*a ≤ 500000*L^5*M^5) (h2 : d₂*b ≤ 500000*L^5*M^5)
    (hE : e ≤ 4*L₀^2*(3*M^2*root3 d₁*root3 d₂+2*M^4)) :
    e*root3 (a*b) ≤ 6000008*L^6*M^5*root3 M := by
  have hL0 : 0 ≤ L := by linarith
  have hR := root3_nonneg hM
  have hS := root3_nonneg (mul_nonneg ha hb)
  have hD1 := root3_nonneg hd₁
  have hD2 := root3_nonneg hd₂
  have hLS : L^2 ≤ L^6 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ (4*L₀^2*(3*M^2*root3 d₁*root3 d₂+2*M^4))*root3 (a*b) :=
      mul_le_mul_of_nonneg_right hE hS
    _ = 4*L₀^2*(3*M^2*(root3 d₁*root3 d₂*root3 (a*b))+2*M^4*root3 (a*b)) := by ring
    _ ≤ 4*L^2*(3*M^2*(500000*L^4*M^3*root3 M)+2*M^4*(M*root3 M)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hLL 2) (by norm_num)
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (pinned_ratio_scale hM hL ha hb hd₁ hd₂ h1 h2) (by positivity))
          (mul_le_mul_of_nonneg_left (root_scale hM ha hb haM hbM) (by positivity))
      · positivity
      · positivity
    _ = (6000000*L^6+8*L^2)*M^5*root3 M := by ring
    _ ≤ (6000000*L^6+8*L^6)*M^5*root3 M := by gcongr
    _ = _ := by ring

theorem global_projective {I : Type*} (P : Finset I) (n : I→ℝ)
    {a b M L E : ℝ} (hM : 0 ≤ M) (hL : 1 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (haM : a ≤ M^2) (hbM : b ≤ M^2)
    (hP : (P.card:ℝ)≤M)
    (he : E≤9*M^5+∑ p∈P,n p)
    (hpin : ∀ p∈P,n p*root3 (a*b)≤6000008*L^6*M^5*root3 M) :
    E^3*(M^2*a*(M^2*b)) ≤ (6000017:ℝ)^3*L^18*M^23 := by
  have hL0 : 0 ≤ L := by linarith
  have hR := root3_nonneg hM
  have hS := root3_nonneg (mul_nonneg ha hb)
  have hL6 : 1≤L^6 := one_le_pow₀ hL
  have hsum : (∑ p∈P,n p)*root3 (a*b)≤6000008*L^6*M^6*root3 M := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _p∈P,6000008*L^6*M^5*root3 M := Finset.sum_le_sum hpin
      _ = (P.card:ℝ)*(6000008*L^6*M^5*root3 M) := by simp
      _ ≤ M*(6000008*L^6*M^5*root3 M) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by ring
  have htot : E*root3 (a*b)≤6000017*L^6*M^6*root3 M := by
    calc
      _ ≤ (9*M^5+∑ p∈P,n p)*root3 (a*b) := mul_le_mul_of_nonneg_right he hS
      _ = (9*M^5)*root3 (a*b)+(∑ p∈P,n p)*root3 (a*b) := by ring
      _ ≤ (9*M^5)*(M*root3 M)+6000008*L^6*M^6*root3 M :=
        (add_le_add (mul_le_mul_of_nonneg_left (root_scale hM ha hb haM hbM) (by positivity)) hsum)
      _ = (9+6000008*L^6)*M^6*root3 M := by ring
      _ ≤ (9*L^6+6000008*L^6)*M^6*root3 M := by gcongr; nlinarith only [hL6]
      _ = _ := by ring
  have hc := pow_le_pow_left₀ (mul_nonneg hE hS) htot 3
  rw [mul_pow,root3_cube (mul_nonneg ha hb),mul_pow,root3_cube hM] at hc
  calc
    _ = (E^3*(a*b))*M^4 := by ring
    _ ≤ (6000017*L^6*M^6)^3*M*M^4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end RectangleProjectionAlgebra
