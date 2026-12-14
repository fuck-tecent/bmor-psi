import Conjectures.Goldbach.Anon16Fermat5p7.Part061

namespace F57Half.Ideals
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩


noncomputable abbrev chartD : ℚ[X] := X ^ 7 - C (-(5^9 / 4))

theorem chartScale : chartD = model * C ((2:ℚ)⁻¹)^2 := by
  have h2 : C ((2:ℚ)⁻¹)*(2:ℚ[X])=1 := by
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul,inv_mul_cancel₀ (by norm_num : (2:ℚ) ≠ 0),map_one]
  unfold chartD model
  rw [show (5^9/4:ℚ)=5^9*((2:ℚ)⁻¹)^2 by norm_num, map_neg,map_mul,map_pow,map_pow,map_ofNat]
  linear_combination -(X^7)*(2*C ((2:ℚ)⁻¹)+1)*h2

theorem noPrincipalMonic11 {x y : ℚ} (h : y^2 = 4*x^7+5^9) :
    ¬ Submodule.IsPrincipal ((pointIdeal chartD x (y/2))^11 : Ideal (Curve chartD)) := by
  intro hp
  have hy : y ≠ 0 := by
    have h' : (y : ℚ_[5])^2 = 4*(x : ℚ_[5])^7 + 5^9 := by exact_mod_cast h
    have hh := (d7Ratio h').2.1
    exact fun he => hh (by rw [he]; norm_num)
  have he : chartD.eval x = (y/2)^2 := by
    simp only [chartD,eval_sub,eval_pow,eval_X,eval_C]
    linear_combination -(1/4)*h
  obtain ⟨A,B,c,hc,hn⟩ := powerNorm chartD he (div_ne_zero hy (by norm_num)) 11 hp
  have hd := degreeNorm11 (f:=chartD) (natDegree_X_pow_sub_C _) hc hn
  apply noRationalNorm11 h A (C ((2:ℚ)⁻¹)*B) c hc hd
  rw [chartScale] at hn
  rw [mul_pow,← mul_assoc]
  exact hn

end F57Half.Ideals
