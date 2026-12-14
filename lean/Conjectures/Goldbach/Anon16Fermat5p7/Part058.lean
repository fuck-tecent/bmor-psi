import Conjectures.Goldbach.Anon16Fermat5p7.Part004
import Conjectures.Goldbach.Anon16Fermat5p7.Part057

namespace F57Half.Ideals
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem degreeNorm11 {f A B : ℚ[X]} {x c : ℚ}
    (hd : f.natDegree = 7) (hc : c ≠ 0)
    (he : A^2 - f*B^2 = C c * (X-C x)^11) : A.natDegree ≤ 5 := by
  have hh := congrArg natDegree he
  rw [natDegree_C_mul hc,natDegree_pow,natDegree_X_sub_C] at hh
  by_cases hB : B = 0
  · rw [hB, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, natDegree_pow] at hh
    omega
  have hf : f ≠ 0 := by
    intro h0
    rw [h0,natDegree_zero] at hd
    omega
  have hdA := natDegree_pow A 2
  have hdB := natDegree_mul hf (pow_ne_zero 2 hB)
  rw [hd,natDegree_pow] at hdB
  rcases lt_or_gt_of_ne (by omega : (A^2).natDegree ≠ (f*B^2).natDegree) with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h] at hh
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt h] at hh
    omega

noncomputable def model : ℚ[X] := 4 * X^7 + 5^9

theorem modelDegree : model.natDegree = 7 := by
  unfold model
  rw [show (4 : ℚ[X]) = C 4 by rw [map_ofNat], show (5 : ℚ[X]) = C 5 by rw [map_ofNat], ← map_pow]
  have h : (C (4 : ℚ) * X^7).natDegree = 7 := by
    rw [natDegree_C_mul (by norm_num : (4 : ℚ) ≠ 0),natDegree_X_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,h]; decide),h]

theorem noPrincipal11 {x y : ℚ} (h : y^2 = 4*x^7 + 5^9) :
    ¬ Submodule.IsPrincipal ((pointIdeal model x y)^11 : Ideal (Curve model)) := by
  intro hp
  have hy : y ≠ 0 := by
    have h' : (y : ℚ_[5])^2 = 4*(x : ℚ_[5])^7 + 5^9 := by exact_mod_cast h
    have hh := (d7Ratio h').2.1
    exact fun he => hh (by rw [he]; norm_num)
  have he : model.eval x = y^2 := by
    unfold model
    simpa using h.symm
  obtain ⟨A,B,c,hc,hn⟩ := powerNorm model he hy 11 hp
  exact noRationalNorm11 h A B c hc (degreeNorm11 modelDegree hc hn) hn

end F57Half.Ideals
