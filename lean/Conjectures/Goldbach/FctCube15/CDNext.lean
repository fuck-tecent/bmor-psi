import Conjectures.Goldbach.FctCube15.CDLift

namespace FctCube15.CD

open Polynomial

private theorem quad_coeff {P : ℚ[X]} (h : P.natDegree ≤ 2) :
    P = C (P.coeff 2) * X^2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext k
  rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
    split_ifs <;> first | omega | norm_num

private theorem det_odd {a b h k : ℚ} (ha : Div2 1 a)
    (hb : Div2 1 (b-1)) (hh : Div2 0 h) (hk : Div2 0 k) :
    Div2 1 (b*(b-a*h)+a^2*k-1) := by
  have ib : Div2 0 b := by simpa using hb.integral.add Div2.one
  rw [show b*(b-a*h)+a^2*k-1 = (b-1)*(b+1) - a*(b*h-a*k) by ring]
  exact (hb.left (ib.add Div2.one)).sub (ha.left ((ib.left hh).sub (ha.integral.left hk)))

theorem integral_inverse {H D : ℚ[X]} (hm : H.Monic) (hh : H.natDegree=2)
    (hi : PD 1 (H-X^2)) (hd : D.natDegree ≤ 2) (id : PD 1 (D-1)) :
    ∃ B W : ℚ[X], PD 0 B ∧ D*B-1 = H*W := by
  let h := H.coeff 1
  let k := H.coeff 0
  let f := D.coeff 2
  let a := D.coeff 1 - f*h
  let b := D.coeff 0 - f*k
  let δ := b*(b-a*h)+a^2*k
  let E : ℚ[X] := C (b-a*h) - C a * X
  have ih : Div2 0 h := by simpa [h, coeff_X_pow] using (hi 1).integral
  have ik : Div2 0 k := by simpa [k, coeff_X_pow] using (hi 0).integral
  have ef : Div2 1 f := by simpa [f, coeff_one] using id 2
  have ea : Div2 1 a :=
    (show Div2 1 (D.coeff 1) by simpa [coeff_one] using id 1).sub (ef.left ih)
  have eb : Div2 1 (b-1) := by
    rw [show b-1 = D.coeff 0-1-f*k by dsimp [b]; ring]
    exact (show Div2 1 (D.coeff 0-1) by simpa using id 0).sub (ef.left ik)
  have ib : Div2 0 b := by simpa using eb.integral.add Div2.one
  have iE : PD 0 E :=
    (PD.const (ib.sub (ea.integral.left ih))).sub ((PD.const ea.integral).left PD.var)
  have d : δ ≠ 0 ∧ Div2 0 δ⁻¹ := (det_odd ea eb ih ik).odd
  have eH : H = X^2 + C h * X + C k := by
    have h₂ := hm.coeff_natDegree
    rw [hh] at h₂
    simpa [h,k,h₂] using quad_coeff hh.le
  have eD : D = C f * H + (C a * X + C b) := by
    dsimp [a,b,f]
    rw [eH, map_sub,map_sub,map_mul,map_mul]
    linear_combination quad_coeff hd
  have eδ : D*E - C δ = H*(C f * E - C a^2) := by
    rw [eD,eH]
    unfold E δ
    simp only [map_add,map_sub,map_mul,map_pow]
    ring
  refine ⟨C δ⁻¹*E, C δ⁻¹*(C f * E - C a^2), (PD.const d.2).left iE, ?_⟩
  have e1 : C δ⁻¹*C δ = 1 := by rw [← map_mul,inv_mul_cancel₀ d.1,map_one]
  linear_combination C δ⁻¹ * eδ + e1

theorem next_good {U L G H D : ℚ[X]} (hs : Step U L G H D) :
    ∃ V : ℚ[X], Good H V ∧ H ∣ V^2 + A*V - X^5 := by
  obtain ⟨hm,hh,hi,_,_,_,ig,_,_,hd,id,he,hf⟩ := hs
  obtain ⟨B,W,ib,hb⟩ := integral_inverse hm hh hi hd id
  have hc : IsCoprime H D := ⟨-W,B,by linear_combination hb⟩
  have hg : PD 0 G := by simpa using ig.integral.add PD.var
  let V := (H-X^2)^2*G*B
  have iv : PD 1 V := by
    dsimp [V]
    rw [sq]
    exact ((hi.left hi.integral).left hg).left ib
  refine ⟨V,⟨hm,hh,hi,iv⟩,?_⟩
  let E := (H-2*X^2)*G + (H-X^2)^2*G*W
  have e : D*V-X^4*G = H*E := by
    dsimp [V,E]
    linear_combination (H-X^2)^2*G*hb
  apply hc.pow_right.dvd_of_dvd_mul_left (y := D^2)
  refine ⟨E*(D*V+X^4*G+A*D)+X^4*U*H,?_⟩
  linear_combination (D*V+X^4*G+A*D)*e - X^4*hf - X^4*D*he

end FctCube15.CD
