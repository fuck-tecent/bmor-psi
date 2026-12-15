import Mathlib

/- For y² = 1 + l x⁵ use the coordinates
  (1,s,t,d),   u = X² - sX + t,   v = mX + n,   d = m² - ls(s² - t).
The first four forms give the duplication map with last coordinate D3/4.
The last form cuts out the Kummer surface. The four rows certify that the
eighth power of each input coordinate lies in the ideal of the four forms
modulo the surface equation. -/

noncomputable section
namespace Fermat75.Descent
namespace Kum
open MvPolynomial Height
variable {L : Type} [Field L] [CharZero L]

def D0 (l x s t d : L) : L :=
  d^3*x - d^2*l*s*t + 2*d*l^2*t^3 - 8*d*l*s*x^2 + l^2*s^4 - 4*l^2*s^2*t*x + 4*l^2*t^2*x^2

def D1 (l x s t d : L) : L :=
  d^3*s + d^2*l*t^2 + 2*d*l*s^2*x - 4*d*l*t*x^2 + 2*l^2*s^3*t + 8*l^2*s*t^2*x + 4*l*x^4

def D2 (l x s t d : L) : L :=
  d^3*t - 3*d^2*x^2 - 2*d*l*s^3 - 6*d*l*s*t*x + 3*l^2*s^2*t^2 - 4*l^2*t^3*x - 8*l*s*x^3

def D3 (l x s t d : L) : L :=
  d^4 + 8*d^2*l*s*x - 16*d*l^2*s^2*t - 8*d*l^2*t^2*x - 8*l^3*s*t^3 + 16*l^2*s^2*x^2 + 32*l^2*t*x^3

def D4 (l x s t d : L) : L :=
  -d^2*s^2 + 4*d^2*t*x + 2*d*l*s*t^2 + 4*d*x^3 - l^2*t^4 + 4*l*s^3*x - 4*l*s*t*x^2

def dup (l : L) (v : Fin 4 → L) : Fin 4 → L :=
  ![D0 l (v 0) (v 1) (v 2) (v 3),
    D1 l (v 0) (v 1) (v 2) (v 3),
    D2 l (v 0) (v 1) (v 2) (v 3),
    D3 l (v 0) (v 1) (v 2) (v 3) / 4]

def surface (l : L) (v : Fin 4 → L) : Prop := D4 l (v 0) (v 1) (v 2) (v 3) = 0

def term (a : L) (i j k n : ℕ) : MvPolynomial (Fin 4) L :=
  C a * X 0 ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ n

omit [CharZero L] in
theorem hterm (a : L) (i j k n : ℕ) (h : i+j+k+n = 4) :
    (term a i j k n).IsHomogeneous 4 := by
  conv => rhs; rw [← h]
  exact ((((isHomogeneous_X_pow _ _).C_mul _).mul
    (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)).mul
      (isHomogeneous_X_pow _ _)

def Q00 (l : L) : MvPolynomial (Fin 4) L :=
  term (2304*l) 3 1 0 0 +
  term (776) 2 0 0 2 +
  term (720*l) 1 1 1 1 +
  term (1632*l^2) 1 0 3 0 +
  term (-504*l^2) 0 2 2 0 +
  term (-504) 0 0 1 3

omit [CharZero L] in
theorem hQ00 (l : L) : (Q00 l).IsHomogeneous 4 :=
  ((((((hterm _ 3 1 0 0 rfl).add
    (hterm _ 2 0 0 2 rfl)).add
    (hterm _ 1 1 1 1 rfl)).add
    (hterm _ 1 0 3 0 rfl)).add
    (hterm _ 0 2 2 0 rfl)).add
    (hterm _ 0 0 1 3 rfl))

def Q01 (l : L) : MvPolynomial (Fin 4) L :=
  term (5000*l) 4 0 0 0 +
  term (1672*l) 2 0 1 1 +
  term (-708*l) 1 2 0 1 +
  term (-1104*l^2) 1 1 2 0 +
  term (252*l^2) 0 3 1 0 +
  term (-42) 0 1 0 3 +
  term (294*l) 0 0 2 2

omit [CharZero L] in
theorem hQ01 (l : L) : (Q01 l).IsHomogeneous 4 :=
  (((((((hterm _ 4 0 0 0 rfl).add
    (hterm _ 2 0 1 1 rfl)).add
    (hterm _ 1 2 0 1 rfl)).add
    (hterm _ 1 1 2 0 rfl)).add
    (hterm _ 0 3 1 0 rfl)).add
    (hterm _ 0 1 0 3 rfl)).add
    (hterm _ 0 0 2 2 rfl))

def Q02 (l : L) : MvPolynomial (Fin 4) L :=
  term (-1184*l) 2 1 0 1 +
  term (1888*l^2) 2 0 2 0 +
  term (-384*l^2) 1 2 1 0 +
  term (384) 1 0 0 3 +
  term (-672*l) 0 1 1 2 +
  term (672*l^2) 0 0 3 1

omit [CharZero L] in
theorem hQ02 (l : L) : (Q02 l).IsHomogeneous 4 :=
  ((((((hterm _ 2 1 0 1 rfl).add
    (hterm _ 2 0 2 0 rfl)).add
    (hterm _ 1 2 1 0 rfl)).add
    (hterm _ 1 0 0 3 rfl)).add
    (hterm _ 0 1 1 2 rfl)).add
    (hterm _ 0 0 3 1 rfl))

def Q03 (l : L) : MvPolynomial (Fin 4) L :=
  term (1168) 3 0 0 1 +
  term (-3216*l) 2 1 1 0 +
  term (144*l) 1 3 0 0 +
  term (144) 1 0 1 2 +
  term (252) 0 2 0 2 +
  term (-504*l) 0 1 2 1 +
  term (252*l^2) 0 0 4 0

omit [CharZero L] in
theorem hQ03 (l : L) : (Q03 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 0 1 rfl).add
    (hterm _ 2 1 1 0 rfl)).add
    (hterm _ 1 3 0 0 rfl)).add
    (hterm _ 1 0 1 2 rfl)).add
    (hterm _ 0 2 0 2 rfl)).add
    (hterm _ 0 1 2 1 rfl)).add
    (hterm _ 0 0 4 0 rfl))

def row0 (l : L) : Fin 4 → MvPolynomial (Fin 4) L :=
  fun j => C ((20000*l^2 : L)⁻¹) * ![Q00 l,Q01 l,Q02 l,Q03 l] j

omit [CharZero L] in
theorem hrow0 (l : L) (j : Fin 4) : (row0 l j).IsHomogeneous 4 := by
  apply IsHomogeneous.C_mul
  fin_cases j
  · exact hQ00 l
  · exact hQ01 l
  · exact hQ02 l
  · exact hQ03 l

set_option maxHeartbeats 4000000 in
theorem cert0 (l : L) (hl : l ≠ 0) (v : Fin 4 → L) (h : surface l v) :
    ∑ j, (row0 l j).eval v * dup l v j = v 0 ^ 8 := by
  let x := v 0
  let s := v 1
  let t := v 2
  let d := v 3
  simp only [row0,eval_mul,eval_C,mul_assoc,← Finset.mul_sum]
  apply mul_left_cancel₀ (show (20000*l^2 : L) ≠ 0 by simp [hl])
  rw [mul_inv_cancel_left₀ (by simp [hl])]
  simp [Fin.sum_univ_succ,dup,Q00,Q01,Q02,Q03,term]
  unfold surface D4 at h
  unfold D0 D1 D2 D3
  linear_combination -(21*d^4 - 936*d^2*l*s*x + 72*d*l^2*t^2*x - 504*l^3*s*t^3 - 720*l^2*s^2*x^2 + 992*l^2*t*x^3) * h

def Q10 (l : L) : MvPolynomial (Fin 4) L :=
  term (552*l) 2 1 0 1 +
  term (588*l^2) 2 0 2 0 +
  term (836*l^2) 1 2 1 0 +
  term (63) 1 0 0 3 +
  term (625*l^2) 0 4 0 0 +
  term (177*l) 0 1 1 2 +
  term (-42*l^2) 0 0 3 1

omit [CharZero L] in
theorem hQ10 (l : L) : (Q10 l).IsHomogeneous 4 :=
  (((((((hterm _ 2 1 0 1 rfl).add
    (hterm _ 2 0 2 0 rfl)).add
    (hterm _ 1 2 1 0 rfl)).add
    (hterm _ 1 0 0 3 rfl)).add
    (hterm _ 0 4 0 0 rfl)).add
    (hterm _ 0 1 1 2 rfl)).add
    (hterm _ 0 0 3 1 rfl))

def Q11 (l : L) : MvPolynomial (Fin 4) L :=
  term (1088*l) 3 0 0 1 +
  term (-512*l^2) 2 1 1 0 +
  term (832*l^2) 1 3 0 0 +
  term (584*l) 1 0 1 2 +
  term (-56*l) 0 2 0 2 +
  term (-176*l^2) 0 1 2 1 +
  term (-188*l^3) 0 0 4 0

omit [CharZero L] in
theorem hQ11 (l : L) : (Q11 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 0 1 rfl).add
    (hterm _ 2 1 1 0 rfl)).add
    (hterm _ 1 3 0 0 rfl)).add
    (hterm _ 1 0 1 2 rfl)).add
    (hterm _ 0 2 0 2 rfl)).add
    (hterm _ 0 1 2 1 rfl)).add
    (hterm _ 0 0 4 0 rfl))

def Q12 (l : L) : MvPolynomial (Fin 4) L :=
  term (-192*l^2) 3 0 1 0 +
  term (-368*l^2) 2 2 0 0 +
  term (192*l) 1 1 0 2 +
  term (384*l^2) 1 0 2 1 +
  term (-280*l^2) 0 2 1 1 +
  term (96*l^3) 0 1 3 0 +
  term (36) 0 0 0 4

omit [CharZero L] in
theorem hQ12 (l : L) : (Q12 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 1 0 rfl).add
    (hterm _ 2 2 0 0 rfl)).add
    (hterm _ 1 1 0 2 rfl)).add
    (hterm _ 1 0 2 1 rfl)).add
    (hterm _ 0 2 1 1 rfl)).add
    (hterm _ 0 1 3 0 rfl)).add
    (hterm _ 0 0 0 4 rfl))

def Q13 (l : L) : MvPolynomial (Fin 4) L :=
  term (-480*l) 3 1 0 0 +
  term (180) 2 0 0 2 +
  term (504*l) 1 1 1 1 +
  term (-432*l^2) 1 0 3 0 +
  term (-44*l^2) 0 2 2 0 +
  term (-144) 0 0 1 3

omit [CharZero L] in
theorem hQ13 (l : L) : (Q13 l).IsHomogeneous 4 :=
  ((((((hterm _ 3 1 0 0 rfl).add
    (hterm _ 2 0 0 2 rfl)).add
    (hterm _ 1 1 1 1 rfl)).add
    (hterm _ 1 0 3 0 rfl)).add
    (hterm _ 0 2 2 0 rfl)).add
    (hterm _ 0 0 1 3 rfl))

def row1 (l : L) : Fin 4 → MvPolynomial (Fin 4) L :=
  fun j => C ((625*l^4 : L)⁻¹) * ![Q10 l,Q11 l,Q12 l,Q13 l] j

omit [CharZero L] in
theorem hrow1 (l : L) (j : Fin 4) : (row1 l j).IsHomogeneous 4 := by
  apply IsHomogeneous.C_mul
  fin_cases j
  · exact hQ10 l
  · exact hQ11 l
  · exact hQ12 l
  · exact hQ13 l

set_option maxHeartbeats 4000000 in
theorem cert1 (l : L) (hl : l ≠ 0) (v : Fin 4 → L) (h : surface l v) :
    ∑ j, (row1 l j).eval v * dup l v j = v 1 ^ 8 := by
  let x := v 0
  let s := v 1
  let t := v 2
  let d := v 3
  simp only [row1,eval_mul,eval_C,mul_assoc,← Finset.mul_sum]
  apply mul_left_cancel₀ (show (625*l^4 : L) ≠ 0 by simp [hl])
  rw [mul_inv_cancel_left₀ (by simp [hl])]
  simp [Fin.sum_univ_succ,dup,Q10,Q11,Q12,Q13,term]
  unfold surface D4 at h
  unfold D0 D1 D2 D3
  linear_combination -(-128*d^3*l*s - 272*d^2*l^2*t^2 + 512*d*l^2*s^2*x + 1088*d*l^2*t*x^2 - 1024*l^3*s*t^2*x - 1088*l^2*x^4) * h

def Q20 (l : L) : MvPolynomial (Fin 4) L :=
  term (-480*l^2) 3 0 1 0 +
  term (336*l^2) 2 2 0 0 +
  term (168*l) 1 1 0 2 +
  term (888*l^2) 1 0 2 1 +
  term (240*l^2) 0 2 1 1 +
  term (376*l^3) 0 1 3 0 +
  term (21) 0 0 0 4

omit [CharZero L] in
theorem hQ20 (l : L) : (Q20 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 1 0 rfl).add
    (hterm _ 2 2 0 0 rfl)).add
    (hterm _ 1 1 0 2 rfl)).add
    (hterm _ 1 0 2 1 rfl)).add
    (hterm _ 0 2 1 1 rfl)).add
    (hterm _ 0 1 3 0 rfl)).add
    (hterm _ 0 0 0 4 rfl))

def Q21 (l : L) : MvPolynomial (Fin 4) L :=
  term (1536*l^2) 3 1 0 0 +
  term (324*l) 2 0 0 2 +
  term (792*l^2) 1 1 1 1 +
  term (192*l^3) 1 0 3 0 +
  term (-120*l^2) 0 3 0 1 +
  term (-188*l^3) 0 2 2 0 +
  term (12*l) 0 0 1 3

omit [CharZero L] in
theorem hQ21 (l : L) : (Q21 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 1 0 0 rfl).add
    (hterm _ 2 0 0 2 rfl)).add
    (hterm _ 1 1 1 1 rfl)).add
    (hterm _ 1 0 3 0 rfl)).add
    (hterm _ 0 3 0 1 rfl)).add
    (hterm _ 0 2 2 0 rfl)).add
    (hterm _ 0 0 1 3 rfl))

def Q22 (l : L) : MvPolynomial (Fin 4) L :=
  term (768*l^2) 4 0 0 0 +
  term (-576*l^2) 2 0 1 1 +
  term (-288*l^2) 1 2 0 1 +
  term (944*l^3) 1 1 2 0 +
  term (24*l) 0 1 0 3 +
  term (-44*l^2) 0 0 2 2

omit [CharZero L] in
theorem hQ22 (l : L) : (Q22 l).IsHomogeneous 4 :=
  ((((((hterm _ 4 0 0 0 rfl).add
    (hterm _ 2 0 1 1 rfl)).add
    (hterm _ 1 2 0 1 rfl)).add
    (hterm _ 1 1 2 0 rfl)).add
    (hterm _ 0 1 0 3 rfl)).add
    (hterm _ 0 0 2 2 rfl))

def Q23 (l : L) : MvPolynomial (Fin 4) L :=
  term (-336*l) 2 1 0 1 +
  term (528*l^2) 2 0 2 0 +
  term (-1104*l^2) 1 2 1 0 +
  term (-84) 1 0 0 3 +
  term (-60*l) 0 1 1 2 +
  term (-40*l^2) 0 0 3 1

omit [CharZero L] in
theorem hQ23 (l : L) : (Q23 l).IsHomogeneous 4 :=
  ((((((hterm _ 2 1 0 1 rfl).add
    (hterm _ 2 0 2 0 rfl)).add
    (hterm _ 1 2 1 0 rfl)).add
    (hterm _ 1 0 0 3 rfl)).add
    (hterm _ 0 1 1 2 rfl)).add
    (hterm _ 0 0 3 1 rfl))

def row2 (l : L) : Fin 4 → MvPolynomial (Fin 4) L :=
  fun j => C ((625*l^6 : L)⁻¹) * ![Q20 l,Q21 l,Q22 l,Q23 l] j

omit [CharZero L] in
theorem hrow2 (l : L) (j : Fin 4) : (row2 l j).IsHomogeneous 4 := by
  apply IsHomogeneous.C_mul
  fin_cases j
  · exact hQ20 l
  · exact hQ21 l
  · exact hQ22 l
  · exact hQ23 l

set_option maxHeartbeats 4000000 in
theorem cert2 (l : L) (hl : l ≠ 0) (v : Fin 4 → L) (h : surface l v) :
    ∑ j, (row2 l j).eval v * dup l v j = v 2 ^ 8 := by
  let x := v 0
  let s := v 1
  let t := v 2
  let d := v 3
  simp only [row2,eval_mul,eval_C,mul_assoc,← Finset.mul_sum]
  apply mul_left_cancel₀ (show (625*l^6 : L) ≠ 0 by simp [hl])
  rw [mul_inv_cancel_left₀ (by simp [hl])]
  simp [Fin.sum_univ_succ,dup,Q20,Q21,Q22,Q23,term]
  unfold surface D4 at h
  unfold D0 D1 D2 D3
  linear_combination -(-147*d^2*l^2*s^2 - 276*d^2*l^2*t*x - 418*d*l^3*s*t^2 + 252*d*l^2*x^3 - 625*l^4*t^4 - 84*l^3*s^3*x + 708*l^3*s*t*x^2) * h

def Q30 (l : L) : MvPolynomial (Fin 4) L :=
  term (5376*l^2) 4 0 0 0 +
  term (-23040*l^2) 2 0 1 1 +
  term (4608*l^2) 1 2 0 1 +
  term (16128*l^3) 1 1 2 0 +
  term (1024*l) 0 1 0 3 +
  term (3456*l^2) 0 0 2 2

omit [CharZero L] in
theorem hQ30 (l : L) : (Q30 l).IsHomogeneous 4 :=
  ((((((hterm _ 4 0 0 0 rfl).add
    (hterm _ 2 0 1 1 rfl)).add
    (hterm _ 1 2 0 1 rfl)).add
    (hterm _ 1 1 2 0 rfl)).add
    (hterm _ 0 1 0 3 rfl)).add
    (hterm _ 0 0 2 2 rfl))

def Q31 (l : L) : MvPolynomial (Fin 4) L :=
  term (18432*l^2) 2 1 0 1 +
  term (-4352*l) 1 0 0 3 +
  term (8448*l^2) 0 1 1 2 +
  term (-4608*l^3) 0 0 3 1

omit [CharZero L] in
theorem hQ31 (l : L) : (Q31 l).IsHomogeneous 4 :=
  ((((hterm _ 2 1 0 1 rfl).add
    (hterm _ 1 0 0 3 rfl)).add
    (hterm _ 0 1 1 2 rfl)).add
    (hterm _ 0 0 3 1 rfl))

def Q32 (l : L) : MvPolynomial (Fin 4) L :=
  term (768*l^2) 3 0 0 1 +
  term (8448*l^3) 2 1 1 0 +
  term (2304*l^3) 1 3 0 0 +
  term (8320*l^2) 1 0 1 2 +
  term (512*l^2) 0 2 0 2 +
  term (4992*l^3) 0 1 2 1 +
  term (-3264*l^4) 0 0 4 0

omit [CharZero L] in
theorem hQ32 (l : L) : (Q32 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 0 1 rfl).add
    (hterm _ 2 1 1 0 rfl)).add
    (hterm _ 1 3 0 0 rfl)).add
    (hterm _ 1 0 1 2 rfl)).add
    (hterm _ 0 2 0 2 rfl)).add
    (hterm _ 0 1 2 1 rfl)).add
    (hterm _ 0 0 4 0 rfl))

def Q33 (l : L) : MvPolynomial (Fin 4) L :=
  term (-2688*l^2) 3 0 1 0 +
  term (9408*l^2) 2 2 0 0 +
  term (-6688*l) 1 1 0 2 +
  term (5664*l^2) 1 0 2 1 +
  term (4416*l^2) 0 2 1 1 +
  term (-2016*l^3) 0 1 3 0 +
  term (2500) 0 0 0 4

omit [CharZero L] in
theorem hQ33 (l : L) : (Q33 l).IsHomogeneous 4 :=
  (((((((hterm _ 3 0 1 0 rfl).add
    (hterm _ 2 2 0 0 rfl)).add
    (hterm _ 1 1 0 2 rfl)).add
    (hterm _ 1 0 2 1 rfl)).add
    (hterm _ 0 2 1 1 rfl)).add
    (hterm _ 0 1 3 0 rfl)).add
    (hterm _ 0 0 0 4 rfl))

def row3 (l : L) : Fin 4 → MvPolynomial (Fin 4) L :=
  fun j => C ((625 : L)⁻¹) * ![Q30 l,Q31 l,Q32 l,Q33 l] j

omit [CharZero L] in
theorem hrow3 (l : L) (j : Fin 4) : (row3 l j).IsHomogeneous 4 := by
  apply IsHomogeneous.C_mul
  fin_cases j
  · exact hQ30 l
  · exact hQ31 l
  · exact hQ32 l
  · exact hQ33 l

set_option maxHeartbeats 4000000 in
theorem cert3 (l : L) (_hl : l ≠ 0) (v : Fin 4 → L) (h : surface l v) :
    ∑ j, (row3 l j).eval v * dup l v j = v 3 ^ 8 := by
  let x := v 0
  let s := v 1
  let t := v 2
  let d := v 3
  simp only [row3,eval_mul,eval_C,mul_assoc,← Finset.mul_sum]
  apply mul_left_cancel₀ (show (625 : L) ≠ 0 by norm_num)
  rw [mul_inv_cancel_left₀ (by norm_num)]
  simp [Fin.sum_univ_succ,dup,Q30,Q31,Q32,Q33,term]
  unfold surface D4 at h
  unfold D0 D1 D2 D3
  linear_combination -(-960*d^3*l^2*t + 3584*d^2*l^2*x^2 + 13824*d*l^3*s*t*x - 5760*l^4*s^2*t^2 + 13056*l^4*t^3*x - 6144*l^3*s*x^3) * h

def coeffs (l : L) (k : Fin 4 × Fin 4) : MvPolynomial (Fin 4) L :=
  ![row0 l,row1 l,row2 l,row3 l] k.1 k.2

omit [CharZero L] in
theorem hcoeffs (l : L) (k : Fin 4 × Fin 4) : (coeffs l k).IsHomogeneous 4 := by
  obtain ⟨i,j⟩ := k
  fin_cases i
  · exact hrow0 l j
  · exact hrow1 l j
  · exact hrow2 l j
  · exact hrow3 l j

theorem growth [AdmissibleAbsValues L] (l : L) (hl : l ≠ 0) :
    ∃ C : ℝ, ∀ v : Fin 4 → L, surface l v → 4 * logHeight v - C ≤ logHeight (dup l v) := by
  obtain ⟨c,hc⟩ := logHeight_eval_ge' (N := 4) (hcoeffs l)
  refine ⟨-c,fun v h => ?_⟩
  have he := hc (fun i => MvPolynomial.C (dup l v i)) (x := v) (by
    intro k
    simp only [eval_C]
    fin_cases k
    · exact cert0 l hl v h
    · exact cert1 l hl v h
    · exact cert2 l hl v h
    · exact cert3 l hl v h)
  simpa [sub_neg_eq_add,add_comm] using he

end Kum
end Fermat75.Descent
end

noncomputable section
namespace Fermat75.Descent.Kum
variable {L : Type} [Field L] [CharZero L]

def den (l s t d : L) : L :=
  -d*s^2 + 4*d*t + l*s*t^2 + 2

def ca (l s t d m n : L) : L :=
  d*m + 3*l*m*s*t + 3*l*n*s^2 - 2*l*n*t

def cb (l s t d m n : L) : L :=
  -2*d*m*s - d*n - 3*l*m*s^2*t - 2*l*m*t^2 - 3*l*n*s^3 - l*n*s*t

def cc (l s t d m n : L) : L :=
  5*d*m*t + d*n*s + 6*l*m*s*t^2 + 6*l*n*s^2*t - 2*l*n*t^2 + 2*m

def ce (l s t d m n : L) : L :=
  -d*m*s*t - d*n*s^2 + 3*d*n*t - 2*l*m*t^3 - 2*l*n*s*t^2 + 2*n

structure OnQuad (l s t d m n : L) : Prop where
  hM : m^2 = d+l*s*(s^2-t)
  hP : 2*m*n = l*(t^2-2*s^2*t)-s*d
  hN : n^2 = 1+l*s*t^2+t*d

variable {l s t d m n : L}

omit [CharZero L] in
theorem OnQuad.surface (h : OnQuad l s t d m n) : D4 l 1 s t d = 0 := by
  unfold D4
  linear_combination (2*m*n+(l*(t^2-2*s^2*t)-s*d))*h.hP -
    4*n^2*h.hM - 4*(d+l*s*(s^2-t))*h.hN

set_option maxHeartbeats 2000000 in
theorem OnQuad.co0 (h : OnQuad l s t d m n) :
    (ce l s t d m n)^2-(den l s t d)^2 = t^2*(D2 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold ce den D2
  linear_combination (d^2*s^2*t^2 + 4*d*l*s*t^4 + 4*l^2*t^6) * h.hM +
    (2*d^2*s^3*t - 6*d^2*s*t^2 + 8*d*l*s^2*t^3 - 12*d*l*t^4 - 4*d*s*t + 8*l^2*s*t^5 - 8*l*t^3) * h.hP / 2 +
    (d^2*s^4 - 6*d^2*s^2*t + 9*d^2*t^2 + 4*d*l*s^3*t^2 - 12*d*l*s*t^3 - 4*d*s^2 + 12*d*t + 4*l^2*s^2*t^4 - 8*l*s*t^2 + 4) * h.hN -
    (-8*d*t^2) * he / 4

set_option maxHeartbeats 2000000 in
theorem OnQuad.co1 (h : OnQuad l s t d m n) :
    2*(cc l s t d m n)*(ce l s t d m n) = -t^2*(D1 l 1 s t d)-2*s*t*(D2 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold cc ce D1 D2
  linear_combination (-10*d^2*s*t^2 - 12*d*l*s^2*t^3 - 20*d*l*t^4 - 4*d*s*t - 24*l^2*s*t^5 - 8*l*t^3) * h.hM +
    (-12*d^2*s^2*t + 30*d^2*t^2 - 24*d*l*s^3*t^2 + 16*d*l*s*t^3 - 4*d*s^2 + 32*d*t - 48*l^2*s^2*t^4 + 8*l^2*t^5 + 16*l*s*t^2 + 8) * h.hP / 2 +
    (-2*d^2*s^3 + 6*d^2*s*t - 12*d*l*s^4*t + 36*d*l*s^2*t^2 - 12*d*l*t^3 + 4*d*s - 24*l^2*s^3*t^3 + 8*l^2*s*t^4 + 24*l*s^2*t - 8*l*t^2) * h.hN -
    (16*d*s*t + 16*l*t^3) * he / 4

set_option maxHeartbeats 2000000 in
theorem OnQuad.co2 (h : OnQuad l s t d m n) :
    2*(cb l s t d m n)*(ce l s t d m n)+(cc l s t d m n)^2 = t^2*(D0 l 1 s t d)+2*s*t*(D1 l 1 s t d)+(s^2+2*t)*(D2 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold cb cc ce D0 D1 D2
  linear_combination (4*d^2*s^2*t + 25*d^2*t^2 + 6*d*l*s^3*t^2 + 72*d*l*s*t^3 + 20*d*t + 48*l^2*s^2*t^4 + 8*l^2*t^5 + 24*l*s*t^2 + 4) * h.hM +
    (4*d^2*s^3 + 12*d*l*s^4*t + 68*d*l*s^2*t^2 - 28*d*l*t^3 - 4*d*s + 96*l^2*s^3*t^3 - 12*l^2*s*t^4 + 12*l*s^2*t - 16*l*t^2) * h.hP / 2 +
    (3*d^2*s^2 - 6*d^2*t + 6*d*l*s^5 - 4*d*l*s^3*t - 6*d*l*s*t^2 - 4*d + 48*l^2*s^4*t^2 - 20*l^2*s^2*t^3 + 4*l^2*t^4 - 12*l*s^3 - 4*l*s*t) * h.hN -
    (-8*d*s^2 - 16*d*t - 40*l*s*t^2) * he / 4

set_option maxHeartbeats 2000000 in
theorem OnQuad.co3 (h : OnQuad l s t d m n) :
    2*(ca l s t d m n)*(ce l s t d m n)+2*(cb l s t d m n)*(cc l s t d m n) = -2*s*t*(D0 l 1 s t d)-(s^2+2*t)*(D1 l 1 s t d)-2*s*(D2 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold ca cb cc ce D0 D1 D2
  linear_combination (-22*d^2*s*t - 60*d*l*s^2*t^2 - 24*d*l*t^3 - 8*d*s - 36*l^2*s^3*t^3 - 36*l^2*s*t^4 - 12*l*s^2*t - 8*l*t^2) * h.hM +
    (-6*d^2*s^2 - 4*d^2*t - 72*d*l*s^3*t - 72*l^2*s^4*t^2 - 48*l^2*s^2*t^3 + 16*l^2*t^4 - 12*l*s^3 + 8*l*s*t) * h.hP / 2 +
    (-2*d^2*s - 12*d*l*s^4 + 8*d*l*s^2*t - 8*d*l*t^2 - 36*l^2*s^5*t - 12*l^2*s^3*t^2 + 12*l^2*s*t^3 + 12*l*s^2 - 8*l*t) * h.hN -
    (16*d*s + 32*l*s^2*t + 32*l*t^2) * he / 4

set_option maxHeartbeats 2000000 in
theorem OnQuad.co4 (h : OnQuad l s t d m n) :
    2*(ca l s t d m n)*(cc l s t d m n)+(cb l s t d m n)^2 = (s^2+2*t)*(D0 l 1 s t d)+2*s*(D1 l 1 s t d)+(D2 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold ca cb cc D0 D1 D2
  linear_combination (4*d^2*s^2 + 10*d^2*t + 12*d*l*s^3*t + 50*d*l*s*t^2 + 4*d + 9*l^2*s^4*t^2 + 48*l^2*s^2*t^3 + 4*l^2*t^4 + 12*l*s*t) * h.hM +
    (6*d^2*s + 12*d*l*s^4 + 58*d*l*s^2*t - 20*d*l*t^2 + 18*l^2*s^5*t + 90*l^2*s^3*t^2 - 32*l^2*s*t^3 + 12*l*s^2 - 8*l*t) * h.hP / 2 +
    (d^2 + 12*d*l*s^3 - 2*d*l*s*t + 9*l^2*s^6 + 42*l^2*s^4*t - 35*l^2*s^2*t^2 + 8*l^2*t^3) * h.hN -
    (-8*d - 8*l*s^3 - 48*l*s*t) * he / 4

set_option maxHeartbeats 2000000 in
theorem OnQuad.co5 (h : OnQuad l s t d m n) :
    2*(ca l s t d m n)*(cb l s t d m n)-l*(den l s t d)^2 = -2*s*(D0 l 1 s t d)-(D1 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold ca cb den D0 D1
  linear_combination (-4*d^2*s - 18*d*l*s^2*t - 4*d*l*t^2 - 18*l^2*s^3*t^2 - 12*l^2*s*t^3) * h.hM +
    (-2*d^2 - 18*d*l*s^3 - 36*l^2*s^4*t - 6*l^2*s^2*t^2 + 8*l^2*t^3) * h.hP / 2 +
    (-6*d*l*s^2 + 4*d*l*t - 18*l^2*s^5 + 6*l^2*s^3*t + 4*l^2*s*t^2) * h.hN -
    (16*l*s^2 + 16*l*t) * he / 4

set_option maxHeartbeats 2000000 in
theorem OnQuad.co6 (h : OnQuad l s t d m n) :
    (ca l s t d m n)^2 = (D0 l 1 s t d) := by
  have he := h.surface
  unfold D4 at he
  unfold ca D0
  linear_combination (d^2 + 6*d*l*s*t + 9*l^2*s^2*t^2) * h.hM +
    (6*d*l*s^2 - 4*d*l*t + 18*l^2*s^3*t - 12*l^2*s*t^2) * h.hP / 2 +
    (9*l^2*s^4 - 12*l^2*s^2*t + 4*l^2*t^2) * h.hN -
    (-8*l*s) * he / 4

set_option maxHeartbeats 12000000 in
theorem OnQuad.co7 (h : OnQuad l s t d m n) :
    ((D1 l 1 s t d)^2-(D0 l 1 s t d)*(D2 l 1 s t d))*(s^2+2*t)+(cb l s t d m n)^2*(D2 l 1 s t d)+2*(cb l s t d m n)*(cc l s t d m n)*(D1 l 1 s t d)+(cc l s t d m n)^2*(D0 l 1 s t d) = (den l s t d)^2*((D3 l 1 s t d)/4) := by
  have he := h.surface
  unfold D4 at he
  unfold cb cc den D0 D1 D2 D3
  linear_combination (-16*d^5*s^2*t + 25*d^5*t^2 - 42*d^4*l*s^3*t^2 + 3*d^4*l*s*t^3 - 20*d^4*s^2 + 20*d^4*t - 27*d^3*l^2*s^4*t^3 - 90*d^3*l^2*s^2*t^4 + 34*d^3*l^2*t^5 - 8*d^3*l*s^5 - 112*d^3*l*s^3*t - 156*d^3*l*s*t^2 + 4*d^3 - 72*d^2*l^3*s^3*t^5 + 96*d^2*l^3*s*t^6 - 24*d^2*l^2*s^6*t - 226*d^2*l^2*s^4*t^2 - 700*d^2*l^2*s^2*t^3 + 200*d^2*l^2*t^4 - 48*d^2*l*s^3 - 212*d^2*l*s*t + 72*d*l^4*s^2*t^7 - 18*d*l^3*s^7*t^2 - 162*d*l^3*s^5*t^3 - 1008*d*l^3*s^3*t^4 + 168*d*l^3*s*t^5 - 116*d*l^2*s^4*t - 584*d*l^2*s^2*t^2 + 40*d*l^2*t^3 - 64*d*l*s - 9*l^4*s^6*t^4 - 480*l^4*s^4*t^5 - 84*l^4*s^2*t^6 - 16*l^4*t^7 - 72*l^3*s^5*t^2 - 448*l^3*s^3*t^3 - 96*l^3*s*t^4 + 4*l^2*s^4 - 64*l^2*s^2*t - 16*l^2*t^2) * h.hM +
    (-4*d^5*s^3 + 4*d^5*s*t - 48*d^4*l*s^4*t + 50*d^4*l*s^2*t^2 - 26*d^4*l*t^3 - 12*d^4*s - 54*d^3*l^2*s^5*t^2 - 66*d^3*l^2*s^3*t^3 + 10*d^3*l^2*s*t^4 - 64*d^3*l*s^4 - 122*d^3*l*s^2*t + 16*d^3*l*t^2 - 144*d^2*l^3*s^4*t^4 + 144*d^2*l^3*s^2*t^5 - 32*d^2*l^3*t^6 - 24*d^2*l^2*s^7 - 264*d^2*l^2*s^5*t - 610*d^2*l^2*s^3*t^2 + 152*d^2*l^2*s*t^3 - 88*d^2*l*s^2 - 24*d^2*l*t + 144*d*l^4*s^3*t^6 - 48*d*l^4*s*t^7 - 36*d*l^3*s^8*t - 300*d*l^3*s^6*t^2 - 1294*d*l^3*s^4*t^3 + 524*d*l^3*s^2*t^4 - 144*d*l^3*t^5 - 116*d*l^2*s^5 - 496*d*l^2*s^3*t - 40*d*l^2*s*t^2 - 16*d*l - 18*l^4*s^7*t^3 - 954*l^4*s^5*t^4 + 148*l^4*s^3*t^5 - 48*l^4*s*t^6 - 144*l^3*s^6*t - 640*l^3*s^4*t^2 - 32*l^3*s^2*t^3 - 48*l^2*s^3 - 16*l^2*s*t) * h.hP / 2 +
    (-d^5*s^2 + d^5*t - 6*d^4*l*s^5 + 3*d^4*l*s^3*t - 3*d^4 - 27*d^3*l^2*s^6*t + 24*d^3*l^2*s^4*t^2 - 27*d^3*l^2*s^2*t^3 + 8*d^3*l^2*t^4 - 32*d^3*l*s^3 - 4*d^3*l*s*t - 72*d^2*l^3*s^5*t^3 + 48*d^2*l^3*s^3*t^4 - 8*d^2*l^3*s*t^5 - 50*d^2*l^2*s^6 - 166*d^2*l^2*s^4*t + 72*d^2*l^2*s^2*t^2 - 20*d^2*l^2*t^3 - 16*d^2*l*s + 72*d*l^4*s^4*t^5 - 48*d*l^4*s^2*t^6 + 8*d*l^4*t^7 - 18*d*l^3*s^9 - 138*d*l^3*s^7*t - 292*d*l^3*s^5*t^2 + 136*d*l^3*s^3*t^3 - 40*d*l^3*s*t^4 - 72*d*l^2*s^4 - 72*d*l^2*s^2*t + 16*d*l^2*t^2 - 9*l^4*s^8*t^2 - 474*l^4*s^6*t^3 + 231*l^4*s^4*t^4 - 84*l^4*s^2*t^5 + 16*l^4*t^6 - 72*l^3*s^7 - 192*l^3*s^5*t - 8*l^3*s^3*t^2 + 16*l^3*s*t^3) * h.hN -
    (11*d^4*s^2 + 52*d^2*l*s^3 - 64*d*l^3*s*t^5 + 16*d*l^2*s^6 + 80*d*l*s + 60*l^2*s^4 + t^4*(-32*d^2*l^2 + 32*l^3*s) + t^3*(64*d^2*l^2*s^2 - 192*d*l^2 + 432*l^3*s^3) + t^2*(12*d^3*l*s + 400*d*l^2*s^2 + 8*l^3*s^5 + 192*l^2) + t*(-20*d^4 + 24*d^3*l*s^3 + 192*d^2*l*s + 144*d*l^2*s^4 + 272*l^2*s^2)) * he / 4

end Fermat75.Descent.Kum
end
