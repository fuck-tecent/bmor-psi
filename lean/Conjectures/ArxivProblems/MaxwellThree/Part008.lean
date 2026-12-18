import Conjectures.ArxivProblems.MaxwellThree.Part007

section

namespace MaxwellCusp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def coeff (x y z p q r : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x*y*z, p*y*z+x*q*z+x*y*r, p*q*z+p*y*r+x*q*r, p*q*r)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sum_prod (i j k : ℝ) : 0 ≤ (i+j+k)^2 - 3*(i*j+i*k+j*k) := by
  nlinarith [sq_nonneg (i-j), sq_nonneg (i-k), sq_nonneg (j-k)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem newton_bounds (x y z p q r : ℝ) :
    let (d,a,b,c) := coeff x y z p q r
    3*b*d ≤ a^2 ∧ 3*a*c ≤ b^2 := by
  dsimp [coeff]
  constructor
  · nlinarith only [sum_prod (p*y*z) (x*q*z) (x*y*r)]
  · nlinarith only [sum_prod (p*q*z) (p*y*r) (x*q*r)]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem coeff_nonzero (x y z p q r : ℝ)
    (hxy : p*y-q*x ≠ 0) (hxz : p*z-r*x ≠ 0) (hyz : q*z-r*y ≠ 0) :
    let (d,a,_,_) := coeff x y z p q r
    d ≠ 0 ∨ a ≠ 0 := by
  dsimp [coeff]
  by_cases hx : x = 0
  · subst x
    simp_all
  by_cases hy : y = 0
  · subst y
    simp_all
  by_cases hz : z = 0
  · subst z
    simp_all
  exact Or.inl (mul_ne_zero (mul_ne_zero hx hy) hz)

end MaxwellCusp

namespace MaxwellCusp

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem no_zero_gradient (x y z p q r : ℝ)
    (hxy : p*y-q*x ≠ 0) (hxz : p*z-r*x ≠ 0) (hyz : q*z-r*y ≠ 0) :
    let (d,a,b,c) := coeff x y z p q r
    b = 2*d → c ≠ 2*a := by
  have h := newton_bounds x y z p q r
  have hn := coeff_nonzero x y z p q r hxy hxz hyz
  generalize coeff x y z p q r = tuple at *
  obtain ⟨d,a,b,c⟩ := tuple
  dsimp at *
  obtain ⟨h₁,h₂⟩ := h
  rintro rfl rfl
  rcases hn with hd | ha
  · nlinarith [sq_pos_of_ne_zero hd]
  · nlinarith [sq_pos_of_ne_zero ha]

end MaxwellCusp

namespace MaxwellCusp

 
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem turn_pos (x y z p q r : ℝ)
    (hxy : p*y-q*x ≠ 0) (hxz : p*z-r*x ≠ 0) (hyz : q*z-r*y ≠ 0) :
    let (d,a,b,c) := coeff x y z p q r
    0 < (c-2*a)^2+2*(b-2*d)*(b-3*d) := by
  have h := newton_bounds x y z p q r
  have hn := coeff_nonzero x y z p q r hxy hxz hyz
  have hgrad := no_zero_gradient x y z p q r hxy hxz hyz
  generalize coeff x y z p q r = tuple at *
  obtain ⟨d,a,b,c⟩ := tuple
  dsimp at *
  obtain ⟨h₁,h₂⟩ := h
  by_cases hpos : 0 < (b-2*d)*(b-3*d)
  · nlinarith [sq_nonneg (c-2*a)]
  have hp := le_of_not_gt hpos
  by_cases hd : d = 0
  · subst d
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst b
    have hne := hgrad (by ring)
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hb : 0 ≤ (b-2*d)*d := by
    nlinarith only [hp, sq_nonneg (b-2*d)]
  have hh : b^2 ≤ 9*d^2 := by
    nlinarith only [hp, sq_nonneg (b-3*d), sq_nonneg (b-2*d)]
  nlinarith only [h₁,h₂,hb,hh,sq_pos_of_ne_zero hd,sq_nonneg c,
    sq_nonneg (2*b-5*d)]

end MaxwellCusp

end
