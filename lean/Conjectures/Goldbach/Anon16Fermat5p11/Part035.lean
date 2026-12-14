import Conjectures.Goldbach.Anon16Fermat5p11.Part014

section
namespace F511Delta

theorem global_not_three {R : Type*} [CommRing R] (t : R)
    (hf : t^5+t^4-4*t^3-3*t^2+3*t+1 = 0) (h4 : (4:R) = 0) (h2 : (2:R) ≠ 0) :
    (t+1)^31 ≠ 3 ∧ (t-1)^31 ≠ 3 ∧ ((t+1)*(t-1))^31 ≠ 3 := by
  change (u t)^31 ≠ 3 ∧ (v t)^31 ≠ 3 ∧ (u t * v t)^31 ≠ 3
  refine ⟨?_,?_,?_⟩
  · rw [deltaU t hf h4]
    intro e
    apply h2
    linear_combination (-2*t^3 - 10*t + 2) * hf + (-9*t^4 - 5*t^3 + 9*t^2 + t) * h4 + (t^4 + t^2) * e
  · rw [deltaV t hf h4]
    intro e
    apply h2
    linear_combination (-2) * hf + (-3*t^3 - 2*t^2 + t + 1) * h4 + (t^2 + t + 1) * e
  · rw [deltaUV t hf h4]
    intro e
    apply h2
    linear_combination (-2*t^3 - 8*t - 2) * hf + (-6*t^4 - 7*t^3 + 4*t^2 + 4*t + 1) * h4 + (t^4 + t^3 + t) * e

end F511Delta

end

section
namespace F511Delta
variable {R : Type*} [CommRing R] (t : R)
    (hf : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0)
    (h4 : (4:R) = 0) (h2 : (2:R) ≠ 0)

def SignEq (x y : R) : Prop := x=y ∨ x= -y

include hf h4 h2 in
theorem near_ex :
    ¬SignEq ((u t)^31) 1 ∧ ¬SignEq ((v t)^31) 1 ∧ ¬SignEq ((u t*v t)^31) 1 := by
  rw [deltaU t hf h4,deltaV t hf h4, deltaUV t hf h4]
  refine ⟨?_,?_,?_⟩
  all_goals rintro (e|e) <;> apply h2
  · linear_combination (-2*t^3 - 2*t^2 - 10*t - 6)*hf + (-9*t^4 - 12*t^3 + 3*t^2 + 7*t + 2)*h4 + (t^4 + t^3 + t^2)*e
  · linear_combination (-2*t^3 - 10*t + 2)*hf + (-10*t^4 - 5*t^3 + 8*t^2 + t)*h4 + (t^4 + t^2)*e
  · linear_combination (2 - 2*t)*hf + (-3*t^4 + 3*t^2 - t)*h4 + (t^3)*e
  · linear_combination (-2)*hf + (-3*t^3 - 3*t^2)*h4 + (t^2 + t + 1)*e
  · linear_combination (-2)*hf + (-2*t^3 - 2*t^2 + t + 1)*h4 + (t + 1)*e
  · linear_combination (-2*t^3 - 8*t - 2)*hf + (-7*t^4 - 8*t^3 + 4*t^2 + 3*t + 1)*h4 + (t^4 + t^3 + t)*e

include hf h4 h2 in
theorem point_ex :
    ¬SignEq 1 ((2-beta t)^31) ∧ ¬SignEq 1 ((5-beta t)^31) := by
  rw [deltaTwo t hf h4,deltaFive t hf h4]
  constructor
  all_goals rintro (e|e) <;> apply h2
  · linear_combination (2)*hf + (2*t^3 + 2*t^2 - t)*h4 + (t^4 + t)*e
  · linear_combination (-2)*hf + (-t^4 - 3*t^3 - 2*t^2)*h4 + (t^4 + t^3 + t + 1)*e
  · linear_combination (2*t^3 + 2*t^2 + 10*t + 6)*hf + (9*t^4 + 12*t^3 - 3*t^2 - 7*t - 1)*h4 + (t^4 + t^3 + t^2)*e
  · linear_combination (-2*t^3 - 10*t + 2)*hf + (-10*t^4 - 5*t^3 + 8*t^2 + t)*h4 + (t^4 + t^2)*e

include hf h4 h2 in
theorem end_ex :
    ¬SignEq 1 (((2-beta t)*(5-beta t))^31) ∧
    ¬SignEq ((u t)^31) (((2-beta t)*(5-beta t))^31) ∧
    ¬SignEq ((v t)^31) (((2-beta t)*(5-beta t))^31) ∧
    ¬SignEq ((u t*v t)^31) (((2-beta t)*(5-beta t))^31) := by
  rw [mul_pow (2-beta t),deltaPair t hf h4,deltaU t hf h4,deltaV t hf h4,deltaUV t hf h4]
  refine ⟨?_,?_,?_,?_⟩
  all_goals rintro (e|e) <;> apply h2
  · linear_combination (2*t^3 + 8*t + 2)*hf + (7*t^4 + 8*t^3 - 4*t^2 - 3*t)*h4 + (t^4 + t + 1)*e
  · linear_combination (-2)*hf + (-2*t^3 - 2*t^2 + t + 1)*h4 + (t)*e
  · linear_combination (2)*hf + (-t^4 + 2*t^3 + 2*t^2 - 2*t)*h4 + (t^4 + t)*e
  · linear_combination (-4*t^3 - 4*t^2 - 16*t - 18)*hf + (-15*t^4 - 28*t^3 - t^2 + 16*t + 4)*h4 + (t^4 + t^3 + t + 1)*e
  · linear_combination (2*t^2 + 8)*hf + (6*t^3 + 5*t^2 - 6*t - 2)*h4 + (t^3 + t^2 + 1)*e
  · linear_combination (-2*t^3 - 4*t^2 - 10*t - 22)*hf + (-9*t^4 - 28*t^3 - 10*t^2 + 18*t + 6)*h4 + (t^4 + t^3 + t^2 + t)*e
  · linear_combination (2*t - 2)*hf + (3*t^4 - 3*t^2 + t + 1)*h4 + (t^3 + t + 1)*e
  · linear_combination (-4*t - 2)*hf + (-4*t^4 - 6*t^3 + 2*t + 1)*h4 + (t^2 + t)*e

include hf h4 in
theorem local_pow :
    (2-beta t)^62=1 ∧ (5-beta t)^62=1 := by
  rw [show (62:ℕ)=31*2 by decide,pow_mul,pow_mul,deltaTwo t hf h4,deltaFive t hf h4]
  constructor
  · linear_combination (t^2 + 3*t + 2)*h4
  · linear_combination (t^8 + 2*t^7 + t^6 + 3*t^4 + 3*t^3 + 2)*h4

end F511Delta

end
