import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace FctCube15.Golden

abbrev R := QuadraticAlgebra ℤ 1 1

def phi : R := ⟨0,1⟩

def delta : R := 2*phi-1

def A : R := 3*delta

def B : R := 15-6*delta

def P (x d : R) : Prop := IsSquare (x*(x+A*d^2)*(x+B*d^2))

abbrev Rn (n : ℕ) := QuadraticAlgebra (ZMod n) 1 1

def red (n : ℕ) : R →+* Rn n where
  toFun x := ⟨x.re,x.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem red_re (n : ℕ) (x : R) : (red n x).re = x.re := rfl
theorem red_im (n : ℕ) (x : R) : (red n x).im = x.im := rfl

def K (x : R) : Prop := ∃ r p q z : R, (r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi) ∧
  (p=1 ∨ p=3) ∧ (q=1 ∨ q=delta) ∧ x=r*p*q*z^2

def IsSquareClass (x k : R) : Prop := ∃ z : R, x=k*z^2

def Small (x : R) : Prop := IsSquareClass x 1 ∨ IsSquareClass x (-3)

end FctCube15.Golden
