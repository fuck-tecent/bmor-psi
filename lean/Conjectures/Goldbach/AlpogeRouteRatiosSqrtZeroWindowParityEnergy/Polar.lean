import Mathlib
open Complex
open scoped ComplexConjugate
namespace WindowPolar
lemma polar (x y : ℂ) : ‖x+y‖^2-‖x-y‖^2 = 4*(x*conj y).re := by
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]; ring

lemma twisted (θ : ℝ) (a b : ℂ) :
    let x := Complex.exp (-((Real.pi*θ:ℝ):ℂ)*I)*a
    let y := Complex.exp (((Real.pi*θ:ℝ):ℂ)*I)*b
    ‖x+y‖^2-‖x-y‖^2 = 4*(Complex.exp (-(2*(Real.pi:ℂ)*(θ:ℂ)*I))*a*conj b).re := by
  intro x y
  rw [polar]
  apply congrArg (fun z : ℂ => 4*z.re)
  dsimp only [x,y]
  simp only [map_mul,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  rw [show -((Real.pi:ℂ)*(θ:ℂ))*I = -((Real.pi:ℂ)*(θ:ℂ)*I) by ring,
      show (Real.pi:ℂ)*(θ:ℂ)*-I = -((Real.pi:ℂ)*(θ:ℂ)*I) by ring]
  rw [show -(2*(Real.pi:ℂ)*(θ:ℂ)*I) = -((Real.pi:ℂ)*(θ:ℂ)*I) + -((Real.pi:ℂ)*(θ:ℂ)*I) by ring,Complex.exp_add]
  ring
end WindowPolar
