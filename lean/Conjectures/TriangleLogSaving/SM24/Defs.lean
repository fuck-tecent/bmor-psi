import Mathlib

noncomputable section
namespace Mesh24

def g (x : ℝ) := if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0

def h (y : ℝ) := Real.cosh y * g (max 0 (2*|y|-1))

def w (a c L : ℝ) (z : ℂ) :=
  ((g ((z.re-c)/a)*h (L*z.im):ℝ):ℂ)*Complex.exp (Complex.I * ((L*z.re:ℝ):ℂ))

def test (a c L : ℝ) (z : ℂ) :=
  (Complex.cos (Real.pi*(z-(c:ℂ))/(2*(a:ℂ))))^2 * Complex.exp (Complex.I*(L:ℂ)*z)

def smooth (a c L : ℝ) (z : ℂ) :=
  (test a c L z + star (test a c (-L) z))/2

def W (t l a c L : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w a c L z else 0

def Away (q : ℝ) (Z : ℂ → ℂ) (x : ℝ) : Prop :=
  ∀ u : ℝ, |u-x| ≤ 1/q^21 → Z (u:ℂ) ≠ 0

def Local (q a c : ℝ) (Z Y : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, |z.re-c| ≤ a+1/2 → |z.im| ≤ 1/10000 →
    AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z ∧
    (1/q^22 ≤ |z.im| ∨ Away q Z z.re →
       Z z ≠ 0 ∧ Y z ≠ 0 ∧ ‖Y z - Z z‖ ≤ Real.exp (-(q^16/50)) * ‖Z z‖)

def diskSum (F f : ℂ → ℂ) (d r : ℝ) : ℂ :=
  ∑ᶠ z : ℂ, if ‖z-(d:ℂ)‖ < r then (analyticOrderNatAt F z : ℂ)*f z else 0

end Mesh24
