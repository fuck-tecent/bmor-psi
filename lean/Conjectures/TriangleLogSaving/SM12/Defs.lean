import Mathlib

noncomputable section

open MeasureTheory Set
namespace Mesh12

def cube (ι : Type) := Icc (0 : ι → ℝ) 1

def Ellipses {ι : Type} [DecidableEq ι] (c y : ℝ) (F : (ι → ℝ) → ℂ) : Prop :=
  ∃ (e : Fin 14 ↪ ι) (A B φ : Fin 14 → ℝ) (G : (ι → ℝ) → ℂ),
    Continuous G ∧ (∀ x j u, G (Function.update x (e j) u) = G x) ∧
    (∀ j, c ≤ A j ∧ c*|y| ≤ |B j|) ∧
    ∀ x, F x = G x + ∑ j, (((A j * Real.cos (2*Real.pi*x (e j)+φ j) : ℝ) : ℂ) +
      ((B j * Real.sin (2*Real.pi*x (e j)+φ j) : ℝ) : ℂ) * Complex.I)

def g (x : ℝ) := if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0

def h (y : ℝ) := Real.cosh y * g (max 0 (2*|y|-1))

def w (a c L : ℝ) (z : ℂ) :=
  ((g ((z.re-c)/a)*h (L*z.im):ℝ):ℂ)*Complex.exp (Complex.I * ((L*z.re:ℝ):ℂ))

def W (t l a c L : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w a c L z else 0

def box (t l : ℝ) : Set ℂ :=
  {z | t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/8}

def Small {ι : Type} [Fintype ι] (D : Set ℂ) (Y : (ι → ℝ) → ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ r : ℝ, 0 < r → r ≤ 1 →
    let d := volume.real {x : ι → ℝ | x ∈ cube ι ∧ ‖Y x z‖ ≤ r}
    d ≤ C*r ∧ |z.im| * d ≤ C*r^2

def Regular {ι : Type} [Fintype ι] (D : Set ℂ) (Y : (ι → ℝ) → ℂ → ℂ) : Prop :=
  ContinuousOn (Function.uncurry Y) (univ ×ˢ D) ∧
  (∀ x, ∀ z ∈ D, AnalyticAt ℂ (Y x) z ∧ analyticOrderAt (Y x) z ≠ ⊤) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ x ∈ cube ι, ∀ y ∈ cube ι, ∀ z ∈ D, ‖Y x z - Y y z‖ ≤ C * dist x y)

end Mesh12
