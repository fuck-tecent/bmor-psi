
import Mathlib
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Obstruction
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Tilt
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Good
import Conjectures.Cuts.Refute20a9f61063251284452456cd.LowMoment

namespace Shift20

theorem good : Reach := good_of tilt low_moments

end Shift20

theorem Conjectures.Cuts.Refute20a9f61063251284452456cd : ¬ (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t
let b := Real.log K
(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)
let ν := a*v (t+l/2)/Real.pi
let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(2*Real.pi*x p)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z+(2*(Real.pi:ℂ)*(x 0:ℂ))
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let far : (ℕ → ℝ) → ℝ → Prop := fun s u =>
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
    q ≤ K → χ.IsPrimitive → |τ-t| ≤ 10*(K:ℝ) →
    u ≤ ∑ p ∈ Finset.Icc 2 K, if p.Prime ∧ ¬ p ∣ q then
      (1-(e (s p) * star (χ (p : ZMod q)*e (τ*Real.log p))).re)/(p:ℝ) else 0
let α : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x p => if h : p < K+1 then 2*Real.pi*x ⟨p,h⟩ else 0
∀ x : (Fin (K+1) → ℝ), x 0 = 0 →
let NR : Set ℕ := {j | ∃ m ∈ Finset.Icc (2:ℕ) 4,
  let U : ℝ → ℂ := fun y => e ((v (c j)-L/(2*(m:ℝ)))*y)*F x y
  let M : ℝ := ∫ y in Set.Icc t (t+l), g ((y-c j)/a)*‖U y‖^2
  0 < M ∧ 9*M ≤ 10*‖∫ y in Set.Icc t (t+l), (g ((y-c j)/a):ℂ)*(U y)^2‖}
far (α x) (Real.log b/2) →
letI : DecidablePred (fun j => j ∈ NR) := Classical.decPred _
(∑ j ∈ J, if j ∈ NR then ‖W (Y x) j‖^2 else 0) ≤ C*(K:ℝ)*ν*b^(1-η)) := by
  exact Shift20.obstruction Shift20.good
