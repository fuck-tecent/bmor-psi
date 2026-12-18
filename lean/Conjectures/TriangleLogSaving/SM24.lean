import Conjectures.TriangleLogSaving.SM24.PrimeGap186.StepDotCheck1

import Mathlib
import Conjectures.TriangleLogSaving.SM24.Finish
import Conjectures.TriangleLogSaving.SM24.Window

theorem Conjectures.TriangleLogSaving.SM24 : (RiemannHypothesis →
∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ d : ℝ, 2 ≤ d → d ≤ 3 →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let Z : ℂ → ℂ := fun z => Complex.exp (Complex.I*θ z)*riemannZeta (1/2+Complex.I*z)
let Y : ℂ → ℂ := fun z => R z +
  ∑ n ∈ Finset.Icc 1 K, 2*Complex.cos (θ z-z*(Real.log n:ℂ))/(Real.sqrt n:ℂ)
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)
let ν := a*v (t+l/2)/Real.pi
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+d
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0

(∑ j ∈ J, ‖W Z j-W Y j‖^2) ≤ C*(K:ℝ)*ν) := by
  intro rh
  obtain ⟨C,hC,K₀,h₀,he⟩ := Mesh24.finish rh Mesh24.window
  refine ⟨C,hC,K₀,h₀,?_⟩
  intro K t hK ht l hwin d hd hu G hG₀ hG
  exact he K t hK ht hwin d hd hu G ⟨hG₀,hG⟩
