import Mathlib
import Conjectures.TriangleLogSaving.Ix6.Recovery

-- For almost all samples the derivative of a phase increment gives an
-- integer number of turns, to a small error. Comparing the same increment
-- after a fixed dilation (J+1)/J forces a large divisor of that integer.
-- Short secants and a sieve show that the nonzero labels are rare.
-- We then isolate one mode of a finite twisted Fourier transform.

theorem Conjectures.TriangleLogSaving.Ix6 : (let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let L := Real.log (5/4:ℝ)
∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
 (∀ t ∈ Set.Icc 0 L, |iteratedDeriv 2 φ t| ≤ Real.pi*X) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let t := fun k : ℕ => Real.log ((k:ℝ)/X)
(∑ k ∈ R X, ‖a k - e (φ (t k))‖^2) ≤ η*X →
∃ σ b : ℝ, |σ-deriv φ 0| ≤ 4*X ∧
 (∑ k ∈ R X, ‖e (φ (t k))-e (b+σ*t k)‖^2) ≤ ε*X) := by
  intro e R L ε hε
  obtain ⟨η,hη,X₀,h₀,h⟩ := Scan.Wave.phase_recovery ε hε
  refine ⟨η,hη,X₀,h₀,?_⟩
  intro X hx φ hc h₂ a hu hm t ha
  apply h X hx φ (Scan.Wave.smooth_of hc h₂) a ⟨hu,hm⟩
  refine le_trans (le_of_eq ?_) ha
  apply Finset.sum_congr rfl
  intro k hk
  rw [Scan.Wave.noise,ite_eq_left hk]
  rfl
