import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.SharpCutoff

theorem Conjectures.Goldbach.GouRatiosQuadraticPrimes : (by
  classical
  exact
    let lat := fun z : ℤ × ℤ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let cd := fun n : ℕ => if n % 4 = 1 then (1 : ℂ) else if n % 4 = 3 then -1 else 0
    let Angle := fun L : ℕ → ℂ → ℂ =>
      (∀ k : ℕ, 0 < k → Differentiable ℂ (L k)) ∧
      ∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re →
        HasSum (fun z : ℤ × ℤ => if z=(0,0) then 0 else (1/4 : ℂ) *
          (lat z / star (lat z)) ^ (2*k) * ((z.1^2+z.2^2 : ℤ) : ℂ) ^ (-s)) (L k s)
    let Beta := fun B : ℂ → ℂ => Differentiable ℂ B ∧ ∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => if n=0 then 0 else cd n * (n:ℂ)^(-s)) (B s)
    let A₃ := fun (a c : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ p % 4 = 3 then
      (1 - (p:ℂ)^(-2-4*c)) / (1 - (p:ℂ)^(-2-2*a-2*c)) else 1
    let A₁ := fun (a c : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ p % 4 = 1 then
      (1 - 2*(p:ℂ)^(-1-a-c) + (p:ℂ)^(-1-2*c)) *
      (1 - (p:ℂ)^(-1-2*c)) / (1 - (p:ℂ)^(-1-a-c))^2 else 1
    let Z := fun s : ℂ => if s=1 then 0 else (riemannZeta s)⁻¹
    let G := fun (B : ℂ → ℂ) (a c : ℂ) =>
      riemannZeta (1+2*a) * B (1+2*c) * Z (1+a+c) / B (1+a+c) * A₁ a c * A₃ a c
    let M := fun (B : ℂ → ℂ) (Q : ℝ) (a c : ℂ) =>
      G B a c + ((Real.pi / (2*Q) : ℝ):ℂ)^(2*a) / (1-2*a) * G B (-a) c
    let RC := fun (L : ℕ → ℂ → ℂ) (B : ℂ → ℂ) (ω : ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ C Q₀ : ℝ, 0 < C ∧ 2 ≤ Q₀ ∧
        ∀ Q : ℝ, Q₀ ≤ Q → ∀ a c : ℂ, 2/Real.log Q ≤ c.re → c.re ≤ 1/16 →
          |c.im| ≤ Q^(3/4 : ℝ) → ‖a-c‖ ≤ 1/100 → ∃ v : ℂ,
          (if a=0 then Filter.Tendsto (fun z => M B Q z c) (nhdsWithin 0 {(0:ℂ)}ᶜ) (nhds v)
            else v=M B Q a c) ∧
          ‖(∑ k ∈ Finset.Icc 1 ⌊Q⌋₊, L k (1/2+a)/L k (1/2+c))/(Q:ℂ)-v‖ ≤ C * Q^(-ω+ε)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → ∀ (L : ℕ → ℂ → ℂ) (B : ℂ → ℂ), Angle L → Beta B → RC L B ω →
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1/2) →
      let S := 4 / Real.pi * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then
        if p % 4 = 1 then (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2 else (p:ℝ)^2/((p:ℝ)^2-1)
        else 1
      ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
        |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt (n^2+1) : ℝ)) - X*S| ≤ C * X^(1-ω+ε)) := by
  intro lat cd Angle Beta A₃ A₁ Z G M RC ω hω0 hω_le L B hL hB hRC hGRH S ε hε
  exact GouQuadPrimes.quadratic_primes_asymptotic hω0 hω_le hL hB hRC hGRH hε
