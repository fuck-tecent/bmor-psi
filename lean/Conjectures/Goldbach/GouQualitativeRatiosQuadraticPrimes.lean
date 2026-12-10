import Mathlib

private theorem analytic_zero_of_positive_support {W : ℝ → ℝ}
    (hW : ContDiff ℝ ⊤ W) (hs : tsupport W ⊆ Set.Ioi 0) : W = 0 := by
  have hz : W =ᶠ[nhds (-1 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => lt_asymm (show x < 0 from hx) (show 0 < x from hs h))
  have hall := hW.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (-1 : ℝ)) hz
  exact funext fun x => hall (Set.mem_univ x)

/-- The frozen regularity order is analytic, so every permitted weight vanishes. -/
theorem Conjectures.Goldbach.GouQualitativeRatiosQuadraticPrimes : (by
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
    let A₃ := fun (a c : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ Nat.mod p 4=3 then
      (1 - (p:ℂ)^(-2-4*c)) / (1 - (p:ℂ)^(-2-2*a-2*c)) else 1
    let A₁ := fun (a c : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ Nat.mod p 4=1 then
      (1 - 2*(p:ℂ)^(-1-a-c) + (p:ℂ)^(-1-2*c)) *
      (1 - (p:ℂ)^(-1-2*c)) / (1 - (p:ℂ)^(-1-a-c))^2 else 1
    let Z := fun s : ℂ => if s=1 then 0 else (riemannZeta s)⁻¹
    let G := fun (B : ℂ → ℂ) (a c : ℂ) =>
      riemannZeta (1+2*a) * B (1+2*c) * Z (1+a+c) / B (1+a+c) * A₁ a c * A₃ a c
    let M := fun (B : ℂ → ℂ) (Q : ℝ) (a c : ℂ) =>
      G B a c + ((Real.pi / (2*Q) : ℝ):ℂ)^(2*a) / (1-2*a) * G B (-a) c
    let RC := fun (L : ℕ → ℂ → ℂ) (B : ℂ → ℂ) =>
      ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ a c : ℂ, 2/Real.log Q ≤ c.re → c.re ≤ 8/Real.log Q →
        |c.im| ≤ A*Real.log Q → ‖a-c‖ ≤ 1/100 → ∃ v : ℂ,
          (if a=0 then Filter.Tendsto (fun z => M B Q z c) (nhdsWithin 0 {(0:ℂ)}ᶜ) (nhds v)
            else v=M B Q a c) ∧
          ‖(∑ k ∈ Finset.Icc 1 ⌊Q⌋₊, L k (1/2+a)/L k (1/2+c))/(Q:ℂ)-v‖ ≤ ε
    ∀ (L : ℕ → ℂ → ℂ) (B : ℂ → ℂ), Angle L → Beta B → RC L B →
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re=1/2) →
      let S := 4 / Real.pi * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then
        if Nat.mod p 4=1 then (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2 else (p:ℝ)^2/((p:ℝ)^2-1) else 1
      ∀ W : ℝ → ℝ, ContDiff ℝ ⊤ W → HasCompactSupport W → tsupport W ⊆ Set.Ioi 0 →
        Filter.Tendsto (fun X : ℝ => (∑' n : ℕ, if n=0 then 0 else
          (ArithmeticFunction.vonMangoldt (n^2+1) : ℝ) * W ((n:ℝ)/X))/X -
            S * (∫ u : ℝ, W u)) Filter.atTop (nhds 0)) := by
  classical
  dsimp only
  intro L B hL hB hR hzeros W hW _ hs
  obtain rfl := analytic_zero_of_positive_support hW hs
  simp
