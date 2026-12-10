import Mathlib
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.UnsmoothEndpoint

open Filter
open scoped Topology

theorem Conjectures.TwinPrimes.LeeRatiosFixedShiftCorrelation : (by
  classical
  exact
    let P := fun (p : ℕ) (z : ℂ) => (p : ℂ) ^ (-1 - z)
    let A := fun (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p then
      ((1 - P p (c + d)) * (1 - P p (b + c) - P p (a + d) + P p (c + d))) /
        ((1 - P p (b + c)) * (1 - P p (a + d))) else 1
    let iz := fun (s : ℂ) => if s = 1 then 0 else (riemannZeta s)⁻¹
    let Y := fun (a b c d : ℂ) => riemannZeta (1 + a + b) * riemannZeta (1 + c + d) *
      iz (1 + a + d) * iz (1 + b + c) * A a b c d
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I)
    let H := fun (θ ν : ℝ) => ∀ ε : ℝ, 0 < ε → ∃ C U₀ : ℝ, 0 < C ∧ 1 ≤ U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∀ a b c d : ℂ,
        (∀ z ∈ ({a,b,c,d} : Set ℂ), 3 / 64 ≤ z.re ∧ z.re ≤ 5 / 64 ∧ |z.im| ≤ U ^ ν) →
        let f := fun x : ℝ => Z a x * Z b (-x) / (Z c x * Z d (-x))
        IntervalIntegrable f MeasureTheory.volume 0 U ∧
        ‖(∫ x in (0 : ℝ)..U, f x) - (U : ℂ) * Y a b c d -
          (∫ x in (0 : ℝ)..U, ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-a-b) * Y (-b) (-a) c d)‖ ≤ C * U ^ (θ + ε)
    let S := fun h : ℕ => (2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ θ ν : ℝ, 1 / 2 ≤ θ → θ < (39 - Real.sqrt 177) / 32 → 0 < ν → ν ≤ 1 / 4 → H θ ν → ∀ h : ℕ, 0 < h → Even h → Filter.Tendsto (fun X : ℝ => ((∑ n ∈ Finset.range (⌊X⌋₊+1), (ArithmeticFunction.vonMangoldt n : ℝ) *
      (ArithmeticFunction.vonMangoldt (n+h) : ℝ)) - X * S h) / X) Filter.atTop (nhds 0)) := by
  classical
  dsimp only
  intro θ ν hθ₁ hθ₂ hν₁ hν₂ hH h hh he
  let w : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h)
  have hlim := LeeRatiosPrimeCountEndpoint.unsmooth_vonMangoldt hθ₁ hθ₂ hν₁ hν₂ hH hh
  let S := LeeRatiosPrimeCountEndpoint.singularSeries h
  have hconst : LeeRatiosPrimeCountEndpoint.S_even h = S := by
    simp only [LeeRatiosPrimeCountEndpoint.S_even, if_pos (And.intro hh he), S]
  rw [hconst] at hlim
  have hz : Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, w n) / X - S)
      atTop (𝓝 (S-S)) := hlim.sub_const S
  rw [sub_self] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, w n) = ∑ n ∈ Finset.range (⌊X⌋₊+1), w n := by
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    · intro n hn hnot
      have hn' := Finset.mem_range.mp hn
      have hn0 : n = 0 := by
        by_contra hne
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      subst n
      simp [w]
  change (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, w n) / X - S =
    ((∑ n ∈ Finset.range (⌊X⌋₊+1), w n) - X*S) / X
  rw [hsum, sub_div, mul_div_cancel_left₀ _ hX.ne']
