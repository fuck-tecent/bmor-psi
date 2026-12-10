import Mathlib
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.UnsmoothEndpoint

theorem Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint : (by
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
    ∀ θ ν : ℝ, 1 / 2 ≤ θ → θ < (39 - Real.sqrt 177) / 32 → 0 < ν → ν ≤ 1 / 4 → H θ ν → ∀ h : ℕ, 0 < h → Even h →
      let ps := fun (X : ℝ) => (Finset.Icc 1 ⌊X⌋₊).filter (fun p => Nat.Prime p ∧ Nat.Prime (p+h))
      Filter.Tendsto (fun X : ℝ => ((ps X).card : ℝ) * (Real.log X)^2 / X) Filter.atTop (nhds (S h)) ∧
      Filter.Tendsto (fun X : ℝ => (∑ p ∈ ps (X-h), Real.log p * Real.log (p+h) *
        (1 / ((p+h:ℕ):ℝ) - 1/X)) / Real.log X) Filter.atTop (nhds (S h))) := by
  dsimp only
  intro θ ν hθ1 hθ2 hν1 hν2 hH h hh hev
  have hS :
      (2 : ℝ) *
        (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      LeeRatiosPrimeCountEndpoint.S_even h := by
    unfold LeeRatiosPrimeCountEndpoint.S_even LeeRatiosPrimeCountEndpoint.singularSeries
      LeeRatiosPrimeCountEndpoint.twinConst
    simp [hh, hev]
  have hps : ∀ X : ℝ,
      (Finset.Icc 1 ⌊X⌋₊).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + h)) =
        LeeRatiosPrimeCountEndpoint.primePairSet h X := by
    intro X
    unfold LeeRatiosPrimeCountEndpoint.primePairSet
    congr 1
  rw [hS]
  refine ⟨?_, ?_⟩
  · simpa only [hps] using
      LeeRatiosPrimeCountEndpoint.endpoint_count_tendsto hθ1 hθ2 hν1 hν2 hH hh
  · refine (LeeRatiosPrimeCountEndpoint.endpoint_weighted_tendsto hθ1 hθ2 hν1 hν2 hH hh).congr fun X => ?_
    rw [← hps]
    refine congrArg (· / Real.log X) (Finset.sum_congr rfl fun p _ => ?_)
    rw [show Real.log ((p + h : ℕ) : ℝ) = Real.log ((p : ℝ) + (h : ℝ)) by rw [Nat.cast_add]]
