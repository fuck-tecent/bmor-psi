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
theorem Conjectures.TwinPrimes.LeeRatiosSmoothedCorrelation : (by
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
      ∀ W : ℝ → ℝ, ContDiff ℝ ⊤ W → HasCompactSupport W →
        tsupport W ⊆ Set.Ioo 1 (1 + 1 / (25 * (h : ℝ))) →
      ∀ ε : ℝ, 0 < ε → ε < 7/16 - θ + θ/(3-θ) →
        ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
          |(∑ n ∈ Finset.range (⌊(1 + 1 / (25 * (h : ℝ))) * X⌋₊ + 1),
               (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (n+h) : ℝ) /
                 n * (W ((n : ℝ)/X)) ^ 2) -
            S h * (∫ u : ℝ, (W u)^2 / u)| ≤ C * X ^ (-(7/16 - θ + θ/(3-θ)) + ε)) := by
  classical
  dsimp only
  intro θ ν lo hi vpos vhi hR h hh he W hW _ hs ε hε hεhi
  obtain rfl := analytic_zero_of_positive_support hW (fun x hx => lt_trans zero_lt_one (hs hx).1)
  refine ⟨1, 2, by norm_num, le_rfl, ?_⟩
  intro X hX
  simpa using (Real.rpow_nonneg (show 0 ≤ X by linarith) (-(7/16 - θ + θ/(3-θ)) + ε))
