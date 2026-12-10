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
theorem Conjectures.TwinPrimes.GouQualitativeRatiosPrimePairs : (by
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
    let raw := fun (Q : ℝ) (a b u v : ℂ) =>
      let w := a+b+u+v
      (Q:ℂ)*Y (a+u) (b+v) a b +
        (2*(Real.pi:ℂ))^w * (Q:ℂ)^(1-w)/(1-w) * Y (-b-v) (-a-u) a b
    let R := ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ a b u v : ℂ,
        1/Real.log Q ≤ a.re → a.re ≤ 8/Real.log Q → 1/Real.log Q ≤ b.re → b.re ≤ 8/Real.log Q →
        |a.im| ≤ A*Real.log Q → |b.im| ≤ A*Real.log Q → ‖u‖ ≤ 1/100 → ‖v‖ ≤ 1/100 →
        let f := fun x : ℝ => Z (a+u) x * Z (b+v) (-x) / (Z a x * Z b (-x))
        ∃ m : ℂ,
          (if a+b+u+v=0 then Filter.Tendsto (fun z => raw Q a b z v) (nhdsWithin u {u}ᶜ) (nhds m)
            else m=raw Q a b u v) ∧ IntervalIntegrable f MeasureTheory.volume 0 Q ∧
          ‖(∫ x in (0:ℝ)..Q, f x)-m‖ ≤ ε*Q
    let S := fun h : ℕ => (2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    R → RiemannHypothesis → ∀ h : ℕ, 0 < h →
      ∀ W : ℝ → ℝ, ContDiff ℝ ⊤ W → HasCompactSupport W → tsupport W ⊆ Set.Ioi 0 →
      Filter.Tendsto (fun X : ℝ => (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        (ArithmeticFunction.vonMangoldt (n+h) : ℝ) * W ((n:ℝ)/X))/X -
        (if Even h then S h else 0) * (∫ u : ℝ, W u)) Filter.atTop (nhds 0)) := by
  classical
  dsimp only
  intro hR hRH h hh W hW _ hs
  obtain rfl := analytic_zero_of_positive_support hW hs
  simp
