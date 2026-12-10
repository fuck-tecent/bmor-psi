import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.Assembly

theorem Conjectures.Goldbach.GouReciprocalRatiosChowla : (by
  classical
  exact
    let Z := fun (a : ℂ) (x : ℝ) => riemannZeta (1/2+a+(x:ℂ)*Complex.I)
    let D := fun (s : ℂ) => riemannZeta (1+s) / riemannZeta (2+2*s)
    let R := fun (η ω θ ν A B : ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
        ∀ a b : ℂ, a.re=η → b.re=η → |a.im| ≤ U^θ → |b.im| ≤ U^θ →
        ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → (k:ℝ) ≤ U^ν → (l:ℝ) ≤ U^ν →
          let f := fun x : ℝ => ((l:ℂ)/k)^(2*Complex.I*(x:ℂ))/(Z a x * Z b (-x))
          IntervalIntegrable f MeasureTheory.volume 0 U ∧
          ‖(∫ x in (0:ℝ)..U, f x) - (if k=l then (U:ℂ)*D (a+b) else 0)‖ ≤
            C * U^(1-ω+ε) * ((k:ℝ)*l)^A * (1+|a.im|+|b.im|)^B
    ∀ η ω θ ν A B : ℝ, 0 < η → η ≤ 1/16 → 0 < ω → ω ≤ 1/2 → 0 < θ → 0 < ν → 0 ≤ A → 0 ≤ B → 2*η < ω →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 1/2+η-δ ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0) →
      R η ω θ ν A B →
      ∀ c ∈ ({ArithmeticFunction.moebius, ArithmeticFunction.liouville} : Set (ArithmeticFunction ℤ)),
        ∃ κ : ℝ, 0 < κ ∧ ∀ h : ℕ, 0 < h → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
          |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (c n : ℝ)*(c (n+h) : ℝ))| ≤ C * X^(1-κ)) := by
  dsimp only
  intro η ω θ ν A B hη hηu hω hωu hθ hν hA hB h2ηω hzero hR c hc
  exact GouChowla.gou_reciprocal_ratios_chowla_main η ω θ ν A B
    hη hηu hω hωu hθ hν hA hB h2ηω hzero hR c hc
