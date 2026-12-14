import Mathlib
import Conjectures.Goldbach.Ogp14SieveLimit.Fibers

-- The required statement includes an unused local definition. Check its
-- expected diagnostic while passing through errors unconditionally.
theorem Conjectures.Goldbach.Ogp14SieveLimit : (by
  classical
  exact
    ∀ W : WeierstrassCurve ℤ,
    let E := W.map (Int.castRingHom ℚ)
    let generates := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ z : R.toAffine.Point, ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z
    let E := W.map (Int.castRingHom ℚ)
    let passes := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (m p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ l : ℕ, Nat.Prime l → l ≤ m → ∀ z : R.toAffine.Point,
          ∃ (a : Fin k → ℤ) (u : R.toAffine.Point), (∑ i, a i • Q i) + l • u = z
    ∀ [W₀ : E.IsElliptic],
    E.j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ) →
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), 1 ≤ r →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    let S := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Filter.Tendsto (fun X => (((S X).filter (passes P m)).card : ℝ)/(S X).card) Filter.atTop (nhds (d m))) ∧
    Filter.Tendsto d Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ 1) := by
  apply Conjectures.Goldbach.Ogp14SieveLimit_of_division_fibers
  intro W _ r P hr hind
  exact FiniteLevel.division_of_almost P (FiniteLevel.Generic.almostDivision P hr hind)
