import Mathlib
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part13Identify
import Conjectures.Erdos.Ea14DegreeOneCount

/- Based on the local Ogp14Artin team proof and the earlier OGP14 sieve
   reductions, following sections 2 to 4 of Non-CM Elliptic Artin Densities.
   Truncating by the whole reduction index works uniformly for every finite
   sieve. A uniform dyadic estimate then permits taking the limit in m. -/
open FiniteLevel SieveBalance SieveIndex Filter Topology
open scoped Classical

theorem Conjectures.Goldbach.Ogp14SieveAsymptotic : (by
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
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), 7 ≤ r →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    let S := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Filter.Tendsto (fun X => (((S X).filter (passes P m)).card : ℝ)/(S X).card) Filter.atTop (nhds (d m))) ∧
    Filter.Tendsto d Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    |(((S ⌊X⌋₊).filter (generates P)).card : ℝ) - D*(∫ t in (2 : ℝ)..X, 1/Real.log t)| ≤
    C*X^(1-((r : ℝ)-6)/(6*r+4)+ε)) := by
  classical
  intro W E generates E' passes hE hj r P hr hind S
  obtain ⟨d,D,hd,hD,h0,h1⟩ := Conjectures.Goldbach.Ogp14SieveLimit W hj r P (by omega) hind
  refine ⟨d,D,hd,hD,h0,h1,?_⟩
  have hd' : ∀ m, Tendsto (ratio (FiniteLevel.pass P m)) atTop (𝓝 (d m)) := by
    intro m
    refine (hd m).congr' (Eventually.of_forall fun X => ?_)
    unfold ratio primesTo
    congr 2
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    rfl
  have result := Cutoff.asymptotic P hr hind Conjectures.Erdos.Ea14DegreeOneCount hd' hD
  intro ε hε
  obtain ⟨C,X₀,hc,bound⟩ := result ε hε
  refine ⟨C,X₀,hc,fun X hx => ?_⟩
  have he : (S ⌊X⌋₊).filter (generates P) =
      (primesTo ⌊X⌋₊).filter (gen P) := by
    apply Finset.filter_congr
    intro p _
    rfl
  rw [he]
  exact bound X hx
