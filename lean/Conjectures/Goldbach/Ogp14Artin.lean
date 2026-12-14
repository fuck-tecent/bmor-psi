import Mathlib
import Conjectures.Goldbach.Ogp14Artin.Part11Limit
import Conjectures.Goldbach.Ogp14Artin.Part12Truncation
import Conjectures.Erdos.Ea14DegreeOneCount

open FiniteLevel SieveBalance SieveIndex Filter Topology
open scoped Classical

theorem Conjectures.Goldbach.Ogp14Artin : (by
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
    ∀ [W₀ : E.IsElliptic],
    E.j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ) →
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), 7 ≤ r →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Icc 2 ⌊X⌋₊).filter (generates P)).card : ℝ) - D*(∫ t in (2 : ℝ)..X, 1/Real.log t)| ≤
    C*X^(1-((r : ℝ)-6)/(6*r+4)+ε)) := by
  classical
  intro W E generates hE hj r P hr hind
  have psi : IdealCount.DegreeInput := Conjectures.Erdos.Ea14DegreeOneCount
  obtain ⟨D,hd,result⟩ := local_limit (r := r) (by exact_mod_cast hr)
    (Cutoff.approximate P hr hind psi)
  obtain ⟨h0,h1⟩ := Cutoff.density_bounds P hr hind psi hd
  refine ⟨D,h0,h1,?_⟩
  intro ε hε
  obtain ⟨C,X₀,hc,bound⟩ := result ε hε
  refine ⟨C,X₀,hc,fun X hx => ?_⟩
  have he : (Finset.Icc 2 ⌊X⌋₊).filter (generates P) =
      (primesTo ⌊X⌋₊).filter (gen P) := by
    ext p
    simp only [primesTo,Finset.mem_filter]
    have eq : generates P p ↔ gen P p := Iff.rfl
    rw [eq]
    exact ⟨fun h => ⟨⟨h.1,h.2.choose⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]
  exact bound X hx
