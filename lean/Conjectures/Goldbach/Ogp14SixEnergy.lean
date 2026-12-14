import Mathlib
import Conjectures.Goldbach.Ogp14SixEnergy.Part10Density

open FiniteLevel Filter Topology SixEnergy
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Ogp14SixEnergy : (by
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
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), r = 6 →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    let S := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Filter.Tendsto (fun X => (((S X).filter (passes P m)).card : ℝ)/(S X).card) Filter.atTop (nhds (d m))) ∧
    Filter.Tendsto d Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ 1 ∧
    let hx := fun T : E.toAffine.Point => sSup {y : ℝ | ∃ (x z : ℚ) (h : E.toAffine.Nonsingular x z),
      T = WeierstrassCurve.Affine.Point.some x z h ∧ y = Real.log (max (x.num.natAbs : ℝ) x.den)}
    let ht := fun T : E.toAffine.Point => Filter.limUnder Filter.atTop (fun n : ℕ => hx ((2^n : ℕ) • T)/(2*4^n))
    let R := Matrix.det (Matrix.of fun i j => (ht (P i + P j) - ht (P i) - ht (P j))/2)
    let A := 1/(4*Real.sqrt 3)
    let m := sInf {v : ℝ | ∃ M : Matrix (Fin 6) (Fin 6) ℝ, |M.det| = 1 ∧
      v = ∑' z : Fin 6 → ℤ, ((∑ i, (M.mulVec (fun j => (z j : ℝ)) i)^2)^4)⁻¹}
    let B := Real.pi^3 * R^((1:ℝ)/6)/(8*m)
    (A^((2:ℝ)/5)*B^((3:ℝ)/5) < D → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c*((S X).card : ℝ) ≤ (((S X).filter (generates P)).card : ℝ))) := by
  classical
  intro W E generates E' passes hE hj r P hr hind S
  subst r
  obtain ⟨d,D,hd,hD,h0,h1⟩ :=
    Conjectures.Goldbach.Ogp14SieveLimit W hj 6 P (by decide) hind
  refine ⟨d,D,hd,hD,h0,h1,?_⟩
  intro hx ht R A m B hgap
  have hfixed : ∀ n, Tendsto (ratio (pass P n)) atTop (𝓝 (d n)) := by
    intro n
    refine (hd n).congr' (Eventually.of_forall fun X => ?_)
    unfold ratio primesTo
    congr 2
    apply congrArg Finset.card
    exact Finset.filter_congr fun _ _ => Iff.rfl
  obtain ⟨c,hc,N,hN⟩ := conclude P hj hind hfixed hD hgap
  refine ⟨c,hc,N,fun X hX => ?_⟩
  have he : (S X).filter (generates P) =
      (primesTo X).filter (SixEnergy.generates P) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  rw [he]
  exact hN X hX
