import Conjectures.Goldbach.Ogp14SecondUnion14.LineProduct

open Conjectures.Goldbach.Ogp14SecondUnion14_aux

theorem Conjectures.Goldbach.Ogp14SecondUnion14 : (by
  classical
  exact
    let W : WeierstrassCurve ℤ := ⟨0,0,1,-1387,68046⟩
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
    let xy : Fin 7 → ℚ × ℚ := ![(-49, 135),(-47, 171),(-44, 209),(-16, 293),(13, 228),(21, 219),(43, 296)]
    ∀ P : Fin 7 → E.toAffine.Point, (∀ i, ∃ h : E.toAffine.Nonsingular (xy i).1 (xy i).2,
     P i = WeierstrassCurve.Affine.Point.some _ _ h) →
    ∀ T : Finset ℤ, T.card = 14 → 
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter Nat.Prime
    c * S.card ≤ ((S.filter (fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 7, t^i.val • P i) p)).card : ℝ)) := by
  classical
  intro _ _ _ _ pts hp params size
  have reduction := reduction_of_tests frobenius_tests
  have serre := serre_of_full full_image
  have images := large_of_serre reduction serre
  obtain ⟨mass,pos,start,bound⟩ := density_of_inputs (pts := pts) (params := params) hp size
    (positive_of_block (initial_of_inputs reduction serre pts hp params))
    (fun param _ => witness_of_layers (affine_layers reduction images hp param))
    (orders_of_orbits (orbits_of_linear (linear_layers reduction images)))
  refine ⟨mass,pos,start,fun limit high => (bound limit high).trans_eq ?_⟩
  apply congrArg (fun set : Finset ℕ => (set.card : ℝ))
  ext prime
  rw [Finset.mem_filter,Finset.mem_filter]
  exact Iff.rfl
