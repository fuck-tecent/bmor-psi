import Mathlib

open Polynomial

-- In a domain Frobenius is injective and takes the expanded polynomial to a cube.
private lemma ogp09_domain {A : Type} [CommRing A] [CharP A 3] [IsDomain A]
    (q w : A[X]) :
    resultant (expand A 3 w) q (w.natDegree * 3) q.natDegree =
      resultant w (q.map (frobenius A 3)) w.natDegree q.natDegree := by
  by_cases hw : w = 0
  · subst w
    simp
  apply frobenius_inj A 3
  rw [← resultant_map_map, map_frobenius_expand, frobenius_def,
    Nat.mul_comm w.natDegree, ← natDegree_pow]
  exact resultant_pow_left _ _ _ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hw))
    natDegree_map_le

theorem Conjectures.Goldbach.Ogp09Collapse : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 3] (q w : Polynomial R),
    let u := w.comp (Polynomial.X^3)
    Polynomial.resultant u q u.natDegree q.natDegree =
    Polynomial.resultant w (q.map (frobenius R 3)) w.natDegree q.natDegree) := by
  intro R _ _ q w
  change resultant (expand R 3 w) q (expand R 3 w).natDegree q.natDegree = _
  rw [natDegree_expand]
  -- Lift both polynomials with their original degrees, then specialize the two determinants.
  let φ : MvPolynomial R (ZMod 3) →+* R :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 3) R) id
  have hφ : Function.Surjective φ := fun x ↦ ⟨.X x, by simp [φ, MvPolynomial.eval₂Hom]⟩
  obtain ⟨Q, hQ, dQ⟩ := exists_natDegree_eq_of_mem_lifts (Polynomial.map_surjective φ hφ q)
  obtain ⟨W, hW, dW⟩ := exists_natDegree_eq_of_mem_lifts (Polynomial.map_surjective φ hφ w)
  have hF : (Q.map (frobenius _ 3)).map φ = q.map (frobenius R 3) := by
    rw [← hQ, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun f ↦ Q.map f) (RingHom.ext fun x ↦ φ.map_frobenius 3 x)
  have h := congrArg φ (ogp09_domain Q W)
  rw [← resultant_map_map, ← resultant_map_map, map_expand, hF, dQ, dW, hQ, hW] at h
  exact h
