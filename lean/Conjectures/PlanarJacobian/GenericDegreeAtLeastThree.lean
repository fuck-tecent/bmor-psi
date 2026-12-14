import Mathlib

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.PlanarJacobian.GenericDegreeAtLeastThree : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let L := FractionRing A
    let imageField : (Fin 2 → A) → IntermediateField k L := fun F =>
      IntermediateField.adjoin k (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
    (∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) →
      IsGalois (imageField F) L → Inv F) →
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
      ∀ [FiniteDimensional (imageField F) L],
        ¬ IsGalois (imageField F) L ∧ 3 ≤ Module.finrank (imageField F) L) := by
  classical
  have bound (K E : Type _) [Field K] [Field E] [Algebra K E] [CharZero K]
      [FiniteDimensional K E] (ng : ¬ IsGalois K E) : 3 ≤ Module.finrank K E := by
    letI : Module.Free K E := Module.Free.of_divisionRing K E
    have hp := Module.finrank_pos (R := K) (M := E)
    by_contra! h
    have cases : Module.finrank K E = 1 ∨ Module.finrank K E = 2 := by omega
    apply ng
    rcases cases with h1 | h2
    · first
      | obtain ⟨e⟩ := (Module.nonempty_algEquiv_iff_finrank_eq_one).2 h1
        first | exact IsGalois.of_algEquiv e.symm | exact IsGalois.of_algEquiv e
      | obtain ⟨e⟩ := (nonempty_algEquiv_iff_finrank_eq_one).2 h1
        first | exact IsGalois.of_algEquiv e.symm | exact IsGalois.of_algEquiv e
    · letI : Algebra.IsQuadraticExtension K E := ⟨h2⟩
      letI : PerfectField K := PerfectField.ofCharZero
      letI : Algebra.IsAlgebraic K E := ⟨fun x => (IsIntegral.of_finite K x).isAlgebraic⟩
      letI : Algebra.IsSeparable K E := Algebra.IsAlgebraic.isSeparable_of_perfectField
      exact Algebra.IsQuadraticExtension.isGalois K E
  intro k A X J Inv L imageField crit F hJ hn hfd
  have ng : ¬ IsGalois (imageField F) L := fun hg => hn (crit F hJ hg)
  exact ⟨ng, bound (imageField F) L ng⟩
