import Mathlib.RingTheory.RingHom.StandardSmooth

open MvPolynomial Algebra

namespace ParshinThickness.Surface

/- The polynomial re-presentation argument follows Mathlib's proof of
IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial (Christian Merten,
Apache 2.0), retaining the supplied coordinate indices. -/
theorem etale_selected {A S ι σ κ : Type} [CommRing A] [CommRing S] [Algebra A S]
    [Finite ι] [Finite σ] [Finite κ] (P : SubmersivePresentation A S ι σ)
    (e₀ : σ ⊕ κ ≃ ι) (h₀ : ∀ i, e₀ (.inl i) = P.map i) :
    (aeval (R := A) (fun k => P.val (e₀ (.inr k)))).Etale := by
  classical
  let := Fintype.ofFinite
  let e : MvPolynomial σ (MvPolynomial κ A) ≃ₐ[A] P.Ring :=
    (MvPolynomial.sumAlgEquiv A _ _).symm.trans (MvPolynomial.renameEquiv _ e₀)
  let φ := e.toAlgHom.comp (IsScalarTower.toAlgHom _ (MvPolynomial κ A) _)
  algebraize [φ.toRingHom, (algebraMap P.Ring S).comp φ.toRingHom]
  have := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower A (MvPolynomial κ A) S := .to₁₂₄ _ _ P.Ring _
  have coord : (aeval (R := A) (fun k => P.val (e₀ (.inr k)))).toRingHom =
      algebraMap (MvPolynomial κ A) S := by
    ext x
    · simp [IsScalarTower.algebraMap_eq A (MvPolynomial κ A) S]
    · simp [@RingHom.algebraMap_toAlgebra (MvPolynomial κ A) S, φ, e, P.algebraMap_apply]
  change (aeval (R := A) (fun k => P.val (e₀ (.inr k)))).toRingHom.Etale
  rw [coord]
  have H : (aeval fun x ↦ (algebraMap P.Ring S) (e (X x))).toRingHom =
      (algebraMap P.Ring S).comp e.toRingHom := by
    ext
    · simp [e, IsScalarTower.algebraMap_eq A (MvPolynomial κ A) S]
    · simp [e, @RingHom.algebraMap_toAlgebra (MvPolynomial κ A) S, φ]
    · simp [e]
  let P' : PreSubmersivePresentation (MvPolynomial κ A) S σ σ :=
    { toGenerators := .ofSurjective (algebraMap _ _ <| e <| .X ·) <| by
        convert P.algebraMap_surjective.comp e.surjective
        congrm $H
      relation := e.symm ∘ P.relation
      span_range_relation_eq_ker := by
        rw [Set.range_comp, ← AlgEquiv.coe_toRingEquiv e.symm, AlgEquiv.symm_toRingEquiv,
          ← Ideal.map_span, P.span_range_relation_eq_ker, Ideal.map_symm]
        exact congr(RingHom.ker $H).symm
      map := id
      map_inj := Function.injective_id }
  let Q : SubmersivePresentation (MvPolynomial κ A) S σ σ :=
    { __ := P'
      jacobian_isUnit := by
        suffices eqj : P'.jacobian = P.jacobian by rw [eqj]; exact P.jacobian_isUnit
        rw [P'.jacobian_eq_jacobiMatrix_det, P.jacobian_eq_jacobiMatrix_det,
          RingHom.map_det, RingHom.map_det]
        congr 1
        ext i j
        trans algebraMap P.Ring S (e ((e.symm (P.relation j)).pderiv i))
        · change algebraMap P'.Ring S (P'.jacobiMatrix i j) = _
          rw [P'.algebraMap_apply, PreSubmersivePresentation.jacobiMatrix_apply]
          exact DFunLike.congr_fun H ((e.symm (P.relation j)).pderiv i)
        suffices e ((e.symm (P.relation j)).pderiv i) = (P.relation j).pderiv (P.map i) by
          simp [PreSubmersivePresentation.jacobiMatrix_apply, this]
        simp [e, ← MvPolynomial.pderiv_rename e₀.injective, h₀] }
  exact RingHom.etale_algebraMap.mpr (Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
    ⟨_, _, _, inferInstance, Q, by simp [Presentation.dimension]⟩)

end ParshinThickness.Surface
