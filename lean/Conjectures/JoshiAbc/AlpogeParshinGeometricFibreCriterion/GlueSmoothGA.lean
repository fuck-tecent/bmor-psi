import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.GlueSmoothPC

/-! Pointwise descent of smoothness along a base change to a field. -/

open TensorProduct KaehlerDifferential

namespace ParshinFibre.Descent

set_option maxHeartbeats 1600000 in
theorem isSmoothAt_of_tensor_aux {R S K P : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Field K] [Algebra R K]
    [CommRing P] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [Algebra.FormallySmooth R P] [Module.Free P Ω[P⁄R]] [Module.Finite P Ω[P⁄R]]
    (hf₁ : Function.Surjective (algebraMap P S)) (h₂ : (RingHom.ker (algebraMap P S)).FG)
    (Q : Ideal (K ⊗[R] S)) [Q.IsPrime] (h : Algebra.IsSmoothAt K Q) :
    Algebra.IsSmoothAt R
      (Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom) := by
  letI : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P (K ⊗[R] P) := Algebra.TensorProduct.rightAlgebra
  let L := Q.ResidueField
  let Sp := K ⊗[R] S
  let Pp := K ⊗[R] P
  let φ : Pp →ₐ[K] Sp :=
    Algebra.TensorProduct.map (.id _ _) (IsScalarTower.toAlgHom R P S)
  let e₀ : Ω[Pp⁄K] ≃ₗ[Pp] Pp ⊗[P] Ω[P⁄R] :=
    (KaehlerDifferential.tensorKaehlerEquiv R K P Pp).symm
  have : Module.Free Pp Ω[Pp⁄K] := .of_equiv e₀.symm
  have : Module.Finite Pp Ω[Pp⁄K] := .of_surjective e₀.symm.toLinearMap e₀.symm.surjective
  let e₁ : RingHom.ker φ ≃ₗ[Pp] Pp ⊗[P] RingHom.ker (algebraMap P S) :=
    Algebra.kerTensorProductMapIdToAlgHomEquiv _ _ _ _ hf₁
  have h₁' : Function.Surjective φ := LinearMap.lTensor_surjective _ hf₁
  have h₂' : (RingHom.ker φ.toRingHom).FG := by
    suffices Module.Finite Pp (RingHom.ker φ) from (Submodule.fg_top _).mp this.1
    have : Module.Finite P (RingHom.ker (algebraMap P S)) := ⟨(Submodule.fg_top _).mpr h₂⟩
    exact .equiv e₁.symm
  algebraize [φ.toRingHom, (φ.toRingHom.comp (algebraMap P Pp)),
    (algebraMap Sp L).comp φ.toRingHom, (algebraMap Sp L).comp (algebraMap S Sp),
    ((algebraMap Sp L).comp (algebraMap S Sp)).comp (algebraMap P S)]
  have : IsScalarTower P S Sp := .of_algebraMap_eq fun x => by
    change φ (algebraMap P Pp x) = _
    rfl
  have : IsScalarTower P Pp Sp := .of_algebraMap_eq' rfl
  have : IsScalarTower S Sp L := .of_algebraMap_eq' rfl
  have : IsScalarTower P S L := .of_algebraMap_eq' rfl
  have : IsScalarTower P Pp L := .of_algebraMap_eq fun x => by
    change _ = algebraMap Sp L (algebraMap P Sp x)
    rw [IsScalarTower.algebraMap_apply P S Sp]
    rfl
  have hK := (isSmoothAt_iff_injective (R := K) (A := Sp) (P := Pp) (L := L) h₁' h₂' Q
    (Ideal.ker_algebraMap_residueField Q)).mp h
  have hqS : RingHom.ker (algebraMap S L) = Q.comap (algebraMap S Sp) := by
    rw [IsScalarTower.algebraMap_eq S Sp L, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
  refine (isSmoothAt_iff_injective (R := R) (A := S) (P := P) (L := L) hf₁ h₂ _ hqS).mpr ?_
  let eᵣ : L ⊗[Pp] Ω[Pp⁄K] ≃ₗ[L] L ⊗[P] Ω[P⁄R] :=
    AlgebraTensorModule.congr (.refl L L) e₀ ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange P Pp L L Ω[P⁄R]
  let eₗ : L ⊗[Pp] RingHom.ker φ ≃ₗ[L] L ⊗[P] RingHom.ker (algebraMap P S) :=
    AlgebraTensorModule.congr (.refl L L) e₁ ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange P Pp L L _
  have he₁ : ∀ y : RingHom.ker (algebraMap P S),
      ((e₁.symm (1 ⊗ₜ y) : RingHom.ker φ) : Pp) = (1 : K) ⊗ₜ (y : P) := by
    intro y
    rw [Algebra.TensorProduct.one_def]
    change (1 : K) ⊗ₜ ((1 : P) * (y : P)) = _
    rw [one_mul]
  convert (eᵣ.injective.comp hK).comp eₗ.symm.injective
  ext x
  induction x with
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
    exact (map_add (eᵣ.toLinearMap ∘ₗ cotangentComplexBaseChange K Sp Pp L ∘ₗ
      eₗ.symm.toLinearMap) x y).symm
  | tmul x y =>
  show _ = eᵣ (cotangentComplexBaseChange K Sp Pp L (eₗ.symm (x ⊗ₜ y)))
  have hl : eₗ.symm (x ⊗ₜ y) = x ⊗ₜ e₁.symm (1 ⊗ₜ y) := rfl
  rw [hl, cotangentComplexBaseChange_tmul]
  erw [cotangentComplexBaseChange_tmul]
  rw [map_smul, kerToTensor_apply, kerToTensor_apply]
  erw [he₁]
  simp only [eᵣ, e₀, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  erw [KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul]
  simp only [map_one, AlgebraTensorModule.cancelBaseChange_tmul]
  rw [one_smul]

theorem isSmoothAt_of_tensor {R S K : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S] [Field K] [Algebra R K]
    (Q : Ideal (K ⊗[R] S)) [Q.IsPrime] (h : Algebra.IsSmoothAt K Q) :
    Algebra.IsSmoothAt R
      (Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom) := by
  obtain ⟨n, f₀, hf₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  have h₂₀ := Algebra.FinitePresentation.ker_fG_of_surjective f₀ hf₀
  algebraize [f₀.toRingHom]
  have : IsScalarTower R (MvPolynomial (Fin n) R) S := .of_algebraMap_eq' f₀.comp_algebraMap.symm
  exact isSmoothAt_of_tensor_aux (P := MvPolynomial (Fin n) R) hf₀ h₂₀ Q h

end ParshinFibre.Descent
