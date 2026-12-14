import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book008Density

-- Catalan.Density.RootCoordinateAction
section
noncomputable section
namespace Catalan.Kummer
variable (L : Type*) [Field L] (n : ℕ) [NeZero n]
variable (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ n)

lemma rootsOfUnityCoordinate_aut (σ : L ≃+* L) (u : rootsOfUnity n L) :
    rootsOfUnityCoordinate L n ζ hζ
      (Additive.ofMul (σ.toMulEquiv.restrictRootsOfUnity n u)) =
      rootsOfUnityCoordinate L n ζ hζ
        (Additive.ofMul (σ.toMulEquiv.restrictRootsOfUnity n
          (Additive.toMul ((rootsOfUnityCoordinate L n ζ hζ).symm 1)))) *
      rootsOfUnityCoordinate L n ζ hζ (Additive.ofMul u) := by
  let e := rootsOfUnityCoordinate L n ζ hζ
  let f : ZMod n →+ ZMod n := e.toAddMonoidHom.comp
    ((σ.toMulEquiv.restrictRootsOfUnity n).toAdditive.toAddMonoidHom.comp
      e.symm.toAddMonoidHom)
  have hf (a : ZMod n) : f a = f 1 * a := by
    have h := (f.toZModLinearMap n).map_smul a (1 : ZMod n)
    simpa only [AddMonoidHom.coe_toZModLinearMap, smul_eq_mul, mul_one, mul_comm]
      using h
  have h := hf (e (Additive.ofMul u))
  simpa [f] using h

end Catalan.Kummer
end
end


-- Catalan.Density.RootCharacter
section
noncomputable section
namespace Catalan.Kummer
variable (L : Type*) [Field L] (n : ℕ) [NeZero n]
variable (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ n)

def rootCoordinateScalar (σ : L ≃+* L) : ZMod n :=
  rootsOfUnityCoordinate L n ζ hζ
    (Additive.ofMul (σ.toMulEquiv.restrictRootsOfUnity n
      (Additive.toMul ((rootsOfUnityCoordinate L n ζ hζ).symm 1))))

lemma rootCoordinateScalar_one :
    rootCoordinateScalar L n ζ hζ (RingEquiv.refl L) = 1 := by
  let e := rootsOfUnityCoordinate L n ζ hζ
  change e (e.symm 1) = 1
  exact e.apply_symm_apply _

lemma rootCoordinateScalar_trans (σ τ : L ≃+* L) :
    rootCoordinateScalar L n ζ hζ (σ.trans τ) =
      rootCoordinateScalar L n ζ hζ σ * rootCoordinateScalar L n ζ hζ τ := by
  let e := rootsOfUnityCoordinate L n ζ hζ
  let u : rootsOfUnity n L := Additive.toMul (e.symm 1)
  have htrans :
      (σ.trans τ).toMulEquiv.restrictRootsOfUnity n u =
        τ.toMulEquiv.restrictRootsOfUnity n
          (σ.toMulEquiv.restrictRootsOfUnity n u) := by
    apply Subtype.ext
    rfl
  have h := rootsOfUnityCoordinate_aut L n ζ hζ τ
    (σ.toMulEquiv.restrictRootsOfUnity n u)
  have h' :
      e (Additive.ofMul
          (τ.toMulEquiv.restrictRootsOfUnity n
            (σ.toMulEquiv.restrictRootsOfUnity n u))) =
        e (Additive.ofMul
            (τ.toMulEquiv.restrictRootsOfUnity n u)) *
          e (Additive.ofMul (σ.toMulEquiv.restrictRootsOfUnity n u)) := by
    simpa [e, u] using h
  change e (Additive.ofMul ((σ.trans τ).toMulEquiv.restrictRootsOfUnity n u)) =
    e (Additive.ofMul (σ.toMulEquiv.restrictRootsOfUnity n u)) *
      e (Additive.ofMul (τ.toMulEquiv.restrictRootsOfUnity n u))
  rw [htrans, h']
  ring

lemma isUnit_rootCoordinateScalar (σ : L ≃+* L) :
    IsUnit (rootCoordinateScalar L n ζ hζ σ) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨rootCoordinateScalar L n ζ hζ σ.symm, ?_⟩
  rw [← rootCoordinateScalar_trans L n ζ hζ σ σ.symm,
    show σ.trans σ.symm = RingEquiv.refl L from RingEquiv.symm_trans_self σ.symm,
    rootCoordinateScalar_one]

end Catalan.Kummer
end
end


-- Catalan.Density.KummerCovariance
section
open NumberField
noncomputable section
namespace Catalan.A3
open UnitQuotient
variable (p q : ℕ) [Fact q.Prime]

def cyclotomicScalar (σ : Msub p q ≃ₐ[ℚ] Msub p q) : ZMod q :=
  Kummer.rootCoordinateScalar (Msub p q) q (kummerZetaUnitM p q)
    (kummerZetaUnitM_spec p q) σ.toRingEquiv

lemma cyclotomicScalar_isUnit (σ : Msub p q ≃ₐ[ℚ] Msub p q) :
    IsUnit (cyclotomicScalar p q σ) :=
  Kummer.isUnit_rootCoordinateScalar (Msub p q) q (kummerZetaUnitM p q)
    (kummerZetaUnitM_spec p q) σ.toRingEquiv

lemma cyclotomicScalar_ne_zero (σ : Msub p q ≃ₐ[ℚ] Msub p q) :
    cyclotomicScalar p q σ ≠ 0 := (cyclotomicScalar_isUnit p q σ).ne_zero

lemma kummerValue_conjugate (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (τ : Msub p q ≃ₐ[Bsub p q] Msub p q) (u : (𝓞 (F p))ˣ) :
    kummerValue p q (conjugateKummer p q hp σ τ) u =
      σ.toRingEquiv.toMulEquiv.restrictRootsOfUnity q
        (kummerValue p q τ (Circular.unitAction p (F p) (restrictToF p q hp σ)⁻¹ u)) := by
  let hq := (Fact.out : q.Prime).pos
  let v := Circular.unitAction p (F p) (restrictToF p q hp σ)⁻¹ u
  have hpow : (σ⁻¹ (unitRoot p q hq u)) ^ q = unitRoot p q hq v ^ q := by
    rw [← map_pow, unitRoot_pow, unitRoot_pow, restrictToF_unitAction,
      restrictToF_inv]
  have hr := Kummer.root_ratio_independent (Bsub p q) (Msub p q) q
    (kummerZeta p q) (kummerZeta_spec p q hq) τ
    (σ⁻¹ (unitRoot p q hq u)) (unitRoot p q hq v)
    ((map_ne_zero σ⁻¹).2 (unitRoot_ne_zero p q hq u)) (unitRoot_ne_zero p q hq v) hpow
  have heq : σ (τ (σ⁻¹ (unitRoot p q hq u))) / unitRoot p q hq u =
      σ (τ (unitRoot p q hq v) / unitRoot p q hq v) := by
    calc
      _ = σ (τ (σ⁻¹ (unitRoot p q hq u)) / (σ⁻¹ (unitRoot p q hq u))) := by
        rw [map_div₀]
        simp
      _ = _ := congrArg σ hr
  apply Subtype.ext
  apply Units.ext
  exact heq

lemma kummerFunctional_conjugate_apply (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (τ : Msub p q ≃ₐ[Bsub p q] Msub p q) (z : PowerQuotient (𝓞 (F p))ˣ q) :
    kummerFunctional p q (conjugateKummer p q hp σ τ) z =
      cyclotomicScalar p q σ * kummerFunctional p q τ
        (UnitModule.unitRepresentation p (F p) q (restrictToF p q hp σ)⁻¹ z) := by
  induction z using QuotientGroup.induction_on with
  | _ u =>
    change kummerCoordinate p q (Additive.ofMul (kummerValue p q (conjugateKummer p q hp σ τ) u)) =
      cyclotomicScalar p q σ * kummerCoordinate p q
        (Additive.ofMul (kummerValue p q τ
          (Circular.unitAction p (F p) (restrictToF p q hp σ)⁻¹ u)))
    rw [kummerValue_conjugate]
    exact Kummer.rootsOfUnityCoordinate_aut (Msub p q) q (kummerZetaUnitM p q)
      (kummerZetaUnitM_spec p q) σ.toRingEquiv _

lemma kummerFunctional_conjugate (hp : 0 < p) (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (τ : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    kummerFunctional p q (conjugateKummer p q hp σ τ) =
      cyclotomicScalar p q σ •
        ((UnitModule.unitRepresentation p (F p) q).dual (restrictToF p q hp σ)
          (kummerFunctional p q τ)) := by
  apply LinearMap.ext
  intro z
  exact kummerFunctional_conjugate_apply p q hp σ τ z

lemma commuting_kummerFunctional_eigen (hp : 0 < p)
    (σ : Msub p q ≃ₐ[ℚ] Msub p q) (τ : Msub p q ≃ₐ[Bsub p q] Msub p q)
    (h : σ * τ.restrictScalars ℚ = τ.restrictScalars ℚ * σ) :
    (UnitModule.unitRepresentation p (F p) q).dual (restrictToF p q hp σ)
      (kummerFunctional p q τ) =
        (cyclotomicScalar p q σ)⁻¹ • kummerFunctional p q τ := by
  have hc := kummerFunctional_conjugate p q hp σ τ
  rw [conjugateKummer_eq_self_of_commute p q hp σ τ h] at hc
  calc
    _ = (cyclotomicScalar p q σ)⁻¹ •
        (cyclotomicScalar p q σ •
          ((UnitModule.unitRepresentation p (F p) q).dual (restrictToF p q hp σ)
            (kummerFunctional p q τ))) := by
      rw [smul_smul, inv_mul_cancel₀ (cyclotomicScalar_ne_zero p q σ), one_smul]
    _ = _ := congrArg (fun f => (cyclotomicScalar p q σ)⁻¹ • f) hc.symm

end Catalan.A3
end
end


-- Catalan.Density.ScalarFixed
section
noncomputable section
namespace Catalan.Kummer
variable (L : Type*) [Field L] (n : ℕ) [NeZero n]
variable (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ n)

lemma rootCoordinateScalar_eq_one_iff (σ : L ≃+* L) :
    rootCoordinateScalar L n ζ hζ σ = 1 ↔ σ (ζ : L) = (ζ : L) := by
  let e := rootsOfUnityCoordinate L n ζ hζ
  let u : rootsOfUnity n L := Additive.toMul (e.symm 1)
  have hu : (u : Lˣ) = ζ := by
    simpa only [Nat.cast_one, pow_one] using
      rootsOfUnityCoordinate_symm_nat L n ζ hζ 1
  change e (Additive.ofMul (σ.toMulEquiv.restrictRootsOfUnity n u)) = 1 ↔ _
  rw [← e.apply_symm_apply 1, e.injective.eq_iff]
  change σ.toMulEquiv.restrictRootsOfUnity n u = u ↔ _
  rw [Subtype.ext_iff, Units.ext_iff]
  change σ ((u : Lˣ) : L) = ((u : Lˣ) : L) ↔ _
  rw [hu]

end Catalan.Kummer
end
end


-- Catalan.Density.BaseFixing
section
noncomputable section
namespace Catalan.A3
variable (p q : ℕ)

lemma fixes_B_of_restrictToF_eq_one_of_zeta_fixed (hp : 0 < p)
    (σ : Msub p q ≃ₐ[ℚ] Msub p q)
    (hF : restrictToF p q hp σ = 1)
    (hζ : σ (kummerZetaM p q) = kummerZetaM p q) :
    ∀ b : Bsub p q, σ (algebraMap (Bsub p q) (Msub p q) b) =
      algebraMap (Bsub p q) (Msub p q) b := by
  have hFmap (a : F p) : σ (algebraMap (F p) (Msub p q) a) =
      algebraMap (F p) (Msub p q) a := by
    rw [← restrictToF_commutes p q hp σ a, hF]
    rfl
  let φ : Bsub p q →ₐ[F p] Msub p q :=
    { toRingHom := σ.toRingHom.comp (algebraMap (Bsub p q) (Msub p q))
      commutes' a := by
        change σ (algebraMap (Bsub p q) (Msub p q)
          (algebraMap (F p) (Bsub p q) a)) = algebraMap (F p) (Msub p q) a
        rw [← IsScalarTower.algebraMap_apply, hFmap] }
  let ψ : Bsub p q →ₐ[F p] Msub p q :=
    IsScalarTower.toAlgHom (F p) (Bsub p q) (Msub p q)
  have hζmap : algebraMap (Bsub p q) (Msub p q) (kummerZeta p q) =
      kummerZetaM p q := by
    apply Subtype.ext
    exact algebraMap_Bsub_Msub_coe p q (kummerZeta p q)
  have hφ : φ = ψ := by
    apply IntermediateField.adjoin_algHom_ext (F p)
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change σ (algebraMap (Bsub p q) (Msub p q) (kummerZeta p q)) =
      algebraMap (Bsub p q) (Msub p q) (kummerZeta p q)
    rw [hζmap]
    exact hζ
  intro b
  exact DFunLike.congr_fun hφ b

variable [Fact q.Prime]

lemma cyclotomicScalar_eq_one_iff (σ : Msub p q ≃ₐ[ℚ] Msub p q) :
    cyclotomicScalar p q σ = 1 ↔ σ (kummerZetaM p q) = kummerZetaM p q := by
  exact Kummer.rootCoordinateScalar_eq_one_iff (Msub p q) q (kummerZetaUnitM p q)
    (kummerZetaUnitM_spec p q) σ.toRingEquiv

lemma abs_pow_eq_one_of_restrictToF_eq_one_of_scalar_eq_one (hp : 0 < p)
    (σ : Msub p q ≃ₐ[ℚ] Msub p q) (hF : restrictToF p q hp σ = 1)
    (hχ : cyclotomicScalar p q σ = 1) : σ ^ q = 1 := by
  let τ : Msub p q ≃ₐ[Bsub p q] Msub p q :=
    { toRingEquiv := σ.toRingEquiv
      commutes' := fixes_B_of_restrictToF_eq_one_of_zeta_fixed p q hp σ hF
        ((cyclotomicScalar_eq_one_iff p q σ).mp hχ) }
  have hτ : τ.restrictScalars ℚ = σ := by
    ext x
    rfl
  have h := congrArg (AlgEquiv.restrictScalarsHom ℚ) (kummerGal_pow_eq_one p q τ)
  simpa only [map_pow, map_one, AlgEquiv.restrictScalarsHom_apply, hτ] using h

end Catalan.A3
end
end


-- Catalan.Density.MCentralizer
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma exists_kummer_centralizer_element (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2) :
    ∃ τ : Msub p q ≃ₐ[Bsub p q] Msub p q,
      τ ≠ 1 ∧ τ ^ q = 1 ∧
      ∀ σ : Msub p q ≃ₐ[ℚ] Msub p q,
        σ * τ.restrictScalars ℚ = τ.restrictScalars ℚ * σ →
          (∀ b : Bsub p q, σ (algebraMap (Bsub p q) (Msub p q) b) =
            algebraMap (Bsub p q) (Msub p q) b) ∧ σ ^ q = 1 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : p ≠ 2 := by omega
  have instCyclicF : IsCyclic (G p (F p)) := gal_F_cyclic p Fact.out
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G p (F p))
  have horder : orderOf γ = (p - 1) / 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, card_gal_F p Fact.out hp2]
  obtain ⟨f, hf0, _, hrig⟩ := F_unit_dual_projective_generator p q hp7 hq2 hdegree γ hγ
  obtain ⟨τ, hτ⟩ := exists_kummer_aut_of_functional p q f
  refine ⟨τ, ?_, kummerGal_pow_eq_one p q τ, ?_⟩
  · intro heq
    rw [heq, kummerFunctional_one] at hτ
    exact hf0 hτ.symm
  · intro σ hcomm
    obtain ⟨k, hk, hkpow⟩ := Finset.mem_image.mp
      ((mem_zpowers_iff_mem_range_orderOf).mp (hγ (restrictToF p q hp σ)))
    have hkn : k < (p - 1) / 2 := by
      rw [Finset.mem_range, horder] at hk
      exact hk
    have heigen := commuting_kummerFunctional_eigen p q hp σ τ hcomm
    rw [hτ, ← hkpow, map_pow] at heigen
    obtain ⟨hk0, hscalar⟩ := hrig k hkn (cyclotomicScalar p q σ)⁻¹ heigen
    have hF : restrictToF p q hp σ = 1 := by rw [← hkpow, hk0, pow_zero]
    have hχ : cyclotomicScalar p q σ = 1 := inv_eq_one.mp hscalar
    exact ⟨fixes_B_of_restrictToF_eq_one_of_zeta_fixed p q hp σ hF
      ((cyclotomicScalar_eq_one_iff p q σ).mp hχ),
      abs_pow_eq_one_of_restrictToF_eq_one_of_scalar_eq_one p q hp σ hF hχ⟩

end Catalan.A3
end
end


-- Catalan.Density.TTower
section
noncomputable section
namespace Catalan.A3

private theorem inclusion_T_coe {k L : Type*} [Field k] [Field L] [Algebra k L]
    {E D : IntermediateField k L} (h : E ≤ D) (b : E) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ((algebraMap E D b : D) : L) = (b : L) := rfl

private theorem inclusion_T_scalarTower {k L : Type*} [Field k] [Field L] [Algebra k L]
    {E D : IntermediateField k L} (h : E ≤ D) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsScalarTower E D L := by
  let instInclusion : Algebra E D := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

instance instAlgebraHsubT (p q : ℕ) : Algebra (Hsub p q) (T p q) :=
  (IntermediateField.inclusion (show Hsub p q ≤ Tsub p q from le_sup_left)).toRingHom.toAlgebra

instance instModuleHsubT (p q : ℕ) : Module (Hsub p q) (T p q) :=
  (instAlgebraHsubT p q).toModule

instance instAlgebraMsubT (p q : ℕ) : Algebra (Msub p q) (T p q) :=
  (IntermediateField.inclusion (show Msub p q ≤ Tsub p q from le_sup_right)).toRingHom.toAlgebra

instance instModuleMsubT (p q : ℕ) : Module (Msub p q) (T p q) :=
  (instAlgebraMsubT p q).toModule

instance instAlgebraBsubT (p q : ℕ) : Algebra (Bsub p q) (T p q) :=
  (IntermediateField.inclusion (show Bsub p q ≤ Tsub p q from
    (show Bsub p q ≤ Msub p q from le_sup_left).trans le_sup_right)).toRingHom.toAlgebra

instance instModuleBsubT (p q : ℕ) : Module (Bsub p q) (T p q) :=
  (instAlgebraBsubT p q).toModule

instance instScalarTowerFHsubT (p q : ℕ) : IsScalarTower (F p) (Hsub p q) (T p q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instScalarTowerFMsubT (p q : ℕ) : IsScalarTower (F p) (Msub p q) (T p q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instScalarTowerFBsubT (p q : ℕ) : IsScalarTower (F p) (Bsub p q) (T p q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instScalarTowerBsubMsubT (p q : ℕ) : IsScalarTower (Bsub p q) (Msub p q) (T p q) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance instScalarTowerHsubTOmega (p q : ℕ) : IsScalarTower (Hsub p q) (T p q) Omega :=
  inclusion_T_scalarTower (show Hsub p q ≤ Tsub p q from le_sup_left)

instance instScalarTowerMsubTOmega (p q : ℕ) : IsScalarTower (Msub p q) (T p q) Omega :=
  inclusion_T_scalarTower (show Msub p q ≤ Tsub p q from le_sup_right)

instance instScalarTowerBsubTOmega (p q : ℕ) : IsScalarTower (Bsub p q) (T p q) Omega :=
  inclusion_T_scalarTower (show Bsub p q ≤ Tsub p q from
    (show Bsub p q ≤ Msub p q from le_sup_left).trans le_sup_right)

lemma algebraMap_Hsub_T_coe (p q : ℕ) (x : Hsub p q) :
    ((algebraMap (Hsub p q) (T p q) x : T p q) : Omega) = (x : Omega) :=
  inclusion_T_coe (show Hsub p q ≤ Tsub p q from le_sup_left) x

lemma algebraMap_Msub_T_coe (p q : ℕ) (x : Msub p q) :
    ((algebraMap (Msub p q) (T p q) x : T p q) : Omega) = (x : Omega) :=
  inclusion_T_coe (show Msub p q ≤ Tsub p q from le_sup_right) x

lemma algebraMap_Bsub_T_coe (p q : ℕ) (x : Bsub p q) :
    ((algebraMap (Bsub p q) (T p q) x : T p q) : Omega) = (x : Omega) :=
  inclusion_T_coe (show Bsub p q ≤ Tsub p q from
    (show Bsub p q ≤ Msub p q from le_sup_left).trans le_sup_right) x

lemma isGalois_Tsub_over_F (p q : ℕ) (hq : 0 < q) : IsGalois (F p) (T p q) := by
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instGaloisM : IsGalois (F p) (Msub p q) := isGalois_Msub p q hq
  have instNormalT : Normal (F p) (T p q) :=
    @IntermediateField.normal_sup (F p) Omega _ _ _ (Hsub p q) (Msub p q)
      instGaloisH.to_normal instGaloisM.to_normal
  exact {}

lemma isGalois_Tsub_over_B (p q : ℕ) (hq : 0 < q) : IsGalois (Bsub p q) (T p q) := by
  have instGaloisT : IsGalois (F p) (T p q) := isGalois_Tsub_over_F p q hq
  exact IsGalois.tower_top_of_isGalois (F p) (Bsub p q) (T p q)

end Catalan.A3
end
end


-- Catalan.Density.TRelative
section
noncomputable section
namespace Catalan.A3

private lemma T_algEquiv_ext (p q : ℕ)
    (σ τ : T p q ≃ₐ[Bsub p q] T p q)
    (hH : ∀ x : Hsub p q, σ (algebraMap (Hsub p q) (T p q) x) =
      τ (algebraMap (Hsub p q) (T p q) x))
    (hM : ∀ x : Msub p q, σ (algebraMap (Msub p q) (T p q) x) =
      τ (algebraMap (Msub p q) (T p q) x)) : σ = τ := by
  have h := FieldTower.sup_algHom_ext (F p) Omega (T p q) (Hsub p q) (Msub p q)
    (σ.toAlgHom.restrictScalars (F p)) (τ.toAlgHom.restrictScalars (F p)) hH hM
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun h x

lemma T_gal_pow_eq_one (p q : ℕ) [Fact q.Prime]
    (σ : T p q ≃ₐ[Bsub p q] T p q) : σ ^ q = 1 := by
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instGaloisM : IsGalois (Bsub p q) (Msub p q) :=
    isGalois_Msub_over_B p q (Fact.out : q.Prime).pos
  let rH : (T p q ≃ₐ[Bsub p q] T p q) →* (Hsub p q ≃ₐ[F p] Hsub p q) :=
    (AlgEquiv.restrictNormalHom (Hsub p q)).comp (AlgEquiv.restrictScalarsHom (F p))
  let rM : (T p q ≃ₐ[Bsub p q] T p q) →* (Msub p q ≃ₐ[Bsub p q] Msub p q) :=
    AlgEquiv.restrictNormalHom (Msub p q)
  have hH : rH (σ ^ q) = 1 := by
    rw [map_pow]
    exact Hsub_gal_pow_eq_one p q (rH σ)
  have hM : rM (σ ^ q) = 1 := by
    rw [map_pow]
    exact kummerGal_pow_eq_one p q (rM σ)
  apply T_algEquiv_ext p q (σ ^ q) 1
  · intro x
    have h := ((σ ^ q).restrictScalars (F p)).restrictNormal_commutes (Hsub p q) x
    change algebraMap (Hsub p q) (T p q) (rH (σ ^ q) x) =
      (σ ^ q) (algebraMap (Hsub p q) (T p q) x) at h
    rw [hH] at h
    exact h.symm
  · intro x
    have h := (σ ^ q).restrictNormal_commutes (Msub p q) x
    change algebraMap (Msub p q) (T p q) (rM (σ ^ q) x) =
      (σ ^ q) (algebraMap (Msub p q) (T p q) x) at h
    rw [hM] at h
    exact h.symm

lemma T_gal_mul_comm (p q : ℕ) [Fact q.Prime]
    (σ τ : T p q ≃ₐ[Bsub p q] T p q) : σ * τ = τ * σ := by
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  have instGaloisM : IsGalois (Bsub p q) (Msub p q) :=
    isGalois_Msub_over_B p q (Fact.out : q.Prime).pos
  let instKummerComm : CommGroup (Msub p q ≃ₐ[Bsub p q] Msub p q) :=
    kummerGalCommGroup p q
  let rH : (T p q ≃ₐ[Bsub p q] T p q) →* (Hsub p q ≃ₐ[F p] Hsub p q) :=
    (AlgEquiv.restrictNormalHom (Hsub p q)).comp (AlgEquiv.restrictScalarsHom (F p))
  let rM : (T p q ≃ₐ[Bsub p q] T p q) →* (Msub p q ≃ₐ[Bsub p q] Msub p q) :=
    AlgEquiv.restrictNormalHom (Msub p q)
  have hH : rH (σ * τ) = rH (τ * σ) := by
    rw [map_mul, map_mul]
    exact Hsub_gal_mul_comm p q (rH σ) (rH τ)
  have hM : rM (σ * τ) = rM (τ * σ) := by
    rw [map_mul, map_mul, mul_comm]
  apply T_algEquiv_ext p q (σ * τ) (τ * σ)
  · intro x
    calc
      (σ * τ) (algebraMap (Hsub p q) (T p q) x) =
          algebraMap (Hsub p q) (T p q) (rH (σ * τ) x) :=
        (((σ * τ).restrictScalars (F p)).restrictNormal_commutes (Hsub p q) x).symm
      _ = algebraMap (Hsub p q) (T p q) (rH (τ * σ) x) := by rw [hH]
      _ = (τ * σ) (algebraMap (Hsub p q) (T p q) x) :=
        ((τ * σ).restrictScalars (F p)).restrictNormal_commutes (Hsub p q) x
  · intro x
    calc
      (σ * τ) (algebraMap (Msub p q) (T p q) x) =
          algebraMap (Msub p q) (T p q) (rM (σ * τ) x) :=
        ((σ * τ).restrictNormal_commutes (Msub p q) x).symm
      _ = algebraMap (Msub p q) (T p q) (rM (τ * σ) x) := by rw [hM]
      _ = (τ * σ) (algebraMap (Msub p q) (T p q) x) :=
        (τ * σ).restrictNormal_commutes (Msub p q) x

lemma exists_T_lift (p q : ℕ) (hq : 0 < q)
    (τ : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    ∃ σ : T p q ≃ₐ[Bsub p q] T p q,
      ∀ x : Msub p q,
        σ (algebraMap (Msub p q) (T p q) x) =
          algebraMap (Msub p q) (T p q) (τ x) := by
  have instGaloisM : IsGalois (Bsub p q) (Msub p q) := isGalois_Msub_over_B p q hq
  have instGaloisT : IsGalois (Bsub p q) (T p q) := isGalois_Tsub_over_B p q hq
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective
    (F := Bsub p q) (K₁ := Msub p q) (E := T p q) τ
  refine ⟨σ, ?_⟩
  intro x
  have h := σ.restrictNormal_commutes (Msub p q) x
  change algebraMap (Msub p q) (T p q) ((AlgEquiv.restrictNormalHom (Msub p q)) σ x) =
    σ (algebraMap (Msub p q) (T p q) x) at h
  rw [hσ] at h
  exact h.symm

end Catalan.A3
end
end


-- Catalan.Density.GaloisModules
section
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]

abbrev TGalCommGroup : CommGroup (T p q ≃ₐ[Bsub p q] T p q) :=
  { (inferInstance : Group (T p q ≃ₐ[Bsub p q] T p q)) with
    mul_comm := T_gal_mul_comm p q }

abbrev HGalCommGroup : CommGroup (Hsub p q ≃ₐ[F p] Hsub p q) :=
  { (inferInstance : Group (Hsub p q ≃ₐ[F p] Hsub p q)) with
    mul_comm := Hsub_gal_mul_comm p q }

noncomputable local instance instanceGaloisModules1TGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(Catalan.A3.T p q/↥(Catalan.A3.Bsub p q)) := @TGalCommGroup

noncomputable local instance instanceGaloisModules2HGalCommGroup :
    (p q : ℕ) → CommGroup Gal(↥(Catalan.A3.Hsub p q)/Catalan.A3.F p) := @HGalCommGroup

noncomputable local instance instanceGaloisModules3KummerGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q)) := @kummerGalCommGroup


abbrev TGalModule : Module (ZMod q) (Additive (T p q ≃ₐ[Bsub p q] T p q)) :=
  AddCommGroup.zmodModule (fun sigma => by
    change (Additive.toMul sigma) ^ q = 1
    exact T_gal_pow_eq_one p q _)

abbrev HGalModule : Module (ZMod q) (Additive (Hsub p q ≃ₐ[F p] Hsub p q)) :=
  AddCommGroup.zmodModule (fun sigma => by
    change (Additive.toMul sigma) ^ q = 1
    exact Hsub_gal_pow_eq_one p q _)

noncomputable local instance instanceGaloisModules4TGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(Catalan.A3.T p q/↥(Catalan.A3.Bsub p q))) := @TGalModule

noncomputable local instance instanceGaloisModules5HGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(↥(Catalan.A3.Hsub p q)/Catalan.A3.F p)) := @HGalModule

noncomputable local instance instanceGaloisModules6KummerGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q))) := @kummerGalModule


def restrictTToM : (T p q ≃ₐ[Bsub p q] T p q) →* (Msub p q ≃ₐ[Bsub p q] Msub p q) := by
  have instGaloisM : IsGalois (Bsub p q) (Msub p q) :=
    isGalois_Msub_over_B p q (Fact.out : q.Prime).pos
  exact AlgEquiv.restrictNormalHom (Msub p q)

def restrictTToH : (T p q ≃ₐ[Bsub p q] T p q) →* (Hsub p q ≃ₐ[F p] Hsub p q) := by
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  exact (AlgEquiv.restrictNormalHom (Hsub p q)).comp (AlgEquiv.restrictScalarsHom (F p))

lemma restrictTToM_commutes (sigma : T p q ≃ₐ[Bsub p q] T p q) (x : Msub p q) :
    algebraMap (Msub p q) (T p q) (restrictTToM p q sigma x) =
      sigma (algebraMap (Msub p q) (T p q) x) := by
  have instGaloisM : IsGalois (Bsub p q) (Msub p q) :=
    isGalois_Msub_over_B p q (Fact.out : q.Prime).pos
  exact sigma.restrictNormal_commutes (Msub p q) x

omit [Fact q.Prime] in
lemma restrictTToH_commutes (sigma : T p q ≃ₐ[Bsub p q] T p q) (x : Hsub p q) :
    algebraMap (Hsub p q) (T p q) (restrictTToH p q sigma x) =
      sigma (algebraMap (Hsub p q) (T p q) x) := by
  have instGaloisH : IsGalois (F p) (Hsub p q) := isGalois_Hsub p q
  exact (sigma.restrictScalars (F p)).restrictNormal_commutes (Hsub p q) x

def TToMLinear : Additive (T p q ≃ₐ[Bsub p q] T p q) →ₗ[ZMod q]
    Additive (Msub p q ≃ₐ[Bsub p q] Msub p q) :=
  (restrictTToM p q).toAdditive.toZModLinearMap q

def TToHLinear : Additive (T p q ≃ₐ[Bsub p q] T p q) →ₗ[ZMod q]
    Additive (Hsub p q ≃ₐ[F p] Hsub p q) :=
  (restrictTToH p q).toAdditive.toZModLinearMap q

lemma TToMLinear_surjective : Function.Surjective (TToMLinear p q) := by
  intro tau
  obtain ⟨sigma, hsigma⟩ := exists_T_lift p q (Fact.out : q.Prime).pos (Additive.toMul tau)
  refine ⟨Additive.ofMul sigma, ?_⟩
  apply Additive.toMul.injective
  change restrictTToM p q sigma = Additive.toMul tau
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (Msub p q) (T p q)).injective
  rw [restrictTToM_commutes, hsigma]

end Catalan.A3
end
end


-- Catalan.Density.BoundedSup
section
noncomputable section
namespace Catalan.FieldTower

lemma sSup_mem_of_bounded_finrank
    (F L : Type*) [Field F] [Field L] [Algebra F L]
    (S : Set (IntermediateField F L)) (N : ℕ)
    (hne : S.Nonempty)
    (hfinite : ∀ K ∈ S, FiniteDimensional F K)
    (hbound : ∀ K ∈ S, Module.finrank F K ≤ N)
    (hjoin : ∀ K ∈ S, ∀ J ∈ S, K ⊔ J ∈ S) :
    sSup S ∈ S := by
  classical
  have hdegfin : ((fun K : IntermediateField F L => Module.finrank F K) '' S).Finite := by
    apply (Set.finite_le_nat N).subset
    rintro d ⟨K, hK, rfl⟩
    exact hbound K hK
  obtain ⟨Kmax, hKmax, hmax⟩ :=
    hdegfin.exists_maximalFor' (fun K : IntermediateField F L => Module.finrank F K) S hne
  have hKsup_mem : ∀ J ∈ S, Kmax ⊔ J ∈ S := by
    intro J hJ
    exact hjoin Kmax hKmax J hJ
  have hKsup_le : ∀ J ∈ S,
      Module.finrank F (Kmax ⊔ J : IntermediateField F L) ≤ Module.finrank F Kmax := by
    intro J hJ
    haveI : FiniteDimensional F (Kmax ⊔ J : IntermediateField F L) :=
      hfinite (Kmax ⊔ J : IntermediateField F L) (hKsup_mem J hJ)
    exact hmax (hKsup_mem J hJ)
      (IntermediateField.finrank_le_of_le_right (K := F)
        (F := Kmax) (E := (Kmax ⊔ J : IntermediateField F L)) le_sup_left)
  have hJ_le : ∀ J ∈ S, J ≤ Kmax := by
    intro J hJ
    haveI : FiniteDimensional F (Kmax ⊔ J : IntermediateField F L) :=
      hfinite (Kmax ⊔ J : IntermediateField F L) (hKsup_mem J hJ)
    have heq : Kmax = Kmax ⊔ J :=
      IntermediateField.eq_of_le_of_finrank_le le_sup_left (hKsup_le J hJ)
    calc
      J ≤ Kmax ⊔ J := le_sup_right
      _ = Kmax := heq.symm
  have hsup_le : sSup S ≤ Kmax := sSup_le hJ_le
  have hKmax_le_sup : Kmax ≤ sSup S := le_sSup hKmax
  have heq : sSup S = Kmax := le_antisymm hsup_le hKmax_le_sup
  rw [heq]
  exact hKmax

lemma finiteDimensional_sSup_of_bounded_finrank
    (F L : Type*) [Field F] [Field L] [Algebra F L]
    (S : Set (IntermediateField F L)) (N : ℕ)
    (hfinite : ∀ K ∈ S, FiniteDimensional F K)
    (hbound : ∀ K ∈ S, Module.finrank F K ≤ N)
    (hjoin : ∀ K ∈ S, ∀ J ∈ S, K ⊔ J ∈ S) :
    FiniteDimensional F ↥(sSup S) := by
  classical
  by_cases hS : S.Nonempty
  · exact hfinite (sSup S) (sSup_mem_of_bounded_finrank F L S N hS hfinite hbound hjoin)
  · have hS' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hS', sSup_empty]
    infer_instance

end Catalan.FieldTower
end
end


-- Catalan.Density.InertiaBridge
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma inertiaTrivial_iff_isUnramifiedAt
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (hP : P ≠ ⊥) :
    InertiaTrivial K L P ↔ Algebra.IsUnramifiedAt (𝓞 K) P := by
  have hInertia : InertiaTrivial K L P ↔ P.inertia (L ≃ₐ[K] L) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    constructor
    · intro h σ hσ
      change ∀ x : 𝓞 L, integralAut σ x - x ∈ P at hσ
      apply h σ _ hσ
      intro x
      constructor
      · intro hx
        simpa only [sub_sub_cancel] using P.sub_mem hx (hσ x)
      · intro hx
        simpa only [sub_add_cancel] using P.add_mem (hσ x) hx
    · intro h σ _ hσ
      apply h σ
      change ∀ x : 𝓞 L, integralAut σ x - x ∈ P
      exact hσ
  rw [hInertia, Subgroup.eq_bot_iff_card,
    Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (P.under (𝓞 K)) P,
    Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 K)) P (L ≃ₐ[K] L),
    Ideal.ramificationIdx_eq_one_iff]

end Catalan.A3
end
end


-- Catalan.Density.UnramifiedWitness
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma unramifiedAbelianQ_finitePlaces (p q : ℕ)
    (J : IntermediateField (F p) Omega) (hJ : UnramifiedAbelianQ p q J) :
    ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 J),
      Algebra.IsUnramifiedAt (𝓞 (F p)) P.asIdeal := by
  let instFiniteJ : FiniteDimensional (F p) J := hJ.1
  let instNumberFieldJ : NumberField J := NumberField.of_module_finite (F p) J
  let instGaloisJ : IsGalois (F p) J := hJ.2.1
  intro P
  exact (inertiaTrivial_iff_isUnramifiedAt (F p) J P.asIdeal P.ne_bot).mp
    (hJ.2.2.2.2 P.asIdeal P.isMaximal P.ne_bot)

lemma unramifiedAbelianQ_infinitePlaces (p q : ℕ) (hq : Odd q)
    (J : IntermediateField (F p) Omega) (hJ : UnramifiedAbelianQ p q J) :
    IsUnramifiedAtInfinitePlaces (F p) J := by
  let instFiniteJ : FiniteDimensional (F p) J := hJ.1
  let instNumberFieldJ : NumberField J := NumberField.of_module_finite (F p) J
  let instGaloisJ : IsGalois (F p) J := hJ.2.1
  exact isUnramifiedAtInfinitePlaces_of_odd_exponent (F p) J q hq hJ.2.2.2.1

lemma unramifiedAbelianQ_of_unramifiedAtFinitePlaces (p q : ℕ)
    (J : IntermediateField (F p) Omega)
    (hfinite : FiniteDimensional (F p) J) (hgalois : IsGalois (F p) J)
    (hcomm : ∀ σ τ : J ≃ₐ[F p] J, σ * τ = τ * σ)
    (hpow : ∀ σ : J ≃ₐ[F p] J, σ ^ q = 1)
    (hunram : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 J),
      Algebra.IsUnramifiedAt (𝓞 (F p)) P.asIdeal) :
    UnramifiedAbelianQ p q J := by
  let instFiniteJ : FiniteDimensional (F p) J := hfinite
  let instNumberFieldJ : NumberField J := NumberField.of_module_finite (F p) J
  let instGaloisJ : IsGalois (F p) J := hgalois
  refine ⟨hfinite, hgalois, hcomm, hpow, ?_⟩
  intro P hP hPbot
  let instMaximalP : P.IsMaximal := hP
  exact (inertiaTrivial_iff_isUnramifiedAt (F p) J P hPbot).mpr
    (hunram ⟨P, hP.isPrime, hPbot⟩)

end Catalan.A3
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

namespace IdeleGroup

def principalIdele : Kˣ →* IdeleGroup K :=
  (equivAdeleRingUnits (K := K)).symm.toMonoidHom.comp
    (Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)))

variable {K}

@[simp]
theorem finiteComponent_principalIdele
    (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ((finiteComponent v (principalIdele K x) :
      (v.adicCompletion K)ˣ) : v.adicCompletion K) = (x : K) :=
  rfl

@[simp]
theorem infiniteComponent_principalIdele
    (x : Kˣ) (w : InfinitePlace K) :
    ((infiniteComponent w (principalIdele K x) :
      w.Completionˣ) : w.Completion) = (x : K) := by
  exact NumberField.AdeleRing.algebraMap_fst_apply (R := 𝓞 K) (K := K) (x : K) w

variable (K)

theorem principalIdele_injective :
    Function.Injective (principalIdele K) := by
  apply (equivAdeleRingUnits (K := K)).symm.injective.comp
  exact Units.map_injective
    (NumberField.AdeleRing.algebraMap_injective (R := 𝓞 K) (K := K))

def principalSubgroup : Subgroup (IdeleGroup K) :=
  (principalIdele K).range

def principalEquiv : Kˣ ≃* principalSubgroup K :=
  MonoidHom.ofInjective (principalIdele_injective K)

@[simp]
theorem coe_principalEquiv (x : Kˣ) :
    (principalEquiv K x : IdeleGroup K) = principalIdele K x :=
  MonoidHom.ofInjective_apply (principalIdele_injective K)

end IdeleGroup

abbrev IdeleClassGroup :=
  IdeleGroup K ⧸ IdeleGroup.principalSubgroup K
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

abbrev RelativeAdeleRing :=
  NumberField.AdeleRing (𝓞 K) K ⊗[K] L

abbrev RelativeIdeleGroup :=
  (RelativeAdeleRing K L)ˣ

namespace RelativeIdeleGroup

instance baseAdeleRingNontrivial :
    Nontrivial (NumberField.AdeleRing (𝓞 K) K) :=
  Function.Injective.nontrivial
    (NumberField.AdeleRing.algebraMap_injective
      (R := 𝓞 K) (K := K))

def adeleInclusion :
    NumberField.AdeleRing (𝓞 K) K →+*
      RelativeAdeleRing K L :=
  (Algebra.TensorProduct.includeLeft
    (R := K) (S := K)
    (A := NumberField.AdeleRing (𝓞 K) K) (B := L)).toRingHom

def fieldInclusion :
    L →+* RelativeAdeleRing K L :=
  (Algebra.TensorProduct.includeRight
    (R := K) (A := NumberField.AdeleRing (𝓞 K) K)
    (B := L)).toRingHom

def inclusion :
    IdeleGroup K →* RelativeIdeleGroup K L :=
  (Units.map (adeleInclusion K L)).comp
    (IdeleGroup.equivAdeleRingUnits (K := K)).toMonoidHom

omit [NumberField L] in
theorem inclusion_injective :
    Function.Injective (inclusion K L) := by
  exact
    (Units.map_injective
      (Algebra.TensorProduct.includeLeft_injective
        (R := K) (S := K)
        (A := NumberField.AdeleRing (𝓞 K) K) (B := L)
        (FaithfulSMul.algebraMap_injective K L))).comp
      (IdeleGroup.equivAdeleRingUnits (K := K)).injective

def principalIdele :
    Lˣ →* RelativeIdeleGroup K L :=
  Units.map (fieldInclusion K L)

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem inclusion_principalIdele
    (x : Kˣ) :
    inclusion K L (IdeleGroup.principalIdele K x) =
      principalIdele K L
        (Units.map (algebraMap K L) x) := by
  apply Units.ext
  change
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := L))
        (algebraMap K
          (NumberField.AdeleRing (𝓞 K) K) (x : K)) =
      (Algebra.TensorProduct.includeRight
        (R := K) (A := NumberField.AdeleRing (𝓞 K) K)
        (B := L))
        (algebraMap K L (x : K))
  simp

def norm :
    RelativeIdeleGroup K L →* IdeleGroup K :=
  (IdeleGroup.equivAdeleRingUnits (K := K)).symm.toMonoidHom.comp
    (Units.map
      (Algebra.norm
        (NumberField.AdeleRing (𝓞 K) K)))

omit [NumberField L] in
@[simp]
theorem norm_inclusion (a : IdeleGroup K) :
    norm K L (inclusion K L a) =
      a ^ Module.finrank K L := by
  apply (IdeleGroup.equivAdeleRingUnits (K := K)).injective
  simp only [norm, inclusion, MonoidHom.comp_apply]
  apply Units.ext
  change
    Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (algebraMap
          (NumberField.AdeleRing (𝓞 K) K)
          (RelativeAdeleRing K L)
          ((IdeleGroup.equivAdeleRingUnits (K := K) a :
            (NumberField.AdeleRing (𝓞 K) K)ˣ) :
            NumberField.AdeleRing (𝓞 K) K)) =
      (((IdeleGroup.equivAdeleRingUnits (K := K) a) ^
          Module.finrank K L :
        (NumberField.AdeleRing (𝓞 K) K)ˣ) :
        NumberField.AdeleRing (𝓞 K) K)
  rw [Algebra.norm_algebraMap,
    Module.finrank_baseChange]
  rfl

omit [NumberField L] in

theorem norm_fieldInclusion (x : L) :
    Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (fieldInclusion K L x) =
      algebraMap K (NumberField.AdeleRing (𝓞 K) K)
        (Algebra.norm K x) := by
  classical
  let b := Module.Free.chooseBasis K L
  let bA := b.baseChange
    (NumberField.AdeleRing (𝓞 K) K)
  rw [Algebra.norm_eq_matrix_det bA,
    Algebra.norm_eq_matrix_det b,
    (algebraMap K
      (NumberField.AdeleRing (𝓞 K) K)).map_det]
  congr 1
  ext i j
  simp [bA, b, fieldInclusion,
    Algebra.smul_def,
    Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [NumberField L] in

@[simp]
theorem norm_principalIdele (x : Lˣ) :
    norm K L (principalIdele K L x) =
      IdeleGroup.principalIdele K
        (Units.map (Algebra.norm K) x) := by
  apply (IdeleGroup.equivAdeleRingUnits (K := K)).injective
  apply Units.ext
  change
    Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (fieldInclusion K L (x : L)) =
      algebraMap K (NumberField.AdeleRing (𝓞 K) K)
        (Algebra.norm K (x : L))
  exact norm_fieldInclusion K L (x : L)

def conjugation
    (σ : L ≃ₐ[K] L) :
    RelativeAdeleRing K L ≃ₐ[
      NumberField.AdeleRing (𝓞 K) K]
      RelativeAdeleRing K L :=
  Algebra.TensorProduct.congr AlgEquiv.refl σ

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem conjugation_tmul
    (σ : L ≃ₐ[K] L)
    (a : NumberField.AdeleRing (𝓞 K) K) (x : L) :
    conjugation K L σ (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] σ x := by
  rfl

def conjugationIdele
    (σ : L ≃ₐ[K] L) :
    RelativeIdeleGroup K L ≃*
      RelativeIdeleGroup K L :=
  Units.mapEquiv (conjugation K L σ).toMulEquiv

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem conjugationIdele_coe
    (σ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L) :
    ((conjugationIdele K L σ a :
      RelativeIdeleGroup K L) : RelativeAdeleRing K L) =
      conjugation K L σ (a : RelativeAdeleRing K L) :=
  rfl

omit [NumberField L] [FiniteDimensional K L] in
theorem conjugation_one
    (a : RelativeAdeleRing K L) :
    conjugation K L (1 : L ≃ₐ[K] L) a = a := by
  change
    Algebra.TensorProduct.congr
        (AlgEquiv.refl :
          NumberField.AdeleRing (𝓞 K) K ≃ₐ[
            NumberField.AdeleRing (𝓞 K) K]
            NumberField.AdeleRing (𝓞 K) K)
        (AlgEquiv.refl : L ≃ₐ[K] L) a =
      a
  rw [Algebra.TensorProduct.congr_refl]
  rfl

omit [NumberField L] [FiniteDimensional K L] in
theorem conjugation_mul
    (σ τ : L ≃ₐ[K] L)
    (a : RelativeAdeleRing K L) :
    conjugation K L (σ * τ) a =
      conjugation K L σ (conjugation K L τ a) := by
  let e :
      NumberField.AdeleRing (𝓞 K) K ≃ₐ[
        NumberField.AdeleRing (𝓞 K) K]
        NumberField.AdeleRing (𝓞 K) K :=
    AlgEquiv.refl
  have he : e.trans e = e := by
    ext
    rfl
  have h :=
    Algebra.TensorProduct.congr_trans e e τ σ
  rw [he] at h
  change
    Algebra.TensorProduct.congr e (τ.trans σ) a =
      Algebra.TensorProduct.congr e σ
        (Algebra.TensorProduct.congr e τ a)
  exact congrArg
    (fun f :
      RelativeAdeleRing K L ≃ₐ[
        NumberField.AdeleRing (𝓞 K) K]
        RelativeAdeleRing K L ↦ f a) h

instance relativeIdeleMulAction :
    MulAction (L ≃ₐ[K] L) (RelativeIdeleGroup K L) where
  smul σ a := conjugationIdele K L σ a
  one_smul a := by
    apply Units.ext
    exact conjugation_one K L (a : RelativeAdeleRing K L)
  mul_smul σ τ a := by
    apply Units.ext
    change conjugation K L (σ * τ)
        (a : RelativeAdeleRing K L) =
      conjugation K L σ
        (conjugation K L τ (a : RelativeAdeleRing K L))
    exact conjugation_mul K L σ τ _

noncomputable abbrev relativeIdeleMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) (RelativeIdeleGroup K L) where
  __ := relativeIdeleMulAction K L
  smul_one σ := map_one (conjugationIdele K L σ)
  smul_mul σ a b := map_mul (conjugationIdele K L σ) a b

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem smul_def
    (σ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L) :
    σ • a = conjugationIdele K L σ a :=
  rfl

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem smul_inclusion
    (σ : L ≃ₐ[K] L) (a : IdeleGroup K) :
    σ • inclusion K L a = inclusion K L a := by
  apply Units.ext
  change conjugation K L σ
      (algebraMap
        (NumberField.AdeleRing (𝓞 K) K)
        (RelativeAdeleRing K L)
        ((IdeleGroup.equivAdeleRingUnits (K := K) a :
          (NumberField.AdeleRing (𝓞 K) K)ˣ) :
          NumberField.AdeleRing (𝓞 K) K)) =
    algebraMap
      (NumberField.AdeleRing (𝓞 K) K)
      (RelativeAdeleRing K L)
      ((IdeleGroup.equivAdeleRingUnits (K := K) a :
        (NumberField.AdeleRing (𝓞 K) K)ˣ) :
        NumberField.AdeleRing (𝓞 K) K)
  exact (conjugation K L σ).commutes _

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem smul_principalIdele
    (σ : L ≃ₐ[K] L) (x : Lˣ) :
    σ • principalIdele K L x =
      principalIdele K L (Units.map σ.toRingEquiv.toMonoidHom x) := by
  apply Units.ext
  change conjugation K L σ
      (Algebra.TensorProduct.includeRight (x : L)) =
    Algebra.TensorProduct.includeRight (σ (x : L))
  change conjugation K L σ (1 ⊗ₜ[K] (x : L)) =
    1 ⊗ₜ[K] σ (x : L)
  rw [conjugation_tmul]

def galoisAverage
    (z : RelativeAdeleRing K L) :
    RelativeAdeleRing K L :=
  ((Fintype.card (L ≃ₐ[K] L) : K)⁻¹) •
    ∑ σ : L ≃ₐ[K] L, conjugation K L σ z

omit [NumberField L] in
theorem galoisAverage_eq_of_fixed
    [IsGalois K L]
    (z : RelativeAdeleRing K L)
    (hz : ∀ σ : L ≃ₐ[K] L,
      conjugation K L σ z = z) :
    galoisAverage K L z = z := by
  rw [galoisAverage]
  simp_rw [hz]
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, ← mul_smul,
    inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_smul]

omit [NumberField L] in
theorem galoisAverage_tmul
    [IsGalois K L]
    (a : NumberField.AdeleRing (𝓞 K) K) (x : L) :
    galoisAverage K L (a ⊗ₜ[K] x) =
      adeleInclusion K L
        (a * algebraMap K
          (NumberField.AdeleRing (𝓞 K) K)
          ((Fintype.card (L ≃ₐ[K] L) : K)⁻¹ *
            Algebra.trace K L x)) := by
  rw [galoisAverage]
  simp_rw [conjugation_tmul]
  rw [← TensorProduct.tmul_sum,
    ← trace_eq_sum_automorphisms x]
  change
    ((Fintype.card (L ≃ₐ[K] L) : K)⁻¹) •
        (a ⊗ₜ[K]
          algebraMap K L (Algebra.trace K L x)) =
      (a * algebraMap K
        (NumberField.AdeleRing (𝓞 K) K)
        ((Fintype.card (L ≃ₐ[K] L) : K)⁻¹ *
          Algebra.trace K L x)) ⊗ₜ[K] 1
  rw [TensorProduct.smul_tmul',
    Algebra.algebraMap_eq_smul_one]
  rw [← TensorProduct.smul_tmul]
  congr 1
  simp [Algebra.smul_def, map_mul, mul_assoc, mul_comm]

omit [NumberField L] in
theorem galoisAverage_mem_adeleInclusion_range
    [IsGalois K L]
    (z : RelativeAdeleRing K L) :
    ∃ a : NumberField.AdeleRing (𝓞 K) K,
      adeleInclusion K L a = galoisAverage K L z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      refine ⟨a * algebraMap K
        (NumberField.AdeleRing (𝓞 K) K)
        ((Fintype.card (L ≃ₐ[K] L) : K)⁻¹ *
          Algebra.trace K L x), ?_⟩
      exact (galoisAverage_tmul K L a x).symm
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [map_add, ha, hb]
      simp [galoisAverage, Finset.sum_add_distrib,
        smul_add]

omit [NumberField L] in
theorem exists_adele_eq_of_galois_fixed
    [IsGalois K L]
    (z : RelativeAdeleRing K L)
    (hz : ∀ σ : L ≃ₐ[K] L,
      conjugation K L σ z = z) :
    ∃ a : NumberField.AdeleRing (𝓞 K) K,
      adeleInclusion K L a = z := by
  obtain ⟨a, ha⟩ :=
    galoisAverage_mem_adeleInclusion_range K L z
  exact ⟨a, ha.trans (galoisAverage_eq_of_fixed K L z hz)⟩

def galoisFixedSubgroup :
    Subgroup (RelativeIdeleGroup K L) := by
  letI := relativeIdeleMulDistribMulAction K L
  exact FixedPoints.subgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L)

omit [NumberField L] in

theorem inclusion_range_eq_galoisFixedSubgroup
    [IsGalois K L] :
    (inclusion K L).range =
      galoisFixedSubgroup K L := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩ σ
    exact smul_inclusion K L σ a
  · intro hu
    have hfixed :
        ∀ σ : L ≃ₐ[K] L,
          conjugation K L σ
              (u : RelativeAdeleRing K L) =
            (u : RelativeAdeleRing K L) := by
      intro σ
      exact congrArg Units.val (hu σ)
    obtain ⟨a, ha⟩ :=
      exists_adele_eq_of_galois_fixed K L
        (u : RelativeAdeleRing K L) hfixed
    have hfixedInv :
        ∀ σ : L ≃ₐ[K] L,
          conjugation K L σ
              ((u⁻¹ : RelativeIdeleGroup K L) :
                RelativeAdeleRing K L) =
            ((u⁻¹ : RelativeIdeleGroup K L) :
              RelativeAdeleRing K L) := by
      intro σ
      have huσ : conjugationIdele K L σ u = u := by
        simpa only [smul_def] using hu σ
      exact congrArg Units.val (by
        change conjugationIdele K L σ u⁻¹ = u⁻¹
        rw [map_inv, huσ])
    obtain ⟨b, hb⟩ :=
      exists_adele_eq_of_galois_fixed K L
        ((u⁻¹ : RelativeIdeleGroup K L) :
          RelativeAdeleRing K L) hfixedInv
    unfold adeleInclusion at ha hb
    change
      (Algebra.TensorProduct.includeLeft
        (R := K) (S := K)
        (A := NumberField.AdeleRing (𝓞 K) K) (B := L)) a =
          (u : RelativeAdeleRing K L) at ha
    change
      (Algebra.TensorProduct.includeLeft
        (R := K) (S := K)
        (A := NumberField.AdeleRing (𝓞 K) K) (B := L)) b =
          ((u⁻¹ : RelativeIdeleGroup K L) :
            RelativeAdeleRing K L) at hb
    let q : (NumberField.AdeleRing (𝓞 K) K)ˣ :=
      { val := a
        inv := b
        val_inv := by
          apply
            (Algebra.TensorProduct.includeLeft_injective
              (R := K) (S := K)
              (A := NumberField.AdeleRing (𝓞 K) K) (B := L)
              (FaithfulSMul.algebraMap_injective K L))
          rw [map_mul, ha, hb]
          exact u.val_inv
        inv_val := by
          apply
            (Algebra.TensorProduct.includeLeft_injective
              (R := K) (S := K)
              (A := NumberField.AdeleRing (𝓞 K) K) (B := L)
              (FaithfulSMul.algebraMap_injective K L))
          rw [map_mul, hb, ha]
          exact u.inv_val }
    refine ⟨(IdeleGroup.equivAdeleRingUnits
      (K := K)).symm q, ?_⟩
    apply Units.ext
    change adeleInclusion K L (q :
      NumberField.AdeleRing (𝓞 K) K) =
        (u : RelativeAdeleRing K L)
    exact ha

end RelativeIdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormProperties
section
open scoped BigOperators
open NumberField

noncomputable section

namespace RelativeIdeleGroup

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

omit [NumberField K] [NumberField L] in

theorem fieldNormUnits_eq_prod_conjugates
    [IsGalois K L] (x : Lˣ) :
    Units.map (algebraMap K L)
        (Units.map (Algebra.norm K) x) =
      ∏ σ : L ≃ₐ[K] L,
        Units.map σ.toRingEquiv.toMonoidHom x := by
  apply Units.ext
  simp only [Units.coe_map, Units.coe_prod]
  convert
    (Algebra.norm_eq_prod_automorphisms K (x : L))
    using 1; rfl

omit [NumberField L] in

theorem inclusion_norm_principalIdele_eq_prod_conjugates
    [IsGalois K L] (x : Lˣ) :
    inclusion K L (norm K L (principalIdele K L x)) =
      ∏ σ : L ≃ₐ[K] L,
        σ • principalIdele K L x := by
  rw [norm_principalIdele, inclusion_principalIdele]
  simp_rw [smul_principalIdele]
  rw [← map_prod]
  exact congrArg (principalIdele K L)
    (fieldNormUnits_eq_prod_conjugates K L x)

end RelativeIdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.GaloisNorm
section
open scoped BigOperators TensorProduct
open NumberField

noncomputable section

namespace RelativeIdeleGroup

universe u v w

variable
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]

def normPolynomial
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) : MvPolynomial ι K :=
  (-1 : MvPolynomial ι K) ^ Module.finrank K L *
    ((Algebra.lmul K L).toLinearMap.polyCharpoly b).coeff 0

@[simp]
theorem eval_normPolynomial
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    MvPolynomial.eval (b.repr x) (normPolynomial b) =
      Algebra.norm K x := by
  rw [normPolynomial, map_mul, map_pow, map_neg, map_one,
    LinearMap.polyCharpoly_coeff_eval]
  exact ((Algebra.norm_apply K x).trans
    (LinearMap.det_eq_sign_charpoly_coeff
      ((Algebra.lmul K L) x))).symm

def conjugatePolynomial
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (σ : L ≃ₐ[K] L) :
    MvPolynomial ι L :=
  ∑ i, MvPolynomial.X i * MvPolynomial.C (σ (b i))

omit [FiniteDimensional K L] in
@[simp]
theorem eval_conjugatePolynomial
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (σ : L ≃ₐ[K] L) (x : L) :
    MvPolynomial.eval
        (fun i ↦ algebraMap K L (b.repr x i))
        (conjugatePolynomial b σ) =
      σ x := by
  rw [conjugatePolynomial, map_sum]
  simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  calc
    ∑ i, algebraMap K L (b.repr x i) * σ (b i) =
        ∑ i, σ ((b.repr x i) • b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Algebra.smul_def]
    _ = σ (∑ i, (b.repr x i) • b i) := by
      rw [map_sum]
    _ = σ x := by rw [b.sum_repr]

def galoisProductPolynomial
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    MvPolynomial ι L :=
  ∏ σ : L ≃ₐ[K] L, conjugatePolynomial b σ

@[simp]
theorem eval_galoisProductPolynomial
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    MvPolynomial.eval
        (fun i ↦ algebraMap K L (b.repr x i))
        (galoisProductPolynomial b) =
      ∏ σ : L ≃ₐ[K] L, σ x := by
  simp [galoisProductPolynomial]

theorem map_normPolynomial_eq_galoisProductPolynomial
    [IsGalois K L] [Infinite K]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    MvPolynomial.map (algebraMap K L) (normPolynomial b) =
      galoisProductPolynomial b := by
  apply MvPolynomial.funext_set
    (fun _ : ι ↦ Set.range (algebraMap K L))
  · intro i
    exact Set.infinite_range_of_injective
      (algebraMap K L).injective
  · intro c hc
    choose d hd using fun i ↦ hc i (Set.mem_univ i)
    let x : L :=
      b.repr.symm (Finsupp.equivFunOnFinite.symm d)
    have hcoords :
        c = fun i ↦ algebraMap K L (b.repr x i) := by
      funext i
      calc
        c i = algebraMap K L (d i) := (hd i).symm
        _ = algebraMap K L (b.repr x i) := by simp [x]
    rw [hcoords, eval_galoisProductPolynomial]
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (algebraMap K L)
        ((algebraMap K L) ∘ fun i ↦ b.repr x i)
        (normPolynomial b) =
      _
    rw [← MvPolynomial.eval₂_comp]
    rw [eval_normPolynomial]
    exact Algebra.norm_eq_prod_automorphisms K x

omit [FiniteDimensional K L] in

theorem baseChangedLmul_eq
    (A : Type w) [CommRing A] [Algebra K A] :
    LinearMap.tensorProduct K A L L ∘ₗ
        (Algebra.lmul K L).toLinearMap.baseChange A =
      (Algebra.lmul A (A ⊗[K] L)).toLinearMap := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, hz₁, hz₂]
  | tmul a x =>
      apply LinearMap.ext
      intro y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
          rw [map_add, map_add, hy₁, hy₂]
      | tmul b t =>
          simp [LinearMap.tensorProduct,
            Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.smul_def, mul_comm]

theorem eval₂_normPolynomial_baseChange
    (A : Type*) [CommRing A] [Algebra K A] [Nontrivial A]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (z : A ⊗[K] L) :
    MvPolynomial.eval₂ (algebraMap K A)
        ((Algebra.TensorProduct.basis A b).repr z)
        (normPolynomial b) =
      Algebra.norm A z := by
  have hcoeff := congrArg
      (fun p : Polynomial (MvPolynomial ι A) ↦ p.coeff 0)
      (LinearMap.polyCharpoly_baseChange
        (Algebra.lmul K L).toLinearMap b A)
  rw [Polynomial.coeff_map] at hcoeff
  rw [normPolynomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_neg,
    MvPolynomial.eval₂_one]
  have heval :=
    MvPolynomial.eval₂_eq_eval_map
      (algebraMap K A)
      ((Algebra.TensorProduct.basis A b).repr z)
      (((Algebra.lmul K L).toLinearMap.polyCharpoly b).coeff 0)
  rw [heval, ← hcoeff]
  rw [LinearMap.polyCharpoly_coeff_eval]
  rw [baseChangedLmul_eq (K := K) (L := L) A]
  rw [Algebra.norm_apply,
    LinearMap.det_eq_sign_charpoly_coeff,
    Module.finrank_baseChange]
  rfl

def scalarConjugation
    (A : Type*) [CommRing A] [Algebra K A]
    (σ : L ≃ₐ[K] L) :
    A ⊗[K] L →ₐ[A] A ⊗[K] L :=
  Algebra.TensorProduct.map (AlgHom.id A A) σ.toAlgHom

omit [FiniteDimensional K L] in
@[simp]
theorem scalarConjugation_tmul
    (A : Type*) [CommRing A] [Algebra K A]
    (σ : L ≃ₐ[K] L) (a : A) (x : L) :
    scalarConjugation (K := K) (L := L) A σ (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] σ x :=
  rfl

omit [FiniteDimensional K L] in

theorem eval₂_conjugatePolynomial_baseChange
    (A : Type*) [CommRing A] [Algebra K A]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (σ : L ≃ₐ[K] L)
    (z : A ⊗[K] L) :
    MvPolynomial.eval₂
        ((Algebra.TensorProduct.includeRight
          (R := K) (A := A) (B := L)).toRingHom)
        (fun i ↦ (Algebra.TensorProduct.includeLeft
          (R := K) (S := K) (A := A) (B := L))
          ((Algebra.TensorProduct.basis A b).repr z i))
        (conjugatePolynomial b σ) =
      scalarConjugation (K := K) (L := L) A σ z := by
  simp only [conjugatePolynomial, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_C]
  calc
    ∑ i, (Algebra.TensorProduct.includeLeft
          (R := K) (S := K) (A := A) (B := L))
          ((Algebra.TensorProduct.basis A b).repr z i) *
        (Algebra.TensorProduct.includeRight
          (R := K) (A := A) (B := L)) (σ (b i)) =
        ∑ i, scalarConjugation (K := K) (L := L) A σ
          (((Algebra.TensorProduct.basis A b).repr z i) •
            Algebra.TensorProduct.basis A b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [scalarConjugation, Algebra.TensorProduct.basis_apply,
        Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.smul_def]
    _ = scalarConjugation (K := K) (L := L) A σ
          (∑ i, ((Algebra.TensorProduct.basis A b).repr z i) •
            Algebra.TensorProduct.basis A b i) := by
      rw [map_sum]
    _ = scalarConjugation (K := K) (L := L) A σ z := by
      rw [(Algebra.TensorProduct.basis A b).sum_repr]

theorem includeLeft_norm_eq_prod_scalarConjugations
    [IsGalois K L] [Infinite K]
    (A : Type*) [CommRing A] [Algebra K A] [Nontrivial A]
    (z : A ⊗[K] L) :
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := L))
        (Algebra.norm A z) =
      ∏ σ : L ≃ₐ[K] L,
        scalarConjugation (K := K) (L := L) A σ z := by
  classical
  let b := Module.Free.chooseBasis K L
  let c : Module.Free.ChooseBasisIndex K L → A :=
    fun i ↦ (Algebra.TensorProduct.basis A b).repr z i
  let iL : A →+* A ⊗[K] L :=
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := L)).toRingHom
  let iR : L →+* A ⊗[K] L :=
    (Algebra.TensorProduct.includeRight
      (R := K) (A := A) (B := L)).toRingHom
  have hmaps :
      iL.comp (algebraMap K A) =
        iR.comp (algebraMap K L) := by
    ext x
    simp [iL, iR]
  have hleft :
      MvPolynomial.eval₂ iR (fun i ↦ iL (c i))
          (MvPolynomial.map (algebraMap K L)
            (normPolynomial b)) =
        iL (Algebra.norm A z) := by
    rw [MvPolynomial.eval₂_map]
    rw [← hmaps]
    rw [← MvPolynomial.hom_eval₂]
    rw [eval₂_normPolynomial_baseChange]
  have hright :
      MvPolynomial.eval₂ iR (fun i ↦ iL (c i))
          (galoisProductPolynomial b) =
        ∏ σ : L ≃ₐ[K] L,
          scalarConjugation (K := K) (L := L) A σ z := by
    rw [galoisProductPolynomial,
      MvPolynomial.eval₂_prod]
    apply Finset.prod_congr rfl
    intro σ hσ
    exact eval₂_conjugatePolynomial_baseChange
      (K := K) (L := L) A b σ z
  change iL (Algebra.norm A z) =
    ∏ σ : L ≃ₐ[K] L,
      scalarConjugation (K := K) (L := L) A σ z
  rw [← hright, ← hleft,
    map_normPolynomial_eq_galoisProductPolynomial b]

omit [FiniteDimensional K L] in
@[simp]
theorem scalarConjugation_baseAdele_apply
    [NumberField K]
    (σ : L ≃ₐ[K] L) (z : RelativeAdeleRing K L) :
    scalarConjugation
        (NumberField.AdeleRing (𝓞 K) K) σ z =
      conjugation K L σ z :=
  rfl

theorem adeleInclusion_norm_eq_prod_conjugates
    [NumberField K] [IsGalois K L]
    (z : RelativeAdeleRing K L) :
    adeleInclusion K L
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K) z) =
      ∏ σ : L ≃ₐ[K] L, conjugation K L σ z := by
  change
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := L))
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K) z) =
      _
  simpa only [scalarConjugation_baseAdele_apply] using
    (includeLeft_norm_eq_prod_scalarConjugations
      (K := K) (L := L)
      (NumberField.AdeleRing (𝓞 K) K) z)

theorem inclusion_norm_eq_prod_conjugates
    [NumberField K] [IsGalois K L]
    (a : RelativeIdeleGroup K L) :
    inclusion K L (norm K L a) =
      ∏ σ : L ≃ₐ[K] L, σ • a := by
  apply Units.ext
  simp only [inclusion, norm, MonoidHom.comp_apply,
    Units.coe_map, Units.coe_prod,
    smul_def, conjugationIdele_coe]
  exact adeleInclusion_norm_eq_prod_conjugates
    (K := K) (L := L) (a : RelativeAdeleRing K L)

end RelativeIdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalComponent
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

def infiniteAdeleComponentAlgHom
    (v : InfinitePlace K) :
    NumberField.AdeleRing (𝓞 K) K →ₐ[K]
      v.Completion :=
  (Pi.evalAlgHom K
      (fun w : InfinitePlace K => w.Completion) v).comp
    (AlgHom.fst K
      (NumberField.InfiniteAdeleRing K)
      (FiniteAdeleRing (𝓞 K) K))

@[simp]
theorem infiniteAdeleComponentAlgHom_apply
    (v : InfinitePlace K)
    (a : NumberField.AdeleRing (𝓞 K) K) :
    infiniteAdeleComponentAlgHom v a = a.1 v :=
  rfl

@[simp]
theorem infiniteAdeleComponentAlgHom_algebraMap
    (v : InfinitePlace K) (x : K) :
    infiniteAdeleComponentAlgHom v
        (algebraMap K
          (NumberField.AdeleRing (𝓞 K) K) x) =
      algebraMap K v.Completion x :=
  rfl

def relativeAdeleInfiniteComponent
    (v : InfinitePlace K) :
    RelativeAdeleRing K L →ₐ[K]
      v.Completion ⊗[K] L :=
  Algebra.TensorProduct.map
    (infiniteAdeleComponentAlgHom v)
    (AlgHom.id K L)

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeAdeleInfiniteComponent_tmul
    (v : InfinitePlace K)
    (a : NumberField.AdeleRing (𝓞 K) K) (x : L) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) v (a ⊗ₜ[K] x) =
      a.1 v ⊗ₜ[K] x := by
  simp [relativeAdeleInfiniteComponent]

def finiteAdeleComponentAlgHom
    (v : HeightOneSpectrum (𝓞 K)) :
    NumberField.AdeleRing (𝓞 K) K →ₐ[K]
      v.adicCompletion K :=
  { __ :=
      (RestrictedProduct.evalRingHom
        (fun w : HeightOneSpectrum (𝓞 K) =>
          w.adicCompletion K) v).comp
        (RingHom.snd
          (NumberField.InfiniteAdeleRing K)
          (FiniteAdeleRing (𝓞 K) K))
    commutes' := by
      intro x
      rfl }

@[simp]
theorem finiteAdeleComponentAlgHom_apply
    (v : HeightOneSpectrum (𝓞 K))
    (a : NumberField.AdeleRing (𝓞 K) K) :
    finiteAdeleComponentAlgHom v a = a.2 v :=
  rfl

@[simp]
theorem finiteAdeleComponentAlgHom_algebraMap
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    finiteAdeleComponentAlgHom v
        (algebraMap K
          (NumberField.AdeleRing (𝓞 K) K) x) =
      algebraMap K (v.adicCompletion K) x :=
  rfl

omit [NumberField L] [FiniteDimensional K L] in

def relativeAdeleFiniteComponent
    (v : HeightOneSpectrum (𝓞 K)) :
    RelativeAdeleRing K L →ₐ[K]
      v.adicCompletion K ⊗[K] L :=
  Algebra.TensorProduct.map
    (finiteAdeleComponentAlgHom v)
    (AlgHom.id K L)

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeAdeleFiniteComponent_tmul
    (v : HeightOneSpectrum (𝓞 K))
    (a : NumberField.AdeleRing (𝓞 K) K) (x : L) :
    relativeAdeleFiniteComponent (K := K) (L := L) v
        (a ⊗ₜ[K] x) =
      a.2 v ⊗ₜ[K] x := by
  simp [relativeAdeleFiniteComponent]

omit [NumberField K] [NumberField L] in

theorem map_norm_tensorProduct_baseChange
    {A : Type*} {B : Type*}
    [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    [Nontrivial A] [Nontrivial B]
    (f : A →ₐ[K] B) (z : A ⊗[K] L) :
    f (Algebra.norm A z) =
      Algebra.norm B
        (Algebra.TensorProduct.map f (AlgHom.id K L) z) := by
  classical
  let b := Module.Free.chooseBasis K L
  have hrepr :
      ∀ i,
        (Algebra.TensorProduct.basis B b).repr
            (Algebra.TensorProduct.map f
              (AlgHom.id K L) z) i =
          f ((Algebra.TensorProduct.basis A b).repr z i) := by
    intro i
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
        simp [map_add, hx, hy]
    | tmul a x =>
        simp
  calc
    f (Algebra.norm A z) =
        f
          (MvPolynomial.eval₂ (algebraMap K A)
            ((Algebra.TensorProduct.basis A b).repr z)
            (RelativeIdeleGroup.normPolynomial b)) := by
      rw [RelativeIdeleGroup.eval₂_normPolynomial_baseChange]
    _ =
        MvPolynomial.eval₂
          (f.toRingHom.comp (algebraMap K A))
          (fun i => f
            ((Algebra.TensorProduct.basis A b).repr z i))
          (RelativeIdeleGroup.normPolynomial b) :=
      MvPolynomial.hom_eval₂
        (RelativeIdeleGroup.normPolynomial b)
        (algebraMap K A) f.toRingHom _
    _ =
        MvPolynomial.eval₂ (algebraMap K B)
          ((Algebra.TensorProduct.basis B b).repr
            (Algebra.TensorProduct.map f
              (AlgHom.id K L) z))
          (RelativeIdeleGroup.normPolynomial b) := by
      congr 1
      · ext x
        exact f.commutes x
      · funext i
        exact (hrepr i).symm
    _ =
        Algebra.norm B
          (Algebra.TensorProduct.map f
            (AlgHom.id K L) z) :=
      RelativeIdeleGroup.eval₂_normPolynomial_baseChange
        B b _

def RelativeIdeleGroup.infiniteComponent
    (v : InfinitePlace K) :
    RelativeIdeleGroup K L →*
      (v.Completion ⊗[K] L)ˣ :=
  Units.map
    (relativeAdeleInfiniteComponent
      (K := K) (L := L) v).toRingHom

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem RelativeIdeleGroup.infiniteComponent_coe
    (v : InfinitePlace K)
    (a : RelativeIdeleGroup K L) :
    ((RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v a :
        (v.Completion ⊗[K] L)ˣ) :
        v.Completion ⊗[K] L) =
      relativeAdeleInfiniteComponent
        (K := K) (L := L) v
        (a : RelativeAdeleRing K L) :=
  rfl

def RelativeIdeleGroup.finiteComponent
    (v : HeightOneSpectrum (𝓞 K)) :
    RelativeIdeleGroup K L →*
      (v.adicCompletion K ⊗[K] L)ˣ :=
  Units.map
    (relativeAdeleFiniteComponent
      (K := K) (L := L) v).toRingHom

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem RelativeIdeleGroup.finiteComponent_coe
    (v : HeightOneSpectrum (𝓞 K))
    (a : RelativeIdeleGroup K L) :
    ((RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v a :
        (v.adicCompletion K ⊗[K] L)ˣ) :
        v.adicCompletion K ⊗[K] L) =
      relativeAdeleFiniteComponent
        (K := K) (L := L) v
        (a : RelativeAdeleRing K L) :=
  rfl

def localTensorNorm
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K ⊗[K] L)ˣ →*
      (v.adicCompletion K)ˣ :=
  Units.map (Algebra.norm (v.adicCompletion K))

omit [NumberField L] in

@[simp]
theorem RelativeIdeleGroup.finiteComponent_norm
    (v : HeightOneSpectrum (𝓞 K))
    (a : RelativeIdeleGroup K L) :
    IdeleGroup.finiteComponent v
        (RelativeIdeleGroup.norm K L a) =
      localTensorNorm (K := K) (L := L) v
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) v a) := by
  apply Units.ext
  change
    finiteAdeleComponentAlgHom v
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K)
          (a : RelativeAdeleRing K L)) =
      Algebra.norm (v.adicCompletion K)
        (relativeAdeleFiniteComponent
          (K := K) (L := L) v
          (a : RelativeAdeleRing K L))
  exact map_norm_tensorProduct_baseChange
    (K := K) (L := L)
    (finiteAdeleComponentAlgHom v)
    (a : RelativeAdeleRing K L)

omit [NumberField L] in

@[simp]
theorem RelativeIdeleGroup.infiniteComponent_norm
    (v : InfinitePlace K)
    (a : RelativeIdeleGroup K L) :
    IdeleGroup.infiniteComponent v
        (RelativeIdeleGroup.norm K L a) =
      Units.map (Algebra.norm v.Completion)
        (RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) v a) := by
  apply Units.ext
  change
    infiniteAdeleComponentAlgHom v
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K)
          (a : RelativeAdeleRing K L)) =
      Algebra.norm v.Completion
        (relativeAdeleInfiniteComponent
          (K := K) (L := L) v
          (a : RelativeAdeleRing K L))
  exact map_norm_tensorProduct_baseChange
    (K := K) (L := L)
    (infiniteAdeleComponentAlgHom v)
    (a : RelativeAdeleRing K L)

def infiniteLocalIdeleInclusion
    (v : InfinitePlace K) :
    v.Completionˣ →*
      (v.Completion ⊗[K] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := v.Completion) (B := L)).toRingHom

def infiniteLocalFieldIdeleInclusion
    (v : InfinitePlace K) :
    Lˣ →* (v.Completion ⊗[K] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.includeRight
      (R := K) (A := v.Completion)
      (B := L)).toRingHom

omit [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem RelativeIdeleGroup.infiniteComponent_inclusion
    (v : InfinitePlace K)
    (a : IdeleGroup K) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v
        (RelativeIdeleGroup.inclusion K L a) =
      infiniteLocalIdeleInclusion
        (K := K) (L := L) v
        (IdeleGroup.infiniteComponent v a) := by
  apply Units.ext
  rfl

omit [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem RelativeIdeleGroup.infiniteComponent_principalIdele
    (v : InfinitePlace K) (x : Lˣ) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v
        (RelativeIdeleGroup.principalIdele K L x) =
      infiniteLocalFieldIdeleInclusion
        (K := K) (L := L) v x := by
  apply Units.ext
  rfl

def localIdeleInclusion
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →*
      (v.adicCompletion K ⊗[K] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := v.adicCompletion K) (B := L)).toRingHom

omit [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem RelativeIdeleGroup.finiteComponent_inclusion
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup K) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v
        (RelativeIdeleGroup.inclusion K L a) =
      localIdeleInclusion (K := K) (L := L) v
        (IdeleGroup.finiteComponent v a) := by
  apply Units.ext
  rfl

def localFieldIdeleInclusion
    (v : HeightOneSpectrum (𝓞 K)) :
    Lˣ →* (v.adicCompletion K ⊗[K] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.includeRight
      (R := K) (A := v.adicCompletion K)
      (B := L)).toRingHom

omit [NumberField L] [FiniteDimensional K L] in

@[simp]
theorem RelativeIdeleGroup.finiteComponent_principalIdele
    (v : HeightOneSpectrum (𝓞 K)) (x : Lˣ) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v
        (RelativeIdeleGroup.principalIdele K L x) =
      localFieldIdeleInclusion (K := K) (L := L) v x := by
  apply Units.ext
  rfl
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Topology
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem isOpen_finiteLocalUnits (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen
      ((v.adicCompletionIntegers K).units :
        Set (v.adicCompletion K)ˣ) :=
  Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)

instance finiteLocalUnitsOpen :
    Fact (∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen
        ((v.adicCompletionIntegers K).units :
          Set (v.adicCompletion K)ˣ)) :=
  ⟨isOpen_finiteLocalUnits K⟩

instance finiteIdeleGroupIsTopologicalGroup :
    IsTopologicalGroup (FiniteIdeleGroup K) :=
  inferInstance

instance ideleGroupIsTopologicalGroup :
    IsTopologicalGroup (IdeleGroup K) :=
  inferInstance

instance finiteIdeleGroupT2Space :
    T2Space (FiniteIdeleGroup K) :=
  inferInstance

instance infiniteAdeleRingT2Space :
    T2Space (NumberField.InfiniteAdeleRing K) := by
  change T2Space ((v : InfinitePlace K) → v.Completion)
  infer_instance

instance infiniteIdeleGroupT2Space :
    T2Space (InfiniteIdeleGroup K) :=
  inferInstance

instance ideleGroupT2Space :
    T2Space (IdeleGroup K) :=
  inferInstance

namespace IdeleGroup

variable {K}

def infiniteComponentContinuous (v : InfinitePlace K) :
    IdeleGroup K →ₜ* v.Completionˣ where
  __ := infiniteComponent v
  continuous_toFun :=
    (continuous_apply v).comp
      (ContinuousMulEquiv.piUnits.continuous.comp continuous_fst)

def finiteComponentContinuous (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup K →ₜ* (v.adicCompletion K)ˣ where
  __ := finiteComponent v
  continuous_toFun :=
    (RestrictedProduct.continuous_eval v).comp continuous_snd

@[simp]
theorem infiniteComponentContinuous_apply
    (a : IdeleGroup K) (v : InfinitePlace K) :
    infiniteComponentContinuous v a =
      ContinuousMulEquiv.piUnits a.1 v :=
  rfl

@[simp]
theorem finiteComponentContinuous_apply
    (a : IdeleGroup K) (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponentContinuous v a = a.2 v :=
  rfl

end IdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.LocallyCompact
section
open scoped NumberField RestrictedProduct Valued
open NumberField IsDedekindDomain

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem exists_ringOfIntegers_approximation
    (v : HeightOneSpectrum (𝓞 K)) (y : K)
    (hy : v.valuation K y ≤ 1) :
    ∃ r : 𝓞 K, v.valuation K (y - algebraMap (𝓞 K) K r) < 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hy' : y ∈ v.valuationSubringAtPrime K := by
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    exact hy
  let y' : v.valuationSubringAtPrime K := ⟨y, hy'⟩
  obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj v.asIdeal.primeCompl y'
  have hd : d.1 ∉ v.asIdeal := d.2
  have hdmk : Ideal.Quotient.mk v.asIdeal d.1 ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk v.asIdeal a /
      Ideal.Quotient.mk v.asIdeal d.1)
  refine ⟨r, ?_⟩
  have hard : a - r * d.1 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [map_sub, map_mul, hr]
    field_simp
    simp
  have hvalard :
      v.valuation K (algebraMap (𝓞 K) K (a - r * d.1)) < 1 :=
    (v.valuation_lt_one_iff_mem (K := K) (a - r * d.1)).2 hard
  have hdval : v.valuation K (algebraMap (𝓞 K) K d.1) = 1 := by
    exact le_antisymm (v.valuation_le_one d.1)
      (not_lt.mp ((v.valuation_lt_one_iff_mem (K := K) d.1).not.mpr hd))
  have hadK :
      y * algebraMap (𝓞 K) K d.1 = algebraMap (𝓞 K) K a := by
    exact congrArg Subtype.val had
  rw [← mul_lt_mul_iff_right₀ (show
    0 < v.valuation K (algebraMap (𝓞 K) K d.1) by simp [hdval])]
  rw [← map_mul, mul_sub, mul_comm _ y, hadK, mul_comm _ (algebraMap (𝓞 K) K r),
    ← map_mul, ← map_sub, hdval, mul_one]
  exact hvalard

namespace GlobalClassFieldTheory.ClassFieldAxiom

universe u

variable {K : Type u} [Field K] [NumberField K]

noncomputable def ringOfIntegersQuotientEquivAdicResidueField
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      Valued.ResidueField (v.adicCompletion K) := by
  let integerMap :
      𝓞 K →+* Valued.integer (v.adicCompletion K) := {
    toFun r :=
      ⟨algebraMap (𝓞 K) (v.adicCompletion K) r, by
        change
          Valued.v
            (algebraMap
              (𝓞 K) (v.adicCompletion K) r) ≤ 1
        rw [show
          Valued.v
              (algebraMap
                (𝓞 K) (v.adicCompletion K) r) =
            v.valuation K
              (algebraMap (𝓞 K) K r) from
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation
            (v := v) r]
        exact v.valuation_le_one r⟩
    map_one' := by
      ext
      simp
    map_mul' _ _ := by
      ext
      simp
    map_zero' := by
      ext
      simp
    map_add' _ _ := by
      ext
      simp
  }
  let residueMap :
      𝓞 K →+*
        Valued.ResidueField (v.adicCompletion K) :=
    (IsLocalRing.residue
      (Valued.integer
        (v.adicCompletion K))).comp integerMap
  have hker :
      RingHom.ker residueMap = v.asIdeal := by
    ext r
    change residueMap r = 0 ↔ r ∈ v.asIdeal
    change
      IsLocalRing.residue
          (Valued.integer (v.adicCompletion K))
          (integerMap r) = 0 ↔
        r ∈ v.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff]
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (integerMap r) ↔ r ∈ v.asIdeal
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change
      Valued.v
          (algebraMap
            (𝓞 K) (v.adicCompletion K) r) < 1 ↔
        r ∈ v.asIdeal
    rw [show
      Valued.v
          (algebraMap
            (𝓞 K) (v.adicCompletion K) r) =
        v.valuation K
          (algebraMap (𝓞 K) K r) from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation
        (v := v) r]
    exact v.valuation_lt_one_iff_mem (K := K) r
  have hsur : Function.Surjective residueMap := by
    intro z
    obtain ⟨x, hx⟩ :=
      (IsLocalRing.residue_surjective
        (R :=
          Valued.integer
            (v.adicCompletion K))) z
    obtain ⟨y, hy⟩ :=
      (v.denseRange_algebraMap K).exists_dist_lt
        (x : v.adicCompletion K) zero_lt_one
    have hxy :
        Valued.v
            ((x : v.adicCompletion K) -
              algebraMap K
                (v.adicCompletion K) y) < 1 := by
      rw [← Valued.toNormedField.norm_lt_one_iff]
      simpa only [dist_eq_norm] using hy
    have hy_integral : v.valuation K y ≤ 1 := by
      rw [show
        v.valuation K y =
          Valued.v
            (algebraMap K
              (v.adicCompletion K) y) from
        (HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          (v := v) y).symm]
      rw [show
        algebraMap K (v.adicCompletion K) y =
          (x : v.adicCompletion K) -
            ((x : v.adicCompletion K) -
              algebraMap K
                (v.adicCompletion K) y) by
        ring]
      exact Valued.v.map_sub_le x.2 hxy.le
    obtain ⟨r, hyr⟩ :=
      exists_ringOfIntegers_approximation
        K v y hy_integral
    have hyr' :
        Valued.v
            (algebraMap K
                (v.adicCompletion K) y -
              algebraMap (𝓞 K)
                (v.adicCompletion K) r) < 1 := by
      rw [IsScalarTower.algebraMap_apply
        (𝓞 K) K, ← map_sub]
      rw [show
        Valued.v
            (algebraMap K
              (v.adicCompletion K)
              (y - algebraMap (𝓞 K) K r)) =
          v.valuation K
            (y - algebraMap (𝓞 K) K r) from
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          (v := v)
          (y - algebraMap (𝓞 K) K r)]
      exact hyr
    have hxr :
        Valued.v
            ((x : v.adicCompletion K) -
              algebraMap (𝓞 K)
                (v.adicCompletion K) r) < 1 := by
      rw [show
        (x : v.adicCompletion K) -
            algebraMap (𝓞 K)
              (v.adicCompletion K) r =
          ((x : v.adicCompletion K) -
              algebraMap K
                (v.adicCompletion K) y) +
            (algebraMap K
                (v.adicCompletion K) y -
              algebraMap (𝓞 K)
                (v.adicCompletion K) r) by
        ring]
      exact Valued.v.map_add_lt hxy hyr'
    refine ⟨r, ?_⟩
    rw [← hx]
    change
      IsLocalRing.residue
          (Valued.integer
            (v.adicCompletion K))
          (integerMap r) =
        IsLocalRing.residue
          (Valued.integer
            (v.adicCompletion K)) x
    apply sub_eq_zero.mp
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff]
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (integerMap r - x)
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change
      Valued.v
          ((integerMap r : v.adicCompletion K) -
            (x : v.adicCompletion K)) < 1
    rw [Valued.v.map_sub_swap]
    exact hxr
  exact
    (Ideal.quotEquivOfEq hker).symm.trans
      (RingHom.quotientKerEquivOfSurjective hsur)

end GlobalClassFieldTheory.ClassFieldAxiom

theorem finite_adicCompletion_residueField
    (v : HeightOneSpectrum (𝓞 K)) :
    Finite (Valued.ResidueField (v.adicCompletion K)) := by
  let : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal)
    (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField
      (K := K) v).toEquiv

instance adicCompletionProperSpace
    (v : HeightOneSpectrum (𝓞 K)) :
    ProperSpace (v.adicCompletion K) := by
  apply
    Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
  refine ⟨inferInstance, ?_, finite_adicCompletion_residueField K v⟩
  change IsDiscreteValuationRing (v.adicCompletionIntegers K)
  infer_instance

theorem isCompact_finiteLocalUnits
    (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact
      ((v.adicCompletionIntegers K).units :
        Set (v.adicCompletion K)ˣ) := by
  apply Submonoid.units_isCompact
  change IsCompact
    ((Valued.integer (v.adicCompletion K)) :
      Set (v.adicCompletion K))
  exact isCompact_iff_compactSpace.mpr
    (Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance)

instance finiteIdeleGroupLocallyCompactSpace :
    LocallyCompactSpace (FiniteIdeleGroup K) := by
  apply RestrictedProduct.locallyCompactSpace_of_group
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ)
  exact Filter.Eventually.of_forall (isCompact_finiteLocalUnits K)

instance infiniteIdeleGroupLocallyCompactSpace :
    LocallyCompactSpace (InfiniteIdeleGroup K) :=
  inferInstance

instance ideleGroupLocallyCompactSpace :
    LocallyCompactSpace (IdeleGroup K) :=
  inferInstance
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.ClassGroup
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

namespace RelativeIdeleGroup

omit [NumberField L] [FiniteDimensional K L] in

theorem exists_scalar_of_adeleInclusion_eq_fieldInclusion
    (a : NumberField.AdeleRing (𝓞 K) K) (x : L)
    (h : adeleInclusion K L a = fieldInclusion K L x) :
    ∃ k : K,
      a = algebraMap K (NumberField.AdeleRing (𝓞 K) K) k ∧
      x = algebraMap K L k := by
  let η :=
    Algebra.linearMap K
      (NumberField.AdeleRing (𝓞 K) K)
  have hη : LinearMap.ker η = ⊥ :=
    LinearMap.ker_eq_bot.mpr
      (NumberField.AdeleRing.algebraMap_injective
        (R := 𝓞 K) (K := K))
  let ε :
      NumberField.AdeleRing (𝓞 K) K →ₗ[K] K :=
    η.leftInverse
  have hε :
      ε (1 : NumberField.AdeleRing (𝓞 K) K) = 1 := by
    change ε (algebraMap K
      (NumberField.AdeleRing (𝓞 K) K) 1) = 1
    exact LinearMap.leftInverse_apply_of_inj hη 1
  let q :
      RelativeAdeleRing K L →ₗ[K] L :=
    (TensorProduct.lid K L).toLinearMap.comp
      (TensorProduct.map ε LinearMap.id)
  have hq := congrArg q h
  have hx : x = algebraMap K L (ε a) := by
    simpa [q, adeleInclusion, fieldInclusion, hε,
      Algebra.smul_def] using hq.symm
  refine ⟨ε a, ?_, hx⟩
  apply
    (Algebra.TensorProduct.includeLeft_injective
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := L)
      (FaithfulSMul.algebraMap_injective K L))
  change adeleInclusion K L a =
    adeleInclusion K L
      (algebraMap K
        (NumberField.AdeleRing (𝓞 K) K) (ε a))
  rw [h, hx]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul
    (A := NumberField.AdeleRing (𝓞 K) K)
    (B := L) (ε a)).symm

def principalSubgroup :
    Subgroup (RelativeIdeleGroup K L) :=
  (principalIdele K L).range

abbrev ClassGroup :=
  RelativeIdeleGroup K L ⧸ principalSubgroup K L

omit [NumberField L] [FiniteDimensional K L] in

theorem comap_principalSubgroup :
    Subgroup.comap (inclusion K L)
        (principalSubgroup K L) =
      IdeleGroup.principalSubgroup K := by
  ext a
  constructor
  · rintro ⟨x, hx⟩
    have htensor :
        adeleInclusion K L
            ((IdeleGroup.equivAdeleRingUnits (K := K) a :
              (NumberField.AdeleRing (𝓞 K) K)ˣ) :
              NumberField.AdeleRing (𝓞 K) K) =
          fieldInclusion K L (x : L) := by
      exact congrArg Units.val hx.symm
    obtain ⟨k, hkA, hkL⟩ :=
      exists_scalar_of_adeleInclusion_eq_fieldInclusion
        K L _ _ htensor
    have hk : k ≠ 0 := by
      intro hk0
      have : (x : L) = 0 := by
        rw [hkL, hk0, map_zero]
      exact x.ne_zero this
    let y : Kˣ := Units.mk0 k hk
    refine ⟨y, ?_⟩
    apply (IdeleGroup.equivAdeleRingUnits (K := K)).injective
    apply Units.ext
    change
      algebraMap K
          (NumberField.AdeleRing (𝓞 K) K) k =
        ((IdeleGroup.equivAdeleRingUnits (K := K) a :
          (NumberField.AdeleRing (𝓞 K) K)ˣ) :
          NumberField.AdeleRing (𝓞 K) K)
    exact hkA.symm
  · rintro ⟨y, rfl⟩
    refine ⟨Units.map (algebraMap K L) y, ?_⟩
    exact (inclusion_principalIdele K L y).symm

def classInclusion :
    IdeleClassGroup K →* ClassGroup K L :=
  QuotientGroup.map
    (IdeleGroup.principalSubgroup K)
    (principalSubgroup K L)
    (inclusion K L)
    (by
      rw [← comap_principalSubgroup K L])

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem classInclusion_mk (a : IdeleGroup K) :
    classInclusion K L
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk' (principalSubgroup K L)
        (inclusion K L a) :=
  rfl

noncomputable def classNorm :
    ClassGroup K L →* IdeleClassGroup K :=
  QuotientGroup.map
    (principalSubgroup K L)
    (IdeleGroup.principalSubgroup K)
    (RelativeIdeleGroup.norm K L)
    (by
      rintro _ ⟨x, rfl⟩
      refine
        ⟨Units.map (Algebra.norm K) x, ?_⟩
      exact
        (RelativeIdeleGroup.norm_principalIdele
          K L x).symm)

omit [NumberField L] in
@[simp]
theorem classNorm_mk
    (a : RelativeIdeleGroup K L) :
    classNorm K L
        (QuotientGroup.mk' (principalSubgroup K L) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K L a) :=
  rfl

abbrev ClassNormQuotient :=
  IdeleClassGroup K ⧸ (classNorm K L).range

omit [NumberField L] [FiniteDimensional K L] in

theorem classInclusion_injective :
    Function.Injective (classInclusion K L) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  unfold classInclusion
  rw [QuotientGroup.ker_map,
    comap_principalSubgroup K L]
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (QuotientGroup.eq_one_iff a).2 ha
  · intro hz
    have hz1 : z = 1 := Subgroup.mem_bot.mp hz
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk_surjective z
    exact ⟨a, (QuotientGroup.eq_one_iff a).1 hz1, rfl⟩

end RelativeIdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Tower
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

universe u

variable
    (K M L : Type u)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]

noncomputable instance (priority := 100)
    relativeAdeleRingIntermediateAlgebra :
    Algebra M (RelativeAdeleRing K M) :=
  Algebra.TensorProduct.rightAlgebra

abbrev TowerRelativeAdeleRing :=
  RelativeAdeleRing K M ⊗[M] L

noncomputable instance (priority := 100)
    relativeAdeleRingTopIntermediateAlgebra :
    Algebra M (RelativeAdeleRing K L) :=
  ((Algebra.TensorProduct.includeRight
      (R := K)
      (A := NumberField.AdeleRing (𝓞 K) K)
      (B := L)).toRingHom.comp
        (algebraMap M L)).toAlgebra

def intermediateAdeleInclusion :
    RelativeAdeleRing K M →ₐ[M]
      RelativeAdeleRing K L where
  __ :=
    (Algebra.TensorProduct.map
      (AlgHom.id
        (NumberField.AdeleRing (𝓞 K) K)
        (NumberField.AdeleRing (𝓞 K) K))
      (IsScalarTower.toAlgHom K M L)).toRingHom
  commutes' m := by
    change
      1 ⊗ₜ[K] algebraMap M L m =
        1 ⊗ₜ[K] algebraMap M L m
    rfl

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem intermediateAdeleInclusion_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (m : M) :
    intermediateAdeleInclusion K M L (a ⊗ₜ[K] m) =
      a ⊗ₜ[K] algebraMap M L m :=
  rfl

def topFieldToOneStep :
    L →ₐ[M] RelativeAdeleRing K L where
  __ :=
    (Algebra.TensorProduct.includeRight
      (R := K)
      (A := NumberField.AdeleRing (𝓞 K) K)
      (B := L)).toRingHom
  commutes' _ := rfl

omit [NumberField M] [NumberField L] [Algebra K M]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem topFieldToOneStep_apply
    (x : L) :
    topFieldToOneStep K M L x =
      (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] x :=
  rfl

def towerRelativeAdeleRingEquiv :
    TowerRelativeAdeleRing K M L ≃+*
      RelativeAdeleRing K L := by
  letI : Algebra L (TowerRelativeAdeleRing K M L) :=
    Algebra.TensorProduct.rightAlgebra
  let e₁ :=
    (Algebra.TensorProduct.commRight
      M L (RelativeAdeleRing K M)).symm
  let e₂ :=
    Algebra.TensorProduct.congr
      (AlgEquiv.refl : L ≃ₐ[M] L)
      (Algebra.TensorProduct.commRight K M
        (NumberField.AdeleRing (𝓞 K) K)).symm
  let e₃ :=
    Algebra.TensorProduct.cancelBaseChange
      K M L L (NumberField.AdeleRing (𝓞 K) K)
  let e₄ :=
    Algebra.TensorProduct.commRight
      K L (NumberField.AdeleRing (𝓞 K) K)
  exact
    e₁.toRingEquiv.trans
      (e₂.toRingEquiv.trans
        (e₃.toRingEquiv.trans e₄.toRingEquiv))

def towerRelativeAdeleFlatten :
    TowerRelativeAdeleRing K M L →ₐ[M]
      RelativeAdeleRing K L :=
  { (towerRelativeAdeleRingEquiv K M L).toRingHom with
    commutes' := by
      intro m
      change _ =
        (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K]
          algebraMap M L m
      simp [towerRelativeAdeleRingEquiv,
        Algebra.TensorProduct.right_algebraMap_apply,
        Algebra.smul_def] }

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem towerRelativeAdeleFlatten_tmul
    (b : RelativeAdeleRing K M)
    (x : L) :
    towerRelativeAdeleFlatten K M L (b ⊗ₜ[M] x) =
      intermediateAdeleInclusion K M L b *
        topFieldToOneStep K M L x := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ hb₁ hb₂ =>
      simp only [TensorProduct.add_tmul, map_add, add_mul, hb₁, hb₂]
  | tmul a m =>
      simp [towerRelativeAdeleFlatten,
        towerRelativeAdeleRingEquiv,
        intermediateAdeleInclusion_tmul,
        topFieldToOneStep_apply,
        Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.smul_def]

def bottomAdeleToTower :
    NumberField.AdeleRing (𝓞 K) K →ₐ[K]
      TowerRelativeAdeleRing K M L :=
  (Algebra.TensorProduct.includeLeft
      (R := M) (S := K)
      (A := RelativeAdeleRing K M) (B := L)).comp
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := M))

omit [NumberField M] [NumberField L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem bottomAdeleToTower_apply
    (a : NumberField.AdeleRing (𝓞 K) K) :
    bottomAdeleToTower K M L a =
      (a ⊗ₜ[K] (1 : M)) ⊗ₜ[M] (1 : L) :=
  rfl

def topFieldToTower :
    L →ₐ[K] TowerRelativeAdeleRing K M L :=
  { (Algebra.TensorProduct.includeRight
      (R := M)
      (A := RelativeAdeleRing K M) (B := L)).toRingHom with
    commutes' := by
      intro k
      rw [IsScalarTower.algebraMap_apply K M L]
      change
        1 ⊗ₜ[M]
            algebraMap M L (algebraMap K M k) =
          algebraMap K
            (TowerRelativeAdeleRing K M L) k
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul
        (R := M)
        (A := RelativeAdeleRing K M)
        (B := L)]
      change
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K]
            algebraMap K M k) ⊗ₜ[M] (1 : L) =
          ((algebraMap K
              (NumberField.AdeleRing (𝓞 K) K) k) ⊗ₜ[K]
                (1 : M)) ⊗ₜ[M] (1 : L)
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul
        (R := K)
        (A := NumberField.AdeleRing (𝓞 K) K)
        (B := M)]
      }

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem topFieldToTower_apply
    (x : L) :
    topFieldToTower K M L x =
      (1 : RelativeAdeleRing K M) ⊗ₜ[M] x :=
  rfl

def towerRelativeAdeleUnflatten :
    RelativeAdeleRing K L →ₐ[K]
      TowerRelativeAdeleRing K M L :=
  { (towerRelativeAdeleRingEquiv K M L).symm.toRingHom with
    commutes' := by
      intro k
      simp [towerRelativeAdeleRingEquiv] }

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem towerRelativeAdeleUnflatten_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    towerRelativeAdeleUnflatten K M L (a ⊗ₜ[K] x) =
      bottomAdeleToTower K M L a *
        topFieldToTower K M L x := by
  simp [towerRelativeAdeleUnflatten,
    towerRelativeAdeleRingEquiv,
    bottomAdeleToTower_apply,
    topFieldToTower_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

def towerRelativeAdeleAlgEquiv :
    TowerRelativeAdeleRing K M L ≃ₐ[
      NumberField.AdeleRing (𝓞 K) K]
      RelativeAdeleRing K L :=
  { towerRelativeAdeleRingEquiv K M L with
    commutes' := by
      intro a
      change
        towerRelativeAdeleFlatten K M L
            ((a ⊗ₜ[K] (1 : M)) ⊗ₜ[M] (1 : L)) =
          a ⊗ₜ[K] (1 : L)
      simp }

abbrev TowerRelativeIdeleGroup :=
  (TowerRelativeAdeleRing K M L)ˣ

def towerRelativeIdeleEquiv :
    TowerRelativeIdeleGroup K M L ≃*
      RelativeIdeleGroup K L :=
  Units.mapEquiv
    (towerRelativeAdeleRingEquiv K M L).toMulEquiv

local instance : IsMulCommutative (TowerRelativeIdeleGroup K M L) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance : IsMulCommutative (RelativeIdeleGroup.ClassGroup K L) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance : IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

namespace TowerRelativeIdeleGroup

def principalIdele :
    Lˣ →* TowerRelativeIdeleGroup K M L :=
  Units.map
    (Algebra.TensorProduct.includeRight
      (R := M) (A := RelativeAdeleRing K M) (B := L)).toRingHom

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in

@[simp]
theorem towerRelativeIdeleEquiv_principalIdele
    (x : Lˣ) :
    towerRelativeIdeleEquiv K M L
        (principalIdele K M L x) =
      RelativeIdeleGroup.principalIdele K L x := by
  apply Units.ext
  change
    towerRelativeAdeleFlatten K M L
        ((1 : RelativeAdeleRing K M) ⊗ₜ[M] (x : L)) =
      (1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)
  rw [towerRelativeAdeleFlatten_tmul]
  simp [topFieldToOneStep_apply]

def principalSubgroup :
    Subgroup (TowerRelativeIdeleGroup K M L) :=
  (principalIdele K M L).range

abbrev ClassGroup :=
  TowerRelativeIdeleGroup K M L ⧸
    principalSubgroup K M L

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in

theorem principalSubgroup_map_towerRelativeIdeleEquiv :
    (principalSubgroup K M L).map
        (towerRelativeIdeleEquiv K M L) =
      RelativeIdeleGroup.principalSubgroup K L := by
  rw [principalSubgroup,
    RelativeIdeleGroup.principalSubgroup,
    MonoidHom.map_range]
  congr 1
  ext x
  exact congrArg Units.val
    (towerRelativeIdeleEquiv_principalIdele K M L x)

def classGroupEquiv :
    ClassGroup K M L ≃*
      RelativeIdeleGroup.ClassGroup K L :=
  QuotientGroup.congr
    (principalSubgroup K M L)
    (RelativeIdeleGroup.principalSubgroup K L)
    (towerRelativeIdeleEquiv K M L)
    (principalSubgroup_map_towerRelativeIdeleEquiv K M L)

omit [NumberField M] [NumberField L]
    [FiniteDimensional K M] [FiniteDimensional M L] in
@[simp]
theorem classGroupEquiv_mk
    (a : TowerRelativeIdeleGroup K M L) :
    classGroupEquiv K M L
        (QuotientGroup.mk' (principalSubgroup K M L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (towerRelativeIdeleEquiv K M L a) :=
  rfl

def norm :
    TowerRelativeIdeleGroup K M L →*
      RelativeIdeleGroup K M :=
  Units.map (Algebra.norm (RelativeAdeleRing K M))

omit [NumberField M] [NumberField L] in

theorem norm_transitive_flatten
    (a : TowerRelativeIdeleGroup K M L) :
    RelativeIdeleGroup.norm K M (norm K M L a) =
      RelativeIdeleGroup.norm K L
        (towerRelativeIdeleEquiv K M L a) := by
  apply
    (IdeleGroup.equivAdeleRingUnits (K := K)).injective
  apply Units.ext
  change
    Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (Algebra.norm (RelativeAdeleRing K M)
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
        (towerRelativeAdeleFlatten K M L
          (a : TowerRelativeAdeleRing K M L))
  calc
    _ = Algebra.norm (NumberField.AdeleRing (𝓞 K) K)
          (a : TowerRelativeAdeleRing K M L) :=
      Algebra.norm_norm
    _ = _ :=
      (Algebra.norm_eq_of_algEquiv
        (towerRelativeAdeleAlgEquiv K M L)
        (a : TowerRelativeAdeleRing K M L)).symm

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional K M] in

theorem norm_fieldInclusion
    (x : L) :
    Algebra.norm (RelativeAdeleRing K M)
        (Algebra.TensorProduct.includeRight
          (R := M) (A := RelativeAdeleRing K M) (B := L) x) =
      algebraMap M (RelativeAdeleRing K M)
        (Algebra.norm M x) := by
  classical
  let b := Module.Free.chooseBasis M L
  let bA := b.baseChange (RelativeAdeleRing K M)
  rw [Algebra.norm_eq_matrix_det bA,
    Algebra.norm_eq_matrix_det b,
    (algebraMap M (RelativeAdeleRing K M)).map_det]
  congr 1
  ext i j
  simp [bA, b, Algebra.smul_def,
    Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional K M] in

@[simp]
theorem norm_principalIdele
    (x : Lˣ) :
    norm K M L (principalIdele K M L x) =
      RelativeIdeleGroup.principalIdele K M
        (Units.map (Algebra.norm M) x) := by
  apply Units.ext
  exact norm_fieldInclusion K M L (x : L)

def classNorm :
    ClassGroup K M L →*
      RelativeIdeleGroup.ClassGroup K M :=
  QuotientGroup.map
    (principalSubgroup K M L)
    (RelativeIdeleGroup.principalSubgroup K M)
    (norm K M L)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (Algebra.norm M) x,
          (norm_principalIdele K M L x).symm⟩)

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional K M] in
@[simp]
theorem classNorm_mk
    (a : TowerRelativeIdeleGroup K M L) :
    classNorm K M L
        (QuotientGroup.mk'
          (principalSubgroup K M L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (norm K M L a) :=
  rfl

end TowerRelativeIdeleGroup

section NormQuotientSequence

abbrev IntermediateClassNormQuotient :=
  RelativeIdeleGroup.ClassGroup K M ⧸
    (TowerRelativeIdeleGroup.classNorm K M L).range

def towerCompositeClassNorm :
    TowerRelativeIdeleGroup.ClassGroup K M L →*
      IdeleClassGroup K :=
  (RelativeIdeleGroup.classNorm K M).comp
    (TowerRelativeIdeleGroup.classNorm K M L)

omit [NumberField M] in

theorem towerCompositeClassNorm_eq_ideleClassNorm
    (c : TowerRelativeIdeleGroup.ClassGroup K M L) :
    towerCompositeClassNorm K M L c =
      RelativeIdeleGroup.classNorm K L
        (TowerRelativeIdeleGroup.classGroupEquiv K M L c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  simp only [towerCompositeClassNorm, MonoidHom.comp_apply]
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K))
    (TowerRelativeIdeleGroup.norm_transitive_flatten K M L a)

omit [NumberField M] in

theorem towerCompositeClassNorm_range_eq :
    (towerCompositeClassNorm K M L).range =
      (RelativeIdeleGroup.classNorm K L).range := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    exact
      ⟨TowerRelativeIdeleGroup.classGroupEquiv K M L d,
        (towerCompositeClassNorm_eq_ideleClassNorm
          K M L d).symm⟩
  · rintro ⟨d, rfl⟩
    refine
      ⟨(TowerRelativeIdeleGroup.classGroupEquiv K M L).symm d,
        ?_⟩
    rw [towerCompositeClassNorm_eq_ideleClassNorm,
      MulEquiv.apply_symm_apply]

abbrev TowerCompositeClassNormQuotient :=
  IdeleClassGroup K ⧸
    (towerCompositeClassNorm K M L).range

def towerCompositeClassNormQuotientEquiv :
    TowerCompositeClassNormQuotient K M L ≃*
      RelativeIdeleGroup.ClassNormQuotient K L :=
  QuotientGroup.congr
    (towerCompositeClassNorm K M L).range
    (RelativeIdeleGroup.classNorm K L).range
    (MulEquiv.refl (IdeleClassGroup K))
    (by
      simpa using towerCompositeClassNorm_range_eq K M L)

def intermediateToCompositeNormQuotient :
    IntermediateClassNormQuotient K M L →*
      TowerCompositeClassNormQuotient K M L :=
  QuotientGroup.map
    (TowerRelativeIdeleGroup.classNorm K M L).range
    (towerCompositeClassNorm K M L).range
    (RelativeIdeleGroup.classNorm K M)
    (by
      rintro _ ⟨c, rfl⟩
      exact ⟨c, rfl⟩)

def compositeToBaseNormQuotient :
    TowerCompositeClassNormQuotient K M L →*
      RelativeIdeleGroup.ClassNormQuotient K M :=
  QuotientGroup.map
    (towerCompositeClassNorm K M L).range
    (RelativeIdeleGroup.classNorm K M).range
    (MonoidHom.id (IdeleClassGroup K))
    (by
      rintro _ ⟨c, rfl⟩
      exact
        ⟨TowerRelativeIdeleGroup.classNorm K M L c, rfl⟩)

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
@[simp]
theorem intermediateToCompositeNormQuotient_mk
    (c : RelativeIdeleGroup.ClassGroup K M) :
    intermediateToCompositeNormQuotient K M L
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M L).range c) =
      QuotientGroup.mk'
        (towerCompositeClassNorm K M L).range
        (RelativeIdeleGroup.classNorm K M c) :=
  rfl

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in
@[simp]
theorem compositeToBaseNormQuotient_mk
    (c : IdeleClassGroup K) :
    compositeToBaseNormQuotient K M L
        (QuotientGroup.mk'
          (towerCompositeClassNorm K M L).range c) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.classNorm K M).range c :=
  rfl

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in

theorem intermediateToCompositeNormQuotient_range_eq_ker :
    MonoidHom.range
        (intermediateToCompositeNormQuotient K M L) =
      MonoidHom.ker
        (compositeToBaseNormQuotient K M L) := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    refine QuotientGroup.induction_on a ?_
    intro c
    change
      QuotientGroup.mk'
          (RelativeIdeleGroup.classNorm K M).range
          (RelativeIdeleGroup.classNorm K M c) = 1
    exact
      (QuotientGroup.eq_one_iff
        (RelativeIdeleGroup.classNorm K M c)).2 ⟨c, rfl⟩
  · intro hq
    refine QuotientGroup.induction_on q ?_ hq
    intro c hc
    change
      QuotientGroup.mk'
          (RelativeIdeleGroup.classNorm K M).range c = 1
      at hc
    have hcRange :
        c ∈ (RelativeIdeleGroup.classNorm K M).range :=
      (QuotientGroup.eq_one_iff c).1 hc
    obtain ⟨d, rfl⟩ := hcRange
    refine
      ⟨QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M L).range d,
        ?_⟩
    rfl

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in

theorem compositeToBaseNormQuotient_surjective :
    Function.Surjective
      (compositeToBaseNormQuotient K M L) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro c
  exact
    ⟨QuotientGroup.mk'
        (towerCompositeClassNorm K M L).range c,
      rfl⟩

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in

theorem towerCompositeClassNormQuotient_card_le_mul
    [Finite (IntermediateClassNormQuotient K M L)]
    [Finite (RelativeIdeleGroup.ClassNormQuotient K M)] :
    Nat.card (TowerCompositeClassNormQuotient K M L) ≤
      Nat.card (IntermediateClassNormQuotient K M L) *
        Nat.card (RelativeIdeleGroup.ClassNormQuotient K M) := by
  let A := IntermediateClassNormQuotient K M L
  let B := TowerCompositeClassNormQuotient K M L
  let C := RelativeIdeleGroup.ClassNormQuotient K M
  let f : A →* B :=
    intermediateToCompositeNormQuotient K M L
  let g : B →* C :=
    compositeToBaseNormQuotient K M L
  let : Fintype A := Fintype.ofFinite A
  let : Fintype C := Fintype.ofFinite C
  let : Fintype B :=
    Group.fintypeOfKerEqRange f g
      (intermediateToCompositeNormQuotient_range_eq_ker
        K M L).symm
  have hg :
      Function.Surjective g :=
    compositeToBaseNormQuotient_surjective K M L
  have hquot :
      Nat.card (B ⧸ g.ker) = Nat.card C :=
    Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        g hg).toEquiv
  have hrange :
      Nat.card f.range ≤ Nat.card A :=
    Nat.card_le_card_of_surjective
      f.rangeRestrict
      f.rangeRestrict_surjective
  calc
    Nat.card B =
        Nat.card (B ⧸ g.ker) *
          Nat.card g.ker :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup
        g.ker
    _ = Nat.card C * Nat.card f.range := by
      rw [hquot,
        ← intermediateToCompositeNormQuotient_range_eq_ker
          K M L]
    _ ≤ Nat.card C * Nat.card A :=
      Nat.mul_le_mul_left (Nat.card C) hrange
    _ = Nat.card A * Nat.card C := Nat.mul_comm _ _

omit [NumberField M] in

theorem ideleClassNormQuotient_card_le_mul
    [Finite (IntermediateClassNormQuotient K M L)]
    [Finite (RelativeIdeleGroup.ClassNormQuotient K M)] :
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) ≤
      Nat.card (IntermediateClassNormQuotient K M L) *
        Nat.card (RelativeIdeleGroup.ClassNormQuotient K M) := by
  calc
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) =
        Nat.card (TowerCompositeClassNormQuotient K M L) :=
      Nat.card_congr
        (towerCompositeClassNormQuotientEquiv K M L).symm.toEquiv
    _ ≤ Nat.card (IntermediateClassNormQuotient K M L) *
          Nat.card (RelativeIdeleGroup.ClassNormQuotient K M) :=
      towerCompositeClassNormQuotient_card_le_mul K M L

end NormQuotientSequence
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.BaseChange
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

universe u

variable
    (K M L N : Type u)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]

local instance (A B C : Type u) [Field A] [NumberField A]
    [Field B] [Field C] [Algebra A B] [Algebra B C] :
    IsMulCommutative (TowerRelativeIdeleGroup A B C) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance (A B : Type u) [Field A] [NumberField A]
    [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance (A : Type u) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

abbrev BaseChangedRelativeAdeleRing :=
  RelativeAdeleRing K M ⊗[K] L

def pushoutTowerAdeleEquiv :
    TowerRelativeAdeleRing K M N ≃ₐ[
      RelativeAdeleRing K M]
      BaseChangedRelativeAdeleRing K M L := by
  letI : Algebra N (TowerRelativeAdeleRing K M N) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra L (BaseChangedRelativeAdeleRing K M L) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra.IsPushout K L M N :=
    Algebra.IsPushout.symm
      (inferInstance : Algebra.IsPushout K M L N)
  let e₁ :=
    (Algebra.TensorProduct.commRight
      M N (RelativeAdeleRing K M)).symm
  let e₂ :=
    Algebra.IsPushout.cancelBaseChangeAlg
      K L M N (RelativeAdeleRing K M)
  let e₃ :=
    Algebra.TensorProduct.commRight
      K L (RelativeAdeleRing K M)
  refine
    { e₁.toRingEquiv.trans
        (e₂.toRingEquiv.trans e₃.toRingEquiv) with
      commutes' := ?_ }
  intro a
  simp [e₁, e₂, e₃]

def baseChangedRelativeAdeleMap :
    RelativeAdeleRing K L →ₐ[K]
      BaseChangedRelativeAdeleRing K M L :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := M))
    (AlgHom.id K L)

def pushoutTowerAdeleInclusion :
    RelativeAdeleRing K L →+*
      TowerRelativeAdeleRing K M N :=
  (pushoutTowerAdeleEquiv K M L N).symm.toRingHom.comp
    (baseChangedRelativeAdeleMap K M L).toRingHom

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N] in
@[simp]
theorem pushoutTowerAdeleInclusion_tmul
    (a : NumberField.AdeleRing (𝓞 K) K)
    (x : L) :
    pushoutTowerAdeleInclusion K M L N (a ⊗ₜ[K] x) =
      (a ⊗ₜ[K] (1 : M)) ⊗ₜ[M]
        algebraMap L N x := by
  let : Algebra N (RelativeAdeleRing K M ⊗[M] N) :=
    Algebra.TensorProduct.rightAlgebra
  let : Algebra L (RelativeAdeleRing K M ⊗[K] L) :=
    Algebra.TensorProduct.rightAlgebra
  have : Algebra.IsPushout K L M N :=
    Algebra.IsPushout.symm
      (inferInstance : Algebra.IsPushout K M L N)
  change
    Algebra.TensorProduct.commRight M N (RelativeAdeleRing K M)
        ((Algebra.IsPushout.cancelBaseChangeAlg
          K L M N (RelativeAdeleRing K M)).symm
          ((Algebra.TensorProduct.commRight
            K L (RelativeAdeleRing K M)).symm
            ((a ⊗ₜ[K] (1 : M)) ⊗ₜ[K] x))) =
      (a ⊗ₜ[K] (1 : M)) ⊗ₜ[M] algebraMap L N x
  simp only [Algebra.TensorProduct.commRight_symm_tmul,
    Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul,
    Algebra.TensorProduct.commRight_tmul]

def pushoutTowerIdeleInclusion :
    RelativeIdeleGroup K L →*
      TowerRelativeIdeleGroup K M N :=
  Units.map (pushoutTowerAdeleInclusion K M L N)

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N] in

@[simp]
theorem pushoutTowerIdeleInclusion_principalIdele
    (x : Lˣ) :
    pushoutTowerIdeleInclusion K M L N
        (RelativeIdeleGroup.principalIdele K L x) =
      TowerRelativeIdeleGroup.principalIdele K M N
        (Units.map (algebraMap L N) x) := by
  apply Units.ext
  change
    pushoutTowerAdeleInclusion K M L N
        ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)) =
      (1 : RelativeAdeleRing K M) ⊗ₜ[M]
        algebraMap L N (x : L)
  rw [pushoutTowerAdeleInclusion_tmul]
  rfl

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional M N]
    [FiniteDimensional L N] in

theorem pushoutTowerIdeleNorm_inclusion
    (a : RelativeIdeleGroup K L) :
    TowerRelativeIdeleGroup.norm K M N
        (pushoutTowerIdeleInclusion K M L N a) =
      RelativeIdeleGroup.inclusion K M
        (RelativeIdeleGroup.norm K L a) := by
  apply Units.ext
  let f :
      NumberField.AdeleRing (𝓞 K) K →ₐ[K]
        RelativeAdeleRing K M :=
    Algebra.TensorProduct.includeLeft
      (R := K) (S := K)
      (A := NumberField.AdeleRing (𝓞 K) K) (B := M)
  change
    Algebra.norm (RelativeAdeleRing K M)
        (pushoutTowerAdeleInclusion K M L N
          (a : RelativeAdeleRing K L)) =
      f (Algebra.norm
        (NumberField.AdeleRing (𝓞 K) K)
        (a : RelativeAdeleRing K L))
  calc
    _ = Algebra.norm (RelativeAdeleRing K M)
          (pushoutTowerAdeleEquiv K M L N
            (pushoutTowerAdeleInclusion K M L N
              (a : RelativeAdeleRing K L))) :=
      (Algebra.norm_eq_of_algEquiv
        (pushoutTowerAdeleEquiv K M L N)
        (pushoutTowerAdeleInclusion K M L N
          (a : RelativeAdeleRing K L))).symm
    _ = Algebra.norm (RelativeAdeleRing K M)
          (baseChangedRelativeAdeleMap K M L
            (a : RelativeAdeleRing K L)) := by
      simp [pushoutTowerAdeleInclusion]
    _ = f (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K)
          (a : RelativeAdeleRing K L)) :=
      (map_norm_tensorProduct_baseChange
        (K := K) (L := L) f
        (a : RelativeAdeleRing K L)).symm

def pushoutTowerClassInclusion :
    RelativeIdeleGroup.ClassGroup K L →*
      TowerRelativeIdeleGroup.ClassGroup K M N :=
  QuotientGroup.map
    (RelativeIdeleGroup.principalSubgroup K L)
    (TowerRelativeIdeleGroup.principalSubgroup K M N)
    (pushoutTowerIdeleInclusion K M L N)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (algebraMap L N) x,
          (pushoutTowerIdeleInclusion_principalIdele
            K M L N x).symm⟩)

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N] in
@[simp]
theorem pushoutTowerClassInclusion_mk
    (a : RelativeIdeleGroup K L) :
    pushoutTowerClassInclusion K M L N
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (TowerRelativeIdeleGroup.principalSubgroup K M N)
        (pushoutTowerIdeleInclusion K M L N a) :=
  rfl

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional L N] in

theorem pushoutTowerClassNorm_inclusion
    (c : RelativeIdeleGroup.ClassGroup K L) :
    TowerRelativeIdeleGroup.classNorm K M N
        (pushoutTowerClassInclusion K M L N c) =
      RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (TowerRelativeIdeleGroup.norm K M N
          (pushoutTowerIdeleInclusion K M L N a)) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (RelativeIdeleGroup.inclusion K M
          (RelativeIdeleGroup.norm K L a))
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K M))
    (pushoutTowerIdeleNorm_inclusion K M L N a)

def pushoutNormQuotientMap :
    RelativeIdeleGroup.ClassNormQuotient K L →*
      IntermediateClassNormQuotient K M N :=
  QuotientGroup.map
    (RelativeIdeleGroup.classNorm K L).range
    (TowerRelativeIdeleGroup.classNorm K M N).range
    (RelativeIdeleGroup.classInclusion K M)
    (by
      rintro _ ⟨c, rfl⟩
      exact
        ⟨pushoutTowerClassInclusion K M L N c,
          pushoutTowerClassNorm_inclusion K M L N c⟩)

omit [NumberField M] [NumberField L] [NumberField N]
    [FiniteDimensional K M] [FiniteDimensional L N] in
@[simp]
theorem pushoutNormQuotientMap_mk
    (c : IdeleClassGroup K) :
    pushoutNormQuotientMap K M L N
        (QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range c) =
      QuotientGroup.mk'
        (TowerRelativeIdeleGroup.classNorm K M N).range
        (RelativeIdeleGroup.classInclusion K M c) :=
  rfl

omit [NumberField M] in

theorem ideleClassNorm_classInclusion
    (c : IdeleClassGroup K) :
    RelativeIdeleGroup.classNorm K M
        (RelativeIdeleGroup.classInclusion K M c) =
      c ^ Module.finrank K M := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K M
          (RelativeIdeleGroup.inclusion K M a)) =
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a) ^
          Module.finrank K M
  rw [RelativeIdeleGroup.norm_inclusion, map_pow]

def changeIntermediateClassGroupEquiv :
    TowerRelativeIdeleGroup.ClassGroup K M N ≃*
      TowerRelativeIdeleGroup.ClassGroup K L N :=
  (TowerRelativeIdeleGroup.classGroupEquiv K M N).trans
    (TowerRelativeIdeleGroup.classGroupEquiv K L N).symm

omit [NumberField M] [NumberField L] [Algebra.IsPushout K M L N] in

theorem towerCompositeClassNorm_changeIntermediate
    (c : TowerRelativeIdeleGroup.ClassGroup K M N) :
    towerCompositeClassNorm K L N
        (changeIntermediateClassGroupEquiv K M L N c) =
      towerCompositeClassNorm K M N c := by
  rw [towerCompositeClassNorm_eq_ideleClassNorm,
    towerCompositeClassNorm_eq_ideleClassNorm]
  simp [changeIntermediateClassGroupEquiv]

omit [NumberField M] [NumberField L] [Algebra.IsPushout K M L N] in

theorem towerCompositeClassNorm_mem_ideleClassNormRange
    (c : TowerRelativeIdeleGroup.ClassGroup K M N) :
    towerCompositeClassNorm K M N c ∈
      (RelativeIdeleGroup.classNorm K L).range := by
  refine
    ⟨TowerRelativeIdeleGroup.classNorm K L N
        (changeIntermediateClassGroupEquiv K M L N c),
      ?_⟩
  exact towerCompositeClassNorm_changeIntermediate K M L N c

def pushoutNormQuotientNormBack :
    IntermediateClassNormQuotient K M N →*
      RelativeIdeleGroup.ClassNormQuotient K L :=
  QuotientGroup.map
    (TowerRelativeIdeleGroup.classNorm K M N).range
    (RelativeIdeleGroup.classNorm K L).range
    (RelativeIdeleGroup.classNorm K M)
    (by
      rintro _ ⟨c, rfl⟩
      exact
        towerCompositeClassNorm_mem_ideleClassNormRange
          K M L N c)

omit [NumberField M] [NumberField L] [Algebra.IsPushout K M L N] in
@[simp]
theorem pushoutNormQuotientNormBack_mk
    (c : RelativeIdeleGroup.ClassGroup K M) :
    pushoutNormQuotientNormBack K M L N
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M N).range c) =
      QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range
        (RelativeIdeleGroup.classNorm K M c) :=
  rfl

omit [NumberField M] [NumberField L] in

theorem pushoutNormQuotientNormBack_comp_map
    (q : RelativeIdeleGroup.ClassNormQuotient K L) :
    pushoutNormQuotientNormBack K M L N
        (pushoutNormQuotientMap K M L N q) =
      q ^ Module.finrank K M := by
  refine QuotientGroup.induction_on q ?_
  intro c
  change
    QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range
        (RelativeIdeleGroup.classNorm K M
          (RelativeIdeleGroup.classInclusion K M c)) =
      (QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range c) ^
        Module.finrank K M
  rw [ideleClassNorm_classInclusion, map_pow]

omit [NumberField M] [NumberField L] in

theorem pushoutNormQuotientMap_injective_of_pow_injective
    (hpow :
      Function.Injective
        (fun q : RelativeIdeleGroup.ClassNormQuotient K L =>
          q ^ Module.finrank K M)) :
    Function.Injective (pushoutNormQuotientMap K M L N) := by
  intro x y hxy
  apply hpow
  change
    x ^ Module.finrank K M =
      y ^ Module.finrank K M
  rw [← pushoutNormQuotientNormBack_comp_map K M L N x,
    ← pushoutNormQuotientNormBack_comp_map K M L N y,
    hxy]
end
end


-- GaloisCohomology.Kummer.Concrete.GaloisCohomology
section
namespace KummerTheory

open groupCohomology

section NoetherHilbert90

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {f : Gal(L/K) → Lˣ}

theorem noetherHilbert90_exists_mul (hf : IsMulCocycle₁ f) :
    ∃ β : Lˣ, ∀ σ : Gal(L/K), σ • β = f σ * β := by
  rcases
      groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf with
    ⟨β, hβ⟩
  refine ⟨β, ?_⟩
  intro σ
  rw [← hβ σ]
  exact (div_mul_cancel (σ • β) β).symm

theorem noetherHilbert90_exists_nonzero_div (hf : IsMulCocycle₁ f) :
    ∃ β : L, β ≠ 0 ∧ ∀ σ : Gal(L/K), σ β / β = f σ := by
  rcases
      groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf with
    ⟨β, hβ⟩
  refine ⟨β, Units.ne_zero β, ?_⟩
  intro σ
  simpa using congrArg Units.val (hβ σ)

theorem noetherHilbert90_exists_nonzero_mul (hf : IsMulCocycle₁ f) :
    ∃ β : L, β ≠ 0 ∧ ∀ σ : Gal(L/K), σ β = f σ * β := by
  rcases noetherHilbert90_exists_nonzero_div (K := K) (L := L) hf with ⟨β, hβ0, hβ⟩
  refine ⟨β, hβ0, ?_⟩
  intro σ
  have h := hβ σ
  rw [div_eq_iff hβ0] at h
  exact h

end NoetherHilbert90

section CyclicHilbert90

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable [IsGalois K L]

theorem cyclicHilbert90_exists_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : L}
    (hx : Algebra.norm K x = 1) :
    ∃ y : Lˣ, ↑y / g ↑y = x := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  exact groupCohomology.exists_div_of_norm_eq_one hg hx

theorem cyclicHilbert90_exists_nonzero_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : L}
    (hx : Algebra.norm K x = 1) :
    ∃ y : L, y ≠ 0 ∧ y / g y = x := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  rcases groupCohomology.exists_div_of_norm_eq_one (K := K) (L := L) hg hx with ⟨y, hy⟩
  exact ⟨y, Units.ne_zero y, hy⟩

theorem cyclicHilbert90_exists_gal_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : L}
    (hx : Algebra.norm K x = 1) :
    ∃ y : Lˣ, g (y : L) / y = x := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  have hg_inv : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g⁻¹ := by
    intro σ
    rw [Subgroup.zpowers_inv]
    exact hg σ
  rcases groupCohomology.exists_div_of_norm_eq_one
      (K := K) (L := L) (g := g⁻¹) hg_inv hx with ⟨z, hz⟩
  refine ⟨g⁻¹ • z, ?_⟩
  simpa using hz

theorem cyclicHilbert90_exists_unit_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : Lˣ}
    (hx : Algebra.norm K (x : L) = 1) :
    ∃ y : Lˣ, x = y / (g • y) := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  rcases groupCohomology.exists_div_of_norm_eq_one (K := K) (L := L) hg hx with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  ext
  simpa using hy.symm

theorem cyclicHilbert90_exists_unit_mul_gal_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : Lˣ}
    (hx : Algebra.norm K (x : L) = 1) :
    ∃ y : Lˣ, x * (g • y) = y := by
  rcases cyclicHilbert90_exists_unit_div_of_norm_eq_one (K := K) (L := L) hg hx with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  rw [hy]
  exact div_mul_cancel y (g • y)

end CyclicHilbert90

section IntegralHilbert90

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {A B : Type*} [CommRing A] [CommRing B]
variable [Algebra A B] [Algebra A L] [Algebra A K] [Algebra B L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing A K]
variable [IsDomain A] [IsIntegralClosure B A L]

theorem cyclicHilbert90_exists_mul_galRestrict_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {η : B}
    (hη : Algebra.norm K ((algebraMap B L) η) = 1) :
    ∃ ε : B, ε ≠ 0 ∧ η * ((galRestrict A K L B) g) ε = ε := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  exact groupCohomology.exists_mul_galRestrict_of_norm_eq_one hg hη

end IntegralHilbert90

end KummerTheory
end


-- GaloisCohomology.Cyclic.TateComparison
section
noncomputable section

open CategoryTheory

namespace TateCohomology

universe u

def isoZeroBoundary {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) :
    tateCohomology A 0 ≅
      (ShortComplex.mk A.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ A)
        (Rep.norm_comp_d_eq_zero A)).homology := by
  let S : ShortComplex (ModuleCat R) :=
    .mk A.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ A)
      (Rep.norm_comp_d_eq_zero A)
  let eS : (tateComplex A).sc 0 ≅ S :=
    (tateComplex A).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫
      ShortComplex.isoMk
        (by exact groupHomology.chainsIso₀ A)
        (groupCohomology.cochainsIso₀ A)
        (groupCohomology.cochainsIso₁ A)
        (by
          change
            (groupHomology.chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom =
              A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
          rw [Rep.tateNorm]
          simp)
        (groupCohomology.comp_d₀₁_eq A)
  exact ShortComplex.homologyMapIso eS

def isoFiniteCyclicZero {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    (A : Rep R G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateCohomology A 0 ≅
      (Rep.FiniteCyclicGroup.normHomCompSub A g).homology := by
  let S : ShortComplex (ModuleCat R) :=
    .mk A.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ A)
      (Rep.norm_comp_d_eq_zero A)
  let T := Rep.FiniteCyclicGroup.normHomCompSub A g
  have hker : LinearMap.ker S.g.hom = LinearMap.ker T.g.hom := by
    dsimp [S, T]
    rw [groupCohomology.d₀₁_ker_eq_invariants]
    ext x
    simpa [Rep.sub_hom, sub_eq_zero] using
      Representation.mem_invariants_iff_of_forall_mem_zpowers A.ρ g hg x
  let eK : LinearMap.ker S.g.hom ≃ₗ[R] LinearMap.ker T.g.hom :=
    LinearEquiv.ofEq _ _ hker
  have hboundary :
      (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
        LinearMap.range T.moduleCatToCycles := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      rfl
    · rintro ⟨z, rfl⟩
      refine ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, ?_⟩
      apply Subtype.ext
      rfl
  let eQ : S.moduleCatLeftHomologyData.H ≅ T.moduleCatLeftHomologyData.H :=
    (Submodule.Quotient.equiv _ _ eK hboundary).toModuleIso
  exact isoZeroBoundary A ≪≫
    S.moduleCatHomologyIso ≪≫ eQ ≪≫ T.moduleCatHomologyIso.symm

def isoFiniteCyclicNegOne {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]
    (A : Rep R G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    tateCohomology A (-1) ≅
      (Rep.FiniteCyclicGroup.subCompNormHom A g).homology := by
  let S : ShortComplex (ModuleCat R) :=
    .mk (groupHomology.d₁₀ A) A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)
  let eS : (tateComplex A).sc (-1) ≅ S :=
    (tateComplex A).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
      ShortComplex.isoMk
        (groupHomology.chainsIso₁ A)
        (groupHomology.chainsIso₀ A)
        (groupCohomology.cochainsIso₀ A)
        (groupHomology.comp_d₁₀_eq A)
        (by simp [S, tateComplex, Rep.tateNorm]; rfl)
  let T := Rep.FiniteCyclicGroup.subCompNormHom A g
  have hRange : LinearMap.range S.f.hom = LinearMap.range T.f.hom := by
    dsimp [S, T]
    rw [groupHomology.range_d₁₀_eq_coinvariantsKer]
    exact Representation.FiniteCyclicGroup.coinvariantsKer_eq_range A.ρ g hg
  let eK : LinearMap.ker S.g.hom ≃ₗ[R] LinearMap.ker T.g.hom :=
    LinearEquiv.ofEq _ _ rfl
  have hboundary :
      (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
        LinearMap.range T.moduleCatToCycles := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      have hz : S.f z ∈ LinearMap.range T.f.hom := by
        rw [← hRange]
        exact ⟨z, rfl⟩
      rcases hz with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply Subtype.ext
      exact hw
    · rintro ⟨w, rfl⟩
      have hw : T.f w ∈ LinearMap.range S.f.hom := by
        rw [hRange]
        exact ⟨w, rfl⟩
      rcases hw with ⟨z, hz⟩
      refine ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, ?_⟩
      apply Subtype.ext
      exact hz
  let eQ : S.moduleCatLeftHomologyData.H ≅ T.moduleCatLeftHomologyData.H :=
    (Submodule.Quotient.equiv _ _ eK hboundary).toModuleIso
  exact ShortComplex.homologyMapIso eS ≪≫
    S.moduleCatHomologyIso ≪≫ eQ ≪≫ T.moduleCatHomologyIso.symm

end TateCohomology
end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuativeExtension
section
namespace Valuation

theorem IsNontrivial.of_hasExtension
    {R A ΓR ΓA : Type*}
    [CommRing R] [Ring A]
    [LinearOrderedCommMonoidWithZero ΓR]
    [LinearOrderedCommMonoidWithZero ΓA]
    [Algebra R A]
    (vR : Valuation R ΓR) (vA : Valuation A ΓA)
    [vR.IsNontrivial] [vR.HasExtension vA] :
    vA.IsNontrivial := {
  exists_val_nontrivial := by
    rcases Valuation.IsNontrivial.exists_val_nontrivial
        (v := vR) with ⟨x, hx0, hx1⟩
    refine ⟨algebraMap R A x, ?_, ?_⟩
    · intro h
      have hm :
          vA (algebraMap R A x) =
            vA (algebraMap R A 0) := by
        simpa using h
      exact hx0 (by
        simpa using
          ((HasExtension.val_map_eq_iff vR vA x 0).1 hm))
    · intro h
      have hm :
          vA (algebraMap R A x) =
            vA (algebraMap R A 1) := by
        simpa using h
      exact hx1 (by
        simpa using
          ((HasExtension.val_map_eq_iff vR vA x 1).1 hm)) }

end Valuation

namespace LocalFieldTheory

noncomputable section

universe u v

open scoped ValuativeRel

class ValuativeExtension (K : Type u) (L : Type v) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L] : Prop where

  integer_isIntegral : ∀ x : 𝒪[L], IsIntegral 𝒪[K] (x : L)

instance valuativeExtensionOfIsIntegralClosure
    (K : Type u) (L : Type v) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [Algebra K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    ValuativeExtension K L where
  integer_isIntegral x :=
    (IsIntegralClosure.isIntegral_iff (A := 𝒪[L]) (R := 𝒪[K]) (B := L)).2 ⟨x, rfl⟩

end
end LocalFieldTheory
end

