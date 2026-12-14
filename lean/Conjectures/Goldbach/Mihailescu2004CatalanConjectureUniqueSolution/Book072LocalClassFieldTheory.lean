import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book066LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book067LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book068AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book069LubinTate

-- ClassFieldTheory.AlgebraicNumberTheory.Completion.AdicCompletionMap
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    w.adicCompletion K →+* W.1.adicCompletion L := by
  letI : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  exact
    (HeightOneSpectrum.adicCompletion.equiv L W.1).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous).comp
        (HeightOneSpectrum.adicCompletion.equiv K w).toRingHom)

theorem finitePlaceAdicCompletionMap_coe
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : K) :
    finitePlaceAdicCompletionMap K L w W
        (x : w.adicCompletion K) =
      (algebraMap K L x : W.1.adicCompletion L) := by
  let : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  change
    HeightOneSpectrum.adicCompletion.ofCompletion
      (UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous
        (algebraMap K (w.valuation K).Completion x)) =
      _
  congr 1
  change
    UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous
        ((WithVal.equiv (w.valuation K)).symm x :
          (w.valuation K).Completion) =
      ((algebraMap
        (WithVal (w.valuation K))
        (WithVal (W.1.valuation L)))
        ((WithVal.equiv (w.valuation K)).symm x) :
          (W.1.valuation L).Completion)
  rw [UniformSpace.Completion.mapRingHom_coe]

theorem finitePlaceAdicCompletionMap_isScalarTower
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    letI : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L w W).toAlgebra
    IsScalarTower K (w.adicCompletion K) (W.1.adicCompletion L) := by
  let : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L w W).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change
    (algebraMap K (W.1.adicCompletion L)) x =
      finitePlaceAdicCompletionMap K L w W
        (x : w.adicCompletion K)
  rw [finitePlaceAdicCompletionMap_coe K L w W x]
  exact IsScalarTower.algebraMap_apply K L (W.1.adicCompletion L) x

theorem finitePlaceAdicCompletionMap_continuous
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    Continuous (finitePlaceAdicCompletionMap K L w W) := by
  let : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  unfold finitePlaceAdicCompletionMap
  exact
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L W.1).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion K w))

@[simp]
theorem finitePlaceAdicCompletionMap_self_apply
    (W : HeightOneSpectrum (𝓞 K))
    (x : W.adicCompletion K) :
    finitePlaceAdicCompletionMap K K W
        ⟨W, finitePlaceBelow_self W⟩ x =
      x := by
  let P : (W.valuation K).Completion → Prop := fun y =>
    finitePlaceAdicCompletionMap K K W
        ⟨W, finitePlaceBelow_self W⟩
        (HeightOneSpectrum.adicCompletion.ofCompletion y) =
      HeightOneSpectrum.adicCompletion.ofCompletion y
  change P x.toCompletion
  refine UniformSpace.Completion.induction_on
    (α := WithVal (W.valuation K)) x.toCompletion ?_ ?_
  · exact isClosed_eq
      ((finitePlaceAdicCompletionMap_continuous
        K K W ⟨W, finitePlaceBelow_self W⟩).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K W))
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K W)
  · intro r
    let k : K := WithVal.equiv (W.valuation K) r
    change
      finitePlaceAdicCompletionMap K K W
          ⟨W, finitePlaceBelow_self W⟩
          (k : W.adicCompletion K) =
        (k : W.adicCompletion K)
    rw [finitePlaceAdicCompletionMap_coe
      K K W ⟨W, finitePlaceBelow_self W⟩ k]
    simp

theorem finitePlaceAdicCompletionMap_comp
    {M : Type w}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    (vK : HeightOneSpectrum (𝓞 K))
    (vM : HeightOneSpectrum (𝓞 M))
    (vL : HeightOneSpectrum (𝓞 L))
    (hMK : finitePlaceBelow (K := K) vM = vK)
    (hLM : finitePlaceBelow (K := M) vL = vM)
    (hLK : finitePlaceBelow (K := K) vL = vK)
    (x : vK.adicCompletion K) :
    finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
        (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩ x) =
      finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩ x := by
  let P : (vK.valuation K).Completion → Prop := fun y =>
    finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
        (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩
          (HeightOneSpectrum.adicCompletion.ofCompletion y)) =
      finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩
        (HeightOneSpectrum.adicCompletion.ofCompletion y)
  change P x.toCompletion
  refine UniformSpace.Completion.induction_on
    (α := WithVal (vK.valuation K)) x.toCompletion ?_ ?_
  · exact isClosed_eq
      ((finitePlaceAdicCompletionMap_continuous
          M L vM ⟨vL, hLM⟩).comp
        ((finitePlaceAdicCompletionMap_continuous
            K M vK ⟨vM, hMK⟩).comp
          (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K vK)))
      ((finitePlaceAdicCompletionMap_continuous
          K L vK ⟨vL, hLK⟩).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K vK))
  · intro r
    let k : K := WithVal.equiv (vK.valuation K) r
    change
      finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
          (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩
            (k : vK.adicCompletion K)) =
        finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩
          (k : vK.adicCompletion K)
    rw [finitePlaceAdicCompletionMap_coe
        K M vK ⟨vM, hMK⟩ k,
      finitePlaceAdicCompletionMap_coe
        M L vM ⟨vL, hLM⟩ (algebraMap K M k),
      finitePlaceAdicCompletionMap_coe
        K L vK ⟨vL, hLK⟩ k,
      IsScalarTower.algebraMap_apply K M L]
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Completion.AdicCompletionComparison
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def finitePlaceExtensionAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    w.adicCompletion K →+*
      (finitePlaceExtensionCentre
        (K := K) (L := L) w a).adicCompletion L :=
  (finitePlaceExtensionAdicCompletionRingEquiv
      (K := K) (L := L) w a).toRingHom.comp
    ((AbsoluteValue.completionMap
      (HeightOneSpectrum.adicAbv K w) a.1 a.2).comp
      (relativeFinitePlaceCompletionAlgEquiv w).symm.toRingHom)

theorem finitePlaceExtensionAdicCompletionMap_coe
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : K) :
    finitePlaceExtensionAdicCompletionMap K L w a
        (x : w.adicCompletion K) =
      (algebraMap K L x :
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).adicCompletion L) := by
  have hcomparison :
      (relativeFinitePlaceCompletionAlgEquiv w).symm
          (x : w.adicCompletion K) =
        algebraMap K
          (HeightOneSpectrum.adicAbv K w).Completion x := by
    change
      (relativeFinitePlaceCompletionAlgEquiv w).symm
          (algebraMap K (w.adicCompletion K) x) =
        algebraMap K
          (HeightOneSpectrum.adicAbv K w).Completion x
    exact (relativeFinitePlaceCompletionAlgEquiv w).symm.commutes x
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
        (AbsoluteValue.completionMap
          (HeightOneSpectrum.adicAbv K w) a.1 a.2
          ((relativeFinitePlaceCompletionAlgEquiv w).symm
            (x : w.adicCompletion K))) =
      _
  rw [hcomparison,
    AbsoluteValue.completionMap_coe,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

theorem finitePlaceExtensionAdicCompletionMap_continuous
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    Continuous
      (finitePlaceExtensionAdicCompletionMap K L w a) := by
  have hrelative :
      Isometry (relativeFinitePlaceCompletionAlgEquiv w).symm :=
    AddMonoidHomClass.isometry_of_norm
      (relativeFinitePlaceCompletionAlgEquiv w).symm
      (relativeFinitePlaceCompletionAlgEquiv_symm_norm w)
  exact
    ((relativeFinitePlaceCompletionRingHom_isometry
      (finitePlaceExtensionCentre
        (K := K) (L := L) w a)).continuous.comp
      (finitePlaceExtensionCompletionRingEquiv_continuous
        (K := K) (L := L) w a)).comp
      ((AbsoluteValue.completionMap_isometry
        (HeightOneSpectrum.adicAbv K w) a.1 a.2).continuous.comp
        hrelative.continuous)

theorem finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K) :
    finitePlaceExtensionAdicCompletionMap K L w a x =
      finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a) x := by
  let P : (w.valuation K).Completion → Prop := fun y =>
    finitePlaceExtensionAdicCompletionMap K L w a
        (HeightOneSpectrum.adicCompletion.ofCompletion y) =
      finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a)
        (HeightOneSpectrum.adicCompletion.ofCompletion y)
  change P x.toCompletion
  refine UniformSpace.Completion.induction_on
    (α := WithVal (w.valuation K)) x.toCompletion ?_ ?_
  · change IsClosed
      {y | finitePlaceExtensionAdicCompletionMap K L w a
          (HeightOneSpectrum.adicCompletion.ofCompletion y) =
        finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a)
          (HeightOneSpectrum.adicCompletion.ofCompletion y)}
    exact isClosed_eq
      ((finitePlaceExtensionAdicCompletionMap_continuous K L w a).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w))
      ((finitePlaceAdicCompletionMap_continuous K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a)).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w))
  · intro r
    let k : K := WithVal.equiv (w.valuation K) r
    change
      finitePlaceExtensionAdicCompletionMap K L w a
          (HeightOneSpectrum.adicCompletion.ofCompletion
            (r : (w.valuation K).Completion)) =
        finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a)
          (HeightOneSpectrum.adicCompletion.ofCompletion
            (r : (w.valuation K).Completion))
    change
      finitePlaceExtensionAdicCompletionMap K L w a
          (k : w.adicCompletion K) =
        finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a)
          (k : w.adicCompletion K)
    rw [finitePlaceExtensionAdicCompletionMap_coe,
      finitePlaceAdicCompletionMap_coe]
    change
      (algebraMap K L k :
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).adicCompletion L) =
      (algebraMap K L k :
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).adicCompletion L)
    rfl

theorem finitePlaceAdicCompletionMap_moduleFinite
    [FiniteDimensional K L]
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    letI : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L w W).toAlgebra
    Module.Finite (w.adicCompletion K) (W.1.adicCompletion L) := by
  classical
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  let : Algebra
      (w.adicCompletion K)
      ((finitePlaceExtensionEquivAbove
        (K := K) (L := L) w a).1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L w
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w a)).toAlgebra
  let : Module
      (w.adicCompletion K)
      ((finitePlaceExtensionEquivAbove
        (K := K) (L := L) w a).1.adicCompletion L) :=
    Algebra.toModule
  let : Algebra (w.adicCompletion K) vK.Completion :=
    (relativeFinitePlaceCompletionAlgEquiv w).symm.toRingHom.toAlgebra
  let : Algebra vK.Completion a.1.Completion :=
    AbsoluteValue.completionAlgebra vK a.1 a.2
  let : Algebra (w.adicCompletion K) a.1.Completion :=
    ((algebraMap vK.Completion a.1.Completion).comp
      (relativeFinitePlaceCompletionAlgEquiv w).symm.toRingHom).toAlgebra
  let : IsScalarTower
      (w.adicCompletion K) vK.Completion a.1.Completion :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite (w.adicCompletion K) vK.Completion :=
    Module.Finite.of_surjective
      (Algebra.linearMap (w.adicCompletion K) vK.Completion)
      (relativeFinitePlaceCompletionAlgEquiv w).symm.surjective
  let : Module.Finite vK.Completion a.1.Completion :=
    completionModuleFinite vK hvK a
  let : Module.Finite (w.adicCompletion K) a.1.Completion :=
    Module.Finite.trans vK.Completion a.1.Completion
  let e :
      a.1.Completion ≃ₐ[w.adicCompletion K]
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a).1.adicCompletion L :=
    { __ :=
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) w a
      commutes' := fun x => by
        change
          finitePlaceExtensionAdicCompletionMap K L w a x =
            finitePlaceAdicCompletionMap K L w
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) w a) x
        exact
          finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
            K L w a x }
  exact Module.Finite.equiv e.toLinearEquiv

theorem finitePlaceExtensionAdicCompletionMap_norm
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K) :
    ‖finitePlaceExtensionAdicCompletionMap K L w a x‖ =
      ‖x‖ ^ finitePlaceExtensionExponent
        (K := K) (L := L) w a := by
  change
    ‖finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
        (AbsoluteValue.completionMap
          (HeightOneSpectrum.adicAbv K w) a.1 a.2
          ((relativeFinitePlaceCompletionAlgEquiv w).symm x))‖ =
      _
  rw [
    finitePlaceExtensionAdicCompletionRingEquiv_norm,
    (AbsoluteValue.completionMap_isometry
      (HeightOneSpectrum.adicAbv K w) a.1 a.2).norm_map_of_map_zero
        (map_zero
          (AbsoluteValue.completionMap
            (HeightOneSpectrum.adicAbv K w) a.1 a.2)),
    relativeFinitePlaceCompletionAlgEquiv_symm_norm]

theorem finitePlaceAdicCompletionMap_norm_le_one_iff
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : w.adicCompletion K) :
    ‖finitePlaceAdicCompletionMap K L w W x‖ ≤ 1 ↔
      ‖x‖ ≤ 1 := by
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  have hnorm :
      ‖finitePlaceExtensionAdicCompletionMap K L w a x‖ =
        ‖finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a) x‖ :=
    congrArg (fun y => ‖y‖)
      (finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
        K L w a x)
  rw [← hnorm,
    finitePlaceExtensionAdicCompletionMap_norm]
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one
      (finitePlaceExtensionExponent_pos
        (K := K) (L := L) w a)

theorem finitePlaceExtensionAdicCompletionMap_valued
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K) :
    Valued.v (finitePlaceExtensionAdicCompletionMap K L w a x) =
      Valued.v x ^ w.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).asIdeal := by
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) w a
  let : W.asIdeal.LiesOver w.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) w a
  by_cases hx : x = 0
  · subst x
    have he :
        w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        W.asIdeal w.ne_bot
    simp only [map_zero]
    exact (zero_pow he).symm
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v x.toCompletion
  let k : K := WithVal.equiv (w.valuation K) r
  have hkval : w.valuation K k = Valued.v x := by
    change Valued.v r = Valued.v x
    rw [← HeightOneSpectrum.adicCompletion.valued_toCompletion]
    exact hr.symm
  have hk : k ≠ 0 := by
    intro hk
    have : Valued.v x = 0 := by
      rw [← hkval, hk, map_zero]
    apply hx
    simpa using this
  let z : w.adicCompletion K := x * (k : w.adicCompletion K)⁻¹
  have hzval : Valued.v z = 1 := by
    simp [z, hkval, hx]
  have hznorm : ‖z‖ = 1 := by
    simp [FinitePlace.norm_def, hzval]
  have hmapznorm :
      ‖finitePlaceExtensionAdicCompletionMap K L w a z‖ = 1 := by
    rw [finitePlaceExtensionAdicCompletionMap_norm, hznorm]
    simp
  have hmapzval :
      Valued.v
        (finitePlaceExtensionAdicCompletionMap K L w a z) = 1 := by
    rw [FinitePlace.norm_def] at hmapznorm
    exact
      (WithZeroMulInt.toNNReal_eq_one_iff
        (Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a z))
        (HeightOneSpectrum.absNorm_ne_zero W)
        (HeightOneSpectrum.one_lt_absNorm_nnreal W).ne').mp
        (NNReal.eq hmapznorm)
  have hkcoe :
      (k : w.adicCompletion K) ≠ 0 := by
    change algebraMap K (w.adicCompletion K) k ≠ 0
    exact (map_ne_zero
      (algebraMap K (w.adicCompletion K))).2 hk
  have hx_factor :
      x = z * (k : w.adicCompletion K) := by
    dsimp [z]
    rw [mul_assoc, inv_mul_cancel₀ hkcoe, mul_one]
  calc
    Valued.v
        (finitePlaceExtensionAdicCompletionMap K L w a x) =
        Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a
            (z * (k : w.adicCompletion K))) := by
          rw [← hx_factor]
    _ = Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a z) *
        Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a
            (k : w.adicCompletion K)) := by
          rw [map_mul, map_mul]
    _ = Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a
            (k : w.adicCompletion K)) := by
          rw [hmapzval, one_mul]
    _ = W.valuation L (algebraMap K L k) := by
          rw [finitePlaceExtensionAdicCompletionMap_coe,
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    _ = (w.valuation K k) ^
          w.asIdeal.ramificationIdx' W.asIdeal :=
      by
        rw [Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal W.asIdeal w.ne_bot]
        exact (HeightOneSpectrum.valuation_liesOver L w W k).symm
    _ = Valued.v x ^
          w.asIdeal.ramificationIdx' W.asIdeal := by
      rw [hkval]

theorem finitePlaceAdicCompletionMap_valued
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : w.adicCompletion K) :
    Valued.v (finitePlaceAdicCompletionMap K L w W x) =
      Valued.v x ^ w.asIdeal.ramificationIdx' W.1.asIdeal := by
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [←
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap]
  exact finitePlaceExtensionAdicCompletionMap_valued K L w a x
end
end


-- ClassFieldTheory.LubinTate.Padic.MultiplicativeIntertwiner
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

noncomputable def padicStandardToMultiplicativeIntertwiner
    (p : ℕ) [Fact p.Prime] :
    PowerSeries (padicLocalField p).valuationSubring :=
  recursiveIntertwiner
    (padicMultiplicativeLubinTateSeries_isUniformizer p)
    (padicMultiplicativeLubinTateSeries p)
    (standardLubinTateSeries
      (padicMultiplicativeLubinTateSeries_isUniformizer p))
    (fun _ : Unit => 1)

theorem padicStandardToMultiplicativeIntertwiner_hasLinearTerm
    (p : ℕ) [Fact p.Prime] :
    HasLinearTerm (padicStandardToMultiplicativeIntertwiner p)
      (fun _ : Unit =>
        (1 : (padicLocalField p).valuationSubring)) :=
  recursiveIntertwiner_hasLinearTerm
    (padicMultiplicativeLubinTateSeries_isUniformizer p)
    (padicMultiplicativeLubinTateSeries p)
    (standardLubinTateSeries
      (padicMultiplicativeLubinTateSeries_isUniformizer p))
    (fun _ : Unit => 1)

theorem padicStandardToMultiplicativeIntertwiner_intertwines
    (p : ℕ) [Fact p.Prime] :
    Intertwines
      (padicMultiplicativeLubinTateSeries p)
      (standardLubinTateSeries
        (padicMultiplicativeLubinTateSeries_isUniformizer p))
      (padicStandardToMultiplicativeIntertwiner p) :=
  recursiveIntertwiner_intertwines
    (padicMultiplicativeLubinTateSeries_isUniformizer p)
    (padicMultiplicativeLubinTateSeries p)
    (standardLubinTateSeries
      (padicMultiplicativeLubinTateSeries_isUniformizer p))
    (fun _ : Unit => 1)

theorem padicStandardToMultiplicativeIntertwiner_functionalEquation
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.subst
        (padicStandardToMultiplicativeIntertwiner p)
        (padicMultiplicativeLubinTateSeries p).toPowerSeries =
      PowerSeries.subst
        (standardLubinTateSeries
          (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries
        (padicStandardToMultiplicativeIntertwiner p) := by
  have h :=
    padicStandardToMultiplicativeIntertwiner_intertwines p
  calc
    PowerSeries.subst
        (padicStandardToMultiplicativeIntertwiner p)
        (padicMultiplicativeLubinTateSeries p).toPowerSeries =
        MvPowerSeries.subst
          (fun i : Unit =>
            inVariable
              (standardLubinTateSeries
                (padicMultiplicativeLubinTateSeries_isUniformizer p)) i)
          (padicStandardToMultiplicativeIntertwiner p) :=
      h
    _ =
        PowerSeries.subst
          (standardLubinTateSeries
            (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries
          (padicStandardToMultiplicativeIntertwiner p) := by
      rw [PowerSeries.subst_def]
      congr 1
      funext i
      cases i
      exact
        PowerSeries.X_subst
          (standardLubinTateSeries
            (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries

theorem padicStandardToMultiplicativeIntertwiner_hasSubst
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.HasSubst
      (padicStandardToMultiplicativeIntertwiner p) :=
  (padicStandardToMultiplicativeIntertwiner_hasLinearTerm p).hasSubst

@[simp]
theorem padicStandardToMultiplicativeIntertwiner_coeff_one
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.coeff 1
        (padicStandardToMultiplicativeIntertwiner p) =
      1 :=
  (padicStandardToMultiplicativeIntertwiner_hasLinearTerm p).coeff_single ()

theorem padicStandardToMultiplicativeIntertwiner_endomorphism
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (standardLubinTateEndomorphism
          (padicMultiplicativeLubinTateSeries_isUniformizer p) a)
        (padicStandardToMultiplicativeIntertwiner p) =
      PowerSeries.subst
        (padicStandardToMultiplicativeIntertwiner p)
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let E := padicMultiplicativeLubinTateSeries p
  let Ebar := standardLubinTateSeries hπ
  let H := padicStandardToMultiplicativeIntertwiner p
  let S := standardLubinTateEndomorphism hπ a
  let M :=
    recursiveIntertwiner hπ E E (fun _ : Unit => a)
  have hH :
      HasLinearTerm H
        (fun _ : Unit =>
          (1 : (padicLocalField p).valuationSubring)) :=
    padicStandardToMultiplicativeIntertwiner_hasLinearTerm p
  have hS :
      HasLinearTerm S (fun _ : Unit => a) :=
    standardLubinTateEndomorphism_hasLinearTerm hπ a
  have hM :
      HasLinearTerm M (fun _ : Unit => a) :=
    recursiveIntertwiner_hasLinearTerm hπ E E (fun _ : Unit => a)
  have hleftLinearRaw :=
    hH.subst
      (G := fun _ : Unit => S)
      (M := fun _ : Unit => fun _ : Unit => a)
      (fun _ => hS)
  have hleftLinear :
      HasLinearTerm (PowerSeries.subst S H)
        (fun _ : Unit => a) := by
    simpa [PowerSeries.subst_def] using hleftLinearRaw
  have hrightLinearRaw :=
    hM.subst
      (G := fun _ : Unit => H)
      (M := fun _ : Unit => fun _ : Unit =>
        (1 : (padicLocalField p).valuationSubring))
      (fun _ => hH)
  have hrightLinear :
      HasLinearTerm (PowerSeries.subst H M)
        (fun _ : Unit => a) := by
    simpa [PowerSeries.subst_def] using hrightLinearRaw
  have hHIntertwines :
      Intertwines E Ebar H :=
    padicStandardToMultiplicativeIntertwiner_intertwines p
  have hSIntertwines :
      Intertwines Ebar Ebar S :=
    standardLubinTateEndomorphism_intertwines hπ a
  have hMIntertwines :
      Intertwines E E M :=
    recursiveIntertwiner_intertwines hπ E E (fun _ : Unit => a)
  have hleftIntertwines :
      Intertwines E Ebar (PowerSeries.subst S H) :=
    hHIntertwines.powerSeries_subst hH.hasSubst
      hSIntertwines hS.hasSubst
  have hrightIntertwines :
      Intertwines E Ebar (PowerSeries.subst H M) :=
    hMIntertwines.powerSeries_subst hM.hasSubst
      hHIntertwines hH.hasSubst
  exact
    eq_of_hasLinearTerm_of_intertwines hπ E Ebar
      (fun _ : Unit => a)
      hleftLinear hleftIntertwines
      hrightLinear hrightIntertwines

noncomputable def padicMultiplicativeToStandardIntertwiner
    (p : ℕ) [Fact p.Prime] :
    PowerSeries (padicLocalField p).valuationSubring :=
  recursiveIntertwiner
    (padicMultiplicativeLubinTateSeries_isUniformizer p)
    (standardLubinTateSeries
      (padicMultiplicativeLubinTateSeries_isUniformizer p))
    (padicMultiplicativeLubinTateSeries p)
    (fun _ : Unit => 1)

theorem padicMultiplicativeToStandardIntertwiner_hasLinearTerm
    (p : ℕ) [Fact p.Prime] :
    HasLinearTerm (padicMultiplicativeToStandardIntertwiner p)
      (fun _ : Unit =>
        (1 : (padicLocalField p).valuationSubring)) :=
  recursiveIntertwiner_hasLinearTerm
    (padicMultiplicativeLubinTateSeries_isUniformizer p)
    (standardLubinTateSeries
      (padicMultiplicativeLubinTateSeries_isUniformizer p))
    (padicMultiplicativeLubinTateSeries p)
    (fun _ : Unit => 1)

theorem padicMultiplicativeToStandardIntertwiner_intertwines
    (p : ℕ) [Fact p.Prime] :
    Intertwines
      (standardLubinTateSeries
        (padicMultiplicativeLubinTateSeries_isUniformizer p))
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeToStandardIntertwiner p) :=
  recursiveIntertwiner_intertwines
    (padicMultiplicativeLubinTateSeries_isUniformizer p)
    (standardLubinTateSeries
      (padicMultiplicativeLubinTateSeries_isUniformizer p))
    (padicMultiplicativeLubinTateSeries p)
    (fun _ : Unit => 1)

theorem padicMultiplicativeToStandardIntertwiner_functionalEquation
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.subst
        (padicMultiplicativeToStandardIntertwiner p)
        (standardLubinTateSeries
          (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries =
      PowerSeries.subst
        (padicMultiplicativeLubinTateSeries p).toPowerSeries
        (padicMultiplicativeToStandardIntertwiner p) := by
  have h :=
    padicMultiplicativeToStandardIntertwiner_intertwines p
  calc
    PowerSeries.subst
        (padicMultiplicativeToStandardIntertwiner p)
        (standardLubinTateSeries
          (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries =
        MvPowerSeries.subst
          (fun i : Unit =>
            inVariable (padicMultiplicativeLubinTateSeries p) i)
          (padicMultiplicativeToStandardIntertwiner p) :=
      h
    _ =
        PowerSeries.subst
          (padicMultiplicativeLubinTateSeries p).toPowerSeries
          (padicMultiplicativeToStandardIntertwiner p) := by
      rw [PowerSeries.subst_def]
      congr 1
      funext i
      cases i
      exact
        PowerSeries.X_subst
          (padicMultiplicativeLubinTateSeries p).toPowerSeries

theorem padicMultiplicativeToStandardIntertwiner_hasSubst
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.HasSubst
      (padicMultiplicativeToStandardIntertwiner p) :=
  (padicMultiplicativeToStandardIntertwiner_hasLinearTerm p).hasSubst

theorem padicStandardToMultiplicativeIntertwiner_subst_reverse
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.subst
        (padicMultiplicativeToStandardIntertwiner p)
        (padicStandardToMultiplicativeIntertwiner p) =
      PowerSeries.X := by
  have hcomp :=
    (padicStandardToMultiplicativeIntertwiner_hasLinearTerm p).subst
      (G := fun _ : Unit =>
        padicMultiplicativeToStandardIntertwiner p)
      (M := fun _ : Unit => fun _ : Unit =>
        (1 : (padicLocalField p).valuationSubring))
      (fun _ =>
        padicMultiplicativeToStandardIntertwiner_hasLinearTerm p)
  have hcomp' :
      HasLinearTerm
        (PowerSeries.subst
          (padicMultiplicativeToStandardIntertwiner p)
          (padicStandardToMultiplicativeIntertwiner p))
        (fun _ : Unit =>
          (1 : (padicLocalField p).valuationSubring)) := by
    simpa [PowerSeries.subst_def] using hcomp
  have hIcomp :=
    (padicStandardToMultiplicativeIntertwiner_intertwines p).powerSeries_subst
      (padicStandardToMultiplicativeIntertwiner_hasSubst p)
      (padicMultiplicativeToStandardIntertwiner_intertwines p)
      (padicMultiplicativeToStandardIntertwiner_hasSubst p)
  have hX :
      HasLinearTerm
        (PowerSeries.X :
          PowerSeries (padicLocalField p).valuationSubring)
        (fun _ : Unit => 1) := by
    simpa [PowerSeries.X] using
      (hasLinearTerm_X
        (R := (padicLocalField p).valuationSubring) ())
  exact
    eq_of_hasLinearTerm_of_intertwines
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => 1)
      hcomp' hIcomp hX
      (intertwines_X (padicMultiplicativeLubinTateSeries p) ())

theorem padicMultiplicativeToStandardIntertwiner_subst_reverse
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.subst
        (padicStandardToMultiplicativeIntertwiner p)
        (padicMultiplicativeToStandardIntertwiner p) =
      PowerSeries.X := by
  have hcomp :=
    (padicMultiplicativeToStandardIntertwiner_hasLinearTerm p).subst
      (G := fun _ : Unit =>
        padicStandardToMultiplicativeIntertwiner p)
      (M := fun _ : Unit => fun _ : Unit =>
        (1 : (padicLocalField p).valuationSubring))
      (fun _ =>
        padicStandardToMultiplicativeIntertwiner_hasLinearTerm p)
  have hcomp' :
      HasLinearTerm
        (PowerSeries.subst
          (padicStandardToMultiplicativeIntertwiner p)
          (padicMultiplicativeToStandardIntertwiner p))
        (fun _ : Unit =>
          (1 : (padicLocalField p).valuationSubring)) := by
    simpa [PowerSeries.subst_def] using hcomp
  have hIcomp :=
    (padicMultiplicativeToStandardIntertwiner_intertwines p).powerSeries_subst
      (padicMultiplicativeToStandardIntertwiner_hasSubst p)
      (padicStandardToMultiplicativeIntertwiner_intertwines p)
      (padicStandardToMultiplicativeIntertwiner_hasSubst p)
  have hX :
      HasLinearTerm
        (PowerSeries.X :
          PowerSeries (padicLocalField p).valuationSubring)
        (fun _ : Unit => 1) := by
    simpa [PowerSeries.X] using
      (hasLinearTerm_X
        (R := (padicLocalField p).valuationSubring) ())
  exact
    eq_of_hasLinearTerm_of_intertwines
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (standardLubinTateSeries
        (padicMultiplicativeLubinTateSeries_isUniformizer p))
      (standardLubinTateSeries
        (padicMultiplicativeLubinTateSeries_isUniformizer p))
      (fun _ : Unit => 1)
      hcomp' hIcomp hX
      (intertwines_X
        (standardLubinTateSeries
          (padicMultiplicativeLubinTateSeries_isUniformizer p)) ())

end LubinTate

end
end


-- GaloisCohomology.Kummer.Concrete.FiniteDualSeparation
section
noncomputable section

namespace KummerTheory

def characterToNthRoots
    {G K : Type*} [Group G] [Field K]
    (n : ℕ+) (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (φ : G →* Kˣ) : G →* nthRootsSubgroup K (n : ℕ) where
  toFun g :=
    ⟨φ g, by
      calc
        φ g ^ (n : ℕ) = φ (g ^ (n : ℕ)) := (map_pow φ g (n : ℕ)).symm
        _ = 1 := by rw [hexponent g, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one φ
  map_mul' := by
    intro g h
    apply Subtype.ext
    exact map_mul φ g h

@[simp] theorem characterToNthRoots_apply
    {G K : Type*} [Group G] [Field K]
    (n : ℕ+) (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (φ : G →* Kˣ) (g : G) :
    (characterToNthRoots n hexponent φ g : Kˣ) = φ g :=
  rfl

theorem exists_nthRoots_character_apply_ne_one
    {G K : Type*} [CommGroup G] [Finite G] [Field K]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* nthRootsSubgroup K (n : ℕ), χ g ≠ 1 := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨zeta, hzeta⟩ := hmu
  have hzeta_primitive : IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hzeta
  let : HasEnoughRootsOfUnity K (n : ℕ) :=
    { prim := ⟨zeta, hzeta_primitive⟩
      cyc := rootsOfUnity.isCyclic K (n : ℕ) }
  have hexponent_dvd : Monoid.exponent G ∣ (n : ℕ) :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun q => by
      simpa only using hexponent q)
  let : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K hexponent_dvd
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G K hg
  refine ⟨characterToNthRoots n hexponent φ, ?_⟩
  intro h
  apply hφ
  exact congrArg Subtype.val h

def nthRootsSubgroupMap
    (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    nthRootsSubgroup K n →* nthRootsSubgroup L n where
  toFun z :=
    ⟨Units.map (algebraMap K L).toMonoidHom z.1, by
      calc
        Units.map (algebraMap K L).toMonoidHom z.1 ^ n =
            Units.map (algebraMap K L).toMonoidHom (z.1 ^ n) :=
          (map_pow (Units.map (algebraMap K L).toMonoidHom) z.1 n).symm
        _ = 1 := by rw [z.2, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap K L).toMonoidHom)
  map_mul' := by
    intro z w
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap K L).toMonoidHom) z.1 w.1

theorem nthRootsSubgroupMap_injective
    (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Function.Injective (nthRootsSubgroupMap K L n) := by
  intro z w h
  apply Subtype.ext
  apply (Units.map_injective (f := (algebraMap K L).toMonoidHom)
    (algebraMap K L).injective)
  exact congrArg Subtype.val h

def nthRootsSubgroupEquivRootsOfUnity
    (K : Type*) [Field K] (n : ℕ) :
    nthRootsSubgroup K n ≃* rootsOfUnity n K where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable instance nthRootsSubgroupFintype
    (K : Type*) [Field K] (n : ℕ) [NeZero n] : Fintype (nthRootsSubgroup K n) :=
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  Fintype.ofEquiv (rootsOfUnity n K)
    (nthRootsSubgroupEquivRootsOfUnity K n).symm.toEquiv

def nthRootsSubgroupEquivOfPrimitiveRoots
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    nthRootsSubgroup K (n : ℕ) ≃* nthRootsSubgroup L (n : ℕ) :=
  MulEquiv.ofBijective (nthRootsSubgroupMap K L (n : ℕ))
    ⟨nthRootsSubgroupMap_injective K L (n : ℕ), by
      intro u
      obtain ⟨zeta, hzeta⟩ :=
        nthRootsOfUnityInBase_of_primitiveRoots
          (K := K) (L := L) n hmu u.1 u.2
      have hzeta_pow : zeta ^ (n : ℕ) = 1 := by
        apply (Units.map_injective (f := (algebraMap K L).toMonoidHom)
          (algebraMap K L).injective)
        calc
          Units.map (algebraMap K L).toMonoidHom (zeta ^ (n : ℕ)) =
              (Units.map (algebraMap K L).toMonoidHom zeta) ^ (n : ℕ) :=
            map_pow (Units.map (algebraMap K L).toMonoidHom) zeta (n : ℕ)
          _ = u.1 ^ (n : ℕ) := by rw [hzeta]
          _ = 1 := u.2
          _ = Units.map (algebraMap K L).toMonoidHom 1 :=
            (map_one (Units.map (algebraMap K L).toMonoidHom)).symm
      exact ⟨⟨zeta, hzeta_pow⟩, Subtype.ext hzeta⟩⟩

def unitCharactersEquivNthRoots
    {G K : Type*} [CommGroup G] [Field K]
    (n : ℕ+) (hexponent : ∀ g : G, g ^ (n : ℕ) = 1) :
    (G →* Kˣ) ≃* (G →* nthRootsSubgroup K (n : ℕ)) where
  toFun := characterToNthRoots n hexponent
  invFun χ := (nthRootsSubgroup K (n : ℕ)).subtype.comp χ
  left_inv φ := by
    apply MonoidHom.ext
    intro g
    rfl
  right_inv χ := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    rfl
  map_mul' φ ψ := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    rfl

theorem finiteNthRootsCharacterDuality
    {G K L : Type*} [CommGroup G] [Finite G]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1) :
    Nonempty ((G →* nthRootsSubgroup L (n : ℕ)) ≃* G) := by
  let rootsEquiv := nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨zeta, hzeta⟩ := hmu
  have hzeta_primitive : IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hzeta
  let : HasEnoughRootsOfUnity K (n : ℕ) :=
    { prim := ⟨zeta, hzeta_primitive⟩
      cyc := rootsOfUnity.isCyclic K (n : ℕ) }
  have hexponent_dvd : Monoid.exponent G ∣ (n : ℕ) :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun g => by
      simpa only using hexponent g)
  let : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K hexponent_dvd
  obtain ⟨dual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G K
  exact ⟨(rootsEquiv.monoidHomCongrRight (M := G)).symm |>.trans
    (unitCharactersEquivNthRoots n hexponent).symm |>.trans dual⟩

theorem exists_nthRoots_character_apply_ne_one_in_extension
    {G K L : Type*} [CommGroup G] [Finite G]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* nthRootsSubgroup L (n : ℕ), χ g ≠ 1 := by
  obtain ⟨χ, hχ⟩ :=
    exists_nthRoots_character_apply_ne_one n hmu hexponent hg
  refine ⟨(nthRootsSubgroupMap K L (n : ℕ)).comp χ, ?_⟩
  intro h
  apply hχ
  apply nthRootsSubgroupMap_injective K L (n : ℕ)
  simpa using h

def transposeCharacterEquiv
    {G R M : Type*} [CommGroup G] [CommGroup R] [CommGroup M]
    (e : R ≃* (G →* M)) : G →* (R →* M) where
  toFun g :=
    { toFun := fun r => e r g
      map_one' := by simp
      map_mul' := by
        intro r s
        exact congrArg (fun χ : G →* M => χ g) (map_mul e r s) }
  map_one' := by
    apply MonoidHom.ext
    intro r
    exact map_one (e r)
  map_mul' := by
    intro g h
    apply MonoidHom.ext
    intro r
    exact map_mul (e r) g h

@[simp] theorem transposeCharacterEquiv_apply
    {G R M : Type*} [CommGroup G] [CommGroup R] [CommGroup M]
    (e : R ≃* (G →* M)) (g : G) (r : R) :
    transposeCharacterEquiv e g r = e r g :=
  rfl

theorem transposeCharacterEquiv_injective
    {G R K L : Type*} [CommGroup G] [Finite G] [CommGroup R]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (e : R ≃* (G →* nthRootsSubgroup L (n : ℕ))) :
    Function.Injective (transposeCharacterEquiv e) := by
  intro g h hgh
  apply div_eq_one.mp
  by_contra hdiv
  obtain ⟨χ, hχ⟩ :=
    exists_nthRoots_character_apply_ne_one_in_extension
      (G := G) (K := K) (L := L) n hmu hexponent hdiv
  obtain ⟨r, hr⟩ := e.surjective χ
  have hquotient : transposeCharacterEquiv e (g / h) = 1 := by
    rw [map_div, hgh]
    exact div_self' (transposeCharacterEquiv e h)
  have hvalue := congrArg
    (fun ψ : R →* nthRootsSubgroup L (n : ℕ) => ψ r) hquotient
  change e r (g / h) = 1 at hvalue
  apply hχ
  simpa only [hr] using hvalue

theorem transposeCharacterEquiv_surjective
    {G R K L : Type*} [CommGroup G] [Finite G] [CommGroup R]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (e : R ≃* (G →* nthRootsSubgroup L (n : ℕ))) :
    Function.Surjective (transposeCharacterEquiv e) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : Finite (G →* nthRootsSubgroup L (n : ℕ)) :=
    Finite.of_injective
      (fun χ : G →* nthRootsSubgroup L (n : ℕ) =>
        (χ : G → nthRootsSubgroup L (n : ℕ))) DFunLike.coe_injective
  let : Finite R := Finite.of_equiv
    (G →* nthRootsSubgroup L (n : ℕ)) e.symm.toEquiv
  have hRexponent : ∀ r : R, r ^ (n : ℕ) = 1 := by
    intro r
    apply e.injective
    rw [map_pow, map_one]
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    exact (e r g).2
  obtain ⟨dualR⟩ := finiteNthRootsCharacterDuality
    (G := R) (K := K) (L := L) n hmu hRexponent
  obtain ⟨dualG⟩ := finiteNthRootsCharacterDuality
    (G := G) (K := K) (L := L) n hmu hexponent
  let targetEquivG : (R →* nthRootsSubgroup L (n : ℕ)) ≃ G :=
    dualR.toEquiv.trans (e.toEquiv.trans dualG.toEquiv)
  exact (transposeCharacterEquiv_injective n hmu hexponent e).surjective_of_finite
    targetEquivG.symm

def transposeCharacterMulEquiv
    {G R K L : Type*} [CommGroup G] [Finite G] [CommGroup R]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (e : R ≃* (G →* nthRootsSubgroup L (n : ℕ))) :
    G ≃* (R →* nthRootsSubgroup L (n : ℕ)) :=
  MulEquiv.ofBijective (transposeCharacterEquiv e)
    ⟨transposeCharacterEquiv_injective n hmu hexponent e,
      transposeCharacterEquiv_surjective n hmu hexponent e⟩

end KummerTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.BaseComparison.EmbeddedInertiaComparison
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem
    intrinsicExtensionInertia_iff_ambientEmbeddedField
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (tau : (intrinsicAbstractBase F).toSubgroup),
      let jF : E →ₐ[F] SeparableClosure K :=
        { j with commutes' := fun x => rfl }
      let jI : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp jF
      let EI :=
        finiteGaloisAbstractExtensionOfEmbedding F E jI
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      tau ∈ (localResidueDatum F).extensionInertiaWithin
          (intrinsicAbstractBase F) EI.field EI.below ↔
        intrinsicBaseEquivAmbientEmbeddedField K F i e tau ∈
          (localResidueDatum K).extensionInertiaWithin
            H₀ J₀ hJH := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e tau
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  have hRange :
      AlgHom.fieldRange i ≤ AlgHom.fieldRange j := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    exact (AlgHom.fieldRange i).fixingSubgroup_le hRange
  let hHabsolute : Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H₀ (le_baseField H₀)) := by
    exact ambientEmbeddedAbsoluteQuotientFinite K F i
  let H : FiniteAbstractField
      Gal(SeparableClosure K / K) :=
    ⟨H₀, ambientEmbeddedAbsoluteQuotientFinite K F i⟩
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  let RH :=
    H.toFiniteResidueAbstractField (localResidueDatum K)
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  let tauRF : RF.field.toSubgroup :=
    ⟨tau.1, tau.2⟩
  let psiTauRH : RH.field.toSubgroup :=
    ⟨(psi tau).1, (psi tau).2⟩
  have hdegree :
      (localResidueDatum F).normalizedDegree RF tauRF =
        (localResidueDatum K).normalizedDegree RH psiTauRH := by
    simpa [RF, RH, psi, tauRF, psiTauRH] using
      intrinsicBase_normalizedDegree_eq_ambientEmbeddedField
        K F i e tau
  change
    (tau ∈ extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below ∧
      tau ∈ (localResidueDatum F).fieldInertiaWithin
        (intrinsicAbstractBase F)) ↔
    (psi tau ∈ extensionSubgroup H₀ J₀ hJH ∧
      psi tau ∈ (localResidueDatum K).fieldInertiaWithin H₀)
  constructor
  · rintro ⟨htauExtension, htauInertia⟩
    refine
      ⟨(intrinsicExtensionSubgroup_iff_ambientEmbeddedField
        K F E j e tau).1 htauExtension, ?_⟩
    have htauRF :
        tauRF ∈
          (localResidueDatum F).fieldInertiaWithin RF.field := by
      exact htauInertia
    have hnormalizedRF :
        (localResidueDatum F).normalizedDegree RF tauRF = 1 := by
      change
        tauRF ∈
          ((localResidueDatum F).normalizedDegree RF).toMonoidHom.ker
      rw [(localResidueDatum F).normalizedDegree_ker RF]
      exact htauRF
    have hnormalizedRH :
        (localResidueDatum K).normalizedDegree RH psiTauRH = 1 :=
      hdegree.symm.trans hnormalizedRF
    change
      psiTauRH ∈
        (localResidueDatum K).fieldInertiaWithin RH.field
    rw [← (localResidueDatum K).normalizedDegree_ker RH]
    exact hnormalizedRH
  · rintro ⟨hpsiExtension, hpsiInertia⟩
    refine
      ⟨(intrinsicExtensionSubgroup_iff_ambientEmbeddedField
        K F E j e tau).2 hpsiExtension, ?_⟩
    have hpsiTauRH :
        psiTauRH ∈
          (localResidueDatum K).fieldInertiaWithin RH.field := by
      exact hpsiInertia
    have hnormalizedRH :
        (localResidueDatum K).normalizedDegree RH psiTauRH = 1 := by
      change
        psiTauRH ∈
          ((localResidueDatum K).normalizedDegree RH).toMonoidHom.ker
      rw [(localResidueDatum K).normalizedDegree_ker RH]
      exact hpsiTauRH
    have hnormalizedRF :
        (localResidueDatum F).normalizedDegree RF tauRF = 1 :=
      hdegree.trans hnormalizedRH
    change
      tauRF ∈
        (localResidueDatum F).fieldInertiaWithin RF.field
    rw [← (localResidueDatum F).normalizedDegree_ker RF]
    exact hnormalizedRF

theorem
    map_intrinsicExtensionInertia_eq_ambientEmbeddedField
    (K F E : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation F)]
    [FiniteDimensional F E] [IsGalois F E]
    (j : E →ₐ[K] SeparableClosure K) :
    let i :=
      j.comp (IsScalarTower.toAlgHom K F E)
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    letI : Algebra F (SeparableClosure K) :=
      i.toRingHom.toAlgebra
    ∀ e : SeparableClosure F ≃ₐ[F] SeparableClosure K,
      let jF : E →ₐ[F] SeparableClosure K :=
        { j with commutes' := fun x => rfl }
      let jI : E →ₐ[F] SeparableClosure F :=
        e.symm.toAlgHom.comp jF
      let EI :=
        finiteGaloisAbstractExtensionOfEmbedding F E jI
      let H₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange i)
      let J₀ :=
        closedFixingSubgroup K (SeparableClosure K)
          (AlgHom.fieldRange j)
      let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
        change
          (AlgHom.fieldRange j).fixingSubgroup ≤
            (AlgHom.fieldRange i).fixingSubgroup
        apply (AlgHom.fieldRange i).fixingSubgroup_le
        intro x hx
        rcases hx with ⟨y, rfl⟩
        exact ⟨algebraMap F E y, rfl⟩
      let psi :=
        intrinsicBaseEquivAmbientEmbeddedField K F i e
      ((localResidueDatum F).extensionInertiaWithin
          (intrinsicAbstractBase F) EI.field EI.below).map
          psi.toMonoidHom =
        (localResidueDatum K).extensionInertiaWithin
          H₀ J₀ hJH := by
  dsimp only
  let i :=
    j.comp (IsScalarTower.toAlgHom K F E)
  let : Algebra F (SeparableClosure K) :=
    i.toRingHom.toAlgebra
  intro e
  let jF : E →ₐ[F] SeparableClosure K :=
    { j with commutes' := fun x => rfl }
  let jI : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp jF
  let EI :=
    finiteGaloisAbstractExtensionOfEmbedding F E jI
  let H₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change
      (AlgHom.fieldRange j).fixingSubgroup ≤
        (AlgHom.fieldRange i).fixingSubgroup
    apply (AlgHom.fieldRange i).fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap F E y, rfl⟩
  let psi :=
    intrinsicBaseEquivAmbientEmbeddedField K F i e
  ext sigma
  constructor
  · rintro ⟨tau, htau, rfl⟩
    exact
      (intrinsicExtensionInertia_iff_ambientEmbeddedField
        K F E j e tau).1 htau
  · intro hsigma
    let tau :
        (intrinsicAbstractBase F).toSubgroup :=
      psi.symm sigma
    refine ⟨tau, ?_, psi.apply_symm_apply sigma⟩
    apply
      (intrinsicExtensionInertia_iff_ambientEmbeddedField
        K F E j e tau).2
    have htauImage : psi tau = sigma :=
      psi.apply_symm_apply sigma
    rw [htauImage]
    exact hsigma

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.BaseComparison.FixedFieldNormQuotient
section
noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

theorem map_fixedFieldFiniteNormSubgroup_eq_additiveNormSubgroup
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω] [IsSepClosed Ω]
    (K L : ClosedSubgroup Gal(Ω / k))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup (baseField Gal(Ω / k)) K
          (le_baseField K))] :
    (finiteNormSubgroup (galoisAmbientUnitsRep k Ω) K L hLK).map
        (abstractFixedFieldUnitsEquivGaloisFixed
          k Ω K).symm.toAddMonoidHom =
      additiveNormSubgroup
        (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK) := by
  let F : IntermediateField k Ω :=
    abstractFixedField k Ω K
  let E : IntermediateField F Ω :=
    abstractRelativeFixedField k Ω hLK
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKabsolute hfinite
  let e := abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ⟨b, rfl⟩
    let u : Eˣ := Additive.toMul
      ((abstractRelativeFixedFieldUnitsEquivGaloisFixed
        k Ω K L hLK).symm b)
    have hb :
        abstractRelativeFixedFieldUnitsEquivGaloisFixed
            k Ω K L hLK (Additive.ofMul u) = b := by
      change
        abstractRelativeFixedFieldUnitsEquivGaloisFixed k Ω K L hLK
            ((abstractRelativeFixedFieldUnitsEquivGaloisFixed
              k Ω K L hLK).symm b) = b
      exact
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK).apply_symm_apply b
    rw [← hb,
      relativeNorm_abstractFixedFieldUnit_eq_normUnits
        k Ω K L hLK]
    change e.symm
        (e (Additive.ofMul (normUnits F E u))) ∈ additiveNormSubgroup F E
    rw [e.symm_apply_apply]
    exact ⟨u, rfl⟩
  · intro hy
    change Additive.toMul y ∈ localNormSubgroup F E at hy
    rcases hy with ⟨u, hu⟩
    refine
      ⟨e (Additive.ofMul (normUnits F E u)), ?_, ?_⟩
    · refine
        ⟨abstractRelativeFixedFieldUnitsEquivGaloisFixed
            k Ω K L hLK (Additive.ofMul u), ?_⟩
      exact
        relativeNorm_abstractFixedFieldUnit_eq_normUnits
          k Ω K L hLK u
    · change e.symm
        (e (Additive.ofMul (normUnits F E u))) = y
      rw [e.symm_apply_apply]
      exact congrArg Additive.ofMul hu

noncomputable def fixedFieldFiniteNormQuotientEquivNormQuotient
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω] [IsSepClosed Ω]
    (K L : ClosedSubgroup Gal(Ω / k))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup (baseField Gal(Ω / k)) K
          (le_baseField K))] :
    FiniteNormQuotient (galoisAmbientUnitsRep k Ω) K L hLK ≃+
      Additive
        (NormQuotient
          (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK)) := by
  let F : IntermediateField k Ω :=
    abstractFixedField k Ω K
  let E : IntermediateField F Ω :=
    abstractRelativeFixedField k Ω hLK
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKabsolute hfinite
  let S := finiteNormSubgroup (galoisAmbientUnitsRep k Ω) K L hLK
  let normAdd : Additive Fˣ →+ Additive (NormQuotient F E) :=
    MonoidHom.toAdditive (normClass F E)
  let T := normAdd.ker
  let e := abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  have hmap : S.map e.symm.toAddMonoidHom = T := by
    simpa [S, T, normAdd, e] using
      (map_fixedFieldFiniteNormSubgroup_eq_additiveNormSubgroup
        k Ω K L hLK).trans
        (additiveNormSubgroup_eq_ker_quotient_map F E)
  have hforward : S ≤ AddSubgroup.comap e.symm.toAddMonoidHom T := by
    intro x hx
    change e.symm x ∈ T
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  have hinverse : T ≤ AddSubgroup.comap e.toAddMonoidHom S := by
    intro y hy
    change e y ∈ S
    have hy' : y ∈ S.map e.symm.toAddMonoidHom := by
      rw [hmap]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    have heq : e y = x := by
      apply e.symm.injective
      simpa using hxy.symm
    rw [heq]
    exact hx
  let f :
      (ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω) K ⧸ S) →+
        (Additive Fˣ ⧸ T) :=
    QuotientAddGroup.map S T e.symm.toAddMonoidHom hforward
  let g :
      (Additive Fˣ ⧸ T) →+
        (ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω) K ⧸ S) :=
    QuotientAddGroup.map T S e.toAddMonoidHom hinverse
  let modelEquiv :
      (ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω) K ⧸ S) ≃+
        (Additive Fˣ ⧸ T) :=
    { toFun := f
      invFun := g
      left_inv := by
        intro q
        refine QuotientAddGroup.induction_on q ?_
        intro x
        change ↑(e (e.symm x)) =
          (↑x : ambientFixedAddSubgroup
            (galoisAmbientUnitsRep k Ω) K ⧸ S)
        rw [e.apply_symm_apply]
      right_inv := by
        intro q
        refine QuotientAddGroup.induction_on q ?_
        intro x
        change ↑(e.symm (e x)) = (↑x : Additive Fˣ ⧸ T)
        rw [e.symm_apply_apply]
      map_add' := f.map_add }
  let quotientEquiv :
      (Additive Fˣ ⧸ T) ≃+ Additive (NormQuotient F E) :=
    QuotientAddGroup.quotientKerEquivOfSurjective normAdd
      (QuotientGroup.mk'_surjective
        (localNormSubgroup
          (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK)))
  exact
    (finiteNormQuotientConcreteEquiv
      (galoisAmbientUnitsRep k Ω) K L hLK).trans
      (modelEquiv.trans quotientEquiv)

theorem fixedFieldFiniteNormQuotientEquivNormQuotient_finiteNormClass
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω] [IsSepClosed Ω]
    (K L : ClosedSubgroup Gal(Ω / k))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup (baseField Gal(Ω / k)) K
          (le_baseField K))]
    (a : ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω) K) :
    fixedFieldFiniteNormQuotientEquivNormQuotient
        k Ω K L hLK
        (finiteNormClass (galoisAmbientUnitsRep k Ω) K L hLK a) =
      MonoidHom.toAdditive
        (normClass
          (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK))
        ((abstractFixedFieldUnitsEquivGaloisFixed k Ω K).symm a) := by
  let F : IntermediateField k Ω :=
    abstractFixedField k Ω K
  let E : IntermediateField F Ω :=
    abstractRelativeFixedField k Ω hLK
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKabsolute hfinite
  let S := finiteNormSubgroup (galoisAmbientUnitsRep k Ω) K L hLK
  let normAdd : Additive Fˣ →+ Additive (NormQuotient F E) :=
    MonoidHom.toAdditive (normClass F E)
  let T := normAdd.ker
  let e := abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  have hmap : S.map e.symm.toAddMonoidHom = T := by
    simpa [S, T, normAdd, e] using
      (map_fixedFieldFiniteNormSubgroup_eq_additiveNormSubgroup
        k Ω K L hLK).trans
        (additiveNormSubgroup_eq_ker_quotient_map F E)
  have hforward : S ≤ AddSubgroup.comap e.symm.toAddMonoidHom T := by
    intro x hx
    change e.symm x ∈ T
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  simp only [fixedFieldFiniteNormQuotientEquivNormQuotient,
    finiteNormQuotientConcreteEquiv_finiteNormClass,
    AddEquiv.trans_apply,
    QuotientAddGroup.quotientKerEquivOfSurjective,
    QuotientAddGroup.quotientKerEquivOfRightInverse]
  change QuotientAddGroup.kerLift normAdd
      (QuotientAddGroup.map S T e.symm.toAddMonoidHom hforward
        (QuotientAddGroup.mk' S a)) =
    normAdd (e.symm a)
  rw [QuotientAddGroup.map_mk', QuotientAddGroup.kerLift_mk]
  rfl

theorem abstractFixedFieldNormResidueSymbol_apply_primeNorm
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω] [IsSepClosed Ω]
    (D : DegreeData Gal(Ω / k))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k Ω))
    (K L : ClosedSubgroup Gal(Ω / k))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup (baseField Gal(Ω / k)) K
          (le_baseField K))]
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (σ : D.FrobeniusElements
      ((⟨K, hKabsolute⟩ : FiniteAbstractField
        Gal(Ω / k)).toFiniteResidueAbstractField D) L hLK)
    (hσ : D.frobeniusRestriction
      ((⟨K, hKabsolute⟩ : FiniteAbstractField
        Gal(Ω / k)).toFiniteResidueAbstractField D) L hLK σ = q)
    (π : ambientFixedAddSubgroup (galoisAmbientUnitsRep k Ω)
      (D.frobeniusFixedField
        ((⟨K, hKabsolute⟩ : FiniteAbstractField
          Gal(Ω / k)).toFiniteResidueAbstractField D)
        L hLK σ))
    (hπ :
      let KF : FiniteAbstractField Gal(Ω / k) :=
        ⟨K, hKabsolute⟩
      let KR := KF.toFiniteResidueAbstractField D
      let S := D.frobeniusFixedField KR L hLK σ
      let hSK := D.frobeniusFixedField_le KR L hLK σ
      letI : Finite
          (K.toSubgroup ⧸ extensionSubgroup K S hSK) :=
        D.frobeniusFixedField_finite KR L hLK σ
      let Sigma : FiniteAbstractField Gal(Ω / k) :=
        ⟨S, D.frobeniusFixedField_absoluteFinite KF L hLK σ⟩
      v.IsPrimeElement Sigma π) :
    let KF : FiniteAbstractField Gal(Ω / k) :=
      ⟨K, hKabsolute⟩
    let KR := KF.toFiniteResidueAbstractField D
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.toSubgroup ⧸ extensionSubgroup K S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    let x : (abstractFixedField k Ω K)ˣ :=
      Additive.toMul
        ((abstractFixedFieldUnitsEquivGaloisFixed k Ω K).symm
          (relativeNorm (galoisAmbientUnitsRep k Ω)
            K S hSK π))
    abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K L hLK (Additive.ofMul x) =
      Additive.ofMul
        ((abstractExtensionQuotientEquivGaloisGroup
          k Ω K L hLK hnormal).abelianizationCongr
          (Group.Abelianization.of q)) := by
  dsimp only
  let KF : FiniteAbstractField Gal(Ω / k) :=
    ⟨K, hKabsolute⟩
  let E : FiniteGaloisSubextension KF.field :=
    ⟨L, hLK, hnormal, hfinite⟩
  let KR := KF.toFiniteResidueAbstractField D
  let S := D.frobeniusFixedField KR L hLK σ
  let hSK := D.frobeniusFixedField_le KR L hLK σ
  let hSfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let qGal :=
    abstractExtensionQuotientEquivGaloisGroup
      k Ω K L hLK hnormal
  let b :=
    abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  let a :=
    relativeNorm (galoisAmbientUnitsRep k Ω) K S hSK π
  let x : (abstractFixedField k Ω K)ˣ :=
    Additive.toMul (b.symm a)
  have hbase : b (Additive.ofMul x) = a := by
    change b (b.symm a) = a
    exact b.apply_symm_apply a
  have hprime :
      D.finiteReciprocityHom
          (galoisAmbientUnitsRep k Ω) v
          (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
          KF L hLK (Additive.ofMul q) =
        finiteNormClass (galoisAmbientUnitsRep k Ω)
          K L hLK a := by
    simpa only [KF, KR, S, hSK, a] using
      D.finiteReciprocityHom_apply_eq_primeNormClass
        (galoisAmbientUnitsRep k Ω) v
        (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
        KF L hLK (Additive.ofMul q) σ hσ π hπ
  change
    (MulEquiv.toAdditive qGal.abelianizationCongr)
        (D.normResidueSymbol
          (galoisAmbientUnitsRep k Ω) v hcf KF E
          (finiteNormClass (galoisAmbientUnitsRep k Ω)
            K L hLK (b (Additive.ofMul x)))) =
      Additive.ofMul
        (qGal.abelianizationCongr (Group.Abelianization.of q))
  rw [hbase, ← hprime]
  exact congrArg
    (fun z : Additive (Group.Abelianization E.extensionQuotient) =>
      MulEquiv.toAdditive qGal.abelianizationCongr z)
    (D.normResidueSymbol_finiteReciprocityHom
      (galoisAmbientUnitsRep k Ω) v hcf KF E
      (show E.extensionQuotient from q))

theorem abstractFixedFieldNormResidueSymbol_eq_of_normClass_eq
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω] [IsSepClosed Ω]
    (D : DegreeData Gal(Ω / k))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k Ω))
    (K L : ClosedSubgroup Gal(Ω / k))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup (baseField Gal(Ω / k)) K
          (le_baseField K))]
    (x y : (abstractFixedField k Ω K)ˣ)
    (hxy :
      normClass (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK) x =
        normClass (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK) y) :
    abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K L hLK (Additive.ofMul x) =
      abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K L hLK (Additive.ofMul y) := by
  let F := abstractFixedField k Ω K
  let E := abstractRelativeFixedField k Ω hLK
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKabsolute hfinite
  let b :=
    abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  have hfiniteClass :
      finiteNormClass (galoisAmbientUnitsRep k Ω)
          K L hLK (b (Additive.ofMul x)) =
        finiteNormClass (galoisAmbientUnitsRep k Ω)
          K L hLK (b (Additive.ofMul y)) := by
    apply
      (fixedFieldFiniteNormQuotientEquivNormQuotient
        k Ω K L hLK).injective
    rw [
      fixedFieldFiniteNormQuotientEquivNormQuotient_finiteNormClass,
      fixedFieldFiniteNormQuotientEquivNormQuotient_finiteNormClass]
    simpa [b, F, E] using congrArg Additive.ofMul hxy
  change
    (MulEquiv.toAdditive
      (abstractExtensionQuotientEquivGaloisGroup
        k Ω K L hLK hnormal).abelianizationCongr)
        (D.normResidueSymbol
          (galoisAmbientUnitsRep k Ω) v hcf
          (⟨K, hKabsolute⟩ : FiniteAbstractField
            Gal(Ω / k))
          (⟨L, hLK, hnormal, hfinite⟩ :
            FiniteGaloisSubextension K)
          (finiteNormClass (galoisAmbientUnitsRep k Ω)
            K L hLK (b (Additive.ofMul x)))) =
      (MulEquiv.toAdditive
        (abstractExtensionQuotientEquivGaloisGroup
          k Ω K L hLK hnormal).abelianizationCongr)
        (D.normResidueSymbol
          (galoisAmbientUnitsRep k Ω) v hcf
          (⟨K, hKabsolute⟩ : FiniteAbstractField
            Gal(Ω / k))
          (⟨L, hLK, hnormal, hfinite⟩ :
            FiniteGaloisSubextension K)
          (finiteNormClass (galoisAmbientUnitsRep k Ω)
            K L hLK (b (Additive.ofMul y))))
  rw [hfiniteClass]

theorem fixedFieldQuotientEquiv_mk_compatibility
    (K : Type) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let φ :
        Gal(SeparableClosure F / F) ≃*
          H.field.toSubgroup :=
      (AlgEquiv.autCongr e).trans
        (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
    abstractExtensionQuotientEquivGaloisGroup
          K (SeparableClosure K) H.field J hJH hJnormal
          (QuotientGroup.mk (φ τ.1)) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          F E i (QuotientGroup.mk τ) := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e τ
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let φ :
      Gal(SeparableClosure F / F) ≃*
        H.field.toSubgroup :=
    (AlgEquiv.autCongr e).trans
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H.field).symm
  let qH :=
    abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) H.field J hJH hJnormal
  let qF :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      F E i
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  have hφ :
      abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field (φ τ.1) =
        AlgEquiv.autCongr e τ.1 :=
    by
      let A :=
        abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field
      change A (A.symm (AlgEquiv.autCongr e τ.1)) =
        AlgEquiv.autCongr e τ.1
      exact A.apply_symm_apply (AlgEquiv.autCongr e τ.1)
  calc
    E.val (qH (QuotientGroup.mk (φ τ.1)) x) =
        (φ τ.1).1 (E.val x) :=
      (abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
        K (SeparableClosure K) H.field J hJH hJnormal
        (φ τ.1) x).symm
    _ =
        abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field (φ τ.1) (E.val x) := by
      exact
        (abstractSubgroupEquivGaloisGroup_apply
          K (SeparableClosure K) H.field (φ τ.1) (E.val x)).symm
    _ = (AlgEquiv.autCongr e τ.1) (E.val x) := by
      exact DFunLike.congr_fun hφ (E.val x)
    _ = e (τ.1 (e.symm (E.val x))) := rfl
    _ = e (τ.1 (i x)) := rfl
    _ = e (i (qF (QuotientGroup.mk τ) x)) := by
      exact congrArg e
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          F E i τ x).symm
    _ = E.val (qF (QuotientGroup.mk τ) x) :=
      e.apply_symm_apply (E.val (qF (QuotientGroup.mk τ) x))

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.FiniteLevelEvaluation
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

variable {K : Type u} [Field K]

noncomputable local instance
    padicMultiplicativeLevelCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace F.valuationSubring :=
  ⊥

noncomputable local instance
    padicMultiplicativeLevelTargetWithIdeal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

noncomputable local instance
    padicMultiplicativeLevelTargetCompleteSpace
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

noncomputable local instance
    padicMultiplicativeLevelTargetT2Space
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

section PadicLevelTopology

noncomputable local instance
    padicMultiplicativeLevelTargetTopologicalSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    TopologicalSpace
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring :=
  @WithIdeal.instTopologicalSpace _ _
    (padicMultiplicativeLevelTargetWithIdeal
      (F := padicLocalField p)
      (π := show (padicLocalField p).valuationSubring from
        padicIntEquivValuationSubring p (p : ℤ_[p]))
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n)

noncomputable def padicMultiplicativePrimitivePoint
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring :=
  standardLubinTatePrimitivePointEvaluation
    (padicMultiplicativeLubinTateSeries_isUniformizer p) n
    (padicStandardToMultiplicativeIntertwiner p)

theorem padicMultiplicativePrimitivePoint_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.HasEval (padicMultiplicativePrimitivePoint p n) := by
  exact
    standardLubinTateLevelPowerSeriesEval_hasEval
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      (standardLubinTatePrimitivePointInteger
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n)
      (standardLubinTatePrimitivePointInteger_hasEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n)
      (padicStandardToMultiplicativeIntertwiner p)
      (padicStandardToMultiplicativeIntertwiner_hasSubst p)

theorem padicMultiplicativeLubinTateSeries_eval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
        (padicMultiplicativeLubinTateSeries p).toPowerSeries =
      (1 + x) ^ p - 1 := by
  rw [
    LubinTateSeries.padicMultiplicativeLubinTateSeries_toPowerSeries,
    PowerSeries.binomialSeries_nat (R := ℤ)]
  simp only [map_sub, map_pow, map_add, map_one]
  exact congrArg
    (fun z : (standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring =>
        (1 + z) ^ p - 1)
    (standardLubinTateLevelPowerSeriesEval_X
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx)

theorem padicStandardToMultiplicativeIntertwiner_eval_functionalEquation
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p))
        (standardLubinTateLevelPowerSeriesEval_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p)
          (padicStandardToMultiplicativeIntertwiner_hasSubst p))
        (padicMultiplicativeLubinTateSeries p).toPowerSeries =
      standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (standardLubinTateSeries
            (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries)
        (standardLubinTateLevelPowerSeriesEval_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (standardLubinTateSeries
            (padicMultiplicativeLubinTateSeries_isUniformizer p)).toPowerSeries
          (PowerSeries.HasSubst.of_constantCoeff_zero
            (LubinTateSeries.constantCoeff_eq_zero
              (standardLubinTateSeries
                (padicMultiplicativeLubinTateSeries_isUniformizer p)))))
        (padicStandardToMultiplicativeIntertwiner p) := by
  let hπ :=
    padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let E := padicMultiplicativeLubinTateSeries p
  let Ebar := standardLubinTateSeries hπ
  let hH : PowerSeries.HasSubst H :=
    padicStandardToMultiplicativeIntertwiner_hasSubst p
  let hEbar : PowerSeries.HasSubst Ebar.toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      Ebar.constantCoeff_eq_zero
  let hHEval :
      PowerSeries.HasEval
        (standardLubinTateLevelPowerSeriesEval hπ n x hx H) :=
    standardLubinTateLevelPowerSeriesEval_hasEval
      hπ n x hx H hH
  let hEbarEval :
      PowerSeries.HasEval
        (standardLubinTateLevelPowerSeriesEval
          hπ n x hx Ebar.toPowerSeries) :=
    standardLubinTateLevelPowerSeriesEval_hasEval
      hπ n x hx Ebar.toPowerSeries hEbar
  calc
    standardLubinTateLevelPowerSeriesEval hπ n
        (standardLubinTateLevelPowerSeriesEval hπ n x hx H)
        hHEval E.toPowerSeries =
        standardLubinTateLevelPowerSeriesEval hπ n x hx
          (PowerSeries.subst H E.toPowerSeries) :=
      (standardLubinTateLevelPowerSeriesEval_subst
        hπ n x hx H E.toPowerSeries hH hHEval).symm
    _ =
        standardLubinTateLevelPowerSeriesEval hπ n x hx
          (PowerSeries.subst Ebar.toPowerSeries H) := by
      rw [padicStandardToMultiplicativeIntertwiner_functionalEquation]
    _ =
        standardLubinTateLevelPowerSeriesEval hπ n
          (standardLubinTateLevelPowerSeriesEval
            hπ n x hx Ebar.toPowerSeries)
          hEbarEval H :=
      standardLubinTateLevelPowerSeriesEval_subst
        hπ n x hx Ebar.toPowerSeries H hEbar hEbarEval

theorem padicStandardToMultiplicativeIntertwiner_eval_endomorphism
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateEndomorphismEvalAt
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx a)
        (standardLubinTateEndomorphismEvalAt_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx a)
        (padicStandardToMultiplicativeIntertwiner p) =
      standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p))
        (standardLubinTateLevelPowerSeriesEval_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p)
          (padicStandardToMultiplicativeIntertwiner_hasSubst p))
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let S := standardLubinTateEndomorphism hπ a
  let M :=
    recursiveIntertwiner hπ
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)
  let xS := standardLubinTateEndomorphismEvalAt hπ n x hx a
  let xH := standardLubinTateLevelPowerSeriesEval hπ n x hx H
  let hSSubst : PowerSeries.HasSubst S :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).hasSubst
  let hHSubst : PowerSeries.HasSubst H :=
    padicStandardToMultiplicativeIntertwiner_hasSubst p
  let hxS : PowerSeries.HasEval xS :=
    standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx a
  let hxH : PowerSeries.HasEval xH :=
    standardLubinTateLevelPowerSeriesEval_hasEval
      hπ n x hx H hHSubst
  calc
    standardLubinTateLevelPowerSeriesEval hπ n xS hxS H =
        standardLubinTateLevelPowerSeriesEval hπ n x hx
          (PowerSeries.subst S H) :=
      (standardLubinTateLevelPowerSeriesEval_subst
        hπ n x hx S H hSSubst hxS).symm
    _ =
        standardLubinTateLevelPowerSeriesEval hπ n x hx
          (PowerSeries.subst H M) := by
      rw [padicStandardToMultiplicativeIntertwiner_endomorphism]
    _ =
        standardLubinTateLevelPowerSeriesEval hπ n xH hxH M :=
      standardLubinTateLevelPowerSeriesEval_subst
        hπ n x hx H M hHSubst hxH

theorem padicMultiplicativeToStandardIntertwiner_eval_comp
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p))
        (standardLubinTateLevelPowerSeriesEval_hasEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p)
          (padicStandardToMultiplicativeIntertwiner_hasSubst p))
        (padicMultiplicativeToStandardIntertwiner p) =
      x := by
  let hπ :=
    padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let G := padicMultiplicativeToStandardIntertwiner p
  let hH : PowerSeries.HasSubst H :=
    padicStandardToMultiplicativeIntertwiner_hasSubst p
  let hHEval :
      PowerSeries.HasEval
        (standardLubinTateLevelPowerSeriesEval hπ n x hx H) :=
    standardLubinTateLevelPowerSeriesEval_hasEval
      hπ n x hx H hH
  calc
    standardLubinTateLevelPowerSeriesEval hπ n
        (standardLubinTateLevelPowerSeriesEval hπ n x hx H)
        hHEval G =
        standardLubinTateLevelPowerSeriesEval hπ n x hx
          (PowerSeries.subst H G) :=
      (standardLubinTateLevelPowerSeriesEval_subst
        hπ n x hx H G hH hHEval).symm
    _ =
        standardLubinTateLevelPowerSeriesEval hπ n x hx
          PowerSeries.X := by
      rw [padicMultiplicativeToStandardIntertwiner_subst_reverse]
    _ = x :=
      standardLubinTateLevelPowerSeriesEval_X
        hπ n x hx

theorem padicStandardToMultiplicativeIntertwiner_eval_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTateLevelPowerSeriesEval
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        0 PowerSeries.HasEval.zero
        (padicStandardToMultiplicativeIntertwiner p) =
      0 := by
  obtain ⟨B, hB⟩ :
      (PowerSeries.X :
          PowerSeries (padicLocalField p).valuationSubring) ∣
        padicStandardToMultiplicativeIntertwiner p := by
    rw [PowerSeries.X_dvd_iff]
    exact
      (padicStandardToMultiplicativeIntertwiner_hasLinearTerm p
        ).constantCoeff_eq_zero
  rw [hB, map_mul]
  exact
    (congrArg
      (fun z : (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring =>
          z * standardLubinTateLevelPowerSeriesEval
            (padicMultiplicativeLubinTateSeries_isUniformizer p) n
            0 PowerSeries.HasEval.zero B)
      (standardLubinTateLevelPowerSeriesEval_X
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        0 PowerSeries.HasEval.zero)).trans (zero_mul _)

theorem padicStandardToMultiplicativeIntertwiner_eval_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    {x y :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n x hx
          (padicStandardToMultiplicativeIntertwiner p) =
        standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n y hy
          (padicStandardToMultiplicativeIntertwiner p)) :
    x = y := by
  let hπ :=
    padicMultiplicativeLubinTateSeries_isUniformizer p
  let H := padicStandardToMultiplicativeIntertwiner p
  let G := padicMultiplicativeToStandardIntertwiner p
  let hxH :=
    standardLubinTateLevelPowerSeriesEval_hasEval
      hπ n x hx H
        (padicStandardToMultiplicativeIntertwiner_hasSubst p)
  let hyH :=
    standardLubinTateLevelPowerSeriesEval_hasEval
      hπ n y hy H
        (padicStandardToMultiplicativeIntertwiner_hasSubst p)
  let evalReverse :
      {z :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
        PowerSeries.HasEval z} →
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
    fun z =>
      standardLubinTateLevelPowerSeriesEval hπ n z.1 z.2 G
  let forwardX :=
    standardLubinTateLevelPowerSeriesEval hπ n x hx H
  let forwardY :=
    standardLubinTateLevelPowerSeriesEval hπ n y hy H
  let packedX :
      {z :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
        PowerSeries.HasEval z} :=
    ⟨forwardX, hxH⟩
  let packedY :
      {z :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring //
        PowerSeries.HasEval z} :=
    ⟨forwardY, hyH⟩
  have hpacked : packedX = packedY := by
    apply Subtype.ext
    exact hxy
  have hxback : evalReverse packedX = x :=
    padicMultiplicativeToStandardIntertwiner_eval_comp p n x hx
  have hyback : evalReverse packedY = y :=
    padicMultiplicativeToStandardIntertwiner_eval_comp p n y hy
  exact hxback.symm.trans ((congrArg evalReverse hpacked).trans hyback)

end PadicLevelTopology

end LubinTate

end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.BaseComparison.FixedFieldSpecialization
section

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

private theorem mem_subgroup_iff_of_map_eq_of_ker_eq
    {G H Q : Type*} [Group G] [Group H] [Group Q]
    (f : G →* Q) (g : H →* Q) (I : Subgroup G) (J : Subgroup H)
    (hf : f.ker = I) (hg : g.ker = J) (x : G) (y : H)
    (hxy : f x = g y) :
    x ∈ I ↔ y ∈ J := by
  rw [← hf, ← hg, MonoidHom.mem_ker, MonoidHom.mem_ker, hxy]

set_option synthInstance.maxHeartbeats 180000 in

theorem intrinsicExtensionSubgroup_iff_ambientFixedField
    (K : Type) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
    let φ :
        Gal(SeparableClosure F / F) ≃*
          H.field.toSubgroup :=
      (AlgEquiv.autCongr e).trans
        (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
    τ ∈ extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below ↔
      φ τ.1 ∈ extensionSubgroup H.field J hJH := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e τ
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
  letI : (extensionSubgroup (intrinsicAbstractBase F) EI.field EI.below).Normal := EI.normal
  let φ :
      Gal(SeparableClosure F / F) ≃*
        H.field.toSubgroup :=
    (AlgEquiv.autCongr e).trans
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H.field).symm
  let qH :=
    abstractExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) H.field J hJH hJnormal
  let qF :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding F E i
  have hcompat :
      qH (QuotientGroup.mk (φ τ.1)) =
        qF (QuotientGroup.mk τ) :=
    fixedFieldQuotientEquiv_mk_compatibility
      K H J hJH e τ
  constructor
  · intro hτ
    have hF : (QuotientGroup.mk τ :
        (intrinsicAbstractBase F).toSubgroup ⧸
          extensionSubgroup
            (intrinsicAbstractBase F) EI.field EI.below) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact hτ
    have hHimage :
        qH (QuotientGroup.mk (φ τ.1)) = 1 := by
      calc
        qH (QuotientGroup.mk (φ τ.1)) =
            qF (QuotientGroup.mk τ) :=
          hcompat
        _ = qF 1 := congrArg qF hF
        _ = 1 := map_one qF
    have hHquotient :
        (QuotientGroup.mk (φ τ.1) :
          H.field.toSubgroup ⧸
            extensionSubgroup H.field J hJH) = 1 := by
      apply qH.injective
      exact hHimage.trans (map_one qH).symm
    exact (QuotientGroup.eq_one_iff (φ τ.1)).1 hHquotient
  · intro hφτ
    have hHquotient :
        (QuotientGroup.mk (φ τ.1) :
          H.field.toSubgroup ⧸
            extensionSubgroup H.field J hJH) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact hφτ
    have hFimage :
        qF (QuotientGroup.mk τ) = 1 := by
      calc
        qF (QuotientGroup.mk τ) =
            qH (QuotientGroup.mk (φ τ.1)) :=
          hcompat.symm
        _ = qH 1 := congrArg qH hHquotient
        _ = 1 := map_one qH
    have hFquotient :
        (QuotientGroup.mk τ :
          (intrinsicAbstractBase F).toSubgroup ⧸
            extensionSubgroup
              (intrinsicAbstractBase F) EI.field EI.below) = 1 := by
      apply qF.injective
      exact hFimage.trans (map_one qF).symm
    exact (QuotientGroup.eq_one_iff τ).1 hFquotient

theorem intrinsicExtensionInertia_iff_ambientFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    letI : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    letI : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    letI : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
    let φ :
        Gal(SeparableClosure F / F) ≃*
          H.field.toSubgroup :=
      (AlgEquiv.autCongr e).trans
        (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
    τ ∈ (localResidueDatum F).extensionInertiaWithin
        (intrinsicAbstractBase F) EI.field EI.below ↔
      φ τ.1 ∈ (localResidueDatum K).extensionInertiaWithin
        H.field J hJH := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e τ
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
  let φ :
      Gal(SeparableClosure F / F) ≃*
        H.field.toSubgroup :=
    (AlgEquiv.autCongr e).trans
      (abstractSubgroupEquivGaloisGroup
        K (SeparableClosure K) H.field).symm
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  let RH :=
    H.toFiniteResidueAbstractField (localResidueDatum K)
  let tauRF : RF.field.toSubgroup :=
    ⟨τ.1, τ.2⟩
  let phiTauRH : RH.field.toSubgroup :=
    ⟨(φ τ.1).1, (φ τ.1).2⟩
  have hRFker :
      ((localResidueDatum F).normalizedDegree RF).toMonoidHom.ker =
        (localResidueDatum F).fieldInertiaWithin RF.field :=
    (localResidueDatum F).normalizedDegree_ker RF
  have hRHker :
      ((localResidueDatum K).normalizedDegree RH).toMonoidHom.ker =
        (localResidueDatum K).fieldInertiaWithin RH.field :=
    (localResidueDatum K).normalizedDegree_ker RH
  have hdegree :
      (localResidueDatum F).normalizedDegree RF tauRF =
        (localResidueDatum K).normalizedDegree RH phiTauRH := by
    simpa [RF, RH, φ, tauRF, phiTauRH] using
      intrinsicBase_normalizedDegree_eq_ambientFixedField K H e τ
  have hinertia :
      tauRF ∈ (localResidueDatum F).fieldInertiaWithin RF.field ↔
        phiTauRH ∈ (localResidueDatum K).fieldInertiaWithin RH.field :=
    mem_subgroup_iff_of_map_eq_of_ker_eq
      ((localResidueDatum F).normalizedDegree RF).toMonoidHom
      ((localResidueDatum K).normalizedDegree RH).toMonoidHom
      ((localResidueDatum F).fieldInertiaWithin RF.field)
      ((localResidueDatum K).fieldInertiaWithin RH.field)
      hRFker hRHker tauRF phiTauRH hdegree
  change
    (τ ∈ extensionSubgroup
        (intrinsicAbstractBase F) EI.field EI.below ∧
      τ ∈ (localResidueDatum F).fieldInertiaWithin
        (intrinsicAbstractBase F)) ↔
    (φ τ.1 ∈ extensionSubgroup H.field J hJH ∧
      φ τ.1 ∈ (localResidueDatum K).fieldInertiaWithin H.field)
  constructor
  · rintro ⟨hτextension, hτinertia⟩
    refine
      ⟨(intrinsicExtensionSubgroup_iff_ambientFixedField
        K H J hJH e τ).1 hτextension, ?_⟩
    exact hinertia.1 hτinertia
  · rintro ⟨hφextension, hφinertia⟩
    refine
      ⟨(intrinsicExtensionSubgroup_iff_ambientFixedField
        K H J hJH e τ).2 hφextension, ?_⟩
    exact hinertia.2 hφinertia

abbrev intrinsicFixedFieldSeparableClosureEquiv
    (K : Type) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K)) :=
  let F := abstractFixedField K (SeparableClosure K) H.field
  @AlgEquiv F (SeparableClosure F) (SeparableClosure K)
    _ _ _
    (separableClosure F (AlgebraicClosure F)).algebra
    F.val.toRingHom.toAlgebra

abbrev intrinsicFixedFieldFrobeniusQuotient
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H) :=
  let F := abstractFixedField K (SeparableClosure K) H.field
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  letI : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  letI : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  letI : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  letI : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
  (intrinsicAbstractBase F).toSubgroup ⧸
    (localResidueDatum F).extensionInertiaWithin
      (intrinsicAbstractBase F) EI.field EI.below

end LocalClassFieldTheory
end
end


-- GaloisCohomology.Kummer.Concrete.InfiniteContinuity
section
noncomputable section

namespace KummerTheory

open scoped Topology
open Filter

def DiscreteNthRootsSubgroup (L : Type*) [Field L] (n : ℕ) :=
  nthRootsSubgroup L n

namespace DiscreteNthRootsSubgroup

variable (L : Type*) [Field L] (n : ℕ)

instance : CommGroup (DiscreteNthRootsSubgroup L n) :=
  inferInstanceAs (CommGroup (nthRootsSubgroup L n))

instance : TopologicalSpace (DiscreteNthRootsSubgroup L n) := ⊥

instance : DiscreteTopology (DiscreteNthRootsSubgroup L n) :=
  discreteTopology_bot _

end DiscreteNthRootsSubgroup

section InfiniteKummerContinuity

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

def infiniteKummerRootCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    Gal(Ω/K) →* DiscreteNthRootsSubgroup Ω (n : ℕ) :=
  (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).rootCharacterToMuWithoutSection
    a (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu)

@[simp] theorem infiniteKummerRootCharacter_apply
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier)
    (σ : Gal(Ω/K)) :
    infiniteKummerRootCharacter n hmu a σ =
      (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).rootCharacterToMuWithoutSection
        a (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu) σ :=
  rfl

variable [IsGalois K Ω]

theorem fixingSubgroup_adjoin_root_le_infiniteKummerRootCharacter_ker
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    (FiniteGaloisIntermediateField.adjoin K
      {((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).root a : Ω)}).fixingSubgroup ≤
        MonoidHom.ker (infiniteKummerRootCharacter n hmu a) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  let E := FiniteGaloisIntermediateField.adjoin K {(D.root a : Ω)}
  intro σ hσ
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  change D.rootCharacter a
      (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu) σ = 1
  rw [D.rootCharacter_apply]
  apply (rootQuotient_eq_one_iff (K := K) (L := Ω) (D.root a) σ).2
  apply Units.ext
  exact ((IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField σ).mp hσ)
    (D.root a : Ω)
    (FiniteGaloisIntermediateField.subset_adjoin K {(D.root a : Ω)}
      (Set.mem_singleton (D.root a : Ω)))

theorem infiniteKummerRootCharacter_isOpen_ker
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    IsOpen (MonoidHom.ker (infiniteKummerRootCharacter n hmu a) :
      Set Gal(Ω/K)) := by
  exact Subgroup.isOpen_mono
    (fixingSubgroup_adjoin_root_le_infiniteKummerRootCharacter_ker n hmu a)
    (IntermediateField.fixingSubgroup_isOpen
      (FiniteGaloisIntermediateField.adjoin K
        {((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).root a : Ω)}).toIntermediateField)

theorem infiniteKummerRootCharacter_continuous
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    Continuous (infiniteKummerRootCharacter n hmu a) := by
  apply continuous_of_continuousAt_one (infiniteKummerRootCharacter n hmu a)
  rw [ContinuousAt, map_one]
  rw [show (𝓝 : DiscreteNthRootsSubgroup Ω (n : ℕ) →
      Filter (DiscreteNthRootsSubgroup Ω (n : ℕ))) = pure from nhds_discrete _,
    tendsto_pure]
  exact (infiniteKummerRootCharacter_isOpen_ker n hmu a).mem_nhds (by simp)

def infiniteKummerContinuousRootCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ) :=
  ⟨infiniteKummerRootCharacter n hmu a,
    infiniteKummerRootCharacter_continuous n hmu a⟩

def infiniteKummerContinuousCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier →*
      (Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ)) where
  toFun := infiniteKummerContinuousRootCharacter n hmu
  map_one' := by
    apply ContinuousMonoidHom.ext
    intro σ
    exact congrArg
      (fun χ : Gal(Ω/K) →* nthRootsSubgroup Ω (n : ℕ) => χ σ)
      (map_one
        ((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).kummerCharacterWithoutSection
          (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu)))
  map_mul' := by
    intro a b
    apply ContinuousMonoidHom.ext
    intro σ
    exact congrArg
      (fun χ : Gal(Ω/K) →* nthRootsSubgroup Ω (n : ℕ) => χ σ)
      (map_mul
        ((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).kummerCharacterWithoutSection
          (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu)) a b)

def infiniteKummerContinuousQuotientCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).RadicalQuotient →*
      (Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ)) :=
  (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).radicalQuotientLift
    (infiniteKummerContinuousCharacter n hmu)
    (by
      let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
      let hfixed := nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu
      intro a ha
      change infiniteKummerContinuousRootCharacter n hmu a = 1
      apply ContinuousMonoidHom.ext
      intro σ
      have hker : D.kummerCharacterWithoutSection hfixed a = 1 :=
        D.ambientNthPowersSubgroup_le_ker hfixed ha
      exact congrArg
        (fun χ : Gal(Ω/K) →* nthRootsSubgroup Ω (n : ℕ) => χ σ) hker)

@[simp] theorem infiniteKummerContinuousQuotientCharacter_toMonoidHom
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (q : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).RadicalQuotient) :
    (infiniteKummerContinuousQuotientCharacter n hmu q).toMonoidHom =
      (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).quotientKummerCharacterWithoutSection
        (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu) q := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  obtain ⟨a, rfl⟩ := D.radicalQuotientMk_surjective q
  apply MonoidHom.ext
  intro σ
  rfl

theorem infiniteKummerContinuousQuotientCharacter_injective
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n) :
    Function.Injective (infiniteKummerContinuousQuotientCharacter n hmu) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  let hfixed := nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu
  intro q r hqr
  apply D.quotientKummerCharacterWithoutSection_injective hfixed
  have hforget := congrArg
    (fun χ : Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ) => χ.toMonoidHom) hqr
  change (infiniteKummerContinuousQuotientCharacter n hmu q).toMonoidHom =
    (infiniteKummerContinuousQuotientCharacter n hmu r).toMonoidHom at hforget
  rw [infiniteKummerContinuousQuotientCharacter_toMonoidHom n hmu q,
    infiniteKummerContinuousQuotientCharacter_toMonoidHom n hmu r] at hforget
  exact hforget

end InfiniteKummerContinuity

end KummerTheory
end
end


-- GaloisCohomology.Kummer.Concrete.SUnitPreparation.PrimePowerKernelCoordinates
section
open scoped Classical IsMulCommutative

noncomputable section

namespace KummerTheory

theorem zmodPrimePower_isLocalRing
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v) :
    IsLocalRing (ZMod (p ^ v)) := by
  let : Fact (1 < p ^ v) := ⟨by
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)⟩
  have hmodulus : p ∣ p ^ v := by
    exact dvd_pow_self p hv.ne'
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  have hunit (x : ZMod (p ^ v)) :
      IsUnit x ↔ ¬ p ∣ x.val := by
    constructor
    · intro hx
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hv).1
      simpa only [ZMod.natCast_zmod_val] using hx
    · intro hx
      have hcast :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp hv).2 hx
      simpa only [ZMod.natCast_zmod_val] using hcast
  have ha' : p ∣ a.val := by
    change ¬ IsUnit a at ha
    exact Classical.not_not.mp
      (mt (hunit a).2 ha)
  have hb' : p ∣ b.val := by
    change ¬ IsUnit b at hb
    exact Classical.not_not.mp
      (mt (hunit b).2 hb)
  have hsum : p ∣ a.val + b.val :=
    dvd_add ha' hb'
  have hmultiple :
      p ∣ p ^ v * ((a.val + b.val) / p ^ v) :=
    dvd_mul_of_dvd_left hmodulus _
  have hrem :
      p ∣ (a.val + b.val) % p ^ v := by
    apply (Nat.dvd_add_iff_left hmultiple).mpr
    simpa only [Nat.mod_add_div] using hsum
  change ¬ IsUnit (a + b)
  intro hab
  apply (hunit (a + b)).1 hab
  rw [ZMod.val_add]
  exact hrem

theorem free_ker_of_surjective_linearMap_of_isLocalRing
    {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    [Module.Free R M] [Module.Free R N]
    [Finite M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Free R (LinearMap.ker f) := by
  obtain ⟨sec, hsec⟩ :=
    Module.projective_lifting_property
      f LinearMap.id hf
  let q : M →ₗ[R] M :=
    LinearMap.id - sec.comp f
  have hq (x : M) : q x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    change f (x - sec (f x)) = 0
    rw [map_sub]
    have hsec_apply :
        f (sec (f x)) = f x := by
      have :=
        DFunLike.congr_fun hsec (f x)
      simpa using this
    rw [hsec_apply, sub_self]
  let projection : M →ₗ[R] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) q hq
  have hprojection :
      projection.comp (LinearMap.ker f).subtype =
        LinearMap.id := by
    ext x
    change x.1 - sec (f x.1) = x.1
    rw [show f x.1 = 0 from x.2]
    simp
  let : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_split
      (LinearMap.ker f).subtype projection hprojection
  let : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_finite
  exact Module.free_of_flat_of_isLocalRing

theorem card_eq_card_pow_card_chooseBasisIndex
    {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M]
    [Module.Free R M] [Finite R] [Finite M] :
    Nat.card M =
      Nat.card R ^
        Fintype.card (Module.Free.ChooseBasisIndex R M) := by
  let : Fintype R :=
    Fintype.ofFinite R
  let : Fintype M :=
    Fintype.ofFinite M
  let : Module.Finite R M :=
    Module.Finite.of_finite
  rw [Nat.card_congr
    (Module.Free.chooseBasis R M).repr.toEquiv]
  simp only [Nat.card_eq_fintype_card,
    Fintype.card_finsupp]

noncomputable def additiveCoordinatesLinearEquiv
    {G A B : Type*} [CommGroup G] [AddCommGroup A]
    [AddCommGroup B] (n : ℕ)
    [Module (ZMod n) (Additive G)]
    [Module (ZMod n) A] [Module (ZMod n) B]
    (e : G ≃* Multiplicative A × Multiplicative B) :
    Additive G ≃ₗ[ZMod n] A × B := by
  let eAdd : Additive G ≃+ A × B :=
    MulEquiv.toAdditiveLeft e
  exact
  { eAdd with
    map_smul' := by
      simpa using ZMod.map_smul eAdd }

noncomputable abbrev additiveZModModuleOfPowEqOne
    {G : Type*} [CommGroup G] (n : ℕ)
    (h : ∀ g : G, g ^ n = 1) :
    Module (ZMod n) (Additive G) :=
  AddCommGroup.zmodModule <| by
    intro x
    apply Additive.toMul.injective
    simpa using h (Additive.toMul x)

noncomputable def additivePiLinearEquiv
    {G A : Type*} [CommGroup G] [AddCommGroup A]
    {ι : Type*} (n : ℕ)
    [Module (ZMod n) (Additive G)]
    [Module (ZMod n) A]
    (e : G ≃* (ι → Multiplicative A)) :
    Additive G ≃ₗ[ZMod n] (ι → A) := by
  let eAdd : Additive G ≃+ (ι → A) :=
    MulEquiv.toAdditiveLeft e
  exact
  { eAdd with
    map_smul' := by
      simpa using ZMod.map_smul eAdd }

noncomputable def monoidKerEquivMultiplicativeLinearKer
    {G H : Type*} [CommGroup G] [CommGroup H]
    (n : ℕ)
    [Module (ZMod n) (Additive G)]
    [Module (ZMod n) (Additive H)]
    (f : G →* H) :
    f.ker ≃*
      Multiplicative
        (LinearMap.ker
          (f.toAdditive.toZModLinearMap n)) where
  toFun x :=
    Multiplicative.ofAdd
      ⟨Additive.ofMul x.1, by
        rw [LinearMap.mem_ker]
        apply Additive.toMul.injective
        exact x.2⟩
  invFun x :=
    ⟨Additive.toMul (Multiplicative.toAdd x).1, by
      change f (Additive.toMul (Multiplicative.toAdd x).1) = 1
      have hx := (Multiplicative.toAdd x).2
      rw [LinearMap.mem_ker] at hx
      exact congrArg Additive.toMul hx⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rfl

theorem exists_kernelMulEquiv_pi_zmod_of_primePower
    {G H : Type*} [CommGroup G] [CommGroup H]
    (n p v q : ℕ)
    (hp : p.Prime) (hv : 0 < v)
    (hn : n = p ^ v)
    [Module (ZMod n) (Additive G)]
    [Module (ZMod n) (Additive H)]
    (freeG : Module.Free (ZMod n) (Additive G))
    (freeH : Module.Free (ZMod n) (Additive H))
    [Finite G]
    (f : G →* H) (hf : Function.Surjective f)
    (hcard : Nat.card f.ker = n ^ q) :
    Nonempty
      (f.ker ≃*
        (Fin q → Multiplicative (ZMod n))) := by
  have hn_one : 1 < n := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  let : Module.Free (ZMod n) (Additive G) :=
    freeG
  let : Module.Free (ZMod n) (Additive H) :=
    freeH
  let : NeZero n := ⟨by omega⟩
  let : IsLocalRing (ZMod n) := by
    rw [hn]
    exact zmodPrimePower_isLocalRing p v hp hv
  let fLinear :
      Additive G →ₗ[ZMod n] Additive H :=
    f.toAdditive.toZModLinearMap n
  have hfLinear :
      Function.Surjective fLinear := by
    intro y
    obtain ⟨x, hx⟩ := hf (Additive.toMul y)
    refine ⟨Additive.ofMul x, ?_⟩
    apply Additive.toMul.injective
    exact hx
  let : Module.Free (ZMod n)
      (LinearMap.ker fLinear) :=
    free_ker_of_surjective_linearMap_of_isLocalRing
      fLinear hfLinear
  let : Module.Finite (ZMod n)
      (LinearMap.ker fLinear) :=
    Module.Finite.of_finite
  let I :=
    Module.Free.ChooseBasisIndex
      (ZMod n) (LinearMap.ker fLinear)
  let b₀ :=
    Module.Free.chooseBasis
      (ZMod n) (LinearMap.ker fLinear)
  have hlinearCard :
      Nat.card (LinearMap.ker fLinear) = n ^ q := by
    calc
      Nat.card (LinearMap.ker fLinear) =
          Nat.card (Multiplicative
            (LinearMap.ker fLinear)) := rfl
      _ = Nat.card f.ker :=
        Nat.card_congr
          (monoidKerEquivMultiplicativeLinearKer
            n f).symm.toEquiv
      _ = n ^ q := hcard
  have hbasisCard :
      Nat.card (LinearMap.ker fLinear) =
        n ^ Fintype.card I := by
    simpa only [Nat.card_zmod] using
      (card_eq_card_pow_card_chooseBasisIndex
        (R := ZMod n)
        (M := LinearMap.ker fLinear))
  have hI : Fintype.card I = q := by
    apply Nat.pow_right_injective hn_one
    exact hbasisCard.symm.trans hlinearCard
  let eI : I ≃ Fin q :=
    (Fintype.equivFin I).trans (finCongr hI)
  let b := b₀.reindex eI
  exact ⟨
    (monoidKerEquivMultiplicativeLinearKer n f).trans <|
      b.repr.toAddEquiv.toMultiplicative |>.trans <|
        (Finsupp.addEquivFunOnFinite).toMultiplicative |>.trans
          (MulEquiv.refl _)⟩

set_option synthInstance.maxHeartbeats 300000 in
theorem galois_pow_eq_one_of_equiv_pi_zmod
    {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]
    (E : IntermediateField K Omega)
    (n : ℕ+) (r : ℕ)
    (eG :
      (E ≃ₐ[K] E) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (sigma : E ≃ₐ[K] E) :
    sigma ^ (n : ℕ) = 1 := by
  apply eG.injective
  rw [map_pow, map_one]
  ext i
  apply Multiplicative.toAdd.injective
  change
    (n : ℕ) • Multiplicative.toAdd (eG sigma i) = 0
  simp

end KummerTheory
end
end


-- GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.BinaryProduct
section
noncomputable section

namespace CyclicCohomology

open CyclicCohomology.ProfiniteCohomology.Herbrand

universe uG uA

variable {G : Type uG} [Group G] [Fintype G]
variable (A B : Type uA)
variable [CommGroup A] [CommGroup B]
variable [MulDistribMulAction G A] [MulDistribMulAction G B]

abbrev BinaryCoefficientFamily : Bool → Type uA
  | false => A
  | true => B

instance binaryCoefficientFamilyCommGroup :
    ∀ i, CommGroup (BinaryCoefficientFamily A B i)
  | false => inferInstance
  | true => inferInstance

noncomputable abbrev binaryCoefficientFamilyAction :
    ∀ i, MulDistribMulAction G
      (BinaryCoefficientFamily A B i)
  | false => inferInstance
  | true => inferInstance

noncomputable instance
    (i : Bool) :
    MulDistribMulAction G
      (BinaryCoefficientFamily A B i) :=
  binaryCoefficientFamilyAction A B i

noncomputable def prodEquivBinaryCoefficientFamily :
    A × B ≃* ∀ i, BinaryCoefficientFamily A B i where
  toFun x
    | false => x.1
    | true => x.2
  invFun x := ⟨x false, x true⟩
  left_inv _ := rfl
  right_inv x := by
    funext i
    cases i <;> rfl
  map_mul' _ _ := by
    funext i
    cases i <;> rfl

omit [Fintype G] in

theorem prodEquivBinaryCoefficientFamily_smul
    (g : G) (x : A × B) :
    letI : ∀ i, MulDistribMulAction G
        (BinaryCoefficientFamily A B i) :=
      binaryCoefficientFamilyAction A B
    letI : MulDistribMulAction G
        (∀ i, BinaryCoefficientFamily A B i) :=
      piMulDistribMulAction G
        (BinaryCoefficientFamily A B)
    prodEquivBinaryCoefficientFamily A B (g • x) =
      g • prodEquivBinaryCoefficientFamily A B x := by
  funext i
  cases i <;> rfl

noncomputable def piHerbrandH0EquivProd :
    (∀ i, HerbrandH0 G
      (BinaryCoefficientFamily A B i)) ≃*
        HerbrandH0 G A × HerbrandH0 G B where
  toFun x := ⟨x false, x true⟩
  invFun x
    | false => x.1
    | true => x.2
  left_inv x := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def piHerbrandHMinusOneEquivProd
    (σ : G) :
    (∀ i, HerbrandHMinusOne G
      (BinaryCoefficientFamily A B i) σ) ≃*
        HerbrandHMinusOne G A σ ×
          HerbrandHMinusOne G B σ where
  toFun x := ⟨x false, x true⟩
  invFun x
    | false => x.1
    | true => x.2
  left_inv x := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def herbrandH0ProdEquiv :
    HerbrandH0 G (A × B) ≃*
      HerbrandH0 G A × HerbrandH0 G B := by
  letI familyAction : ∀ i, MulDistribMulAction G
      (BinaryCoefficientFamily A B i) :=
    binaryCoefficientFamilyAction A B
  letI piAction : MulDistribMulAction G
      (∀ i, BinaryCoefficientFamily A B i) :=
    piMulDistribMulAction G
      (BinaryCoefficientFamily A B)
  exact
    (herbrandH0EquivariantMulEquiv
      (prodEquivBinaryCoefficientFamily A B)
      (prodEquivBinaryCoefficientFamily_smul (A := A) (B := B))).trans
      ((herbrandH0PiEquiv
        (G := G) (BinaryCoefficientFamily A B)).trans
        (piHerbrandH0EquivProd A B))

noncomputable def herbrandHMinusOneProdEquiv
    (σ : G) :
    HerbrandHMinusOne G (A × B) σ ≃*
      HerbrandHMinusOne G A σ ×
        HerbrandHMinusOne G B σ := by
  letI familyAction : ∀ i, MulDistribMulAction G
      (BinaryCoefficientFamily A B i) :=
      binaryCoefficientFamilyAction A B
  letI piAction : MulDistribMulAction G
      (∀ i, BinaryCoefficientFamily A B i) :=
    piMulDistribMulAction G
      (BinaryCoefficientFamily A B)
  exact
    (herbrandHMinusOneEquivariantMulEquiv
      (prodEquivBinaryCoefficientFamily A B)
      (prodEquivBinaryCoefficientFamily_smul (A := A) (B := B)) σ).trans
      ((herbrandHMinusOnePiEquiv
        (G := G) (BinaryCoefficientFamily A B) σ).trans
        (piHerbrandHMinusOneEquivProd A B σ))

theorem herbrandH0ProdFinite
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandH0 G B)] :
    Finite (HerbrandH0 G (A × B)) :=
  Finite.of_equiv
    (HerbrandH0 G A × HerbrandH0 G B)
    (herbrandH0ProdEquiv A B).symm.toEquiv

theorem herbrandHMinusOneProdFinite
    (σ : G)
    [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandHMinusOne G B σ)] :
    Finite (HerbrandHMinusOne G (A × B) σ) :=
  Finite.of_equiv
    (HerbrandHMinusOne G A σ ×
      HerbrandHMinusOne G B σ)
    (herbrandHMinusOneProdEquiv A B σ).symm.toEquiv

theorem herbrandH0Prod_card
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandH0 G B)] :
    letI : Finite (HerbrandH0 G (A × B)) :=
      herbrandH0ProdFinite A B
    Nat.card (HerbrandH0 G (A × B)) =
      Nat.card (HerbrandH0 G A) *
        Nat.card (HerbrandH0 G B) := by
  rw [Nat.card_congr (herbrandH0ProdEquiv A B).toEquiv,
    Nat.card_prod]

theorem herbrandHMinusOneProd_card
    (σ : G)
    [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandHMinusOne G B σ)] :
    letI : Finite (HerbrandHMinusOne G (A × B) σ) :=
      herbrandHMinusOneProdFinite A B σ
    Nat.card (HerbrandHMinusOne G (A × B) σ) =
      Nat.card (HerbrandHMinusOne G A σ) *
        Nat.card (HerbrandHMinusOne G B σ) := by
  rw [Nat.card_congr
      (herbrandHMinusOneProdEquiv A B σ).toEquiv,
    Nat.card_prod]

theorem herbrandQuotient_prod
    (σ : G)
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandH0 G B)]
    [Finite (HerbrandHMinusOne G B σ)] :
    letI : Finite (HerbrandH0 G (A × B)) :=
      herbrandH0ProdFinite A B
    letI : Finite (HerbrandHMinusOne G (A × B) σ) :=
      herbrandHMinusOneProdFinite A B σ
    herbrandQuotient (G := G) (A := A × B) σ =
      herbrandQuotient (G := G) (A := A) σ *
        herbrandQuotient (G := G) (A := B) σ := by
  let : Finite (HerbrandH0 G (A × B)) :=
    herbrandH0ProdFinite A B
  let : Finite (HerbrandHMinusOne G (A × B) σ) :=
    herbrandHMinusOneProdFinite A B σ
  rw [herbrandQuotient_eq_card_ratio,
    herbrandQuotient_eq_card_ratio,
    herbrandQuotient_eq_card_ratio,
    herbrandH0Prod_card A B,
    herbrandHMinusOneProd_card A B σ]
  simp only [Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

end CyclicCohomology
end
end


-- Catalan.Thaine.AuxiliaryIntegralHilbert90
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma auxiliary_integral_hilbert90
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (s : (ZMod ell)ˣ) (hs : ∀ x : (ZMod ell)ˣ, x ∈ Subgroup.zpowers s)
    (eta : (𝓞 (A3.Bsub p ell))ˣ)
    (hN : Algebra.norm (A3.F p) ((eta : 𝓞 (A3.Bsub p ell)) : A3.Bsub p ell) = 1) :
    ∃ tau : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
      tau (auxiliaryRoot p ell) = auxiliaryRoot p ell ^ (s : ZMod ell).val ∧
      orderOf tau = ell - 1 ∧
      (∀ sigma : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell,
        sigma ∈ Subgroup.zpowers tau) ∧
      ∃ alpha : 𝓞 (A3.Bsub p ell), alpha ≠ 0 ∧
        A3.integralAut tau alpha = (eta : 𝓞 (A3.Bsub p ell)) * alpha := by
  obtain ⟨_, tau, hroot, horder, hgen⟩ := auxiliary_cyclic_generator p ell hpe s hs
  have instIntegralHilbertGalois : IsGalois (A3.F p) (A3.Bsub p ell) :=
    A3.isGalois_Bsub p ell (Fact.out : ell.Prime).pos
  have instIntegralHilbertCyclic : IsCyclic (A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨tau, (Subgroup.zpowers tau).eq_top_iff'.mpr hgen⟩
  have hNinv : Algebra.norm (A3.F p)
      (algebraMap (𝓞 (A3.Bsub p ell)) (A3.Bsub p ell)
        ((eta⁻¹ : (𝓞 (A3.Bsub p ell))ˣ) : 𝓞 (A3.Bsub p ell))) = 1 := by
    simp only [map_units_inv, Algebra.norm_inv, hN, inv_one]
  obtain ⟨alpha, halpha, heq⟩ := groupCohomology.exists_mul_galRestrict_of_norm_eq_one
    (A := 𝓞 (A3.F p)) (B := 𝓞 (A3.Bsub p ell)) (K := A3.F p) (L := A3.Bsub p ell)
    hgen hNinv
  refine ⟨tau, hroot, horder, hgen, alpha, halpha, ?_⟩
  have hres : galRestrict (𝓞 (A3.F p)) (A3.F p) (A3.Bsub p ell)
      (𝓞 (A3.Bsub p ell)) tau alpha = A3.integralAut tau alpha := by
    apply RingOfIntegers.ext
    exact algebraMap_galRestrict_apply (𝓞 (A3.F p)) tau alpha
  rw [hres] at heq
  have hmul := congrArg (fun z : 𝓞 (A3.Bsub p ell) => (eta : 𝓞 (A3.Bsub p ell)) * z) heq
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using hmul

end Catalan.Thaine
end
end


-- Catalan.Thaine.TotalInertia
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

lemma all_integral_automorphisms_trivial_mod_prime
    (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (P : HeightOneSpectrum (𝓞 L))
    (he : P.asIdeal.ramificationIdx (𝓞 F) = Module.finrank F L) :
    ∀ sigma : L ≃ₐ[F] L, A3.PreservesPrime sigma P.asIdeal ∧
      ∀ x : 𝓞 L, A3.integralAut sigma x - x ∈ P.asIdeal := by
  have hcard : Nat.card (P.asIdeal.inertia (L ≃ₐ[F] L)) = Nat.card (L ≃ₐ[F] L) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L)
        (P.asIdeal.under (𝓞 F)) P.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (P.asIdeal.under (𝓞 F)) P.asIdeal (L ≃ₐ[F] L),
      he, IsGalois.card_aut_eq_finrank]
  have htop : P.asIdeal.inertia (L ≃ₐ[F] L) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ hcard
  intro sigma
  have hmem : sigma ∈ P.asIdeal.inertia (L ≃ₐ[F] L) := by rw [htop]; trivial
  change ∀ x : 𝓞 L, A3.integralAut sigma x - x ∈ P.asIdeal at hmem
  refine ⟨?_, hmem⟩
  intro x
  constructor
  · intro hx
    simpa only [sub_sub_cancel] using P.asIdeal.sub_mem hx (hmem x)
  · intro hx
    simpa only [sub_add_cancel] using P.asIdeal.add_mem (hmem x) hx

end Catalan.Thaine
end
end

