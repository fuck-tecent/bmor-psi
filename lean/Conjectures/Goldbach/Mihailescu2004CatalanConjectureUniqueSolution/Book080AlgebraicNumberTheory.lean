import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book074Kummer
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book075AlgebraicNumberTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book077AlgebraicNumberTheory

-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerBaseChange
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u

variable
    (K M L : Type u)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]

local instance
    towerBaseChange_towerRelativeIdeleGroupIsMulCommutative
    (A B C : Type u) [Field A] [NumberField A]
    [Field B] [Field C] [Algebra A B] [Algebra B C] :
    IsMulCommutative (TowerRelativeIdeleGroup A B C) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    towerBaseChange_relativeIdeleClassGroupIsMulCommutative
    (A B : Type u) [Field A] [NumberField A]
    [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance towerBaseChange_ideleClassGroupIsMulCommutative
    (A : Type u) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

section RingComparison

noncomputable def intermediateRelativeAdeleBaseChangeAlgEquiv :
    RelativeAdeleRing K M ≃ₐ[M]
      NumberField.AdeleRing (𝓞 M) M :=
  AlgEquiv.ofRingEquiv
    (f := relativeAdeleBaseChangeRingEquiv
      (K := K) (L := M))
    (by
      intro m
      change
        relativeAdeleBaseChangeRingEquiv
            (K := K) (L := M)
            ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] m) =
          algebraMap M
            (NumberField.AdeleRing (𝓞 M) M) m
      exact relativeAdeleBaseChangeRingEquiv_fieldInclusion
        (K := K) (L := M) m)

noncomputable def towerActualRelativeAdeleRingEquiv :
    TowerRelativeAdeleRing K M L ≃+*
      RelativeAdeleRing M L :=
  (Algebra.TensorProduct.congr
    (intermediateRelativeAdeleBaseChangeAlgEquiv K M)
    (AlgEquiv.refl : L ≃ₐ[M] L)).toRingEquiv

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
@[simp]
theorem towerActualRelativeAdeleRingEquiv_tmul
    (b : RelativeAdeleRing K M)
    (x : L) :
    towerActualRelativeAdeleRingEquiv K M L (b ⊗ₜ[M] x) =
      intermediateRelativeAdeleBaseChangeAlgEquiv K M b ⊗ₜ[M] x :=
  rfl

omit [NumberField L] [FiniteDimensional M L] in

theorem towerActualRelativeAdeleRingEquiv_unflatten_conjugation
    (σ : L ≃ₐ[M] L)
    (z : RelativeAdeleRing K L) :
    towerActualRelativeAdeleRingEquiv K M L
        (towerRelativeAdeleUnflatten K M L
          (RelativeIdeleGroup.conjugation K L
            (σ.restrictScalars K) z)) =
      RelativeIdeleGroup.conjugation M L σ
        (towerActualRelativeAdeleRingEquiv K M L
          (towerRelativeAdeleUnflatten K M L z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp [RelativeIdeleGroup.conjugation_tmul,
        towerRelativeAdeleUnflatten_tmul,
        bottomAdeleToTower_apply, topFieldToTower_apply,
        towerActualRelativeAdeleRingEquiv_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

private theorem relativeAdeleBaseChangeRingEquiv_tower_finiteComponent
    (z : TowerRelativeAdeleRing K M L)
    (W : HeightOneSpectrum (𝓞 L)) :
    (relativeAdeleBaseChangeRingEquiv
        (K := M) (L := L)
        (towerActualRelativeAdeleRingEquiv K M L z)).2 W =
      (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        (towerRelativeAdeleRingEquiv K M L z)).2 W := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add]
      change
        (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₁)).2 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₂)).2 W =
        (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₁)).2 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₂)).2 W
      exact congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
          simp only [TensorProduct.add_tmul, map_add]
          change
            (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).2 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).2 W =
            (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).2 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).2 W
          exact congrArg₂ (· + ·) hb₁ hb₂
      | tmul a m =>
          have hflatten :
              towerRelativeAdeleRingEquiv K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x) := by
            change
              towerRelativeAdeleFlatten K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x)
            rw [
              towerRelativeAdeleFlatten_tmul,
              intermediateAdeleInclusion_tmul,
              topFieldToOneStep_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          let V := finitePlaceBelow (K := M) W
          let v := finitePlaceBelow (K := K) W
          have hv :
              finitePlaceBelow (K := K) V = v :=
            finitePlaceBelow_finitePlaceBelow
              (K := K) (M := M) (L := L) W
          have hcomponent
              (v' : HeightOneSpectrum (𝓞 K))
              (hv' : v' = v)
              (hV : finitePlaceBelow (K := K) V = v')
              (hWV : finitePlaceBelow (K := M) W = V)
              (hWv : finitePlaceBelow (K := K) W = v) :
              finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
                    (finitePlaceAdicCompletionMap K M v' ⟨V, hV⟩
                        (a.2 v') *
                      algebraMap M (V.adicCompletion M) m) *
                  algebraMap L (W.adicCompletion L) x =
                finitePlaceAdicCompletionMap K L v ⟨W, hWv⟩
                    (a.2 v) *
                  algebraMap L (W.adicCompletion L)
                    (algebraMap M L m * x) := by
            subst v'
            have hm :
                finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
                    (algebraMap M (V.adicCompletion M) m) =
                  algebraMap L (W.adicCompletion L)
                    (algebraMap M L m) := by
              change
                finitePlaceAdicCompletionMap M L V ⟨W, hWV⟩
                    (m : V.adicCompletion M) =
                  (algebraMap M L m : W.adicCompletion L)
              exact
                finitePlaceAdicCompletionMap_coe M L
                  V ⟨W, hWV⟩ m
            rw [map_mul,
              finitePlaceAdicCompletionMap_comp K L (M := M) v V W
                hV hWV hWv,
              hm,
              map_mul, mul_assoc]
          rw [towerActualRelativeAdeleRingEquiv_tmul, hflatten]
          rw [
            relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
              (K := M) (L := L)]
          change
            finitePlaceAdicCompletionMap M L V ⟨W, rfl⟩
                ((relativeAdeleBaseChangeRingEquiv
                  (K := K) (L := M) (a ⊗ₜ[K] m)).2 V) *
              algebraMap L (W.adicCompletion L) x =
            (relativeAdeleBaseChangeRingEquiv
              (K := K) (L := L)
              (a ⊗ₜ[K] (algebraMap M L m * x))).2 W
          rw [
            relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
              (K := K) (L := M),
            relativeAdeleBaseChangeRingEquiv_finiteComponent_tmul
              (K := K) (L := L)]
          exact hcomponent
            (finitePlaceBelow (K := K) V) hv rfl rfl rfl

private theorem relativeAdeleBaseChangeRingEquiv_tower_infiniteComponent
    (z : TowerRelativeAdeleRing K M L)
    (W : InfinitePlace L) :
    (relativeAdeleBaseChangeRingEquiv
        (K := M) (L := L)
        (towerActualRelativeAdeleRingEquiv K M L z)).1 W =
      (relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        (towerRelativeAdeleRingEquiv K M L z)).1 W := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add]
      change
        (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₁)).1 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerActualRelativeAdeleRingEquiv K M L z₂)).1 W =
        (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₁)).1 W +
          (relativeAdeleBaseChangeRingEquiv
            (towerRelativeAdeleRingEquiv K M L z₂)).1 W
      exact congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
          simp only [TensorProduct.add_tmul, map_add]
          change
            (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).1 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerActualRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).1 W =
            (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₁ ⊗ₜ[M] x))).1 W +
              (relativeAdeleBaseChangeRingEquiv
                (towerRelativeAdeleRingEquiv K M L
                  (b₂ ⊗ₜ[M] x))).1 W
          exact congrArg₂ (· + ·) hb₁ hb₂
      | tmul a m =>
          have hflatten :
              towerRelativeAdeleRingEquiv K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x) := by
            change
              towerRelativeAdeleFlatten K M L
                  ((a ⊗ₜ[K] m) ⊗ₜ[M] x) =
                a ⊗ₜ[K] (algebraMap M L m * x)
            rw [
              towerRelativeAdeleFlatten_tmul,
              intermediateAdeleInclusion_tmul,
              topFieldToOneStep_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          let V := infinitePlaceBelow (K := M) W
          let v := infinitePlaceBelow (K := K) W
          have hv :
              infinitePlaceBelow (K := K) V = v :=
            infinitePlaceBelow_infinitePlaceBelow
              (K := K) (M := M) (L := L) W
          have hcomponent
              (v' : InfinitePlace K)
              (hv' : v' = v)
              [hVv : V.1.LiesOver v'.1]
              [hWV : W.1.LiesOver V.1]
              [hWv : W.1.LiesOver v.1] :
              AbsoluteValue.Completion.map V.1 W.1
                    (AbsoluteValue.Completion.map v'.1 V.1 (a.1 v') *
                      algebraMap M V.Completion m) *
                  algebraMap L W.Completion x =
                AbsoluteValue.Completion.map v.1 W.1 (a.1 v) *
                  algebraMap L W.Completion
                    (algebraMap M L m * x) := by
            subst v'
            have hm :
                AbsoluteValue.Completion.map V.1 W.1
                    (algebraMap M V.Completion m) =
                  algebraMap L W.Completion
                    (algebraMap M L m) := by
              have h :
                  algebraMap M V.Completion m =
                    ((WithAbs.toAbs V.1 m : WithAbs V.1) :
                      V.Completion) :=
                by rw [AbsoluteValue.Completion.algebraMap_def]; rfl
              rw [h,
                NumberField.LiesOver.completionMap_coe
                  (v := V) (w := W)]
              rw [AbsoluteValue.Completion.algebraMap_def]
              rfl
            rw [map_mul,
              infinitePlaceCompletionMap_comp_apply
                (K := K) (M := M) (L := L) W,
              hm,
              map_mul, mul_assoc]
          let : V.1.LiesOver v.1 :=
            ⟨congrArg (fun q : InfinitePlace K => q.1)
              hv⟩
          let : W.1.LiesOver V.1 := ⟨rfl⟩
          let : W.1.LiesOver v.1 := ⟨rfl⟩
          rw [towerActualRelativeAdeleRingEquiv_tmul, hflatten]
          rw [
            relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
              (K := M) (L := L)]
          change
            AbsoluteValue.Completion.map V.1 W.1
                ((relativeAdeleBaseChangeRingEquiv
                  (K := K) (L := M) (a ⊗ₜ[K] m)).1 V) *
              algebraMap L W.Completion x =
            _
          rw [
            relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
              (K := K) (L := M),
            relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul
              (K := K) (L := L)]
          exact hcomponent
            (infinitePlaceBelow (K := K) V) hv
            (hVv := ⟨rfl⟩)
            (hWV := ⟨rfl⟩)
            (hWv := ⟨rfl⟩)

theorem relativeAdeleBaseChangeRingEquiv_tower
    (z : TowerRelativeAdeleRing K M L) :
    relativeAdeleBaseChangeRingEquiv
        (K := M) (L := L)
        (towerActualRelativeAdeleRingEquiv K M L z) =
      relativeAdeleBaseChangeRingEquiv
        (K := K) (L := L)
        (towerRelativeAdeleRingEquiv K M L z) := by
  apply Prod.ext
  · funext W
    exact
      relativeAdeleBaseChangeRingEquiv_tower_infiniteComponent
        K M L z W
  · apply DFunLike.coe_injective
    funext W
    exact
      relativeAdeleBaseChangeRingEquiv_tower_finiteComponent
        K M L z W

end RingComparison

section IdeleComparison

section ViaOrdinary

noncomputable def towerRelativeIdeleViaOrdinaryMulEquiv :
    TowerRelativeIdeleGroup K M L ≃*
      RelativeIdeleGroup M L :=
  (towerRelativeIdeleEquiv K M L).trans
    ((relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)).trans
      (relativeIdeleBaseChangeMulEquiv
        (K := M) (L := L)).symm)

omit [FiniteDimensional K M] in
@[simp]
theorem towerRelativeIdeleViaOrdinaryMulEquiv_apply
    (a : TowerRelativeIdeleGroup K M L) :
    towerRelativeIdeleViaOrdinaryMulEquiv K M L a =
      (relativeIdeleBaseChangeMulEquiv
        (K := M) (L := L)).symm
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)
          (towerRelativeIdeleEquiv K M L a)) :=
  rfl

end ViaOrdinary

noncomputable def towerRelativeIdeleBaseChangeMulEquiv :
    TowerRelativeIdeleGroup K M L ≃*
      RelativeIdeleGroup M L :=
  Units.mapEquiv
    (towerActualRelativeAdeleRingEquiv K M L).toMulEquiv

theorem towerRelativeIdeleBaseChangeMulEquiv_eq_viaOrdinary
    (a : TowerRelativeIdeleGroup K M L) :
    towerRelativeIdeleBaseChangeMulEquiv K M L a =
      towerRelativeIdeleViaOrdinaryMulEquiv K M L a := by
  apply
    (relativeIdeleBaseChangeMulEquiv
      (K := M) (L := L)).injective
  rw [towerRelativeIdeleViaOrdinaryMulEquiv_apply,
    (relativeIdeleBaseChangeMulEquiv
      (K := M) (L := L)).apply_symm_apply]
  apply (IdeleGroup.equivAdeleRingUnits (K := L)).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits
      (K := M) (L := L),
    relativeIdeleBaseChangeMulEquiv_eq_ringUnits
      (K := K) (L := L)]
  apply Units.ext
  exact
    relativeAdeleBaseChangeRingEquiv_tower
      K M L (a : TowerRelativeAdeleRing K M L)

theorem relativeIdeleBaseChangeMulEquiv_tower
    (a : TowerRelativeIdeleGroup K M L) :
    relativeIdeleBaseChangeMulEquiv
        (K := M) (L := L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) =
      relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)
        (towerRelativeIdeleEquiv K M L a) := by
  rw [towerRelativeIdeleBaseChangeMulEquiv_eq_viaOrdinary,
    towerRelativeIdeleViaOrdinaryMulEquiv_apply,
    (relativeIdeleBaseChangeMulEquiv
      (K := M) (L := L)).apply_symm_apply]

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in

@[simp]
theorem towerRelativeIdeleBaseChangeMulEquiv_principalIdele
    (x : Lˣ) :
    towerRelativeIdeleBaseChangeMulEquiv K M L
        (TowerRelativeIdeleGroup.principalIdele K M L x) =
      RelativeIdeleGroup.principalIdele M L x := by
  apply Units.ext
  change
    towerActualRelativeAdeleRingEquiv K M L
        ((1 : RelativeAdeleRing K M) ⊗ₜ[M] (x : L)) =
      (1 : NumberField.AdeleRing (𝓞 M) M) ⊗ₜ[M] (x : L)
  rw [towerActualRelativeAdeleRingEquiv_tmul]
  simp

omit [NumberField L] [FiniteDimensional M L] in

theorem towerRelativeIdeleBaseChangeMulEquiv_unflatten_conjugation
    (σ : L ≃ₐ[M] L)
    (a : RelativeIdeleGroup K L) :
    towerRelativeIdeleBaseChangeMulEquiv K M L
        ((towerRelativeIdeleEquiv K M L).symm
          (RelativeIdeleGroup.conjugationIdele K L
            (σ.restrictScalars K) a)) =
      RelativeIdeleGroup.conjugationIdele M L σ
        (towerRelativeIdeleBaseChangeMulEquiv K M L
          ((towerRelativeIdeleEquiv K M L).symm a)) := by
  apply Units.ext
  exact
    towerActualRelativeAdeleRingEquiv_unflatten_conjugation
      K M L σ (a : RelativeAdeleRing K L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in

theorem towerRelativeIdeleBaseChangeMulEquiv_includeLeft
    (a : RelativeIdeleGroup K M) :
    towerRelativeIdeleBaseChangeMulEquiv K M L
        (Units.map
          (Algebra.TensorProduct.includeLeft
            (R := M) (S := M)
            (A := RelativeAdeleRing K M) (B := L)).toRingHom a) =
      RelativeIdeleGroup.inclusion M L
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := M) a) := by
  apply Units.ext
  change
    towerActualRelativeAdeleRingEquiv K M L
        ((a : RelativeAdeleRing K M) ⊗ₜ[M] (1 : L)) =
      ((IdeleGroup.equivAdeleRingUnits (K := M)
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := M) a) :
        (NumberField.AdeleRing (𝓞 M) M)ˣ) :
          NumberField.AdeleRing (𝓞 M) M) ⊗ₜ[M] (1 : L)
  rw [towerActualRelativeAdeleRingEquiv_tmul]
  congr 1
  simpa [intermediateRelativeAdeleBaseChangeAlgEquiv] using
    congrArg Units.val
      (relativeIdeleBaseChangeMulEquiv_eq_ringUnits
        (K := K) (L := M) a).symm

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in

theorem towerPrincipalSubgroup_map_baseChange :
    (TowerRelativeIdeleGroup.principalSubgroup K M L).map
        (towerRelativeIdeleBaseChangeMulEquiv K M L) =
      RelativeIdeleGroup.principalSubgroup M L := by
  rw [TowerRelativeIdeleGroup.principalSubgroup,
    RelativeIdeleGroup.principalSubgroup,
    MonoidHom.map_range]
  congr 1
  ext x
  exact congrArg Units.val
    (towerRelativeIdeleBaseChangeMulEquiv_principalIdele
      K M L x)

noncomputable def towerRelativeIdeleClassBaseChangeMulEquiv :
    TowerRelativeIdeleGroup.ClassGroup K M L ≃*
      RelativeIdeleGroup.ClassGroup M L :=
  QuotientGroup.congr
    (TowerRelativeIdeleGroup.principalSubgroup K M L)
    (RelativeIdeleGroup.principalSubgroup M L)
    (towerRelativeIdeleBaseChangeMulEquiv K M L)
    (towerPrincipalSubgroup_map_baseChange K M L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in
@[simp]
theorem towerRelativeIdeleClassBaseChangeMulEquiv_mk
    (a : TowerRelativeIdeleGroup K M L) :
    towerRelativeIdeleClassBaseChangeMulEquiv K M L
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.principalSubgroup K M L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) :=
  rfl

theorem relativeIdeleClassBaseChangeMulEquiv_tower
    (c : RelativeIdeleGroup.ClassGroup K L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := M) (L := L)
        (towerRelativeIdeleClassBaseChangeMulEquiv K M L
          ((TowerRelativeIdeleGroup.classGroupEquiv
            K M L).symm c)) =
      relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L) c := by
  obtain ⟨d, hd⟩ :=
    (TowerRelativeIdeleGroup.classGroupEquiv
      K M L).surjective c
  rw [← hd]
  rw [(TowerRelativeIdeleGroup.classGroupEquiv
    K M L).symm_apply_apply]
  refine QuotientGroup.induction_on d ?_
  intro a
  change
    QuotientGroup.mk' (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := M) (L := L)
          (towerRelativeIdeleBaseChangeMulEquiv K M L a)) =
      QuotientGroup.mk' (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)
          (towerRelativeIdeleEquiv K M L a))
  exact
    congrArg
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L))
      (relativeIdeleBaseChangeMulEquiv_tower K M L a)

omit [NumberField L] [FiniteDimensional M L] in

theorem towerRelativeIdeleClassBaseChangeMulEquiv_smul
    (σ : L ≃ₐ[M] L)
    (c : RelativeIdeleGroup.ClassGroup K L) :
    towerRelativeIdeleClassBaseChangeMulEquiv K M L
        ((TowerRelativeIdeleGroup.classGroupEquiv K M L).symm
          ((σ.restrictScalars K) • c)) =
      σ •
        towerRelativeIdeleClassBaseChangeMulEquiv K M L
          ((TowerRelativeIdeleGroup.classGroupEquiv K M L).symm c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L
          ((towerRelativeIdeleEquiv K M L).symm
            (RelativeIdeleGroup.conjugationIdele K L
              (σ.restrictScalars K) a))) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (RelativeIdeleGroup.conjugationIdele M L σ
          (towerRelativeIdeleBaseChangeMulEquiv K M L
            ((towerRelativeIdeleEquiv K M L).symm a)))
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup M L))
    (towerRelativeIdeleBaseChangeMulEquiv_unflatten_conjugation
      K M L σ a)

end IdeleComparison

section NormComparison

noncomputable def towerActualFiniteComponent
    (W : HeightOneSpectrum (𝓞 M)) :
    TowerRelativeIdeleGroup K M L →*
      (W.adicCompletion M ⊗[M] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.map
      ((finiteAdeleComponentAlgHom W).comp
        (intermediateRelativeAdeleBaseChangeAlgEquiv
          K M).toAlgHom)
      (AlgHom.id M L)).toRingHom

noncomputable def towerActualInfiniteComponent
    (W : InfinitePlace M) :
    TowerRelativeIdeleGroup K M L →*
      (W.Completion ⊗[M] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.map
      ((infiniteAdeleComponentAlgHom W).comp
        (intermediateRelativeAdeleBaseChangeAlgEquiv
          K M).toAlgHom)
      (AlgHom.id M L)).toRingHom

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in

@[simp]
theorem towerRelativeIdeleBaseChangeMulEquiv_finiteComponent
    (W : HeightOneSpectrum (𝓞 M))
    (a : TowerRelativeIdeleGroup K M L) :
    RelativeIdeleGroup.finiteComponent
        (K := M) (L := L) W
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) =
      towerActualFiniteComponent K M L W a := by
  apply Units.ext
  change
    relativeAdeleFiniteComponent
        (K := M) (L := L) W
        (towerActualRelativeAdeleRingEquiv K M L
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.TensorProduct.map
        ((finiteAdeleComponentAlgHom W).comp
          (intermediateRelativeAdeleBaseChangeAlgEquiv
            K M).toAlgHom)
        (AlgHom.id M L)
        (a : TowerRelativeAdeleRing K M L)
  induction (a : TowerRelativeAdeleRing K M L) using
      TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul b x =>
      simp [towerActualRelativeAdeleRingEquiv_tmul,
        relativeAdeleFiniteComponent_tmul]

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in

@[simp]
theorem towerRelativeIdeleBaseChangeMulEquiv_infiniteComponent
    (W : InfinitePlace M)
    (a : TowerRelativeIdeleGroup K M L) :
    RelativeIdeleGroup.infiniteComponent
        (K := M) (L := L) W
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) =
      towerActualInfiniteComponent K M L W a := by
  apply Units.ext
  change
    relativeAdeleInfiniteComponent
        (K := M) (L := L) W
        (towerActualRelativeAdeleRingEquiv K M L
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.TensorProduct.map
        ((infiniteAdeleComponentAlgHom W).comp
          (intermediateRelativeAdeleBaseChangeAlgEquiv
            K M).toAlgHom)
        (AlgHom.id M L)
        (a : TowerRelativeAdeleRing K M L)
  induction (a : TowerRelativeAdeleRing K M L) using
      TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul b x =>
      simp [towerActualRelativeAdeleRingEquiv_tmul,
        relativeAdeleInfiniteComponent_tmul]

noncomputable def towerIntermediateFiniteComponentAlgHom
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M) :
    RelativeAdeleRing K M →ₐ[M] uM.1.Completion := by
  let f : RelativeAdeleRing K M →+* uM.1.Completion :=
    (finitePlaceLocalTensorDecompositionComponentRingHom
      (K := K) (L := M) w uM).comp
        (relativeAdeleFiniteComponent
          (K := K) (L := M) w).toRingHom
  exact
    { f with
      commutes' := by
        intro m
        change
          finitePlaceLocalTensorDecompositionComponent
              (K := K) (L := M) w uM
              (relativeAdeleFiniteComponent
                (K := K) (L := M) w
                ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] m)) =
            algebraMap M uM.1.Completion m
        rw [relativeAdeleFiniteComponent_tmul,
          finitePlaceLocalTensorDecompositionComponent_tmul]
        have hOne :
            ((1 : NumberField.AdeleRing (𝓞 K) K).2 w) = 1 :=
          rfl
        rw [hOne, map_one, map_one, one_mul]
        rfl }

noncomputable def towerIntermediateFiniteComponent
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M) :
    TowerRelativeIdeleGroup K M L →*
      (uM.1.Completion ⊗[M] L)ˣ :=
  Units.map
    (Algebra.TensorProduct.map
      (towerIntermediateFiniteComponentAlgHom K M w uM)
      (AlgHom.id M L)).toRingHom

noncomputable def intermediateFiniteComponent
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M) :
    RelativeIdeleGroup K M →* uM.1.Completionˣ :=
  Units.map
    (towerIntermediateFiniteComponentAlgHom K M w uM).toRingHom

omit [NumberField M] [NumberField L] [Algebra K L] [IsScalarTower K M L] in

theorem towerIntermediateFiniteComponent_norm
    (w : HeightOneSpectrum (𝓞 K))
    (uM : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) M)
    (a : TowerRelativeIdeleGroup K M L) :
    intermediateFiniteComponent K M w uM
        (TowerRelativeIdeleGroup.norm K M L a) =
      Units.map (Algebra.norm uM.1.Completion)
        (towerIntermediateFiniteComponent K M L w uM a) := by
  apply Units.ext
  exact
    map_norm_tensorProduct_baseChange
      (K := M) (L := L)
      (towerIntermediateFiniteComponentAlgHom K M w uM)
      (a : TowerRelativeAdeleRing K M L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L] in

theorem towerRelativeIdeleBaseChangeMulEquiv_norm
    (a : TowerRelativeIdeleGroup K M L) :
    relativeIdeleBaseChangeMulEquiv
        (K := K) (L := M)
        (TowerRelativeIdeleGroup.norm K M L a) =
      RelativeIdeleGroup.norm M L
        (towerRelativeIdeleBaseChangeMulEquiv K M L a) := by
  let e₁ :=
    relativeAdeleBaseChangeRingEquiv
      (K := K) (L := M)
  let e₂ :=
    towerActualRelativeAdeleRingEquiv K M L
  have he :
      (algebraMap
          (NumberField.AdeleRing (𝓞 M) M)
          (RelativeAdeleRing M L)).comp e₁.toRingHom =
        e₂.toRingHom.comp
          (algebraMap
            (RelativeAdeleRing K M)
            (TowerRelativeAdeleRing K M L)) := by
    apply DFunLike.ext _ _
    intro b
    change
      (e₁ b) ⊗ₜ[M] (1 : L) =
        e₂ (b ⊗ₜ[M] (1 : L))
    rw [towerActualRelativeAdeleRingEquiv_tmul]
    rfl
  have hnorm :=
    Algebra.norm_eq_of_equiv_equiv
      e₁ e₂ he (a : TowerRelativeAdeleRing K M L)
  have hnorm' :
      e₁
          (Algebra.norm
            (RelativeAdeleRing K M)
            (a : TowerRelativeAdeleRing K M L)) =
        Algebra.norm
          (NumberField.AdeleRing (𝓞 M) M)
          (e₂ (a : TowerRelativeAdeleRing K M L)) := by
    simpa using congrArg e₁ hnorm
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := M)).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits
    (K := K) (L := M)]
  simp only [RelativeIdeleGroup.norm,
    MonoidHom.comp_apply]
  simp only [MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  change
    e₁
        (Algebra.norm
          (RelativeAdeleRing K M)
          (a : TowerRelativeAdeleRing K M L)) =
      Algebra.norm
        (NumberField.AdeleRing (𝓞 M) M)
        (e₂ (a : TowerRelativeAdeleRing K M L))
  exact hnorm'

end NormComparison

section ClassNormComparison

omit [NumberField L] [Algebra K L] [IsScalarTower K M L] in

theorem towerRelativeIdeleClassBaseChangeMulEquiv_classNorm
    (c : TowerRelativeIdeleGroup.ClassGroup K M L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := M)
        (TowerRelativeIdeleGroup.classNorm K M L c) =
      RelativeIdeleGroup.classNorm M L
        (towerRelativeIdeleClassBaseChangeMulEquiv K M L c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup M))
    (towerRelativeIdeleBaseChangeMulEquiv_norm K M L a)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L] in

theorem towerClassNorm_range_map_baseChange :
    (TowerRelativeIdeleGroup.classNorm K M L).range.map
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)).toMonoidHom =
      (RelativeIdeleGroup.classNorm M L).range := by
  ext c
  constructor
  · rintro ⟨d, ⟨a, rfl⟩, rfl⟩
    exact
      ⟨towerRelativeIdeleClassBaseChangeMulEquiv K M L a,
        (towerRelativeIdeleClassBaseChangeMulEquiv_classNorm
          K M L a).symm⟩
  · rintro ⟨d, rfl⟩
    have h :
        relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := M)
            (TowerRelativeIdeleGroup.classNorm K M L
              ((towerRelativeIdeleClassBaseChangeMulEquiv
                K M L).symm d)) =
          RelativeIdeleGroup.classNorm M L d := by
      simpa using
        (towerRelativeIdeleClassBaseChangeMulEquiv_classNorm
          K M L
          ((towerRelativeIdeleClassBaseChangeMulEquiv
            K M L).symm d))
    exact
      ⟨TowerRelativeIdeleGroup.classNorm K M L
          ((towerRelativeIdeleClassBaseChangeMulEquiv
            K M L).symm d),
        ⟨(towerRelativeIdeleClassBaseChangeMulEquiv
            K M L).symm d, rfl⟩, h⟩

noncomputable def intermediateClassNormQuotientBaseChangeMulEquiv :
    IntermediateClassNormQuotient K M L ≃*
      RelativeIdeleGroup.ClassNormQuotient M L :=
  QuotientGroup.congr
    (TowerRelativeIdeleGroup.classNorm K M L).range
    (RelativeIdeleGroup.classNorm M L).range
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := M))
    (towerClassNorm_range_map_baseChange K M L)

omit [NumberField L] [Algebra K L] [IsScalarTower K M L] in
@[simp]
theorem intermediateClassNormQuotientBaseChangeMulEquiv_mk
    (c : RelativeIdeleGroup.ClassGroup K M) :
    intermediateClassNormQuotientBaseChangeMulEquiv K M L
        (QuotientGroup.mk'
          (TowerRelativeIdeleGroup.classNorm K M L).range c) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.classNorm M L).range
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M) c) :=
  rfl

end ClassNormComparison

section OrdinaryNormTower

theorem ordinaryIdeleClassNorm_tower
    (c : IdeleClassGroup L) :
    OrdinaryIdeleClass.normToBase K M
        (OrdinaryIdeleClass.normToBase M L c) =
      OrdinaryIdeleClass.normToBase K L c := by
  let d : RelativeIdeleGroup.ClassGroup K L :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := L)).symm c
  let t : TowerRelativeIdeleGroup.ClassGroup K M L :=
    (TowerRelativeIdeleGroup.classGroupEquiv
      K M L).symm d
  have htop :
      relativeIdeleClassBaseChangeMulEquiv
          (K := M) (L := L)
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t) =
        c := by
    calc
      relativeIdeleClassBaseChangeMulEquiv
          (K := M) (L := L)
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t) =
          relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := L) d := by
        change
          relativeIdeleClassBaseChangeMulEquiv
              (K := M) (L := L)
              (towerRelativeIdeleClassBaseChangeMulEquiv K M L
                ((TowerRelativeIdeleGroup.classGroupEquiv
                  K M L).symm d)) =
            relativeIdeleClassBaseChangeMulEquiv
              (K := K) (L := L) d
        exact relativeIdeleClassBaseChangeMulEquiv_tower K M L d
      _ = c := by
        exact
          (relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := L)).apply_symm_apply c
  calc
    OrdinaryIdeleClass.normToBase K M
        (OrdinaryIdeleClass.normToBase M L c) =
      OrdinaryIdeleClass.normToBase K M
        (OrdinaryIdeleClass.normToBase M L
          (relativeIdeleClassBaseChangeMulEquiv
            (K := M) (L := L)
            (towerRelativeIdeleClassBaseChangeMulEquiv
              K M L t))) := by
                rw [htop]
    _ = OrdinaryIdeleClass.normToBase K M
        (RelativeIdeleGroup.classNorm M L
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t)) := by
      exact congrArg
        (OrdinaryIdeleClass.normToBase K M)
        (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := M) (L := L)
          (towerRelativeIdeleClassBaseChangeMulEquiv
            K M L t))
    _ = OrdinaryIdeleClass.normToBase K M
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)
          (TowerRelativeIdeleGroup.classNorm K M L t)) := by
              rw [
                towerRelativeIdeleClassBaseChangeMulEquiv_classNorm]
    _ = RelativeIdeleGroup.classNorm K M
        (TowerRelativeIdeleGroup.classNorm K M L t) := by
      exact
        ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := K) (L := M)
          (TowerRelativeIdeleGroup.classNorm K M L t)
    _ = towerCompositeClassNorm K M L t := rfl
    _ = RelativeIdeleGroup.classNorm K L
        (TowerRelativeIdeleGroup.classGroupEquiv K M L t) :=
      towerCompositeClassNorm_eq_ideleClassNorm K M L t
    _ = RelativeIdeleGroup.classNorm K L d := by
      exact congrArg
        (RelativeIdeleGroup.classNorm K L)
        ((TowerRelativeIdeleGroup.classGroupEquiv
          K M L).apply_symm_apply d)
    _ = OrdinaryIdeleClass.normToBase K L
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) d) := by
      exact
        (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := K) (L := L) d).symm
    _ = OrdinaryIdeleClass.normToBase K L c := by
      exact congrArg
        (OrdinaryIdeleClass.normToBase K L)
        ((relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L)).apply_symm_apply c)

theorem ordinaryIdeleClassNorm_range_le_of_tower :
    (OrdinaryIdeleClass.normToBase K L).range ≤
      (OrdinaryIdeleClass.normToBase K M).range := by
  rw [
    ordinaryIdeleClassNorm_range_eq_relative
      (K := K) (L := L),
    ordinaryIdeleClassNorm_range_eq_relative
      (K := K) (L := M),
    ← towerCompositeClassNorm_range_eq K M L]
  rintro _ ⟨c, rfl⟩
  exact
    ⟨TowerRelativeIdeleGroup.classNorm K M L c, rfl⟩

end OrdinaryNormTower
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.Herbrand.Local
section
open scoped NumberField BigOperators ValuativeRel Classical NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def relativeUnrestrictedSPlaceLocalDegree
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeUnrestrictedSPlaceIndex (K := K) S → ℕ :=
  fun i =>
    Nat.card
      (absoluteValueDecompositionGroup K
        ((relativeUnrestrictedSPlaceDatum
          (K := K) (L := L) S i).extension.1))

omit [NumberField K] [NumberField L] in

theorem absoluteValueDecompositionGroup_card_eq_localizedDegree
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := localizedCompletionGlobalAlgebra vK w
    letI := localizedCompletionIsScalarTower vK w
    letI : FiniteDimensional vK.Completion
        (LocalizedCompletion vK w) :=
      localizedCompletionModuleFinite vK hvK w
    letI : IsGalois vK.Completion
        (LocalizedCompletion vK w) :=
      HilbertRamification.algebraicLocalization_isGalois vK w
    Nat.card (absoluteValueDecompositionGroup K w.1) =
      Module.finrank vK.Completion
        (LocalizedCompletion vK w) := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let : FiniteDimensional vK.Completion
      (LocalizedCompletion vK w) :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion
      (LocalizedCompletion vK w) :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  calc
    Nat.card (absoluteValueDecompositionGroup K w.1) =
        Nat.card
          (LocalizedCompletion vK w ≃ₐ[vK.Completion]
            LocalizedCompletion vK w) :=
      Nat.card_congr
        (decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK w).toEquiv
    _ = Module.finrank vK.Completion
        (LocalizedCompletion vK w) :=
      IsGalois.card_aut_eq_finrank
        vK.Completion (LocalizedCompletion vK w)

omit [NumberField L] in

theorem relativeUnrestrictedLocalHerbrandH0Finite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : RelativeUnrestrictedSPlaceIndex (K := K) S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : Fintype
        (absoluteValueDecompositionGroup K (d i).extension.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
      decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ) := by
  cases i with
  | inl v =>
      exact
        infinitePlaceLocalHerbrandH0Finite
          v (chosenInfinitePlaceAbove (L := L) v)
          (chosenInfinitePlaceAbove_comap
            (L := L) v)
  | inr v =>
      let vK := HeightOneSpectrum.adicAbv K v.1
      let hvK := RayClass.adicAbv_isNontrivial v.1
      exact
        localHerbrandH0Finite
          vK hvK
          (chosenFinitePlaceExtension
            (L := L) v.1)
          σ hgen

omit [NumberField L] in

theorem relativeUnrestrictedLocalHerbrandHMinusOneFinite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : RelativeUnrestrictedSPlaceIndex (K := K) S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : Fintype
        (absoluteValueDecompositionGroup K (d i).extension.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
      decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          σ hgen)) := by
  cases i with
  | inl v =>
      exact
        infinitePlaceLocalHerbrandHMinusOneFinite
          v (chosenInfinitePlaceAbove (L := L) v)
          (chosenInfinitePlaceAbove_comap
            (L := L) v)
          σ hgen
  | inr v =>
      let vK := HeightOneSpectrum.adicAbv K v.1
      let hvK := RayClass.adicAbv_isNontrivial v.1
      exact
        localHerbrandHMinusOneFinite
          vK hvK
          (chosenFinitePlaceExtension
            (L := L) v.1)
          σ hgen

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem relativeUnrestrictedLocalHerbrandH0_card_eq_localDegree
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : RelativeUnrestrictedSPlaceIndex (K := K) S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : Fintype
        (absoluteValueDecompositionGroup K (d i).extension.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
      decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI : Finite
        (HerbrandH0
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ) :=
      relativeUnrestrictedLocalHerbrandH0Finite
        S i σ hgen
    Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ) =
      relativeUnrestrictedSPlaceLocalDegree
        (K := K) (L := L) S i := by
  cases i with
  | inl v =>
      dsimp only [relativeUnrestrictedSPlaceDatum,
        relativeUnrestrictedSPlaceLocalDegree]
      let w := chosenInfinitePlaceAbove (L := L) v
      let hw := chosenInfinitePlaceAbove_comap
        (L := L) v
      have hcard :=
        infinitePlaceLocalHerbrandH0_card_eq_localDegree
          v (chosenInfinitePlaceAbove (L := L) v)
          (chosenInfinitePlaceAbove_comap
            (L := L) v)
      have hgroup :
          Nat.card (absoluteValueDecompositionGroup K w.1) =
            if w.IsUnramified K then 1 else 2 := by
        rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
          InfinitePlace.card_stabilizer]
      exact hcard.trans hgroup.symm
  | inr v =>
      let vK := HeightOneSpectrum.adicAbv K v.1
      let hvK := RayClass.adicAbv_isNontrivial v.1
      dsimp only [relativeUnrestrictedSPlaceDatum,
        relativeUnrestrictedSPlaceLocalDegree]
      exact
        (localHerbrandH0_card_eq_localDegree
          vK hvK
          (chosenFinitePlaceExtension
            (L := L) v.1)
          σ hgen).trans
        (absoluteValueDecompositionGroup_card_eq_localizedDegree
          (K := K) (L := L)
          vK hvK
          (chosenFinitePlaceExtension
            (L := L) v.1)).symm

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem relativeUnrestrictedLocalHerbrandHMinusOne_card_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (i : RelativeUnrestrictedSPlaceIndex (K := K) S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : Fintype
        (absoluteValueDecompositionGroup K (d i).extension.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ :=
      decompositionGroupLocalUnitsAction
        (d i).base (d i).base_isNontrivial
        (d i).extension
    letI : Finite
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) :=
      relativeUnrestrictedLocalHerbrandHMinusOneFinite
        S i σ hgen
    Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) = 1 := by
  cases i with
  | inl v =>
      dsimp only [relativeUnrestrictedSPlaceDatum]
      exact
        (infinitePlaceLocalClassAxiom_cards
          v (chosenInfinitePlaceAbove (L := L) v)
          (chosenInfinitePlaceAbove_comap
            (L := L) v)
          σ hgen).1
  | inr v =>
      let vK := HeightOneSpectrum.adicAbv K v.1
      let hvK := RayClass.adicAbv_isNontrivial v.1
      dsimp only [relativeUnrestrictedSPlaceDatum]
      exact
        localHerbrandHMinusOne_card_eq_one
          vK hvK
          (chosenFinitePlaceExtension
            (L := L) v.1)
          σ hgen
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerAlgEquivNaturality
section
open scoped NumberField TensorProduct
open NumberField

noncomputable section

variable
    {K K' L L' : Type}
    [Field K] [NumberField K]
    [Field K'] [NumberField K']
    [Field L] [NumberField L] [Algebra K L]
    [Field L'] [NumberField L'] [Algebra K' L']
    [FiniteDimensional K L]
    [FiniteDimensional K' L']

section CongrComposition

variable
    {M N : Type}
    [Field M] [NumberField M]
    [Field N] [NumberField N]

theorem relativeAdeleCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (z : RelativeAdeleRing ℚ K) :
    relativeAdeleCongr (K := ℚ) f
        (relativeAdeleCongr (K := ℚ) e z) =
      relativeAdeleCongr (K := ℚ) (e.trans f) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x =>
      rw [relativeAdeleCongr_tmul,
        relativeAdeleCongr_tmul,
        relativeAdeleCongr_tmul]
      rfl

theorem adeleCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (a : NumberField.AdeleRing (𝓞 K) K) :
    adeleCongr f (adeleCongr e a) =
      adeleCongr (e.trans f) a := by
  change
    relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := N)
        (relativeAdeleCongr (K := ℚ) f
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := M)).symm
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := M)
              (relativeAdeleCongr (K := ℚ) e
                ((relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K)).symm a))))) =
      relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := N)
        (relativeAdeleCongr (K := ℚ) (e.trans f)
          ((relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K)).symm a))
  rw [RingEquiv.symm_apply_apply,
    relativeAdeleCongr_trans]

theorem ideleCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (a : IdeleGroup K) :
    ideleCongr f (ideleCongr e a) =
      ideleCongr (e.trans f) a := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := N)).injective
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  exact adeleCongr_trans e f
    (((IdeleGroup.equivAdeleRingUnits
      (K := K) a :
        (NumberField.AdeleRing (𝓞 K) K)ˣ) :
      NumberField.AdeleRing (𝓞 K) K))

theorem ideleClassCongr_trans
    (e : K ≃ₐ[ℚ] M)
    (f : M ≃ₐ[ℚ] N)
    (c : IdeleClassGroup K) :
    ideleClassCongr f (ideleClassCongr e c) =
      ideleClassCongr (e.trans f) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup N))
    (ideleCongr_trans e f a)

@[simp]
theorem ideleClassCongr_refl
    (c : IdeleClassGroup K) :
    ideleClassCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K) c =
      c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ideleClassCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [ideleClassCongr_mk]
  congr 1
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := K)).injective
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  let u : NumberField.AdeleRing (𝓞 K) K :=
    ((IdeleGroup.equivAdeleRingUnits (K := K) a :
      (NumberField.AdeleRing (𝓞 K) K)ˣ) :
      NumberField.AdeleRing (𝓞 K) K)
  change
    adeleCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K) u =
      u
  let z : RelativeAdeleRing ℚ K :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).symm u
  have hz :
      relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z = u :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).apply_symm_apply u
  have hcongr :
      relativeAdeleCongr (K := ℚ)
          (AlgEquiv.refl : K ≃ₐ[ℚ] K) z = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
        simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul b x =>
        rw [relativeAdeleCongr_tmul]
        rfl
  calc
    adeleCongr
          (AlgEquiv.refl : K ≃ₐ[ℚ] K) u =
        adeleCongr
          (AlgEquiv.refl : K ≃ₐ[ℚ] K)
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := K) z) :=
      congrArg _ hz.symm
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K)
          (relativeAdeleCongr (K := ℚ)
            (AlgEquiv.refl : K ≃ₐ[ℚ] K) z) :=
      (relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
        (AlgEquiv.refl : K ≃ₐ[ℚ] K) z).symm
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z := by
      rw [hcongr]
    _ = u := hz

end CongrComposition

omit [FiniteDimensional K L] [FiniteDimensional K' L'] in

theorem relativeAdeleCongrOfAlgEquiv_towerActual
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (z : TowerRelativeAdeleRing ℚ K L) :
    relativeAdeleCongrOfAlgEquiv eK eL h
        (towerActualRelativeAdeleRingEquiv ℚ K L z) =
      towerActualRelativeAdeleRingEquiv ℚ K' L'
        (towerRelativeAdeleUnflatten ℚ K' L'
          (relativeAdeleCongr (K := ℚ) eL
            (towerRelativeAdeleFlatten ℚ K L z))) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
      simpa only [map_add] using congrArg₂ (· + ·) hz₁ hz₂
  | tmul b x =>
      induction b using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
          simpa only [TensorProduct.add_tmul, map_add] using
            congrArg₂ (· + ·) hb₁ hb₂
      | tmul a y =>
          have hK :
              adeleCongr eK
                  (relativeAdeleBaseChangeRingEquiv
                    (K := ℚ) (L := K) (a ⊗ₜ[ℚ] y)) =
                relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K')
                  (a ⊗ₜ[ℚ] eK y) := by
            rw [←
              relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
                eK (a ⊗ₜ[ℚ] y),
              relativeAdeleCongr_tmul]
          change
            relativeAdeleCongrOfAlgEquiv eK eL h
                (relativeAdeleBaseChangeRingEquiv
                    (K := ℚ) (L := K) (a ⊗ₜ[ℚ] y) ⊗ₜ[K] x) =
              towerActualRelativeAdeleRingEquiv ℚ K' L'
                (towerRelativeAdeleUnflatten ℚ K' L'
                  (relativeAdeleCongr (K := ℚ) eL
                    (towerRelativeAdeleFlatten ℚ K L
                      ((a ⊗ₜ[ℚ] y) ⊗ₜ[K] x))))
          rw [relativeAdeleCongrOfAlgEquiv_tmul,
            towerRelativeAdeleFlatten_tmul,
            intermediateAdeleInclusion_tmul,
            topFieldToOneStep_apply,
            Algebra.TensorProduct.tmul_mul_tmul,
            mul_one,
            relativeAdeleCongr_tmul,
            map_mul, h,
            towerRelativeAdeleUnflatten_tmul,
            bottomAdeleToTower_apply,
            topFieldToTower_apply,
            Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul,
            towerActualRelativeAdeleRingEquiv_tmul]
          rw [hK]
          change
            relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K') (a ⊗ₜ[ℚ] eK y) ⊗ₜ[K'] eL x =
              relativeAdeleBaseChangeRingEquiv
                  (K := ℚ) (L := K') (a ⊗ₜ[ℚ] (1 : K')) ⊗ₜ[K']
                ((algebraMap K' L') (eK y) * eL x)
          have htmul :
              (a ⊗ₜ[ℚ] eK y : RelativeAdeleRing ℚ K') =
                (a ⊗ₜ[ℚ] (1 : K')) *
                  ((1 : NumberField.AdeleRing (𝓞 ℚ) ℚ) ⊗ₜ[ℚ] eK y) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul]
          rw [htmul, map_mul,
            relativeAdeleBaseChangeRingEquiv_fieldInclusion]
          rw [mul_comm
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := K') (a ⊗ₜ[ℚ] (1 : K')))
            (algebraMap K'
              (NumberField.AdeleRing (𝓞 K') K') (eK y)),
            ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def]

theorem relativeAdeleBaseChangeRingEquiv_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (z : RelativeAdeleRing K L) :
    relativeAdeleBaseChangeRingEquiv
        (K := K') (L := L')
        (relativeAdeleCongrOfAlgEquiv eK eL h z) =
      adeleCongr eL
        (relativeAdeleBaseChangeRingEquiv
          (K := K) (L := L) z) := by
  let t : TowerRelativeAdeleRing ℚ K L :=
    (towerActualRelativeAdeleRingEquiv ℚ K L).symm z
  let q : RelativeAdeleRing ℚ L' :=
    relativeAdeleCongr (K := ℚ) eL
      (towerRelativeAdeleFlatten ℚ K L t)
  calc
    relativeAdeleBaseChangeRingEquiv
          (K := K') (L := L')
          (relativeAdeleCongrOfAlgEquiv eK eL h z) =
        relativeAdeleBaseChangeRingEquiv
          (K := K') (L := L')
          (relativeAdeleCongrOfAlgEquiv eK eL h
            (towerActualRelativeAdeleRingEquiv ℚ K L t)) := by
      rw [(towerActualRelativeAdeleRingEquiv ℚ K L).apply_symm_apply]
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := K') (L := L')
          (towerActualRelativeAdeleRingEquiv ℚ K' L'
            (towerRelativeAdeleUnflatten ℚ K' L' q)) := by
      rw [relativeAdeleCongrOfAlgEquiv_towerActual]
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := L')
          (towerRelativeAdeleRingEquiv ℚ K' L'
            (towerRelativeAdeleUnflatten ℚ K' L' q)) :=
      relativeAdeleBaseChangeRingEquiv_tower
        ℚ K' L' (towerRelativeAdeleUnflatten ℚ K' L' q)
    _ =
        relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := L') q := by
      change
        relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L')
            ((towerRelativeAdeleRingEquiv ℚ K' L')
              ((towerRelativeAdeleRingEquiv ℚ K' L').symm q)) =
          relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L') q
      rw [RingEquiv.apply_symm_apply]
    _ =
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L)
            (towerRelativeAdeleFlatten ℚ K L t)) :=
      relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr
        eL (towerRelativeAdeleFlatten ℚ K L t)
    _ =
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := K) (L := L)
            (towerActualRelativeAdeleRingEquiv ℚ K L t)) := by
      change
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := L)
            ((towerRelativeAdeleRingEquiv ℚ K L) t)) =
          adeleCongr eL
            (relativeAdeleBaseChangeRingEquiv
              (K := K) (L := L)
              (towerActualRelativeAdeleRingEquiv ℚ K L t))
      rw [← relativeAdeleBaseChangeRingEquiv_tower]
    _ =
        adeleCongr eL
          (relativeAdeleBaseChangeRingEquiv
            (K := K) (L := L) z) := by
      rw [(towerActualRelativeAdeleRingEquiv ℚ K L).apply_symm_apply]

theorem relativeIdeleBaseChangeMulEquiv_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (a : RelativeIdeleGroup K L) :
    relativeIdeleBaseChangeMulEquiv
        (K := K') (L := L')
        (relativeIdeleCongrOfAlgEquiv eK eL h a) =
      ideleCongr eL
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) a) := by
  apply
    (IdeleGroup.equivAdeleRingUnits
      (K := L')).injective
  rw [relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  simp only [ideleCongr, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply,
    relativeIdeleBaseChangeMulEquiv_eq_ringUnits]
  apply Units.ext
  exact
    relativeAdeleBaseChangeRingEquiv_congrOfAlgEquiv
      eK eL h (a : RelativeAdeleRing K L)

@[simp]
theorem relativeIdeleClassBaseChangeMulEquiv_congrOfAlgEquiv
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (c : RelativeIdeleGroup.ClassGroup K L) :
    relativeIdeleClassBaseChangeMulEquiv
        (K := K') (L := L')
        (relativeIdeleClassCongrOfAlgEquiv eK eL h c) =
      ideleClassCongr eL
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup L'))
    (relativeIdeleBaseChangeMulEquiv_congrOfAlgEquiv
      eK eL h a)

@[simp]
theorem ideleClassCongr_ideleClassNorm
    (eK : K ≃ₐ[ℚ] K')
    (eL : L ≃ₐ[ℚ] L')
    (h : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (c : IdeleClassGroup L) :
    ideleClassCongr eK (OrdinaryIdeleClass.normToBase K L c) =
      OrdinaryIdeleClass.normToBase K' L' (ideleClassCongr eL c) := by
  let d : RelativeIdeleGroup.ClassGroup K L :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := L)).symm c
  have hd :
      relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) d = c :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := L)).apply_symm_apply c
  calc
    ideleClassCongr eK (OrdinaryIdeleClass.normToBase K L c) =
        ideleClassCongr eK
          (OrdinaryIdeleClass.normToBase K L
            (relativeIdeleClassBaseChangeMulEquiv
              (K := K) (L := L) d)) := by rw [hd]
    _ =
        ideleClassCongr eK
          (RelativeIdeleGroup.classNorm K L d) := by
      rw [ordinaryIdeleClassNorm_relativeIdeleClassBaseChange]
    _ =
        RelativeIdeleGroup.classNorm K' L'
          (relativeIdeleClassCongrOfAlgEquiv eK eL h d) :=
      relativeIdeleClassCongrOfAlgEquiv_ideleClassNorm
        eK eL h d
    _ =
        OrdinaryIdeleClass.normToBase K' L'
          (relativeIdeleClassBaseChangeMulEquiv
            (K := K') (L := L')
            (relativeIdeleClassCongrOfAlgEquiv eK eL h d)) := by
      rw [ordinaryIdeleClassNorm_relativeIdeleClassBaseChange]
    _ =
        OrdinaryIdeleClass.normToBase K' L'
          (ideleClassCongr eL
            (relativeIdeleClassBaseChangeMulEquiv
              (K := K) (L := L) d)) := by
      rw [relativeIdeleClassBaseChangeMulEquiv_congrOfAlgEquiv]
    _ =
        OrdinaryIdeleClass.normToBase K' L'
          (ideleClassCongr eL c) := by
      rw [hd]
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.Herbrand.FamilyFinite
section
open scoped NumberField BigOperators ValuativeRel Classical NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem relativeUnrestrictedLocalBlockFamilyHerbrandH0Finite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : MulDistribMulAction (L ≃ₐ[K] L) (LocalBlockFamily d) :=
      localBlockFamilyAction d
    Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (LocalBlockFamily d)) := by
  let d :=
    relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S
  let localAction :=
    localBlockFamilyLocalAction d
  let blockAction :=
    localBlockFamilyBlockAction d
  let familyAction :=
    localBlockFamilyAction d
  let decompositionFintype :=
    localBlockFamilyDecompositionFintype d
  let localFinite : ∀ i, Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ) :=
    fun i =>
      relativeUnrestrictedLocalHerbrandH0Finite
        S i σ hgen
  exact
    Finite.of_equiv
      (∀ i,
        HerbrandH0
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ)
      (localBlockFamilyHerbrandH0Equiv
        d σ hgen).symm.toEquiv

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem relativeUnrestrictedLocalBlockFamilyHerbrandHMinusOneFinite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : MulDistribMulAction (L ≃ₐ[K] L) (LocalBlockFamily d) :=
      localBlockFamilyAction d
    Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (LocalBlockFamily d) σ) := by
  let d :=
    relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S
  let localAction :=
    localBlockFamilyLocalAction d
  let blockAction :=
    localBlockFamilyBlockAction d
  let familyAction :=
    localBlockFamilyAction d
  let decompositionFintype :=
    localBlockFamilyDecompositionFintype d
  let localFinite : ∀ i, Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          σ hgen)) :=
    fun i =>
      relativeUnrestrictedLocalHerbrandHMinusOneFinite
        S i σ hgen
  exact
    Finite.of_equiv
      (∀ i,
        HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen))
      (localBlockFamilyHerbrandHMinusOneEquiv
        d σ hgen).symm.toEquiv
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.NormalClosureNorm
section
open scoped NumberField
open NumberField

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

theorem finiteNormalClosure_ideleClassNorm_range_le_source :
    (OrdinaryIdeleClass.normToBase K (finiteNormalClosure K L)).range ≤
      (OrdinaryIdeleClass.normToBase K L).range := by
  let N := finiteNormalClosure K L
  let : Algebra (finiteNormalClosureOriginalField K L) N :=
    (finiteNormalClosureOriginalField K L).val.toRingHom.toAlgebra
  let : IsScalarTower K (finiteNormalClosureOriginalField K L) N :=
    by infer_instance
  let : FiniteDimensional (finiteNormalClosureOriginalField K L) N :=
    FiniteDimensional.right K (finiteNormalClosureOriginalField K L) N
  let : IsMulCommutative
      (RelativeIdeleGroup K
        (finiteNormalClosureOriginalField K L)) :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  let : Group
      (RelativeIdeleGroup.ClassGroup K
        (finiteNormalClosureOriginalField K L)) :=
    QuotientGroup.Quotient.group
      (RelativeIdeleGroup.principalSubgroup K
        (finiteNormalClosureOriginalField K L))
  calc
    (OrdinaryIdeleClass.normToBase K N).range ≤
        (OrdinaryIdeleClass.normToBase K (finiteNormalClosureOriginalField K L)).range :=
      ordinaryIdeleClassNorm_range_le_of_tower
        (K := K) (M := finiteNormalClosureOriginalField K L) (L := N)
    _ = (RelativeIdeleGroup.classNorm K (finiteNormalClosureOriginalField K L)).range :=
      ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := finiteNormalClosureOriginalField K L)
    _ = (RelativeIdeleGroup.classNorm K L).range :=
      (ideleClassNorm_range_algEquiv
        (K := K) (L := L)
        (M := finiteNormalClosureOriginalField K L)
        (finiteNormalClosureOriginalFieldEquiv K L) :
          (RelativeIdeleGroup.classNorm K
            (finiteNormalClosureOriginalField K L)).range =
            (RelativeIdeleGroup.classNorm K L).range)
    _ = (OrdinaryIdeleClass.normToBase K L).range :=
      (ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := L)).symm

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.Herbrand.FamilyCardinality
section
open scoped NumberField BigOperators ValuativeRel Classical NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem
    relativeUnrestrictedLocalBlockFamilyHerbrandH0_card_eq_product
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : MulDistribMulAction (L ≃ₐ[K] L) (LocalBlockFamily d) :=
      localBlockFamilyAction d
    Nat.card
        (HerbrandH0 (L ≃ₐ[K] L)
          (LocalBlockFamily d)) =
      ∏ i,
        relativeUnrestrictedSPlaceLocalDegree
          (K := K) (L := L) S i := by
  let d :=
    relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S
  let localAction :=
    localBlockFamilyLocalAction d
  let blockAction :=
    localBlockFamilyBlockAction d
  let familyAction :=
    localBlockFamilyAction d
  let decompositionFintype :=
    localBlockFamilyDecompositionFintype d
  let localFinite : ∀ i, Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ) :=
    fun i =>
      relativeUnrestrictedLocalHerbrandH0Finite
        S i σ hgen
  calc
    Nat.card
        (HerbrandH0 (L ≃ₐ[K] L)
          (LocalBlockFamily d)) =
      Nat.card
        (∀ i,
          HerbrandH0
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            (LocalizedCompletion
              (d i).base (d i).extension)ˣ) :=
      Nat.card_congr
        (localBlockFamilyHerbrandH0Equiv
          d σ hgen).toEquiv
    _ = ∏ i, Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ) :=
      Nat.card_pi
    _ = ∏ i,
        relativeUnrestrictedSPlaceLocalDegree
          (K := K) (L := L) S i := by
      apply Finset.prod_congr rfl
      intro i _
      exact
        relativeUnrestrictedLocalHerbrandH0_card_eq_localDegree
          S i σ hgen

omit [NumberField L] in

set_option maxHeartbeats 1000000 in
theorem
    relativeUnrestrictedLocalBlockFamilyHerbrandHMinusOne_card_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let d :=
      relativeUnrestrictedSPlaceDatum
        (K := K) (L := L) S
    letI : MulDistribMulAction (L ≃ₐ[K] L) (LocalBlockFamily d) :=
      localBlockFamilyAction d
    Nat.card
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalBlockFamily d) σ) = 1 := by
  let d :=
    relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S
  let localAction :=
    localBlockFamilyLocalAction d
  let blockAction :=
    localBlockFamilyBlockAction d
  let familyAction :=
    localBlockFamilyAction d
  let decompositionFintype :=
    localBlockFamilyDecompositionFintype d
  let localFinite : ∀ i, Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K (d i).extension.1)
        (LocalizedCompletion
          (d i).base (d i).extension)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          σ hgen)) :=
    fun i =>
      relativeUnrestrictedLocalHerbrandHMinusOneFinite
        S i σ hgen
  calc
    Nat.card
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (LocalBlockFamily d) σ) =
      Nat.card
        (∀ i,
          HerbrandHMinusOne
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            (LocalizedCompletion
              (d i).base (d i).extension)ˣ
            (subgroupGeneratorOfGenerator
              (absoluteValueDecompositionGroup K
                (d i).extension.1)
              σ hgen)) :=
      Nat.card_congr
        (localBlockFamilyHerbrandHMinusOneEquiv
          d σ hgen).toEquiv
    _ = ∏ i, Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K
            (d i).extension.1)
          (LocalizedCompletion
            (d i).base (d i).extension)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K
              (d i).extension.1)
            σ hgen)) :=
      Nat.card_pi
    _ = ∏ _i :
        RelativeUnrestrictedSPlaceIndex (K := K) S, 1 := by
      apply Finset.prod_congr rfl
      intro i _
      exact
        relativeUnrestrictedLocalHerbrandHMinusOne_card_eq_one
          S i σ hgen
    _ = 1 := by simp
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.SufficientlyLarge
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

def classRepresentative (c : ClassGroup (𝓞 K)) :
    IdeleGroup K :=
  Classical.choose (idealClass_surjective (K := K) c)

@[simp]
theorem idealClass_classRepresentative
    (c : ClassGroup (𝓞 K)) :
    idealClass (classRepresentative (K := K) c) = c :=
  Classical.choose_spec (idealClass_surjective (K := K) c)

def classRepresentativeSupport (c : ClassGroup (𝓞 K)) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Classical.choose
    (exists_finset_supportedAt
      (classRepresentative (K := K) c))

theorem classRepresentative_mem_support
    (c : ClassGroup (𝓞 K)) :
    classRepresentative (K := K) c ∈
      supportedAt (K := K)
        (classRepresentativeSupport (K := K) c : Set _) :=
  Classical.choose_spec
    (exists_finset_supportedAt
      (classRepresentative (K := K) c))

def sufficientlyLargeFiniteSet :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact Finset.univ.biUnion (classRepresentativeSupport (K := K))

theorem classRepresentative_mem_sufficientlyLarge
    (c : ClassGroup (𝓞 K)) :
    classRepresentative (K := K) c ∈
      supportedAt (K := K)
        (sufficientlyLargeFiniteSet (K := K) : Set _) := by
  classical
  apply supportedAt_mono
    (S := (classRepresentativeSupport (K := K) c : Set _))
  · intro v hv
    exact Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ c, hv⟩
  · exact classRepresentative_mem_support (K := K) c

theorem idealClass_surjective_on_sufficientlyLarge :
    ∀ c : ClassGroup (𝓞 K),
      ∃ a ∈ supportedAt (K := K)
          (sufficientlyLargeFiniteSet (K := K) : Set _),
        idealClass a = c := by
  intro c
  exact ⟨classRepresentative (K := K) c,
    classRepresentative_mem_sufficientlyLarge (K := K) c,
    idealClass_classRepresentative (K := K) c⟩

theorem supportedAt_sup_principalSubgroup_eq_top :
    supportedAt (K := K)
        (sufficientlyLargeFiniteSet (K := K) : Set _) ⊔
      principalSubgroup K = ⊤ := by
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    (sufficientlyLargeFiniteSet (K := K) : Set _)
  have hintegral :
      integralAtFinitePlaces (K := K) ≤ supportedAt (K := K) S := by
    rw [← supportedAt_empty (K := K)]
    exact supportedAt_mono (K := K) (Set.empty_subset S)
  have hkernel :
      (idealClass (K := K)).ker ≤
        supportedAt (K := K) S ⊔ principalSubgroup K := by
    rw [← ordinaryIdealClassSubgroup_eq_ker (K := K)]
    exact sup_le
      (hintegral.trans le_sup_left)
      le_sup_right
  apply top_unique
  intro a _
  obtain ⟨r, hrS, hr⟩ :=
    idealClass_surjective_on_sufficientlyLarge
      (K := K) (idealClass a)
  have hquot : a * r⁻¹ ∈ (idealClass (K := K)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hr]
    simp
  have hquot' :
      a * r⁻¹ ∈ supportedAt (K := K) S ⊔ principalSubgroup K :=
    hkernel hquot
  have hr' :
      r ∈ supportedAt (K := K) S ⊔ principalSubgroup K :=
    Subgroup.mem_sup_left hrS
  convert Subgroup.mul_mem _ hquot' hr' using 1
  group

theorem exists_finset_supportedAt_sup_principalSubgroup_eq_top :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      supportedAt (K := K) (S : Set _) ⊔ principalSubgroup K = ⊤ :=
  ⟨sufficientlyLargeFiniteSet (K := K),
    supportedAt_sup_principalSubgroup_eq_top (K := K)⟩

end IdeleGroup
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.CompletionToIdeal
section
open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def chosenFinitePlaceTargetIntegralUniformizer
    (v : HeightOneSpectrum (𝓞 K)) :
    𝒪[ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v] :=
  algebraMap
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
      𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v]
    (chosenFinitePlaceCompletionIntegralUniformizer v).completionInteger

omit [NumberField L] in

theorem chosenFinitePlace_integralUniformizer_map_isUniformizer
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    (ValuativeRel.valuation
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v)).IsUniformizer
      ((chosenFinitePlaceTargetIntegralUniformizer
          (K := K) (L := L) v :
        𝒪[ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v]) :
        ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let :
      IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        vK.Completion E := by
    simpa [ChosenFinitePlaceIsUnramified] using hunram
  let πData :=
    chosenFinitePlaceCompletionIntegralUniformizer v
  let baseDVF :
      ValuationTheory.DiscreteValuationField.DVF
        vK.Completion :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero vK.Completion
      valuation := ValuativeRel.valuation vK.Completion }
  have hpiBaseMaximalIdeal :
      (𝓂[vK.Completion] :
          Ideal 𝒪[vK.Completion]) =
        Ideal.span ({πData.completionInteger} :
          Set 𝒪[vK.Completion]) :=
    baseDVF.maximalIdeal_eq_span_uniformizer
      πData.completionInteger_isUniformizer
  let integerMap :
      𝒪[vK.Completion] →+* 𝒪[E] :=
    algebraMap 𝒪[vK.Completion] 𝒪[E]
  let πTarget : 𝒪[E] :=
    integerMap πData.completionInteger
  have hpiTargetMaximalIdeal :
      (𝓂[E] : Ideal 𝒪[E]) =
        Ideal.span ({πTarget} : Set 𝒪[E]) := by
    calc
      (𝓂[E] : Ideal 𝒪[E]) =
          Ideal.map
            integerMap
            (𝓂[vK.Completion] :
              Ideal 𝒪[vK.Completion]) :=
        (maximalIdeal_map_eq_maximalIdeal_of_unramifiedValuation
          vK.Completion E).symm
      _ =
          Ideal.map
            integerMap
            (Ideal.span ({πData.completionInteger} :
              Set 𝒪[vK.Completion])) := by
        exact congrArg
          (Ideal.map integerMap)
          hpiBaseMaximalIdeal
      _ = Ideal.span ({πTarget} : Set 𝒪[E]) := by
        rw [Ideal.map_span, Set.image_singleton]
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF E :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero E
      valuation := ValuativeRel.valuation E }
  change
    targetDVF.valuation.IsUniformizer
      (πTarget : E)
  exact
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := targetDVF.valuation) hpiTargetMaximalIdeal

theorem
    finitePlaceExtensionCentre_ramificationIdx'_eq_one_of_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    v.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal =
      1 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let πData :=
    chosenFinitePlaceCompletionIntegralUniformizer v
  let πTarget : 𝒪[E] :=
    chosenFinitePlaceTargetIntegralUniformizer
      (K := K) (L := L) v
  let eTarget :
      𝒪[E] ≃+* W.adicCompletionIntegers L :=
    chosenFinitePlaceLocalizedIntegerRingEquiv
      (K := K) (L := L) v
  have hpiTargetConcreteIrreducible :
      Irreducible (eTarget πTarget) := by
    apply (MulEquiv.irreducible_iff eTarget.toMulEquiv).2
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    let targetIntrinsicDVF :
        ValuationTheory.DiscreteValuationField.DVF E :=
      { ValueGroup := ValuativeRel.ValueGroupWithZero E
        valuation := ValuativeRel.valuation E }
    exact
      targetIntrinsicDVF.maximalIdeal_eq_span_uniformizer
        (by
          simpa only [πTarget] using
            chosenFinitePlace_integralUniformizer_map_isUniformizer
              (K := K) (L := L) v hunram)
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (W.adicCompletion L) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  have hpiTargetConcreteUniformizer :
      targetDVF.valuation.IsUniformizer
        ((eTarget πTarget :
          W.adicCompletionIntegers L) :
          W.adicCompletion L) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := targetDVF.valuation)
      hpiTargetConcreteIrreducible.maximalIdeal_eq
  have hpiTargetConcreteValuation :
      targetDVF.valuation
          ((eTarget πTarget :
            W.adicCompletionIntegers L) :
            W.adicCompletion L) =
        WithZero.exp (-1 : ℤ) := by
    have h := hpiTargetConcreteUniformizer
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (W.valuedAdicCompletion_surjective L)] at h
    exact h
  have hpiTargetField :
      (eTarget πTarget : W.adicCompletion L) =
        algebraMap L (W.adicCompletion L)
          (algebraMap K L (πData.integer : K)) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (localizedCompletionEquivCompletion
              vK (RayClass.adicAbv_isNontrivial v) w
              (algebraMap vK.Completion E
                (πData.completionInteger :
                  vK.Completion))) =
        _
    rw [(localizedCompletionEquivCompletion
      vK (RayClass.adicAbv_isNontrivial v) w).commutes,
      πData.coe_completionInteger]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (AbsoluteValue.completionMap
              vK w.1 w.2
              (algebraMap K vK.Completion
                (πData.integer : K))) =
        _
    rw [AbsoluteValue.completionMap_coe,
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
    rfl
  have hmapPi :
      finitePlaceExtensionAdicCompletionMap K L v w
          (algebraMap K (v.adicCompletion K)
            (πData.integer : K)) =
        (eTarget πTarget : W.adicCompletion L) := by
    rw [hpiTargetField]
    change
      finitePlaceExtensionAdicCompletionMap K L v w
          ((πData.integer : K) : v.adicCompletion K) =
        ((algebraMap K L (πData.integer : K) : L) :
          W.adicCompletion L)
    exact
      finitePlaceExtensionAdicCompletionMap_coe
        K L v w (πData.integer : K)
  have hpiConcreteValuation :
      Valued.v
          (algebraMap K (v.adicCompletion K)
            (πData.integer : K)) =
        WithZero.exp (-1 : ℤ) := by
    change
      Valued.v
          (πData.integer : v.adicCompletion K) =
        WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap,
      πData.intValuation_eq_exp_neg_one]
  let eGlobal : ℕ :=
    v.asIdeal.ramificationIdx' W.asIdeal
  have hvalued :
      WithZero.exp (-1 : ℤ) =
        WithZero.exp (-1 : ℤ) ^ eGlobal := by
    calc
      WithZero.exp (-1 : ℤ) =
          Valued.v
            (eTarget πTarget :
              W.adicCompletion L) :=
        hpiTargetConcreteValuation.symm
      _ =
          Valued.v
            (finitePlaceExtensionAdicCompletionMap
              K L v w
              (algebraMap K (v.adicCompletion K)
                (πData.integer : K))) := by
        exact congrArg
          (fun x : W.adicCompletion L => Valued.v x)
          hmapPi.symm
      _ =
          Valued.v
              (algebraMap K (v.adicCompletion K)
                (πData.integer : K)) ^
            eGlobal := by
        exact
          finitePlaceExtensionAdicCompletionMap_valued
              K L v w
              (algebraMap K (v.adicCompletion K)
                (πData.integer : K))
      _ = WithZero.exp (-1 : ℤ) ^ eGlobal := by
        exact congrArg (fun z => z ^ eGlobal)
          hpiConcreteValuation
  have hexp :
      WithZero.exp (-1 : ℤ) =
        WithZero.exp (-(eGlobal : ℤ)) := by
    calc
      WithZero.exp (-1 : ℤ) =
          WithZero.exp (-1 : ℤ) ^ eGlobal :=
        hvalued
      _ =
          WithZero.exp (eGlobal • (-1 : ℤ)) :=
        (WithZero.exp_nsmul _ _).symm
      _ =
          WithZero.exp (-(eGlobal : ℤ)) := by
        congr 1
        simp
  have hint :
      (-1 : ℤ) = -(eGlobal : ℤ) :=
    WithZero.exp_injective hexp
  have heGlobal : eGlobal = 1 := by
    have heInt : (1 : ℤ) = (eGlobal : ℤ) :=
      neg_injective hint
    exact_mod_cast heInt.symm
  exact heGlobal

theorem isUnramifiedAt_of_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    Algebra.IsUnramifiedAt (𝓞 K)
      (finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  have hBasePrime :
      W.asIdeal.under (𝓞 K) ≠ ⊥ := by
    rw [← W.asIdeal.over_def v.asIdeal]
    exact v.ne_bot
  let : Finite ((𝓞 K) ⧸ W.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hBasePrime
  let :
      PerfectField
        (W.asIdeal.under (𝓞 K)).ResidueField :=
    PerfectField.ofFinite
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx
    v.asIdeal W.asIdeal v.ne_bot]
  exact
    finitePlaceExtensionCentre_ramificationIdx'_eq_one_of_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v hunram

theorem
    isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (P : HeightOneSpectrum (𝓞 L))
    (hP : finitePlaceBelow (K := K) P = v)
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let : P.asIdeal.LiesOver v.asIdeal := by
    constructor
    have h := congrArg HeightOneSpectrum.asIdeal hP
    simpa only [finitePlaceBelow_asIdeal] using h.symm
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  have hChosen :
      Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
    isUnramifiedAt_of_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v hunram
  have hChosenRamification :
      W.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    let : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
      hChosen
    exact Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 K)
  have hRamification :
      P.asIdeal.ramificationIdx (𝓞 K) =
        W.asIdeal.ramificationIdx (𝓞 K) :=
    HilbertRamification.Dedekind.dedekindRamification_ramificationIdx_eq
      v.asIdeal P.asIdeal W.asIdeal (L ≃ₐ[K] L)
  have hWBasePrime :
      W.asIdeal.under (𝓞 K) ≠ ⊥ := by
    rw [← W.asIdeal.over_def v.asIdeal]
    exact v.ne_bot
  let : Finite ((𝓞 K) ⧸ W.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hWBasePrime
  let :
      PerfectField
        (W.asIdeal.under (𝓞 K)).ResidueField :=
    PerfectField.ofFinite
  have hPBasePrime :
      P.asIdeal.under (𝓞 K) ≠ ⊥ := by
    rw [← P.asIdeal.over_def v.asIdeal]
    exact v.ne_bot
  let : Finite ((𝓞 K) ⧸ P.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hPBasePrime
  let :
      PerfectField
        (P.asIdeal.under (𝓞 K)).ResidueField :=
    PerfectField.ofFinite
  apply Ideal.ramificationIdx_eq_one_iff.mp
  exact hRamification.trans hChosenRamification
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.Herbrand.Factors
section

open scoped NumberField BigOperators ValuativeRel Classical NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] in
noncomputable abbrev
    relativeUnrestrictedSPlaceFactorsActionProvider
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeUnrestrictedSPlaceFactors
        (K := K) (L := L) S) :=
  relativeUnrestrictedSPlaceFactorsAction
    (K := K) (L := L) S

omit [NumberField L] in
noncomputable abbrev
    relativeUnrestrictedSPlaceLocalBlockFamilyActionProvider
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (LocalBlockFamily
        (relativeUnrestrictedSPlaceDatum
          (K := K) (L := L) S)) :=
  localBlockFamilyAction
    (relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S)

omit [NumberField L] in

noncomputable def
    relativeUnrestrictedSPlaceFactorsHerbrandH0EquivLocalBlockFamily
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @HerbrandH0 (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S)
        _ _ _
        (relativeUnrestrictedSPlaceFactorsAction
          (K := K) (L := L) S) ≃*
      @HerbrandH0 (L ≃ₐ[K] L)
        (LocalBlockFamily
          (relativeUnrestrictedSPlaceDatum
            (K := K) (L := L) S))
        _ _ _
        (localBlockFamilyAction
          (relativeUnrestrictedSPlaceDatum
            (K := K) (L := L) S)) := by
  let d :=
    relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S
  letI sourceAction :=
    relativeUnrestrictedSPlaceFactorsActionProvider
      (K := K) (L := L) S
  letI targetAction :=
    relativeUnrestrictedSPlaceLocalBlockFamilyActionProvider
      (K := K) (L := L) S
  exact
    herbrandH0EquivariantMulEquiv
      (relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily
        (K := K) (L := L) S)
      (relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily_smul
        (K := K) (L := L) S)

omit [NumberField L] in

noncomputable def
    relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneEquivLocalBlockFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) :
    @HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S)
        _ _ _
        (relativeUnrestrictedSPlaceFactorsAction
          (K := K) (L := L) S) σ ≃*
      @HerbrandHMinusOne (L ≃ₐ[K] L)
        (LocalBlockFamily
          (relativeUnrestrictedSPlaceDatum
            (K := K) (L := L) S))
        _ _ _
        (localBlockFamilyAction
          (relativeUnrestrictedSPlaceDatum
            (K := K) (L := L) S)) σ := by
  let d :=
    relativeUnrestrictedSPlaceDatum
      (K := K) (L := L) S
  letI sourceAction :=
    relativeUnrestrictedSPlaceFactorsActionProvider
      (K := K) (L := L) S
  letI targetAction :=
    relativeUnrestrictedSPlaceLocalBlockFamilyActionProvider
      (K := K) (L := L) S
  exact
    herbrandHMinusOneEquivariantMulEquiv
      (relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily
        (K := K) (L := L) S)
      (relativeUnrestrictedSPlaceFactorsEquivLocalBlockFamily_smul
        (K := K) (L := L) S) σ

omit [NumberField L] in

theorem relativeUnrestrictedSPlaceFactorsHerbrandH0Finite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      relativeUnrestrictedSPlaceFactorsAction
        (K := K) (L := L) S
    Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S)) := by
  exact (relativeUnrestrictedSPlaceFactorsHerbrandH0EquivLocalBlockFamily
      (K := K) (L := L) S).toEquiv.finite_iff.mpr
    (relativeUnrestrictedLocalBlockFamilyHerbrandH0Finite S σ hgen)

omit [NumberField L] in

theorem relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneFinite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      relativeUnrestrictedSPlaceFactorsAction
        (K := K) (L := L) S
    Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S) σ) := by
  exact (relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneEquivLocalBlockFamily
      (K := K) (L := L) S σ).toEquiv.finite_iff.mpr
    (relativeUnrestrictedLocalBlockFamilyHerbrandHMinusOneFinite S σ hgen)

omit [NumberField L] in

theorem
    relativeUnrestrictedSPlaceFactorsHerbrandH0_card_eq_product
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      relativeUnrestrictedSPlaceFactorsAction
        (K := K) (L := L) S
    Nat.card
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
            (K := K) (L := L) S)) =
      ∏ i,
        relativeUnrestrictedSPlaceLocalDegree
          (K := K) (L := L) S i := by
  exact (Nat.card_congr (relativeUnrestrictedSPlaceFactorsHerbrandH0EquivLocalBlockFamily
      (K := K) (L := L) S).toEquiv).trans
    (relativeUnrestrictedLocalBlockFamilyHerbrandH0_card_eq_product S σ hgen)

omit [NumberField L] in
set_option maxHeartbeats 4000000 in

theorem
    relativeUnrestrictedSPlaceFactorsHerbrandHMinusOne_card_eq_one
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      relativeUnrestrictedSPlaceFactorsAction
        (K := K) (L := L) S
    Nat.card
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
            (K := K) (L := L) S) σ) = 1 := by
  exact (Nat.card_congr (relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneEquivLocalBlockFamily
      (K := K) (L := L) S σ).toEquiv).trans
    (relativeUnrestrictedLocalBlockFamilyHerbrandHMinusOne_card_eq_one S σ hgen)

omit [NumberField L] in

theorem relativeUnrestrictedSPlaceFactors_herbrandQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    letI :=
      relativeUnrestrictedSPlaceFactorsAction
        (K := K) (L := L) S
    letI : Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
            (K := K) (L := L) S)) :=
      relativeUnrestrictedSPlaceFactorsHerbrandH0Finite
        S σ hgen
    letI : Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeUnrestrictedSPlaceFactors
            (K := K) (L := L) S) σ) :=
      relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneFinite
        S σ hgen
    herbrandQuotient
        (G := L ≃ₐ[K] L)
        (A := RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S) σ =
      ∏ i,
        (relativeUnrestrictedSPlaceLocalDegree
          (K := K) (L := L) S i : ℚ) := by
  let :=
    relativeUnrestrictedSPlaceFactorsAction
      (K := K) (L := L) S
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S)) :=
    relativeUnrestrictedSPlaceFactorsHerbrandH0Finite
      S σ hgen
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeUnrestrictedSPlaceFactors
          (K := K) (L := L) S) σ) :=
    relativeUnrestrictedSPlaceFactorsHerbrandHMinusOneFinite
      S σ hgen
  rw [herbrandQuotient_eq_card_ratio,
    relativeUnrestrictedSPlaceFactorsHerbrandH0_card_eq_product
      S σ hgen,
    relativeUnrestrictedSPlaceFactorsHerbrandHMinusOne_card_eq_one
      S σ hgen]
  simp only [Nat.cast_prod, Nat.cast_one, div_one]
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.FiniteAbelianCompositum
section
noncomputable section

namespace AlgebraicNumberTheory

open scoped IsMulCommutative

universe u v

def finiteGaloisFieldRange
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    IntermediateField K (SeparableClosure K) :=
  AlgHom.fieldRange
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

def finiteGaloisFieldRangeEquiv
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    L ≃ₐ[K] finiteGaloisFieldRange K L :=
  AlgEquiv.ofInjectiveField
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

instance finiteGaloisFieldRange_finiteDimensional
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    FiniteDimensional K (finiteGaloisFieldRange K L) :=
  (finiteGaloisFieldRangeEquiv K L).toLinearEquiv.finiteDimensional

instance finiteGaloisFieldRange_isGalois
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    IsGalois K (finiteGaloisFieldRange K L) :=
  IsGalois.of_algEquiv (finiteGaloisFieldRangeEquiv K L)

section AbelianCompositum

variable (K : Type u) [Field K]
variable {Omega : Type v} [Field Omega] [Algebra K Omega]

theorem isAbelianGalois_sup
    (A B : IntermediateField K Omega)
    [FiniteDimensional K A] [FiniteDimensional K B]
    [IsAbelianGalois K A] [IsAbelianGalois K B] :
    IsAbelianGalois K (A ⊔ B : IntermediateField K Omega) := by
  let M : IntermediateField K Omega := A ⊔ B
  let j : M →ₐ[K] Omega := M.val
  let A' : IntermediateField K M := A.comap j
  let B' : IntermediateField K M := B.comap j

  have hjrange : j.fieldRange = M :=
    IntermediateField.fieldRange_val M
  have hAmap : A'.map j = A := by
    apply IntermediateField.map_comap_eq_self
    rw [hjrange]
    exact le_sup_left
  have hBmap : B'.map j = B := by
    apply IntermediateField.map_comap_eq_self
    rw [hjrange]
    exact le_sup_right
  have hsup : A' ⊔ B' = ⊤ := by
    apply IntermediateField.map_injective j
    rw [IntermediateField.map_sup, hAmap, hBmap,
      ← AlgHom.fieldRange_eq_map, hjrange]

  let eA : A' →ₐ[K] A :=
    ((j.comp A'.val).codRestrict A.toSubalgebra fun x ↦ x.2)
  let eB : B' →ₐ[K] B :=
    ((j.comp B'.val).codRestrict B.toSubalgebra fun x ↦ x.2)
  let : IsAbelianGalois K A' := IsAbelianGalois.of_algHom eA
  let : IsAbelianGalois K B' := IsAbelianGalois.of_algHom eB
  let : IsGalois K M := inferInstance

  let rA : (M ≃ₐ[K] M) →* (A' ≃ₐ[K] A') :=
    AlgEquiv.restrictNormalHom A'
  let rB : (M ≃ₐ[K] M) →* (B' ≃ₐ[K] B') :=
    AlgEquiv.restrictNormalHom B'
  let r : (M ≃ₐ[K] M) →* (A' ≃ₐ[K] A') × (B' ≃ₐ[K] B') :=
    rA.prod rB
  have hr : Function.Injective r := by
    rw [injective_iff_map_eq_one]
    intro sigma hsigma
    have hAone : rA sigma = 1 := congrArg Prod.fst hsigma
    have hBone : rB sigma = 1 := congrArg Prod.snd hsigma
    have hmemA : sigma ∈ A'.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker]
      exact hAone
    have hmemB : sigma ∈ B'.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker]
      exact hBone
    have hmem : sigma ∈ (A' ⊔ B').fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨hmemA, hmemB⟩
    simpa [hsup] using hmem

  exact
    { is_comm.comm := fun sigma tau ↦ by
        apply hr
        rw [map_mul, map_mul]
        apply Prod.ext
        · change rA sigma * rA tau = rA tau * rA sigma
          exact mul_comm (rA sigma) (rA tau)
        · change rB sigma * rB tau = rB tau * rB sigma
          exact mul_comm (rB sigma) (rB tau) }

end AbelianCompositum

section ConcreteAbelianCompositum

variable (K L E : Type)
variable [Field K]
variable [Field L] [Field E] [Algebra K L] [Algebra K E]
variable [FiniteDimensional K L] [FiniteDimensional K E]
variable [IsAbelianGalois K L] [IsAbelianGalois K E]

def finiteAbelianCompositumField :
    IntermediateField K (SeparableClosure K) :=
  finiteGaloisFieldRange K L ⊔ finiteGaloisFieldRange K E

instance finiteAbelianCompositumField_finiteDimensional :
    FiniteDimensional K (finiteAbelianCompositumField K L E) :=
  IntermediateField.finiteDimensional_sup
    (finiteGaloisFieldRange K L) (finiteGaloisFieldRange K E)

instance finiteAbelianCompositumField_isAbelianGalois :
    IsAbelianGalois K (finiteAbelianCompositumField K L E) := by
  let : IsAbelianGalois K (finiteGaloisFieldRange K L) :=
    IsAbelianGalois.of_algHom
      (finiteGaloisFieldRangeEquiv K L).symm.toAlgHom
  let : IsAbelianGalois K (finiteGaloisFieldRange K E) :=
    IsAbelianGalois.of_algHom
      (finiteGaloisFieldRangeEquiv K E).symm.toAlgHom
  exact isAbelianGalois_sup K
    (finiteGaloisFieldRange K L) (finiteGaloisFieldRange K E)

def finiteAbelianCompositumEmbeddingLeft :
    L →ₐ[K] finiteAbelianCompositumField K L E :=
  (IntermediateField.inclusion le_sup_left).comp
    (finiteGaloisFieldRangeEquiv K L).toAlgHom

def finiteAbelianCompositumEmbeddingRight :
    E →ₐ[K] finiteAbelianCompositumField K L E :=
  (IntermediateField.inclusion le_sup_right).comp
    (finiteGaloisFieldRangeEquiv K E).toAlgHom

theorem finiteAbelianCompositum_embeddingRanges_sup_eq_top :
    (finiteAbelianCompositumEmbeddingLeft K L E).fieldRange ⊔
        (finiteAbelianCompositumEmbeddingRight K L E).fieldRange = ⊤ := by
  let A₀ : IntermediateField K (SeparableClosure K) :=
    finiteGaloisFieldRange K L
  let B₀ : IntermediateField K (SeparableClosure K) :=
    finiteGaloisFieldRange K E
  let M : IntermediateField K (SeparableClosure K) :=
    finiteAbelianCompositumField K L E
  let j : M →ₐ[K] SeparableClosure K := M.val
  have hjrange : j.fieldRange = M :=
    IntermediateField.fieldRange_val M
  have hjleft :
      j.comp (finiteAbelianCompositumEmbeddingLeft K L E) =
        A₀.val.comp (finiteGaloisFieldRangeEquiv K L).toAlgHom := by
    ext x
    rfl
  have hjright :
      j.comp (finiteAbelianCompositumEmbeddingRight K L E) =
        B₀.val.comp (finiteGaloisFieldRangeEquiv K E).toAlgHom := by
    ext x
    rfl
  have heqLeft :
      (finiteGaloisFieldRangeEquiv K L).toAlgHom.fieldRange =
        (⊤ : IntermediateField K A₀) :=
    AlgHom.fieldRange_eq_top.mpr
      (finiteGaloisFieldRangeEquiv K L).surjective
  have heqRight :
      (finiteGaloisFieldRangeEquiv K E).toAlgHom.fieldRange =
        (⊤ : IntermediateField K B₀) :=
    AlgHom.fieldRange_eq_top.mpr
      (finiteGaloisFieldRangeEquiv K E).surjective
  have hleft :
      (finiteAbelianCompositumEmbeddingLeft K L E).fieldRange.map j = A₀ := by
    calc
      (finiteAbelianCompositumEmbeddingLeft K L E).fieldRange.map j =
          (j.comp (finiteAbelianCompositumEmbeddingLeft K L E)).fieldRange :=
        AlgHom.map_fieldRange _ _
      _ = (A₀.val.comp
          (finiteGaloisFieldRangeEquiv K L).toAlgHom).fieldRange :=
        congrArg AlgHom.fieldRange hjleft
      _ = (finiteGaloisFieldRangeEquiv K L).toAlgHom.fieldRange.map A₀.val :=
        (AlgHom.map_fieldRange _ _).symm
      _ = (⊤ : IntermediateField K A₀).map A₀.val := by
        rw [heqLeft]
      _ = A₀.val.fieldRange :=
        (AlgHom.fieldRange_eq_map A₀.val).symm
      _ = A₀ := IntermediateField.fieldRange_val A₀
  have hright :
      (finiteAbelianCompositumEmbeddingRight K L E).fieldRange.map j = B₀ := by
    calc
      (finiteAbelianCompositumEmbeddingRight K L E).fieldRange.map j =
          (j.comp (finiteAbelianCompositumEmbeddingRight K L E)).fieldRange :=
        AlgHom.map_fieldRange _ _
      _ = (B₀.val.comp
          (finiteGaloisFieldRangeEquiv K E).toAlgHom).fieldRange :=
        congrArg AlgHom.fieldRange hjright
      _ = (finiteGaloisFieldRangeEquiv K E).toAlgHom.fieldRange.map B₀.val :=
        (AlgHom.map_fieldRange _ _).symm
      _ = (⊤ : IntermediateField K B₀).map B₀.val := by
        rw [heqRight]
      _ = B₀.val.fieldRange :=
        (AlgHom.fieldRange_eq_map B₀.val).symm
      _ = B₀ := IntermediateField.fieldRange_val B₀
  apply IntermediateField.map_injective j
  calc
    ((finiteAbelianCompositumEmbeddingLeft K L E).fieldRange ⊔
        (finiteAbelianCompositumEmbeddingRight K L E).fieldRange).map j =
        A₀ ⊔ B₀ := by
      rw [IntermediateField.map_sup, hleft, hright]
    _ = M := rfl
    _ = j.fieldRange := hjrange.symm
    _ = (⊤ : IntermediateField K M).map j :=
      AlgHom.fieldRange_eq_map j

theorem finiteAbelianCompositum_finrank_left_le :
    Module.finrank K L ≤
      Module.finrank K (finiteAbelianCompositumField K L E) :=
  (finiteAbelianCompositumEmbeddingLeft K L E).toLinearMap
    |>.finrank_le_finrank_of_injective
      (finiteAbelianCompositumEmbeddingLeft K L E).injective

theorem finiteAbelianCompositum_finrank_right_le :
    Module.finrank K E ≤
      Module.finrank K (finiteAbelianCompositumField K L E) :=
  (finiteAbelianCompositumEmbeddingRight K L E).toLinearMap
    |>.finrank_le_finrank_of_injective
      (finiteAbelianCompositumEmbeddingRight K L E).injective

end ConcreteAbelianCompositum

end AlgebraicNumberTheory
end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.UniqueExtensionIntegralClosure
section
noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open RamificationTheory.DiscreteValuationField.DVF
open ValuationTheory.DiscreteValuationField.Valuation
open scoped Polynomial

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [FiniteDimensional K L] [base.valuation.HasExtension target.valuation]
variable [IsGalois K L]

def integralOrbitPolynomial
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (a : target.valuationSubring) : Polynomial target.valuationSubring := by
  classical
  exact ∏ σ : Gal(L/K),
    (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a))

omit [IsGalois K L] in

theorem integralOrbitPolynomial_monic
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (a : target.valuationSubring) :
    (integralOrbitPolynomial
      (base := base) (target := target) huniq a).Monic := by
  classical
  apply Polynomial.monic_prod_of_monic
  intro σ _hσ
  exact Polynomial.monic_X_sub_C _

omit [IsGalois K L] in

theorem integralOrbitPolynomial_map_valuationSubringAut
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (a : target.valuationSubring) (ρ : Gal(L/K)) :
    (integralOrbitPolynomial
        (base := base) (target := target) huniq a).map
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq ρ).toRingHom =
      integralOrbitPolynomial
        (base := base) (target := target) huniq a := by
  classical
  change
    (∏ σ : Gal(L/K), (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a))).map
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq ρ).toRingHom =
    ∏ σ : Gal(L/K), (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a))
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Fintype.prod_equiv (Equiv.mulLeft ρ)
    (fun σ : Gal(L/K) =>
      Polynomial.X - Polynomial.C
        ((valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq ρ).toRingHom
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a)))
    (fun σ : Gal(L/K) =>
      Polynomial.X - Polynomial.C
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq σ a)) ?_
  intro σ
  apply congrArg (fun z : target.valuationSubring =>
    Polynomial.X - Polynomial.C z)
  exact
    (congrFun
      (RingEquiv.coe_toRingHom
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq ρ))
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a)).trans
      (valuationSubringAutOfUniqueExtension_mul_apply
        (base := base) (target := target) huniq ρ σ a).symm

theorem integralOrbitPolynomial_coeff_mem_range
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (a : target.valuationSubring) (n : ℕ) :
    (integralOrbitPolynomial
        (base := base) (target := target) huniq a).coeff n ∈
      Set.range (algebraMap base.valuationSubring target.valuationSubring) := by
  let c : target.valuationSubring :=
    (integralOrbitPolynomial
      (base := base) (target := target) huniq a).coeff n
  have hfixed : ∀ σ : Gal(L/K), σ (c : L) = (c : L) := by
    intro σ
    have hmap := congrArg
      (fun p : Polynomial target.valuationSubring => p.coeff n)
      (integralOrbitPolynomial_map_valuationSubringAut
        (base := base) (target := target) huniq a σ)
    simpa [c] using congrArg Subtype.val hmap
  obtain ⟨b, hb⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed
      (F := K) (E := L) (c : L)).2 hfixed
  have hbmem : base.valuation b ≤ 1 := by
    apply (Valuation.HasExtension.val_map_le_one_iff
      (vR := base.valuation) (vA := target.valuation) b).1
    rw [hb]
    exact c.property
  let b0 : base.valuationSubring := ⟨b, hbmem⟩
  refine ⟨b0, ?_⟩
  apply Subtype.ext
  exact hb

theorem target_valuationSubring_element_isIntegral_of_uniqueExtension
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (a : target.valuationSubring) :
    IsIntegral base.valuationSubring a := by
  let p := integralOrbitPolynomial
    (base := base) (target := target) huniq a
  have hpmonic : p.Monic :=
    integralOrbitPolynomial_monic
      (base := base) (target := target) huniq a
  have hplifts :
      p ∈ Polynomial.lifts
        (algebraMap base.valuationSubring target.valuationSubring) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact integralOrbitPolynomial_coeff_mem_range
      (base := base) (target := target) huniq a n
  rcases Polynomial.lifts_and_natDegree_eq_and_monic hplifts hpmonic with
    ⟨q, hqmap, _hqdeg, hqmonic⟩
  refine ⟨q, hqmonic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hqmap]
  change
    (integralOrbitPolynomial
      (base := base) (target := target) huniq a).eval a = 0
  classical
  change
    (∏ σ : Gal(L/K), (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a))).eval a = 0
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : Gal(L/K)))
  simp

theorem target_valuationSubring_isIntegral_of_uniqueExtension
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    Algebra.IsIntegral base.valuationSubring target.valuationSubring := by
  exact ⟨fun a =>
    target_valuationSubring_element_isIntegral_of_uniqueExtension
      (base := base) (target := target) huniq a⟩

theorem target_valuationSubring_isIntegralClosure_of_uniqueExtension
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  let : Algebra.IsIntegral base.valuationSubring target.valuationSubring :=
    target_valuationSubring_isIntegral_of_uniqueExtension
      (base := base) (target := target) huniq
  exact valuationSubring_isIntegralClosure_of_isIntegral
    (L := L) base.valuation target.valuation

theorem target_valuationSubring_moduleFinite_of_uniqueExtension
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsNoetherianRing base.valuationSubring :=
    base.valuationSubring_isNoetherianRing
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_uniqueExtension
      (base := base) (target := target) huniq
  exact moduleFinite_valuationSubring_of_isIntegralClosure
    (L := L) base.valuation target.valuation

end Higher
end RamificationTheory.HilbertRamification
end
end


-- ValuedFieldTheory.Ramification.Herbrand.Tower
section
noncomputable section

universe u

namespace RamificationTheory.DiscreteValuationField
namespace HerbrandGroupTheory

variable {G : Type u} [Group G]

structure NonarchimedeanDepth (G : Type u) [Group G] where

  depth : G → WithTop ℕ

  depth_eq_top_iff : ∀ σ, depth σ = ⊤ ↔ σ = 1

  depth_mul_ge_min : ∀ σ τ, min (depth σ) (depth τ) ≤ depth (σ * τ)

  depth_mul_eq_min_of_ne :
    ∀ {σ τ}, depth σ ≠ depth τ → depth (σ * τ) = min (depth σ) (depth τ)

  depth_conj : ∀ γ σ, depth (γ * σ * γ⁻¹) = depth σ

namespace NonarchimedeanDepth

variable (D : NonarchimedeanDepth G)

@[simp] theorem depth_one : D.depth 1 = ⊤ :=
  (D.depth_eq_top_iff 1).2 rfl

theorem depth_ne_top_iff {σ : G} : D.depth σ ≠ ⊤ ↔ σ ≠ 1 := by
  rw [not_iff_not]
  exact D.depth_eq_top_iff σ

variable (H : Subgroup G) [H.Normal]

abbrev QuotientFiber (q : G ⧸ H) : Type u :=
  {σ : G // QuotientGroup.mk' H σ = q}

noncomputable local instance subgroupFintype [Finite G] : Fintype H :=
  Fintype.ofFinite H

noncomputable local instance groupFintype [Finite G] : Fintype G :=
  Fintype.ofFinite G

noncomputable local instance quotientFiberFintype [Finite G] (q : G ⧸ H) :
    Fintype (QuotientFiber H q) :=
  Fintype.ofFinite (QuotientFiber H q)

noncomputable local instance quotientFintype [Finite G] : Fintype (G ⧸ H) :=
  Fintype.ofFinite (G ⧸ H)

instance quotientFiber_nonempty (q : G ⧸ H) : Nonempty (QuotientFiber H q) := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective H q
  exact ⟨⟨σ, rfl⟩⟩

theorem ne_one_of_mem_quotientFiber {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) : (σ : G) ≠ 1 := by
  intro hσ
  apply hq
  rw [← σ.property, hσ]
  simp

theorem depth_ne_top_of_mem_quotientFiber {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) : D.depth (σ : G) ≠ ⊤ :=
  D.depth_ne_top_iff.2 (ne_one_of_mem_quotientFiber H hq σ)

def quotientFiberDepth {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) : ℕ :=
  (D.depth (σ : G)).untop (D.depth_ne_top_of_mem_quotientFiber H hq σ)

theorem coe_quotientFiberDepth {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) :
    (D.quotientFiberDepth H hq σ : WithTop ℕ) = D.depth (σ : G) :=
  WithTop.coe_untop _ _

theorem exists_maximal_depth_representative [Finite G]
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, QuotientGroup.mk' H σ = q ∧
      ∀ γ : G, QuotientGroup.mk' H γ = q → D.depth γ ≤ D.depth σ := by
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image
    (Finset.univ : Finset (QuotientFiber H q))
    (D.quotientFiberDepth H hq) Finset.univ_nonempty
  refine ⟨σ, σ.property, ?_⟩
  intro γ hγ
  let γ' : QuotientFiber H q := ⟨γ, hγ⟩
  have hnat : D.quotientFiberDepth H hq γ' ≤
      D.quotientFiberDepth H hq σ := hσ γ' (Finset.mem_univ γ')
  rw [← D.coe_quotientFiberDepth H hq γ',
    ← D.coe_quotientFiberDepth H hq σ]
  exact WithTop.coe_le_coe.2 hnat

def rightCosetEquivQuotientFiber (σ : G) : H ≃ QuotientFiber H (QuotientGroup.mk' H σ) where
  toFun τ := ⟨σ * τ, by
    rw [map_mul]
    simp [(QuotientGroup.eq_one_iff (N := H) (x := (τ : G))).2 τ.property]⟩
  invFun γ := ⟨σ⁻¹ * γ, by
    apply (QuotientGroup.eq_one_iff (N := H) (x := σ⁻¹ * (γ : G))).1
    change QuotientGroup.mk' H (σ⁻¹ * (γ : G)) = 1
    rw [map_mul, map_inv, γ.property]
    simp⟩
  left_inv τ := by
    apply Subtype.ext
    simp
  right_inv γ := by
    apply Subtype.ext
    simp

theorem card_quotientFiber [Finite G] (σ : G) :
    Fintype.card (QuotientFiber H (QuotientGroup.mk' H σ)) = Fintype.card H := by
  classical
  exact (Fintype.card_congr (rightCosetEquivQuotientFiber H σ)).symm

theorem sum_quotientFiber_eq_sum_subgroup [Finite G]
    {M : Type*} [AddCommMonoid M] (f : G → M) (σ : G) :
    (∑ γ : QuotientFiber H (QuotientGroup.mk' H σ), f (γ : G)) =
      ∑ τ : H, f (σ * τ) := by
  classical
  simpa using Fintype.sum_equiv
    (rightCosetEquivQuotientFiber H σ).symm
    (fun γ : QuotientFiber H (QuotientGroup.mk' H σ) => f (γ : G))
    (fun τ : H => f (σ * τ)) (fun γ => by
      change f (γ : G) = f (σ * (σ⁻¹ * (γ : G)))
      simp)

theorem sum_quotientFiber [Finite G]
    {M : Type*} [AddCommMonoid M] (f : G → M) :
    (∑ q : G ⧸ H, ∑ σ : QuotientFiber H q, f (σ : G)) = ∑ σ : G, f σ := by
  classical
  calc
    (∑ q : G ⧸ H, ∑ σ : QuotientFiber H q, f (σ : G)) =
        ∑ z : (q : G ⧸ H) × QuotientFiber H q, f (z.2 : G) :=
      (Fintype.sum_sigma
        (fun z : (q : G ⧸ H) × QuotientFiber H q => f (z.2 : G))).symm
    _ = ∑ σ : G, f σ := Fintype.sum_equiv
      (Equiv.sigmaFiberEquiv (QuotientGroup.mk' H))
      (fun z : (q : G ⧸ H) × QuotientFiber H q => f (z.2 : G))
      f (fun _ => rfl)

theorem depth_mul_eq_min_of_maximal_representative
    {σ : G}
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = QuotientGroup.mk' H σ →
      D.depth γ ≤ D.depth σ)
    (τ : H) :
    D.depth (σ * τ) = min (D.depth (τ : G)) (D.depth σ) := by
  have hfiber : QuotientGroup.mk' H (σ * (τ : G)) = QuotientGroup.mk' H σ := by
    rw [map_mul]
    simp [(QuotientGroup.eq_one_iff (N := H) (x := (τ : G))).2 τ.property]
  rcases lt_trichotomy (D.depth (τ : G)) (D.depth σ) with hlt | heq | hgt
  · simpa [min_comm] using D.depth_mul_eq_min_of_ne hlt.ne'
  · rw [heq, min_self]
    apply le_antisymm (hmax _ hfiber)
    simpa [heq] using D.depth_mul_ge_min σ (τ : G)
  · simpa [min_comm] using D.depth_mul_eq_min_of_ne hgt.ne

theorem sum_depth_quotientFiber_eq_sum_min_of_maximal_representative
    [Finite G] {M : Type*} [AddCommMonoid M]
    (f : WithTop ℕ → M) {σ : G}
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = QuotientGroup.mk' H σ →
      D.depth γ ≤ D.depth σ) :
    (∑ γ : QuotientFiber H (QuotientGroup.mk' H σ), f (D.depth (γ : G))) =
      ∑ τ : H, f (min (D.depth (τ : G)) (D.depth σ)) := by
  rw [sum_quotientFiber_eq_sum_subgroup H (fun γ => f (D.depth γ)) σ]
  apply Finset.sum_congr rfl
  intro τ _
  rw [D.depth_mul_eq_min_of_maximal_representative H hmax τ]

theorem exists_representative_depth_mul_eq_min [Finite G]
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, QuotientGroup.mk' H σ = q ∧
      ∀ τ : H, D.depth (σ * τ) = min (D.depth (τ : G)) (D.depth σ) := by
  obtain ⟨σ, hσq, hmax⟩ := D.exists_maximal_depth_representative H hq
  refine ⟨σ, hσq, ?_⟩
  intro τ
  apply D.depth_mul_eq_min_of_maximal_representative H
  intro γ hγ
  exact hmax γ (hγ.trans hσq)

theorem exists_representative_sum_depth_eq_sum_min [Finite G]
    {M : Type*} [AddCommMonoid M] (f : WithTop ℕ → M)
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, QuotientGroup.mk' H σ = q ∧
      (∑ γ : QuotientFiber H q, f (D.depth (γ : G))) =
        ∑ τ : H, f (min (D.depth (τ : G)) (D.depth σ)) := by
  obtain ⟨σ, hσq, hmax⟩ := D.exists_maximal_depth_representative H hq
  refine ⟨σ, hσq, ?_⟩
  rw [← hσq]
  apply D.sum_depth_quotientFiber_eq_sum_min_of_maximal_representative H f
  intro γ hγ
  exact hmax γ (hγ.trans hσq)

end NonarchimedeanDepth
end HerbrandGroupTheory
end RamificationTheory.DiscreteValuationField
end
end

