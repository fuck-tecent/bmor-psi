import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
import Conjectures.Erdos.MerelFrobeniusDegree.R01
import Conjectures.Erdos.MerelFrobeniusDegree.D05

-- Rigidity.ReducedTensor
section

/-!
# Products of reduced algebras over a finite field

The cardinality power is a linear endomorphism over the given field.
On tensor products it is the tensor of the two endomorphisms, so
injectivity on both factors implies injectivity on the tensor product.
-/

namespace MerelFD.Rigidity

open scoped TensorProduct

variable (K R S : Type*) [Field K] [Fintype K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S]

private theorem frobenius_injective [IsReduced R] :
    Function.Injective (FiniteField.frobeniusAlgHom K R).toLinearMap := by
  intro x y he
  apply sub_eq_zero.mp
  apply (isReduced_iff_pow_one_lt (Fintype.card K) Fintype.one_lt_card).mp
    (inferInstance : IsReduced R)
  change (FiniteField.frobeniusAlgHom K R).toLinearMap (x - y) = 0
  rw [map_sub, he, sub_self]

/-- Tensoring two reduced commutative algebras over a finite field preserves
reducedness. Neither factor needs to be finitely generated. -/
theorem isReduced_tensor_finiteField [IsReduced R] [IsReduced S] :
    IsReduced (R ⊗[K] S) := by
  have he : (FiniteField.frobeniusAlgHom K (R ⊗[K] S)).toLinearMap =
      TensorProduct.map (FiniteField.frobeniusAlgHom K R).toLinearMap
        (FiniteField.frobeniusAlgHom K S).toLinearMap := by
    ext r s
    exact Algebra.TensorProduct.tmul_pow r s (Fintype.card K)
  have hi : Function.Injective (FiniteField.frobeniusAlgHom K (R ⊗[K] S)).toLinearMap := by
    rw [he]
    exact TensorProduct.map_injective_of_flat_flat _ _
      (frobenius_injective K R) (frobenius_injective K S)
  rw [isReduced_iff_pow_one_lt (Fintype.card K) Fintype.one_lt_card]
  intro x hx
  apply hi
  rw [map_zero]
  exact hx

end MerelFD.Rigidity

end

-- Rigidity.ReducedProduct
section

/-!
# Reduced fibre products over a finite field

On pairs of affine charts the coordinate ring of the fibre product is the
tensor product of two reduced algebras. These charts cover the product.
-/

namespace MerelFD.Rigidity

open AlgebraicGeometry hiding IsReduced
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Fintype K]

private theorem isReduced_pullback_affine {R S : CommRingCat.{u}}
    [AlgebraicGeometry.IsReduced (Spec R)] [AlgebraicGeometry.IsReduced (Spec S)]
    (f : Spec R ⟶ Spec (.of K)) (g : Spec S ⟶ Spec (.of K)) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  obtain ⟨b, rfl⟩ := Spec.map_surjective g
  let _ : Algebra K R := a.hom.toAlgebra
  let _ : Algebra K S := b.hom.toAlgebra
  have : IsReduced R := (affine_isReduced_iff R).mp inferInstance
  have : IsReduced S := (affine_isReduced_iff S).mp inferInstance
  have : IsReduced (R ⊗[K] S) := isReduced_tensor_finiteField K R S
  exact isReduced_of_isOpenImmersion (pullbackSpecIso K R S).hom

/-- Any pair of reduced schemes over a finite field has reduced fibre product.
This applies in particular to extension of scalars by an arbitrary field. -/
theorem isReduced_pullback_finiteField {X Y : Scheme.{u}} [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced Y]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) :
    AlgebraicGeometry.IsReduced (pullback f g) := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeftRight
    X.affineCover Y.affineCover f g)]
  intro ij
  have : IsOpenImmersion (X.affineOpenCover.f ij.1) := X.affineOpenCover.map_prop ij.1
  have : IsOpenImmersion (Y.affineOpenCover.f ij.2) := Y.affineOpenCover.map_prop ij.2
  have : AlgebraicGeometry.IsReduced (Spec (X.affineOpenCover.X ij.1)) :=
    isReduced_of_isOpenImmersion (X.affineOpenCover.f ij.1)
  have : AlgebraicGeometry.IsReduced (Spec (Y.affineOpenCover.X ij.2)) :=
    isReduced_of_isOpenImmersion (Y.affineOpenCover.f ij.2)
  exact isReduced_pullback_affine (X.affineOpenCover.f ij.1 ≫ f)
    (Y.affineOpenCover.f ij.2 ≫ g)

end MerelFD.Rigidity

end

-- Rigidity.SmoothReduced
section

/-!
# Reducedness of smooth schemes from the affine case

The ring-theoretic hypothesis is explicit so that over a finite field one
can apply the existing Frobenius argument for smooth algebras.
-/

namespace MerelFD.Rigidity

open AlgebraicGeometry hiding IsReduced
open CategoryTheory CategoryTheory.Limits

universe u

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}

private theorem reduced_spec_of_smooth {R : CommRingCat.{u}} (p : Spec R ⟶ Spec (.of K))
    [Smooth p] (h : ∀ (A : Type u) [CommRing A] [Algebra K A] [Algebra.Smooth K A],
      IsReduced A) : AlgebraicGeometry.IsReduced (Spec R) := by
  let a := Spec.preimage p
  let _ : Algebra K R := a.hom.toAlgebra
  have : Algebra.Smooth K R := by
    change a.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := a)).mp
    rw [show Spec.map a = p from Spec.map_preimage p]
    infer_instance
  exact (affine_isReduced_iff R).mpr (h R)

/-- Check reducedness on the affine charts of the smooth scheme. -/
theorem reduced_of_smooth (p : X ⟶ Spec (.of K)) [Smooth p]
    (h : ∀ (A : Type u) [CommRing A] [Algebra K A] [Algebra.Smooth K A], IsReduced A) :
    AlgebraicGeometry.IsReduced X := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover X X.affineOpenCover.openCover).mpr
  intro i
  let j : Spec (X.affineOpenCover.X i) ⟶ X := X.affineOpenCover.f i
  have : IsOpenImmersion j := X.affineOpenCover.map_prop i
  exact reduced_spec_of_smooth (j ≫ p) h

/-- The product of two smooth schemes is smooth by base change and
composition, so the same affine hypothesis applies to the product. -/
theorem reduced_pullback_of_smooth (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth p] [Smooth q]
    (h : ∀ (A : Type u) [CommRing A] [Algebra K A] [Algebra.Smooth K A], IsReduced A) :
    AlgebraicGeometry.IsReduced (pullback p q) :=
  reduced_of_smooth (pullback.fst p q ≫ p) h

end MerelFD.Rigidity

end

-- Rigidity.ProductExtension
section

/-!
# Base change of a fibre product

Regroup the pullbacks to compare the product after extending both
factors with the extension of their product.
-/

namespace MerelFD.Rigidity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y S T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (k : T ⟶ S)

/-- The canonical comparison over the new base. -/
noncomputable def productExtensionIso :
    pullback (pullback.snd p k) (pullback.snd q k) ≅ pullback (pullback.snd p q ≫ q) k :=
  pullbackLeftPullbackSndIso p k (pullback.snd q k) ≪≫
    pullback.congrHom rfl pullback.condition.symm ≪≫ (pullbackAssoc p q q k).symm

@[simp]
theorem productExtensionIso_hom_fst_fst :
    (productExtensionIso p q k).hom ≫ pullback.fst _ _ ≫ pullback.fst p q =
      pullback.fst _ _ ≫ pullback.fst p k := by
  simp [productExtensionIso]

@[simp]
theorem productExtensionIso_hom_fst_snd :
    (productExtensionIso p q k).hom ≫ pullback.fst _ _ ≫ pullback.snd p q =
      pullback.snd _ _ ≫ pullback.fst q k := by
  simp [productExtensionIso]

@[simp]
theorem productExtensionIso_hom_snd :
    (productExtensionIso p q k).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd q k := by
  simp [productExtensionIso]

@[simp]
theorem productExtensionIso_inv_fst_fst :
    (productExtensionIso p q k).inv ≫ pullback.fst _ _ ≫ pullback.fst p k =
      pullback.fst _ _ ≫ pullback.fst p q := by
  rw [Iso.inv_comp_eq, productExtensionIso_hom_fst_fst]

@[simp]
theorem productExtensionIso_inv_snd_fst :
    (productExtensionIso p q k).inv ≫ pullback.snd _ _ ≫ pullback.fst q k =
      pullback.fst _ _ ≫ pullback.snd p q := by
  rw [Iso.inv_comp_eq, productExtensionIso_hom_fst_snd]

@[simp]
theorem productExtensionIso_inv_snd_snd :
    (productExtensionIso p q k).inv ≫ pullback.snd _ _ ≫ pullback.snd q k =
      pullback.snd _ _ := by
  rw [Iso.inv_comp_eq, productExtensionIso_hom_snd]

/-- Transfer reducedness from the extension of the product to the product
of the two extended schemes. -/
theorem reduced_product_extension [AlgebraicGeometry.IsReduced (pullback (pullback.snd p q ≫ q) k)] :
    AlgebraicGeometry.IsReduced (pullback (pullback.snd p k) (pullback.snd q k)) :=
  isReduced_of_isOpenImmersion (productExtensionIso p q k).hom

end MerelFD.Rigidity

end

-- Rigidity.GeometricRigidity
section

/-!
# Rigidity on geometric products of smooth finite-field schemes

The smooth algebra fact is exactly the fieldwise reducedness theorem of
the verified Frobenius module. The application first forms the smooth
product over the finite field, then extends its scalars.
-/

namespace MerelFD.Rigidity

open AlgebraicGeometry hiding IsReduced
open CategoryTheory CategoryTheory.Limits MerelFD.Intersection
universe u

variable {K Ω : Type u} [Field K] [Fintype K] [Field Ω] [IsAlgClosed Ω]
    {X Y : Over (Spec (.of K))} [Smooth X.hom] [Smooth Y.hom]
    [GeometricallyConnected X.hom] [GeometricallyConnected Y.hom]
    [IsProper X.hom] {Z : Scheme.{u}}

theorem rigidity_over_extension
    (k : Spec (.of Ω) ⟶ Spec (.of K))
    (hred : ∀ (R : Type u) [CommRing R] [Algebra K R] [Algebra.Smooth K R], IsReduced R)
    (a : SectionPoint ((Over.pullback k).obj X))
    (b : SectionPoint ((Over.pullback k).obj Y))
    (q : Z ⟶ Spec (.of Ω)) [IsSeparated q] [LocallyOfFiniteType q]
    (f : pullback (pullback.snd X.hom k) (pullback.snd Y.hom k) ⟶ Z)
    (hf : f ≫ q = pullback.snd (pullback.snd X.hom k) (pullback.snd Y.hom k) ≫
      pullback.snd Y.hom k)
    (h0 : ∀ x y : ((Over.pullback k).obj X).left,
      f (parameterGraph ((Over.pullback k).obj X) b x) =
      f (parameterGraph ((Over.pullback k).obj X) b y)) :
    f = pullback.snd (pullback.snd X.hom k) (pullback.snd Y.hom k) ≫
      fixedSection a ((Over.pullback k).obj Y) ≫ f := by
  let A := (Over.pullback k).obj X
  let B := (Over.pullback k).obj Y
  have := reduced_of_smooth X.hom hred
  have := reduced_pullback_of_smooth X.hom Y.hom hred
  have : AlgebraicGeometry.IsReduced (Spec (.of Ω)) := (affine_isReduced_iff _).mpr inferInstance
  have : AlgebraicGeometry.IsReduced A.left := isReduced_pullback_finiteField X.hom k
  have := isReduced_pullback_finiteField (pullback.snd X.hom Y.hom ≫ Y.hom) k
  have : AlgebraicGeometry.IsReduced (pullback A.hom B.hom) := reduced_product_extension X.hom Y.hom k
  have : IsProper A.hom := baseChange_proper k X
  have : ConnectedSpace A.left := baseChange_connected k X
  have : ConnectedSpace B.left := baseChange_connected k Y
  have : LocallyOfFiniteType B.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Y.hom k))
  exact rigidity (X := A) (Y := B) a b q f hf h0

end MerelFD.Rigidity

end
