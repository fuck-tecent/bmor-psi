import Conjectures.Erdos.MerelFrobeniusDegree.B04

/-!
A symmetric divisor with affine complement containing the identity.
The construction adapts MerelFrobeniusDegree.B03 and B04. Choosing the
initial chart around the origin makes every pointed pullback movable.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

namespace MrGeo

variable {K : Type} [Field K] {A : Over (Spec (.of K))} (G : PointLaw A)

def Avoids (D : A.left.IdealSheafData) : Prop :=
  let _ := G.group A
  ∀ x : A.left, (0 : A ⟶ A).left x ∉ D.support

private theorem zero_const (x y : A.left) :
    let _ := G.group A
    (0 : A ⟶ A).left x = (0 : A ⟶ A).left y := by
  let _ := G.group A
  let _ := G.group (Over.mk (𝟙 (Spec (.of K))))
  let u : SectionPoint A := 0
  let i : (SectionPoint A) →+ (A ⟶ A) :=
    AddMonoidHom.mk' (fun z => toBase A ≫ z) (G.natural _ _ _)
  have he : toBase A ≫ u = 0 := i.map_zero
  dsimp only
  rw [← he, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact congrArg u.left (show A.hom x = A.hom y from Subsingleton.elim _ _)

theorem seed [IsProper A.hom] [GeometricallyConnected A.hom] [IsIntegral A.left] [Fintype K] :
    ∃ E : Movable A.left, ∃ M, SymmetricPair G M E.val ∧ Avoids G E.val := by
  let _ := G.group A
  let x₀ : A.left := (0 : A ⟶ A).left (Classical.arbitrary A.left)
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x₀ ∈ (⊤ : A.left.Opens) from trivial)
  have : Nonempty U := ⟨⟨x₀,hx⟩⟩
  obtain ⟨D,hD⟩ := group_boundary G hU
  have hd : IsAffineOpen D.val.support.compl := hD.symm ▸ hU
  have h₀ : Avoids G D.val := by
    intro z
    change (0 : A ⟶ A).left z ∈ D.val.support.compl
    rw [hD, zero_const G z (Classical.arbitrary A.left)]
    exact hx
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨L,a,ha,he⟩ := exists_cartier_line D
  have hL : Represents L D.val := ⟨a,ha,he⟩
  let i := (inversion G).hom
  let E : Movable A.left := ⟨D.val.comap i, (movable_principal D).comap i,
    support_comap_ne_univ i (movable_support D)⟩
  refine ⟨D * E, L * linePull i L, ⟨represents_mul hL (represents_comap i hL), ?_, ?_, ?_⟩, ?_⟩
  · have he : (D * E).val.support.compl = D.val.support.compl ⊓ E.val.support.compl := by
      apply TopologicalSpace.Opens.ext
      ext x
      exact not_or
    rw [he]
    exact affine_overlap A.hom _ _ hd (affine_compl_comap hd i)
  · change linePull i (L * linePull i L) = _
    rw [map_mul, ← linePull_comp, show i ≫ i = 𝟙 _ from inversion_sq G, linePull_id, mul_comm]
  · change (D.val * D.val.comap i).comap i = D.val * D.val.comap i
    apply stalkIdeal_ext
    intro x
    rw [stalkIdeal_comap_mul, stalkIdeal_mul, ← Scheme.IdealSheafData.comap_comp,
      show i ≫ i = 𝟙 _ from inversion_sq G, Scheme.IdealSheafData.comap_id, mul_comm]
  · intro x
    have hi : (0 : A ⟶ A).left ≫ i = (0 : A ⟶ A).left := by
      rw [show i = (inversion G).hom from rfl, inversion_apply, neg_zero]
    change ¬ ((0 : A ⟶ A).left x ∈ D.val.support ∨
      (0 : A ⟶ A).left x ∈ (D.val.comap i).support)
    rw [Scheme.IdealSheafData.support_comap]
    refine not_or.mpr ⟨h₀ x, ?_⟩
    change ((0 : A ⟶ A).left ≫ i) x ∉ D.val.support
    rw [hi]
    exact h₀ x

variable {Ω : Type} [Field Ω]

theorem avoids_baseChange {D : A.left.IdealSheafData} (h : Avoids G D)
    (k : Spec (.of Ω) ⟶ Spec (.of K)) :
    Avoids (baseChangeLaw G k) (D.comap (pullback.fst A.hom k)) := by
  let _ := G.group A
  let Y := (Over.pullback k).obj A
  let _ := (baseChangeLaw G k).group Y
  intro y
  rw [Scheme.IdealSheafData.support_comap]
  change ((0 : Y ⟶ Y).left ≫ pullback.fst A.hom k) y ∉ D.support
  rw [← baseChange_map_zero G k A, ← (baseChange_map_square k _).w]
  exact h _

theorem injective_baseChange (k : Spec (.of Ω) ⟶ Spec (.of K)) (A : Over (Spec (.of K))) :
    Function.Injective (fun f : A ⟶ A => (Over.pullback k).map f) := by
  have : Surjective k := ⟨Function.surjective_to_subsingleton (α := Spec (.of Ω)) k⟩
  have : Epi (pullback.fst A.hom k) := Flat.epi_of_flat_of_surjective _
  intro f g h
  change (Over.pullback k).map f = (Over.pullback k).map g at h
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.hom k), (baseChange_map_square k f).w,
    (baseChange_map_square k g).w, h]

end MrGeo
