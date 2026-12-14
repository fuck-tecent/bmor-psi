import Conjectures.Erdos.MerelFrobeniusDegree.B04

-- Polarization.SymmetricBase
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MerelFD.Intersection MerelFD.Seesaw

universe u

variable {K Ω : Type u} [Field K] [Field Ω] {A : Over (Spec (.of K))}
    {G : PointLaw A} {L : GermLine A.left}

theorem SymmetricPair.baseChange {D : A.left.IdealSheafData}
    (h : SymmetricPair G L D) (k : Spec (.of Ω) ⟶ Spec (.of K)) :
    SymmetricPair (baseChangeLaw G k) (linePull (pullback.fst A.hom k) L)
      (D.comap (pullback.fst A.hom k)) := by
  have : IsAffineHom (pullback.fst A.hom k) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback A.hom k).flip (show IsAffineHom k from inferInstance)
  refine ⟨represents_comap _ h.1, affine_compl_comap h.2.1 _, ?_, ?_⟩
  · rw [← linePull_comp, inversion_over, linePull_comp, h.2.2.1]
  · rw [← Scheme.IdealSheafData.comap_comp, inversion_over,
      Scheme.IdealSheafData.comap_comp, h.2.2.2]

theorem SymmetricPair.square {D : A.left.IdealSheafData} (h : SymmetricPair G L D) :
    SymmetricPair G (L * L) (D * D) := by
  refine ⟨represents_mul h.1 h.1, ?_, ?_, ?_⟩
  · have e : (D * D).support.compl = D.support.compl := by
      apply TopologicalSpace.Opens.ext
      ext x
      change ¬(x ∈ D.support ∨ x ∈ D.support) ↔ x ∉ D.support
      rw [or_self]
    rw [e]
    exact h.2.1
  · rw [map_mul, h.2.2.1]
  · apply stalkIdeal_ext
    intro x
    rw [stalkIdeal_comap_mul, stalkIdeal_mul, h.2.2.2]

variable [IrreducibleSpace A.left] {D : Movable A.left}

theorem SymmetricPair.affine_unit_section (h : SymmetricPair G L D.val) :
    ∃ t : Coeff A.left, IsSection L t ∧ ∃ U : A.left.Opens, IsAffineOpen U ∧
      (∀ w : A.left, w ∈ U ↔ IsUnit (t w)) ∧ ∃ z : A.left, z ∈ U := by
  obtain ⟨t, ht, he⟩ := h.1
  refine ⟨t, ht, D.val.support.compl, h.2.1, fun w ↦ ?_, ?_⟩
  · change w ∉ D.val.support ↔ IsUnit (t w)
    rw [← stalkIdeal_eq_top_iff_notMem_support, he, Ideal.span_singleton_eq_top]
  · exact Set.nonempty_compl.mpr (movable_support D)

noncomputable def movableBaseChange (D : Movable A.left) (k : Spec (.of Ω) ⟶ Spec (.of K))
    [IrreducibleSpace ((Over.pullback k).obj A).left] :
    Movable ((Over.pullback k).obj A).left := by
  have : Surjective k := ⟨Function.surjective_to_subsingleton (α := Spec (.of Ω)) k⟩
  exact ⟨D.val.comap (pullback.fst A.hom k), (movable_principal D).comap _,
    support_comap_ne_univ (pullback.fst A.hom k) (movable_support D)⟩

theorem movableBaseChange_val (D : Movable A.left) (k : Spec (.of Ω) ⟶ Spec (.of K))
    [IrreducibleSpace ((Over.pullback k).obj A).left] :
    (movableBaseChange (A := A) D k).val = D.val.comap (pullback.fst A.hom k) :=
  rfl

theorem SymmetricPair.baseChange_square (h : SymmetricPair G L D.val)
    (k : Spec (.of Ω) ⟶ Spec (.of K)) [IrreducibleSpace ((Over.pullback k).obj A).left] :
    PrincipalStalks (D.val * D.val) ∧ ∃ E : Movable ((Over.pullback k).obj A).left,
      E.val = (D.val * D.val).comap (pullback.fst A.hom k) ∧
      SymmetricPair (baseChangeLaw G k)
        (linePull (pullback.fst A.hom k) L * linePull (pullback.fst A.hom k) L) E.val := by
  refine ⟨(movable_principal D).mul (movable_principal D),
    movableBaseChange (A := A) (D * D) k, rfl, ?_⟩
  rw [← map_mul]
  exact h.square.baseChange k

end MerelFD.Polarization

end

-- Polarization.TranslationSections
section

/-!
# Squares of symmetric lines have no base points

Choose a translation that avoids both a given point and its inverse.
By symmetry the opposite translation then avoids the original point too.
The square identity transfers the product section to the square of the line.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
    [LocallyOfFiniteType A.hom] [IrreducibleSpace A.left] (G : PointLaw A)

theorem symmetric_basepoint_free (D : Movable A.left) (L : GermLine A.left)
    (h : SymmetricPair G L D.val)
    (hsq : ∀ a : SectionPoint A, let _ := G.group (Over.mk (𝟙 (Spec (.of K))))
      Trivial ((linePull (translation G a).hom L * linePull (translation G (-a)).hom L) /
        (L * L))) :
    ∀ x : A.left, ∃ b : Coeff A.left, IsSection (L * L) b ∧ IsUnit (b x) := by
  let _ := G.group (Over.mk (𝟙 (Spec (.of K))))
  intro x
  obtain ⟨a, ha⟩ := exists_translation_avoiding G D.val (movable_support D)
    {x, (inversion G).hom x} ((Set.finite_singleton _).insert _)
  have hx : x ∉ (D.val.comap (translation G a).hom).support :=
    Set.disjoint_left.mp ha (Set.mem_insert _ _)
  have hi : (inversion G).hom x ∉ (D.val.comap (translation G a).hom).support :=
    Set.disjoint_left.mp ha (Set.mem_insert_of_mem _ rfl)
  have he : (D.val.comap (translation G a).hom).comap (inversion G).hom =
      D.val.comap (translation G (-a)).hom := by
    rw [← Scheme.IdealSheafData.comap_comp, inversion_translation G,
      Scheme.IdealSheafData.comap_comp, h.2.2.2]
  have hn : x ∉ (D.val.comap (translation G (-a)).hom).support := by
    rw [← he, Scheme.IdealSheafData.support_comap]
    exact hi
  obtain ⟨b, hb, hst⟩ := represents_change (hsq a)
    (represents_mul (represents_comap (translation G a).hom h.1)
      (represents_comap (translation G (-a)).hom h.1))
  exact ⟨b, hb, isUnit_of_notMem_support (hst x) (not_or.mpr ⟨hx, hn⟩)⟩

end MerelFD.Polarization

end
