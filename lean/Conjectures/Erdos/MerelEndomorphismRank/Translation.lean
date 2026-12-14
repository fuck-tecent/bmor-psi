import Mathlib

namespace MerelTower

open AlgebraicGeometry CategoryTheory

lemma smooth_trans {F : Type} [Field F] [IsAlgClosed F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [AlgebraicGeometry.IsReduced Y] [Nonempty Y]
    [LocallyOfFiniteType p]
    (h : ∀ x y : Y, x ∈ closedPoints Y → y ∈ closedPoints Y →
      ∃ u : Y ≅ Y, u.hom ≫ p = p ∧ u.hom x = y) : Smooth p := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    p.dense_smoothLocus_of_perfectField.nonempty p.smoothLocus.2.isLocallyClosed
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply TopologicalSpace.Opens.coe_eq_univ.mp
  by_contra hproper
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hproper)
    p.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨u, hu, hxy⟩ := h x y hxc hyc
  have hpre : x ∈ u.hom ⁻¹ᵁ p.smoothLocus := by
    rw [Scheme.Hom.mem_preimage, hxy]
    exact hy
  rw! [Scheme.Hom.preimage_smoothLocus_eq, hu] at hpre
  exact hx hpre

lemma no_interior {F : Type} [Field F] [IsAlgClosed F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [ConnectedSpace Y] [LocallyOfFiniteType p]
    (U : Set Y) (hU : IsClosed U)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ∈ closedPoints Y → y ∈ closedPoints Y →
      ∃ u : Y ≅ Y, u.hom ⁻¹' U = U ∧ u.hom x = y)
    (hne : U ≠ Set.univ) : interior U = ∅ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  by_contra hi
  have hi' : (interior U).Nonempty := Set.nonempty_iff_ne_empty.mpr hi
  have hf : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨hi'.mono interior_subset, hne⟩
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hi' isOpen_interior.isLocallyClosed
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hf isClosed_frontier.isLocallyClosed
  rw [frontier, hU.closure_eq] at hx
  obtain ⟨u, hu, hxy⟩ := h x hx.1 y (interior_subset hy) hxc hyc
  have hsub : u.hom ⁻¹' interior U ⊆ U := (Set.preimage_mono interior_subset).trans hu.le
  have hmem : x ∈ u.hom ⁻¹' interior U := by
    rw [Set.mem_preimage, hxy]
    exact hy
  exact hx.2 (interior_maximal hsub (isOpen_interior.preimage u.hom.continuous) hmem)

end MerelTower
