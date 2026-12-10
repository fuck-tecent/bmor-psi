import Mathlib.AlgebraicGeometry.Morphisms.Etale

open CategoryTheory AlgebraicGeometry

namespace ParshinNodeDescent

universe u

/-- Take an affine neighbourhood of the point on the common étale chart.
The prime upstairs contracts to the prescribed point of the affine target. -/
theorem parshin_affine_node_chart
    {R N : Type u} [CommRing R] [CommRing N] (g : R →+* N)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (u : Y ⟶ X)
    (v : Y ⟶ Spec (.of N)) (z : Y) [Smooth f] [Etale u] [Etale v]
    (hcomm : u ≫ f = v ≫ Spec.map (CommRingCat.ofHom g)) :
    ∃ (B : CommRingCat.{u}) (h : N →+* B) (w : PrimeSpectrum B),
      h.Etale ∧ (h.comp g).Smooth ∧ PrimeSpectrum.comap h w = v z := by
  obtain ⟨i, w, rfl⟩ := Y.affineCover.exists_eq z
  let j : Spec (Y.affineOpenCover.X i) ⟶ Y := Y.affineCover.f i
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (Y.affineCover.f i))
  have hjv : Etale (j ≫ v) := Etale.etale_comp j v
  have hjuf : Smooth (j ≫ u ≫ f) := by infer_instance
  obtain ⟨h, he⟩ := Spec.map_surjective (j ≫ v)
  refine ⟨Y.affineOpenCover.X i, h.hom, w, ?_, ?_, ?_⟩
  · apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    rw [he]
    exact hjv
  · change (CommRingCat.ofHom g ≫ h).hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    simpa only [Spec.map_comp, he, Category.assoc, ← hcomm] using hjuf
  · change (Spec.map h) w = v (j w)
    rw [he]
    rfl

/-- Match the six fields of a node in the frozen statement. The affine
obstruction only sees the contracted prime and the two coordinate images. -/
theorem parshin_no_etale_node_of_obstruction
    {R N : Type u} [CommRing R] [CommRing N] (g : R →+* N) (x : Fin 2 → N)
    (obstruction : ∀ (B : CommRingCat.{u}) (h : N →+* B) (w : PrimeSpectrum B),
      h.Etale → (h.comp g).Smooth → (∀ j, h (x j) ∈ w.asIdeal) → False)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f] (y : X) :
    ¬ ∃ (Y : Scheme.{u}) (u : Y ⟶ X) (v : Y ⟶ Spec (.of N)) (z : Y),
      Etale u ∧ Etale v ∧ u ≫ f = v ≫ Spec.map (CommRingCat.ofHom g) ∧
      u z = y ∧ ∀ j, x j ∈ (v z).asIdeal := by
  rintro ⟨Y, u, v, z, hu, hv, hcomm, _, hz⟩
  obtain ⟨B, h, w, he, hs, hw⟩ := parshin_affine_node_chart g f u v z hcomm
  apply obstruction B h w he hs
  intro j
  change x j ∈ (PrimeSpectrum.comap h w).asIdeal
  simpa only [hw] using hz j

end ParshinNodeDescent
