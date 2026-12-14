import Mathlib

namespace MerelProjNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma open_component {X Y K : Scheme.{0}} (u : K ⟶ X) (i : Y ⟶ X)
    [IsClosedImmersion u] [IsClosedImmersion i]
    (j : Y ⟶ K) (r : K ⟶ Y) [LocallyOfFiniteType r]
    (m : X ⟶ X) (n : Y ⟶ Y) [Etale m] [Etale n]
    (hju : j ≫ u = i) (hri : r ≫ i = u ≫ m) (hjr : j ≫ r = n) :
    IsOpenImmersion j ∧ IsClosedImmersion j := by
  have : IsClosedImmersion (j ≫ u) := hju.symm ▸ ‹IsClosedImmersion i›
  have : IsClosedImmersion j := IsClosedImmersion.of_comp_isClosedImmersion j u
  have : FormallyUnramified (r ≫ i) := by
    rw [hri]
    exact MorphismProperty.comp_mem (@FormallyUnramified) u m
      (inferInstanceAs (FormallyUnramified u)) (inferInstanceAs (FormallyUnramified m))
  have : FormallyUnramified r := FormallyUnramified.of_comp r i
  have : Etale (j ≫ r) := hjr.symm ▸ ‹Etale n›
  have : Etale j := Etale.of_comp j r
  exact ⟨IsOpenImmersion.of_flat_of_mono j, ‹IsClosedImmersion j›⟩

lemma separates {S K Y : Scheme.{0}} [TopologicalSpace.NoetherianSpace K]
    (f : K ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (i : Y ⟶ K) [IsOpenImmersion i] [IsClosedImmersion i]
    (x : K) (y : Y) (h : f.toNormalization x = f.toNormalization (i y)) :
    x ∈ Set.range i := by
  let V : K.Opens := ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have _ : TopologicalSpace.NoetherianSpace (V : Scheme.{0}) :=
    V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hc : IsCompl i.opensRange V.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj]
    have h' : IsCompl (Set.range i) (Set.range i)ᶜ := isCompl_compl
    exact ⟨h'.disjoint.eq_bot,h'.codisjoint.eq_top⟩
  let e := (nonempty_isColimit_binaryCofanMk_of_isCompl i V.ι hc).some
  let j := (f.normalizationCoprodIso e).inv
  by_contra hn
  let v : V := ⟨x,hn⟩
  have hv : ((V.ι ≫ f.toNormalization ≫ j) v) = ((i ≫ f.toNormalization ≫ j) y) :=
    congrArg (fun w => j w) h
  unfold j at hv
  rw [Scheme.Hom.inr_toNormalization_normalizationCoprodIso_inv,
      Scheme.Hom.inl_toNormalization_normalizationCoprodIso_inv] at hv
  exact inl_ne_inr _ _ ((i ≫ f).toNormalization y) ((V.ι ≫ f).toNormalization v) hv.symm

lemma fiber_iff {S K Y T : Scheme.{0}} [TopologicalSpace.NoetherianSpace K]
    (f : K ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (i : Y ⟶ K) [IsOpenImmersion i] [IsClosedImmersion i]
    [IsIso (i ≫ f).fromNormalization]
    (x : T ⟶ K) (y : T ⟶ Y) (h : x ≫ f = y ≫ i ≫ f) :
    x ≫ f.toNormalization = y ≫ i ≫ f.toNormalization ↔
      ∃ z : T ⟶ Y, z ≫ i = x := by
  constructor
  · intro he
    have hr : Set.range x ⊆ Set.range i := by
      rintro _ ⟨t,rfl⟩
      exact separates f i _ (y t) (congrArg (fun w : T ⟶ f.normalization => w t) he)
    exact ⟨IsOpenImmersion.lift i x hr, IsOpenImmersion.lift_fac _ _ _⟩
  · rintro ⟨z,rfl⟩
    have he : z ≫ (i ≫ f).toNormalization = y ≫ (i ≫ f).toNormalization := by
      apply (cancel_mono (i ≫ f).fromNormalization).mp
      rw [Category.assoc,Category.assoc,Scheme.Hom.toNormalization_fromNormalization]
      rw [Category.assoc] at h
      exact h
    have hr : i ≫ f = (i ≫ f.toNormalization) ≫ f.fromNormalization := by
      rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
    rw [Category.assoc, ← (i ≫ f).toNormalization_normalizationDesc _ _ hr,
      ← Category.assoc, he, Category.assoc]

end MerelProjNorm
