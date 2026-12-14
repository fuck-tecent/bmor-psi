import Mathlib

namespace MerelProjNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma flat_descent {X Z U : Scheme.{0}} (f : X ⟶ Z) (g : U ⟶ Z)
    [Surjective g] [Flat g] [QuasiCompact g] [Flat (pullback.snd f g)] : Flat f := by
  have hd : MorphismProperty.DescendsAlong
      (C := Scheme.{0}) @Flat (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
    apply HasRingHomProperty.descendsAlong_flat (Q := RingHom.Flat)
    apply RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso
    introv h H
    rw [RingHom.faithfullyFlat_algebraMap_iff] at h
    rw [RingHom.flat_algebraMap_iff] at H ⊢
    exact (Module.Flat.iff_flat_tensorProduct _ _ _).mp H
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Flat) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (g := g) ⟨⟨‹Surjective g›,‹Flat g›⟩,‹QuasiCompact g›⟩ ‹Flat (pullback.snd f g)›

lemma flat_of_comp_etale {X W Z : Scheme.{0}} (q : X ⟶ W) (p : W ⟶ Z)
    [Etale p] [Flat (q ≫ p)] : Flat q := by
  have hd : MorphismProperty.HasOfPostcompProperty (C := Scheme.{0}) @Flat @Etale := by
    refine (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal
      (C := Scheme.{0}) (P := @Flat) (Q := @Etale)).mpr ?_
    intro U V f hf
    exact inferInstanceAs (Flat (pullback.diagonal f))
  exact MorphismProperty.of_postcomp (W := @Flat) (W' := @Etale) q p ‹_› ‹_›

lemma norm_congr {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (e : X ≅ Y) (he : e.hom ≫ g = f) :
    ∃ a : f.normalization ≅ g.normalization,
      f.toNormalization ≫ a.hom = e.hom ≫ g.toNormalization ∧
        a.hom ≫ g.fromNormalization = f.fromNormalization := by
  have he' : e.inv ≫ f = g := by rw [← he,e.inv_hom_id_assoc]
  let u := f.normalizationDesc (e.hom ≫ g.toNormalization)
    g.fromNormalization (by rw [Category.assoc,Scheme.Hom.toNormalization_fromNormalization,he])
  let v := g.normalizationDesc (e.inv ≫ f.toNormalization)
    f.fromNormalization (by rw [Category.assoc,Scheme.Hom.toNormalization_fromNormalization,he'])
  have hu : f.toNormalization ≫ u = e.hom ≫ g.toNormalization :=
    f.toNormalization_normalizationDesc _ _ _
  have hu' : u ≫ g.fromNormalization = f.fromNormalization := f.normalizationDesc_comp _ _ _
  have hv : g.toNormalization ≫ v = e.inv ≫ f.toNormalization :=
    g.toNormalization_normalizationDesc _ _ _
  have hv' : v ≫ f.fromNormalization = g.fromNormalization := g.normalizationDesc_comp _ _ _
  have huv : u ≫ v = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext _ _ _ f.fromNormalization ?_ ?_ (Category.id_comp _)
    · rw [← Category.assoc,hu,Category.assoc,hv,e.hom_inv_id_assoc,Category.comp_id]
    · rw [Category.assoc,hv',hu']
  have hvu : v ≫ u = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext _ _ _ g.fromNormalization ?_ ?_ (Category.id_comp _)
    · rw [← Category.assoc,hv,Category.assoc,hu,e.inv_hom_id_assoc,Category.comp_id]
    · rw [Category.assoc,hu',hv']
  exact ⟨⟨u,v,huv,hvu⟩,hu,hu'⟩

lemma norm_proj_iff {X S U T : Scheme.{0}} (f : X ⟶ S) (g : U ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [Smooth g]
    (a b : T ⟶ pullback f g) (he : a ≫ pullback.snd f g = b ≫ pullback.snd f g) :
    a ≫ pullback.fst f g ≫ f.toNormalization = b ≫ pullback.fst f g ≫ f.toNormalization ↔
      a ≫ (pullback.snd f g).toNormalization = b ≫ (pullback.snd f g).toNormalization := by
  constructor
  · intro h
    apply (cancel_mono (f.normalizationPullback g)).mp
    apply pullback.hom_ext
    · simp only [Category.assoc,Scheme.Hom.toNormalization_normalizationPullback_fst,h]
    · simp only [Category.assoc,Scheme.Hom.normalizationPullback_snd,
        Scheme.Hom.toNormalization_fromNormalization,he]
  · intro h
    rw [← Scheme.Hom.toNormalization_normalizationPullback_fst f g,← Category.assoc,h,
        Category.assoc]

set_option maxHeartbeats 1000000 in
lemma norm_cover {K S X Z : Scheme.{0}} (p : K ⟶ S) [IsProper p] [Flat p]
    (s : Z ⟶ S) [Smooth s] (f : X ⟶ Z) [IsProper f]
    (n : Z ⟶ Z) [Etale n] [Surjective n] [QuasiCompact n]
    (e : pullback f n ≅ pullback p s)
    (he : e.hom ≫ pullback.snd p s = pullback.snd f n) [Etale p.fromNormalization] :
    Etale f.fromNormalization ∧ Flat f.toNormalization ∧
      ∀ {T : Scheme.{0}} (a b : T ⟶ pullback f n),
        a ≫ pullback.snd f n = b ≫ pullback.snd f n →
        (a ≫ pullback.fst f n ≫ f.toNormalization = b ≫ pullback.fst f n ≫ f.toNormalization ↔
          a ≫ e.hom ≫ pullback.fst p s ≫ p.toNormalization =
          b ≫ e.hom ≫ pullback.fst p s ≫ p.toNormalization) := by
  obtain ⟨u,hu,hw⟩ := norm_congr (pullback.snd f n) (pullback.snd p s) e he
  have : Flat (pullback.snd f n) := by rw [← he]; infer_instance
  have hflat : Flat f := flat_descent f n
  have : Etale (pullback.snd p s).fromNormalization := by
    rw [← Scheme.Hom.normalizationPullback_snd p s]
    infer_instance
  have : Etale (pullback.snd f n).fromNormalization := by rw [← hw]; infer_instance
  have : Etale (pullback.snd f.fromNormalization n) := by
    have : Etale (f.normalizationPullback n ≫ pullback.snd f.fromNormalization n) := by
      rw [Scheme.Hom.normalizationPullback_snd]; infer_instance
    rw [← IsIso.inv_hom_id_assoc (f.normalizationPullback n) (pullback.snd f.fromNormalization n)]
    infer_instance
  have hfin : Etale f.fromNormalization :=
    MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (g := n) ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ ‹_›
  have : Flat (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact hflat
  refine ⟨hfin,flat_of_comp_etale _ f.fromNormalization,?_⟩
  intro T a b hab
  have hs : (a ≫ e.hom) ≫ pullback.snd p s = (b ≫ e.hom) ≫ pullback.snd p s := by
    rw [Category.assoc,Category.assoc,he,hab]
  rw [norm_proj_iff f n a b hab,← Category.assoc a e.hom,← Category.assoc b e.hom,
    norm_proj_iff p s _ _ hs,← cancel_mono u.hom]
  simp only [Category.assoc,hu]

end MerelProjNorm
