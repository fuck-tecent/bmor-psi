import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Eq
import Conjectures.Erdos.MerelProjectorTorsion.Flat
import Conjectures.Erdos.MerelProjectorTorsion.Clopen
import Conjectures.Erdos.MerelProjectorTorsion.Normalization
import Conjectures.Erdos.MerelProjectorTorsion.Components
import Conjectures.Erdos.MerelProjectorTorsion.Smooth
import Conjectures.Erdos.MerelProjectorTorsion.Support

namespace MerelProjNorm.Diagram
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k]
variable {X Y Z : Over (Spec (CommRingCat.of k))} {n : ℕ} (P : Diagram X Y Z n)

set_option maxHeartbeats 1400000 in
lemma kernel_reduced [Smooth X.hom] [IsProper Z.hom] [GeometricallyConnected Z.hom]
    [Mono P.u] [Etale P.mZ.left] :
    AlgebraicGeometry.IsReduced P.K.left := by
  have _ : IsSchemeTheoreticallyDominant Z.hom :=
    IsSchemeTheoreticallyDominant.of_isDominant Z.hom
  have _ : AlgebraicGeometry.IsReduced (pullback P.K.hom Z.hom) :=
    MPTLocalGeometry.reduced_scheme
      (P.iso.inv ≫ pullback.fst P.r.left P.mZ.left ≫ X.hom)
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst P.K.hom Z.hom)

set_option maxHeartbeats 1600000 in
lemma cover_rule [IsProper P.r.left] [IsProper P.K.hom]
    [Smooth X.hom] [IsProper Z.hom] [Smooth Z.hom] [GeometricallyConnected Z.hom] [Mono P.u]
    [Etale P.mZ.left] [Surjective P.mZ.left] [QuasiCompact P.mZ.left] :
    Etale P.l.left ∧ Flat P.q.left ∧ P.NormRule := by
  have _ : AlgebraicGeometry.IsReduced P.K.left := P.kernel_reduced
  have _ : Etale P.K.hom.fromNormalization := (finite_components P.K.hom).2
  obtain ⟨he,hf,h⟩ := norm_cover P.K.hom Z.hom P.r.left P.mZ.left P.iso P.iso_snd
  refine ⟨he,hf,?_⟩
  intro T x y hb
  have hb' : x.left ≫ pullback.snd P.r.left P.mZ.left =
      y.left ≫ pullback.snd P.r.left P.mZ.left :=
    congrArg (fun z : T ⟶ Z => z.left) hb
  have h1 (w : T ⟶ P.A) :
      w.left ≫ pullback.fst P.r.left P.mZ.left ≫ P.r.left.toNormalization =
       ((w ≫ P.a) ≫ P.q).left := (Category.assoc _ _ _).symm
  have h2 (w : T ⟶ P.A) :
      w.left ≫ P.iso.hom ≫ pullback.fst P.K.hom Z.hom ≫ P.K.hom.toNormalization =
        (w ≫ P.extract).left ≫ P.K.hom.toNormalization := by
    rw [← P.forward_c]
    change w.left ≫ P.forward.left ≫ P.c.left ≫ _ =
      (w.left ≫ P.forward.left ≫ P.c.left) ≫ _
    rw [Category.assoc,Category.assoc]
  have hp := h x.left y.left hb'
  constructor
  · intro hu
    have hh := congrArg (fun z : T ⟶ P.W => z.left) hu
    have hxy := hp.mp ((h1 x).trans (hh.trans (h1 y).symm))
    exact (h2 x).symm.trans (hxy.trans (h2 y))
  · intro hu
    have hxy := hp.mpr ((h2 x).trans (hu.trans (h2 y).symm))
    exact Over.OverMorphism.ext ((h1 x).symm.trans (hxy.trans (h1 y)))

omit [CharZero k] in
lemma open_inc [IsProper P.K.hom] [IsSeparated Y.hom] [IsClosedImmersion P.u.left]
    [Etale P.mX.left] [Etale P.mY.left] :
    IsOpenImmersion P.inc.left ∧ IsClosedImmersion P.inc.left := by
  have _ : IsClosedImmersion P.i.left := P.ci
  have _ : Mono P.i := Over.mono_of_mono_left P.i
  have _ : IsProper (P.u ≫ P.s).left := over_proper _
  exact open_component P.u.left P.i.left P.inc.left (P.u ≫ P.s).left P.mX.left P.mY.left
    (congrArg (fun z : Y ⟶ X => z.left) P.inc_u)
    (congrArg (fun z : P.K ⟶ X => z.left) P.u_s_i)
    (congrArg (fun z : Y ⟶ Y => z.left) P.inc_s)

lemma split_inc [IsProper P.K.hom] [IsProper Y.hom] [Smooth Y.hom]
    [GeometricallyConnected Y.hom] [IsClosedImmersion P.inc.left] :
    IsIso (P.inc.left ≫ P.K.hom).fromNormalization := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let _ := P.H T
  let y : T ⟶ Y := 0
  have _ : ConnectedSpace Y.left := GeometricallyConnected.connectedSpace_of_subsingleton Y.hom
  have _ : AlgebraicGeometry.IsReduced Y.left := MPTLocalGeometry.reduced_scheme Y.hom
  exact split_norm _ y.left (by rw [Over.w]; exact Over.w y)

end MerelProjNorm.Diagram
