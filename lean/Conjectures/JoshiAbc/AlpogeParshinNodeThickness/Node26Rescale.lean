import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25NoNode
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases

open GoldbachNode

namespace ParshinThickness

variable {A T : Type*} [CommRing A] [CommRing T]

noncomputable def nodeMap (b : A) (r : A →+* T) (x y : T) (h : x * y = r b) :
    NodeRing b →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom r (fun i : Fin 2 => if i = 0 then x else y)) (by
    change nodeIdeal b ≤ RingHom.ker _
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change MvPolynomial.eval₂Hom _ _ _ = 0
    simp [h])

@[simp] theorem nodeMap_scalar (b : A) (r : A →+* T) (x y : T) (h) (a : A) :
    nodeMap b r x y h (scalar b a) = r a := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C a) = _
  simp

@[simp] theorem nodeMap_x (b : A) (r : A →+* T) (x y : T) (h) :
    nodeMap b r x y h (coord b 0) = x := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
  simp

@[simp] theorem nodeMap_y (b : A) (r : A →+* T) (x y : T) (h) :
    nodeMap b r x y h (coord b 1) = y := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
  simp

private theorem node_ext {b : A} {f g : NodeRing b →+* T}
    (hr : ∀ a, f (scalar b a) = g (scalar b a))
    (hx : f (coord b 0) = g (coord b 0)) (hy : f (coord b 1) = g (coord b 1)) : f = g := by
  have he : f.comp (Ideal.Quotient.mk _) = g.comp (Ideal.Quotient.mk _) := by
    apply MvPolynomial.ringHom_ext
    · exact hr
    · intro i
      fin_cases i
      · exact hx
      · exact hy
  apply RingHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun he p

noncomputable def scaleNode (c b : A) : NodeRing (c * b) →+* NodeRing b :=
  nodeMap _ (scalar b) (scalar b c * coord b 0) (coord b 1)
    (by rw [mul_assoc, coord_mul, map_mul])

@[simp] theorem scaleNode_scalar (c b a : A) : scaleNode c b (scalar (c*b) a) = scalar b a :=
  nodeMap_scalar .. 
@[simp] theorem scaleNode_x (c b : A) : scaleNode c b (coord (c*b) 0) = scalar b c * coord b 0 :=
  nodeMap_x ..
@[simp] theorem scaleNode_y (c b : A) : scaleNode c b (coord (c*b) 1) = coord b 1 :=
  nodeMap_y ..

abbrev LocalNode (b c : A) := Localization.Away (scalar b c)
noncomputable abbrev nodeLoc (b c : A) := algebraMap (NodeRing b) (LocalNode b c)

noncomputable def scaleNodeAway (c b : A) : LocalNode (c*b) c →+* LocalNode b c :=
  IsLocalization.Away.lift (scalar (c*b) c) (g := (nodeLoc b c).comp (scaleNode c b))
    (by simpa only [RingHom.comp_apply, scaleNode_scalar] using
          (show IsUnit (nodeLoc b c (scaleNode c b (scalar (c*b) c))) by
            rw [scaleNode_scalar]; exact IsLocalization.Away.algebraMap_isUnit _))

@[simp] theorem scaleNodeAway_apply (c b : A) (a : NodeRing (c*b)) :
    scaleNodeAway c b (nodeLoc _ c a) = nodeLoc b c (scaleNode c b a) :=
  IsLocalization.Away.lift_eq .. 

private noncomputable def inverseRaw (c b : A) : NodeRing b →+* LocalNode (c*b) c :=
  let j := nodeLoc (c*b) c
  let d : LocalNode (c*b) c := IsLocalization.Away.invSelf (scalar (c*b) c)
  nodeMap b (j.comp (scalar (c*b))) (d * j (coord (c*b) 0)) (j (coord (c*b) 1)) (by
    rw [mul_assoc, ← map_mul, coord_mul, map_mul, map_mul, ← mul_assoc, mul_comm d]
    simp [d, j])

private theorem invScalar (c b a : A) : inverseRaw c b (scalar b a) =
    nodeLoc (c*b) c (scalar (c*b) a) := by
  dsimp only [inverseRaw]
  rw [nodeMap_scalar]; rfl
private theorem invX (c b : A) : inverseRaw c b (coord b 0) =
    IsLocalization.Away.invSelf (scalar (c*b) c) * nodeLoc (c*b) c (coord (c*b) 0) := by
  dsimp only [inverseRaw]
  rw [nodeMap_x]

private noncomputable def inverseAway (c b : A) : LocalNode b c →+* LocalNode (c*b) c :=
  IsLocalization.Away.lift (scalar b c) (g := inverseRaw c b) (by
    rw [invScalar]
    exact IsLocalization.Away.algebraMap_isUnit _)

private theorem inverseAway_apply (c b : A) (a : NodeRing b) :
    inverseAway c b (nodeLoc _ c a) = inverseRaw c b a :=
  IsLocalization.Away.lift_eq ..

private theorem unscale_scale (c b : A) : (inverseAway c b).comp (scaleNodeAway c b) =
    RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (scalar (c*b) c))
  apply node_ext
  · intro a
    change inverseAway c b (scaleNodeAway c b (nodeLoc _ _ (scalar (c*b) a))) = _
    rw [scaleNodeAway_apply,scaleNode_scalar,inverseAway_apply,invScalar]
    rfl
  · change inverseAway c b (scaleNodeAway c b (nodeLoc _ _ (coord (c*b) 0))) =
      nodeLoc (c*b) c (coord (c*b) 0)
    rw [scaleNodeAway_apply, scaleNode_x, inverseAway_apply, map_mul, invScalar, invX,
      ← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  · change inverseAway c b (scaleNodeAway c b (nodeLoc _ _ _)) = _
    simp [inverseAway_apply,inverseRaw]

private theorem scale_unscale (c b : A) : (scaleNodeAway c b).comp (inverseAway c b) =
    RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (scalar b c))
  apply node_ext
  · intro a
    change scaleNodeAway c b (inverseAway c b (nodeLoc b c (scalar b a))) = _
    rw [inverseAway_apply,invScalar,scaleNodeAway_apply,scaleNode_scalar]
    rfl
  · change scaleNodeAway c b (inverseAway c b (nodeLoc b c (coord b 0))) = nodeLoc b c (coord b 0)
    let d : LocalNode (c*b) c := IsLocalization.Away.invSelf (scalar (c*b) c)
    have he : scaleNodeAway c b d * nodeLoc b c (scalar b c) = 1 := by
      have := congrArg (scaleNodeAway c b) (IsLocalization.Away.mul_invSelf
        (S := LocalNode (c*b) c) (scalar (c*b) c))
      rw [mul_comm]
      simpa only [map_mul, map_one, scaleNodeAway_apply, scaleNode_scalar] using this
    change scaleNodeAway c b (inverseAway c b (nodeLoc b c (coord b 0))) = _
    rw [inverseAway_apply, invX]
    change scaleNodeAway c b (d * nodeLoc (c*b) c (coord (c*b) 0)) = _
    rw [map_mul, scaleNodeAway_apply, scaleNode_x, map_mul, ← mul_assoc, he, one_mul]
  · change scaleNodeAway c b (inverseAway c b (nodeLoc _ _ _)) = _
    simp [inverseAway_apply,inverseRaw]

noncomputable def scaleNodeAwayEquiv (c b : A) : LocalNode (c*b) c ≃+* LocalNode b c :=
  RingEquiv.ofRingHom (scaleNodeAway c b) (inverseAway c b) (scale_unscale c b) (unscale_scale c b)

@[simp] theorem scaleNodeAwayEquiv_apply_algebraMap (c b : A) (a : NodeRing (c*b)) :
    scaleNodeAwayEquiv c b (nodeLoc _ c a) = nodeLoc b c (scaleNode c b a) :=
  scaleNodeAway_apply .. 

end ParshinThickness
