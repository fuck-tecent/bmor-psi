import Conjectures.Goldbach.Ogp14SecondUnion14.Initial

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine ArtinTwo TauCeti.Isogeny
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [he : Fact ell.Prime]

lemma roots_action (elem : GQ) (root : Additive (rootsOfUnity ell qbar)) :
    Additive.ofMul (restrictRootsOfUnity elem.toAlgHom.toRingHom ell root.toMul) =
      (modCyc ell elem).val • root := by
  have pow : (root.toMul.val.val : qbar)^ell = 1 := by
    have eq : root.toMul.val ^ ell = 1 := root.toMul.property
    exact congrArg Units.val eq
  have eq := modCyc_spec elem pow
  conv_rhs => rw [← ZMod.natCast_zmod_val (modCyc ell elem).val,Nat.cast_smul_eq_nsmul]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact eq

lemma cast_act (elem : GQ) (pt : geometric.Point) :
    AddEquiv.cast (curve.map_baseChange elem.toAlgHom)
      (Point.mapAlong (W := geometric) elem.toAlgHom.toRingHom elem.toAlgHom.toRingHom.injective pt) =
        galoisAct elem pt := by
  cases pt with
  | zero =>
    exact (map_zero (AddEquiv.cast (curve.map_baseChange elem.toAlgHom))).trans (map_zero (galoisAct elem)).symm
  | some absc ord proof =>
    rw [Point.mapAlong_some elem.toAlgHom.toRingHom elem.toAlgHom.toRingHom.injective proof,
      galoisAct,Point.mapEquiv_apply,Point.map_some]
    exact Point.cast_some (curve.map_baseChange elem.toAlgHom) _

def actTorsion (ell : ℕ) [Fact ell.Prime] (elem : GQ) : Module.End (ZMod ell) (torsionSpace ell) :=
  ((galoisAct elem).torsionByCongr (ell : ℤ)).toAddMonoidHom.toZModLinearMap ell

lemma weil_action (elem : GQ) (unit : (ell : qbar) ≠ 0) (left right : torsionSpace ell) :
    weilPairing geometric ell unit (actTorsion ell elem left) (actTorsion ell elem right) =
      (modCyc ell elem).val • weilPairing geometric ell unit left right := by
  let emb := elem.toAlgHom.toRingHom
  let eq : geometric.map emb = geometric := curve.map_baseChange elem.toAlgHom
  have agree (pt : torsionSpace ell) :
      (AddEquiv.cast eq).torsionByCongr (ell : ℤ) (geometric.torsionMapAlong emb (ell : ℤ) pt) =
        actTorsion ell elem pt := by
    apply Subtype.ext
    rw [AddEquiv.torsionByCongr_apply_coe,WeierstrassCurve.coe_torsionMapAlong_apply]
    exact cast_act elem _
  rw [← agree left,← agree right,WeierstrassCurve.weilPairing_torsionByCongr_cast eq,
    WeierstrassCurve.weilPairing_torsionMapAlong geometric emb ell unit]
  exact roots_action elem _

theorem det_linear (ell : ℕ) [hp : Fact ell.Prime] (elem : GQ) :
    Matrix.GeneralLinearGroup.det (linearRep ell elem) = modCyc ell elem := by
  have unit : (ell : qbar) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let coord := (WeierstrassCurve.nonempty_basis_torsionBy geometric ell unit).some.equivFun
  let lin := actTorsion ell elem
  let action := coord.toLinearMap.comp (lin.comp coord.symm.toLinearMap)
  have mat : (linearRep ell elem).val = LinearMap.toMatrix' action := by
    apply Matrix.mulVec_injective
    funext vec
    rw [LinearMap.toMatrix'_mulVec]
    apply coord.symm.injective
    apply Subtype.ext
    change torsionPoint ell ((linearRep ell elem).val.mulVec vec) =
      (coord.symm (coord (lin (coord.symm vec)))).val
    rw [LinearEquiv.symm_apply_apply,linear_spec]
    rfl
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply,mat,LinearMap.det_toMatrix']
  exact (LinearMap.det_conj lin coord).trans (det_eq_of_weilPairing_eq_smul (W := geometric)
    unit (weil_action elem unit))

theorem inertia_full (ell : ℕ) [Fact ell.Prime] : InertialDet ell := by
  intro unit
  let emb : qbar →+* Qpbar ell := Classical.arbitrary _
  obtain ⟨elem,mem,eq⟩ := modCyc_inertia_prime_surjective emb unit
  exact ⟨emb,elem,mem,(det_linear ell _).trans eq⟩

def FullImage : Prop := ∀ ell : ℕ, ∀ [Fact ell.Prime], Function.Surjective (linearRep ell)

theorem serre_of_full (full : FullImage) : SerreImage := ⟨full,fun ell _ _ => inertia_full ell⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
