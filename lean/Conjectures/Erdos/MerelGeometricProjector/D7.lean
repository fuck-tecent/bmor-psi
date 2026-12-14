import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.Group

namespace MGPAuxMerelDifferential.BC

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm

noncomputable section
variable {S D : Scheme.{0}} (X : Over S) (i : D ⟶ S)

abbrev res (T : Over D) : Over S := Over.mk (T.hom ≫ i)

abbrev liftMap {T Z : Over D} (a : T ⟶ Z) : res i T ⟶ res i Z :=
  Over.homMk a.left (by
    change a.left ≫ Z.hom ≫ i = T.hom ≫ i
    rw [← Category.assoc, Over.w])

abbrev apex (T : Over D) : res i T ⟶ Over.mk i :=
  Over.homMk T.hom rfl

abbrev base : Over D := Over.mk (pullback.snd X.hom i)

instance baseIsProper [IsProper X.hom] : IsProper (base X i).hom :=
  MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback X.hom i)
    ‹IsProper X.hom›

instance baseSmooth [Smooth X.hom] : Smooth (base X i).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback X.hom i)
    ‹Smooth X.hom›

instance baseGeometricallyConnected [GeometricallyConnected X.hom] : GeometricallyConnected (base X i).hom :=
  MorphismProperty.of_isPullback (P := @GeometricallyConnected) (IsPullback.of_hasPullback X.hom i)
    ‹GeometricallyConnected X.hom›

instance baseLocallyOfFiniteType [LocallyOfFiniteType X.hom] : LocallyOfFiniteType (base X i).hom :=
  MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback X.hom i)
    ‹LocallyOfFiniteType X.hom›

def compEquiv (T : Over D) :
    (T ⟶ base X i) ≃ (res i T ⟶ X) where
  toFun x := Over.homMk (x.left ≫ pullback.fst X.hom i) (by
    change (x.left ≫ pullback.fst X.hom i) ≫ X.hom = T.hom ≫ i
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun l => l ≫ i) (Over.w x))
  invFun u := Over.homMk (pullback.lift u.left T.hom (Over.w u)) (pullback.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w x).symm
  right_inv u := Over.OverMorphism.ext (pullback.lift_fst _ _ _)

abbrev law (G : GroupLaw X) : GroupLaw (base X i) :=
  fun T => (compEquiv X i T).addCommGroup

variable {X} {T Z : Over D} {U Y : Over S}

def addEquiv (G : GroupLaw X) (T : Over D) :
    let _ := law X i G T
    let _ := G (res i T)
    (T ⟶ base X i) ≃+ (res i T ⟶ X) := by
  let _ := G (res i T)
  exact (compEquiv X i T).addEquiv

lemma natE (u : T ⟶ Z) (z : Z ⟶ base X i) :
    compEquiv X i T (u ≫ z) = liftMap i u ≫ compEquiv X i Z z :=
  Over.OverMorphism.ext (Category.assoc u.left z.left (pullback.fst X.hom i))

lemma pulls (G : GroupLaw X) (hG : Pulls G) : Pulls (law X i G) := by
  let _ : ∀ T, AddCommGroup (T ⟶ base X i) := law X i G
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  intro P Q u x y
  apply (addEquiv i G P).injective
  change addEquiv i G P (u ≫ (x+y)) = addEquiv i G P (u ≫ x + u ≫ y)
  have e (z : Q ⟶ base X i) :
      addEquiv i G P (u ≫ z) = liftMap i u ≫ addEquiv i G Q z := natE i u z
  rw [map_add,e,e,e,map_add,pre_add G hG]

def act (f : U ⟶ X) : base U i ⟶ base X i :=
  (compEquiv X i _).symm (compEquiv U i _ (𝟙 _) ≫ f)

lemma act_app (f : U ⟶ X) (x : T ⟶ base U i) :
    compEquiv X i T (x ≫ act i f) = compEquiv U i T x ≫ f := by
  rw [natE,act,Equiv.apply_symm_apply,← Category.assoc,← natE,Category.comp_id]

lemma square (f : U ⟶ X) :
    IsPullback (pullback.fst U.hom i) (act i f).left f.left (pullback.fst X.hom i) := by
  have h : pullback.fst U.hom i ≫ f.left = (act i f).left ≫ pullback.fst X.hom i :=
    by
      have h := act_app i f (𝟙 _)
      rw [Category.id_comp] at h
      have e := congrArg (fun l => l.left) h.symm
      change (𝟙 _ ≫ pullback.fst U.hom i) ≫ f.left = _ at e
      rw [Category.id_comp] at e
      exact e
  refine IsPullback.of_bot ?_ h (IsPullback.of_hasPullback X.hom i)
  change IsPullback (pullback.fst U.hom i) ((act i f).left ≫ (base X i).hom)
    (f.left ≫ X.hom) i
  rw [Over.w,Over.w]
  exact IsPullback.of_hasPullback _ _

lemma act_open (f : U ⟶ X) [IsOpenImmersion f.left] :
    IsOpenImmersion (act i f).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (square i f) inferInstance

lemma act_closed (f : U ⟶ X) [IsClosedImmersion f.left] :
    IsClosedImmersion (act i f).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square i f) inferInstance

end
end MGPAuxMerelDifferential.BC
