import Mathlib
import Conjectures.Erdos.MerelMulFinite
import Conjectures.Erdos.MerelMulEtale

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MerelGeomFactor

set_option maxHeartbeats 1300000 in
lemma detect {F : Type} [Field F] [IsAlgClosed F] {Z X : Scheme.{0}} [QuasiSeparatedSpace X]
    (g : Z ⟶ Spec (CommRingCat.of F)) [IsFinite g] [Etale g] (a b : Z ⟶ X)
    (h : ∀ v : Spec (CommRingCat.of F) ⟶ Z, v ≫ g = 𝟙 _ → v ≫ a = v ≫ b) : a = b := by
  classical
  have _ : IsAffine Z := isAffine_of_isAffineHom g
  let A : CommRingCat := Γ(Z, ⊤)
  let j : Z ≅ Spec A := Z.isoSpec
  let u : CommRingCat.of F ⟶ A := Spec.preimage (j.inv ≫ g)
  let _ : Algebra F A := u.hom.toAlgebra
  have hj : Spec.algebraMap F A = j.inv ≫ g := Spec.map_preimage _
  have hF : IsFinite (Spec.algebraMap F A) := by rw [hj]; infer_instance
  have hE : Etale (Spec.algebraMap F A) := by rw [hj]; infer_instance
  have _ : Module.Finite F A := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap F A))).mp hF)
  have _ : Algebra.Etale F A := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap F A))).mp hE)
  let e : A ≃ₐ[F] (PrimeSpectrum A → F) := Algebra.FormallyEtale.equivPiOfIsSepClosed F A
  let P := CommRingCat.of (PrimeSpectrum A → F)
  let ρ : A ⟶ P := CommRingCat.ofHom e.toAlgHom.toRingHom
  have _ : IsIso ρ := (ConcreteCategory.isIso_iff_bijective ρ).mpr e.bijective
  rw [← cancel_epi (Spec.map ρ ≫ j.inv)]
  apply pointsPi_injective (fun _ : PrimeSpectrum A => CommRingCat.of F) X
  funext i
  let ev : P ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (Pi.evalRingHom (fun _ : PrimeSpectrum A => F) i)
  change Spec.map ev ≫ (Spec.map ρ ≫ j.inv) ≫ a = Spec.map ev ≫ (Spec.map ρ ≫ j.inv) ≫ b
  rw [← Category.assoc, ← Category.assoc]
  apply h
  have hv : CommRingCat.ofHom (algebraMap F A) ≫ ρ ≫ ev = 𝟙 (CommRingCat.of F) := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change e (algebraMap F A x) i = x
    rw [e.commutes]
    rfl
  rw [Category.assoc, Category.assoc, ← hj]
  change Spec.map ev ≫ Spec.map ρ ≫ Spec.map (CommRingCat.ofHom (algebraMap F A)) = _
  rw [← Spec.map_comp_assoc, ← Spec.map_comp, hv, Spec.map_id]

lemma cover {S : Scheme.{0}} {T X : Over S} (t : X ⟶ X) [IsFinite t.left]
    [Etale t.left] [Surjective t.left] (x : T ⟶ X) :
    ∃ (D : Over S) (u : D ⟶ T) (y : D ⟶ X),
      EffectiveEpi u.left ∧ IsFinite u.left ∧ Etale u.left ∧ u ≫ x = y ≫ t ∧
      ∀ (U : Over S) (v : U ⟶ T) (z : U ⟶ X), v ≫ x = z ≫ t →
        ∃ w : U ⟶ D, w ≫ u = v ∧ w ≫ y = z := by
  let a := pullback.snd t.left x.left
  let b := pullback.fst t.left x.left
  let D := Over.mk (a ≫ T.hom)
  let u : D ⟶ T := Over.homMk a rfl
  let y : D ⟶ X := Over.homMk b (by
    change b ≫ X.hom = a ≫ T.hom
    have hc : b ≫ t.left = a ≫ x.left := pullback.condition
    rw [← Over.w t, ← Category.assoc, hc, Category.assoc, Over.w])
  refine ⟨D,u,y,?_,?_,?_,Over.OverMorphism.ext pullback.condition.symm,?_⟩
  · change EffectiveEpi (pullback.snd t.left x.left)
    infer_instance
  · change IsFinite (pullback.snd t.left x.left)
    infer_instance
  · change Etale (pullback.snd t.left x.left)
    infer_instance
  · intro U v z h
    have he : z.left ≫ t.left = v.left ≫ x.left :=
      congrArg (fun p : U ⟶ X => p.left) h.symm
    let r := pullback.lift z.left v.left he
    have hr : r ≫ a = v.left := pullback.lift_snd _ _ _
    refine ⟨Over.homMk r (by
      change r ≫ a ≫ T.hom = U.hom
      rw [← Category.assoc,hr,Over.w]),Over.OverMorphism.ext hr,?_⟩
    exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)

lemma descend {S : Scheme.{0}} {D T X : Over S} (u : D ⟶ T) [EffectiveEpi u.left]
    (y : D ⟶ X) (h : ∀ (U : Over S) (a b : U ⟶ D), a ≫ u = b ≫ u → a ≫ y = b ≫ y) :
    ∃ z : T ⟶ X, u ≫ z = y := by
  have eq : ∀ {V : Scheme.{0}} (a b : V ⟶ D.left), a ≫ u.left = b ≫ u.left →
      a ≫ y.left = b ≫ y.left := by
    intro V a b hab
    let U := Over.mk (a ≫ D.hom)
    let aa : U ⟶ D := Over.homMk a rfl
    let bb : U ⟶ D := Over.homMk b (by
      change b ≫ D.hom = a ≫ D.hom
      rw [← Over.w u, ← Category.assoc, ← Category.assoc, hab])
    exact congrArg (fun p : U ⟶ X => p.left) (h U aa bb (Over.OverMorphism.ext hab))
  let z := EffectiveEpi.desc u.left y.left eq
  have hz : u.left ≫ z = y.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk z ?_,Over.OverMorphism.ext hz⟩
  apply (cancel_epi u.left).mp
  rw [← Category.assoc,hz,Over.w,Over.w]

lemma cancel {S : Scheme.{0}} {D T X : Over S} (u : D ⟶ T) [EffectiveEpi u.left]
    {y z : T ⟶ X} (h : u ≫ y = u ≫ z) : y = z :=
  Over.OverMorphism.ext ((cancel_epi u.left).mp (congrArg (fun p : D ⟶ X => p.left) h))

end MerelGeomFactor

set_option maxHeartbeats 18000000 in
theorem Conjectures.Erdos.MerelGeometricFactor : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    ∀ f : E q, lin q f →
    (∀ x : H q X, 3 • x = 0 → f q (CategoryTheory.CategoryStruct.id q) x = 0) →
    ∃ r : E q, lin q r ∧
      ∀ (T : O) (p : H T q) (x : H T X),
        letI : AddCommGroup (H T X) := G T
        f T p x = r T p (3 • x)) := by
  classical
  intro K _ _ g hg S O H m _pt _ X G hX hx q E lin f hf hkill
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  have _ : IsProper X.hom := hX.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have _ : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have _ : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  let t : H X X := (3 : ℕ) • (𝟙 X : H X X)
  have _ : IsFinite t.left := Conjectures.Erdos.MerelMulFinite K g 3 hg (by decide) X G hX hx
  have _ : Etale t.left := Conjectures.Erdos.MerelMulEtale K g 3 hg (by decide) X G hX hx
  have _ : Surjective t.left := by
    have hc : IsClopen (Set.range t.left) :=
      ⟨t.left.isClosedMap.isClosed_range, t.left.isOpenMap.isOpen_range⟩
    exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩
  let pull {Y Z : O} (u : H Y Z) : H Z X →+ H Y X :=
    AddMonoidHom.mk' (fun x => u ≫ x) (hX.2.2.2 Y Z u)
  let val {T : O} (p : H T q) : H T X →+ H T X :=
    AddMonoidHom.mk' (fun x => f T p x) (hf.2 T p)
  have add {T U : O} (u : H T U) (x y : H U X) :
      u ≫ (x + y) = u ≫ x + u ≫ y := hX.2.2.2 T U u x y
  have zero {T U : O} (u : H T U) : u ≫ (0 : H U X) = 0 := map_zero (pull u)
  have triple {T : O} (x : H T X) : 3 • x = x ≫ t := by
    change 3 • x = pull x ((3:ℕ) • (𝟙 X : H X X))
    rw [map_nsmul, show pull x (𝟙 X) = x from Category.comp_id x]
  have nat {T U : O} (u : H T U) (p : H U q) (x : H U X) :
      u ≫ f U p x = f T (u ≫ p) (u ≫ x) := hf.1 T U u p x
  have kernel {T : O} (p : H T q) (x : H T X) (he : x ≫ t = 0) : f T p x = 0 := by
    obtain ⟨D,d,y,_,hfin,het,hdy,univ⟩ := MerelGeomFactor.cover t (0 : H q X)
    have hz : y ≫ t = 0 := hdy.symm.trans (zero d)
    have hy : f D d y = 0 := by
      apply Over.OverMorphism.ext
      refine MerelGeomFactor.detect (F := AlgebraicClosure K) d.left _ _ ?_
      intro v hv
      let w : H q D := Over.homMk v (by
        change v ≫ D.hom = q.hom
        rw [← Over.w d, ← Category.assoc, hv, Category.id_comp])
      have hw : w ≫ d = 𝟙 q := Over.OverMorphism.ext hv
      have hy' : 3 • (w ≫ y) = 0 := by rw [triple,Category.assoc,hz,zero]
      have ha : w ≫ f D d y = w ≫ (0 : H D X) := by
        rw [nat,hw,hkill _ hy',zero]
      exact congrArg (fun z : H q X => z.left) ha
    obtain ⟨w,hw,hw'⟩ := univ T p x ((zero p).trans he.symm)
    have hh := nat w d y
    rw [hy,zero,hw,hw'] at hh
    exact hh.symm
  have agree {T : O} (p : H T q) (x y : H T X) (h : x ≫ t = y ≫ t) :
      f T p x = f T p y := by
    change val p x = val p y
    rw [← sub_eq_zero,← map_sub]
    apply kernel p
    rw [← triple, smul_sub, triple, triple,h,sub_self]
  have desc (T : O) (p : H T q) (x : H T X) : ∃ b : H T X,
      ∀ (U : O) (v : H U T) (z : H U X), v ≫ x = z ≫ t → v ≫ b = f U (v ≫ p) z := by
    obtain ⟨D,u,y,hu,_,_,hxy,univ⟩ := MerelGeomFactor.cover t x
    have compat (U : O) (a b : H U D) (hab : a ≫ u = b ≫ u) :
        a ≫ f D (u ≫ p) y = b ≫ f D (u ≫ p) y := by
      rw [nat,nat,← Category.assoc a u p,← Category.assoc b u p,hab]
      apply agree
      rw [Category.assoc, Category.assoc,← hxy,← Category.assoc,← Category.assoc,hab]
    obtain ⟨b,hb⟩ := MerelGeomFactor.descend u _ compat
    refine ⟨b,?_⟩
    intro U v z h
    obtain ⟨w,hw,hz⟩ := univ U v z h
    have hh := nat w (u ≫ p) y
    rw [← hb,← Category.assoc,← Category.assoc,hw,hz] at hh
    exact hh
  choose r hr using desc
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro T U v p x
    change v ≫ r U p x = r T (v ≫ p) (v ≫ x)
    obtain ⟨D,u,y,hu,_,_,hxy,_⟩ := MerelGeomFactor.cover t (v ≫ x)
    apply MerelGeomFactor.cancel u
    rw [← Category.assoc, hr U p x D (u ≫ v) y (by rw [Category.assoc,hxy]),
      hr T _ _ D u y hxy,Category.assoc]
  · intro T p x x'
    change r T p (x + x') = r T p x + r T p x'
    obtain ⟨D,u,y,hu,_,_,hy,_⟩ := MerelGeomFactor.cover t x
    obtain ⟨U,v,z,hv,_,_,hz,_⟩ := MerelGeomFactor.cover t (u ≫ x')
    have hy' : (v ≫ u) ≫ x = (v ≫ y) ≫ t := by rw [Category.assoc,hy,Category.assoc]
    have hz' : (v ≫ u) ≫ x' = z ≫ t := by rw [Category.assoc,hz]
    have he : (v ≫ u) ≫ (x + x') = (v ≫ y + z) ≫ t := by
      rw [add,hy',hz',← triple,← triple,← triple,smul_add]
    apply MerelGeomFactor.cancel u
    apply MerelGeomFactor.cancel v
    rw [← Category.assoc,← Category.assoc,add,hr T p _ _ _ _ he,
      hr T p x _ _ _ hy',hr T p x' _ _ _ hz']
    exact hf.2 U _ _ _
  · intro T p x
    have he := hr T p (3 • x) T (𝟙 T) x (by rw [Category.id_comp,triple])
    rw [Category.id_comp,Category.id_comp] at he
    exact he.symm
