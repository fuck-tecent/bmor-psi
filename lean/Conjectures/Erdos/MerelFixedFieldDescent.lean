import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

section
open CategoryTheory AlgebraicGeometry Limits

namespace DescentAV

variable {S : Scheme.{0}} {Q B X T : Over S}

private abbrev Op (Q X : Over S) := ∀ T : Over S, (T ⟶ Q) → (T ⟶ X) → (T ⟶ X)

private def NatOp (f : Op Q X) : Prop :=
  ∀ (T U : Over S) (u : T ⟶ U) (p : U ⟶ Q) (x : U ⟶ X),
    u ≫ f U p x = f T (u ≫ p) (u ≫ x)

private def Inv (v : Q ⟶ B) (f : Op Q X) : Prop :=
  ∀ (h : Q ⟶ Q), h ≫ v = v →
  ∀ (T : Over S) (p : T ⟶ Q) (x : T ⟶ X), f T (p ≫ h) x = f T p x

private def Indep (v : Q ⟶ B) (f : Op Q X) : Prop :=
  ∀ (T : Over S) (p p' : T ⟶ Q), p ≫ v = p' ≫ v →
  ∀ x : T ⟶ X, f T p x = f T p' x

variable (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]

private lemma cover (p : T ⟶ B) :
    ∃ (P : Over S) (a : P ⟶ Q) (i : P ⟶ T),
      a ≫ v = i ≫ p ∧ EffectiveEpi i.left ∧
      ∀ (U : Over S) (b : U ⟶ Q) (k : U ⟶ T), b ≫ v = k ≫ p →
        ∃ j : U ⟶ P, j ≫ a = b ∧ j ≫ i = k := by
  let π := pullback.snd v.left p.left
  let τ := pullback.fst v.left p.left
  have h : τ ≫ v.left = π ≫ p.left := pullback.condition
  let P : Over S := Over.mk (π ≫ T.hom)
  let a : P ⟶ Q := Over.homMk τ (by
    change τ ≫ Q.hom = π ≫ T.hom
    rw [← Over.w v, ← Category.assoc, h, Category.assoc, Over.w p])
  let i : P ⟶ T := Over.homMk π rfl
  refine ⟨P, a, i, by ext1; exact h, inferInstanceAs (EffectiveEpi π), ?_⟩
  intro U b k he
  have eq : b.left ≫ v.left = k.left ≫ p.left :=
    congrArg (fun t => t.left) he
  let j := pullback.lift b.left k.left eq
  have hj : j ≫ π = k.left := pullback.lift_snd _ _ _
  let j' : U ⟶ P := Over.homMk j (by
    change j ≫ π ≫ T.hom = U.hom
    rw [← Category.assoc, hj, Over.w])
  exact ⟨j', by ext1; exact pullback.lift_fst _ _ _, by ext1; exact hj⟩

private lemma descend {P : Over S} (i : P ⟶ T) [EffectiveEpi i.left] (e : P ⟶ X)
    (compat : ∀ (U : Over S) (a b : U ⟶ P), a ≫ i = b ≫ i → a ≫ e = b ≫ e) :
    ∃ r : T ⟶ X, i ≫ r = e := by
  have h : ∀ {U : Scheme.{0}} (a b : U ⟶ P.left),
      a ≫ i.left = b ≫ i.left → a ≫ e.left = b ≫ e.left := by
    intro U a b he
    let U' : Over S := Over.mk (a ≫ P.hom)
    let a' : U' ⟶ P := Over.homMk a rfl
    let b' : U' ⟶ P := Over.homMk b (by
      change b ≫ P.hom = a ≫ P.hom
      rw [← Over.w i, ← Category.assoc, ← he, Category.assoc])
    exact congrArg (fun t => t.left) (compat U' a' b' (by ext1; exact he))
  let r := EffectiveEpi.desc i.left e.left h
  have hr : i.left ≫ r = e.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk r ?_, by ext1; exact hr⟩
  apply (cancel_epi i.left).mp
  rw [← Category.assoc, hr, Over.w, Over.w]

private def Matches (f : Op Q X) (p : T ⟶ B) (x r : T ⟶ X) : Prop :=
  ∀ (U : Over S) (b : U ⟶ Q) (k : U ⟶ T), b ≫ v = k ≫ p →
    k ≫ r = f U b (k ≫ x)

private lemma lift (f : Op Q X) (hf : NatOp f) (hin : Indep v f) (p : T ⟶ B) (x : T ⟶ X) :
    ∃ r : T ⟶ X, Matches v f p x r := by
  obtain ⟨P, a, i, he, _, h⟩ := cover v p
  unfold NatOp at hf
  obtain ⟨r, hr⟩ := descend i (f P a (i ≫ x)) (by
    intro U j k hj
    rw [hf, hf, ← Category.assoc j i, ← Category.assoc k i, hj]
    apply hin
    rw [Category.assoc, Category.assoc, he, ← Category.assoc, hj, Category.assoc])
  refine ⟨r, ?_⟩
  intro U b k hb
  obtain ⟨j, hj, hj'⟩ := h U b k hb
  rw [← hj', Category.assoc, hr, hf, hj, Category.assoc]

private lemma match_unique (f : Op Q X) (p : T ⟶ B) (x r r' : T ⟶ X)
    (hr : Matches v f p x r) (hr' : Matches v f p x r') : r = r' := by
  obtain ⟨P, a, i, he, _, _⟩ := cover v p
  ext1
  apply (cancel_epi i.left).mp
  exact congrArg (fun t => t.left) ((hr P a i he).trans (hr' P a i he).symm)

end DescentAV
end

section
open CategoryTheory AlgebraicGeometry Limits

namespace DescentAV

variable {S : Scheme.{0}} {Q B X T : Over S}

variable [G : ∀ U : Over S, AddCommGroup (U ⟶ X)]

private def NaturalAdd (X : Over S) [∀ U : Over S, AddCommGroup (U ⟶ X)] : Prop :=
  ∀ (Y Z : Over S) (g : Y ⟶ Z) (a b : Z ⟶ X), g ≫ (a + b) = g ≫ a + g ≫ b

private def AddOp (f : Op Q X) : Prop :=
  ∀ (T : Over S) (p : T ⟶ Q) (x y : T ⟶ X), f T p (x + y) = f T p x + f T p y

private lemma liftOp (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (hN : NaturalAdd X) (f : Op Q X) (hf : NatOp f) (ha : AddOp f) (hi : Indep v f) :
    ∃ r : Op B X, (NatOp r ∧ AddOp r) ∧
      ∀ (T : Over S) (p : T ⟶ Q) (x : T ⟶ X), r T (p ≫ v) x = f T p x := by
  choose r hr using fun (T : Over S) (p : T ⟶ B) (x : T ⟶ X) => lift v f hf hi p x
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · intro T U g p x
    apply match_unique v f _ _ _ _ _ (hr T _ _)
    intro V b k hk
    rw [← Category.assoc, ← Category.assoc]
    exact hr U p x V b (k ≫ g) (by rw [Category.assoc, hk])
  · intro T p x y
    apply match_unique v f _ _ _ _ (hr T _ _)
    intro U b k hk
    unfold NaturalAdd at hN
    unfold AddOp at ha
    rw [hN, hr T p x U b k hk, hr T p y U b k hk, hN, ha]
  · intro T p x
    simpa only [Category.id_comp] using hr T (p ≫ v) x T p (𝟙 T) (Category.id_comp _).symm

end DescentAV
end

section
open AlgebraicGeometry CategoryTheory IsLocalRing

private lemma eqGermsOfLocal {Y : Scheme.{0}} {p q : Y} (e : p = q)
    {R : CommRingCat.{0}} (s : Y.presheaf.stalk p ⟶ R) (t : Y.presheaf.stalk q ⟶ R)
    (h : Spec.map s ≫ Y.fromSpecStalk p = Spec.map t ≫ Y.fromSpecStalk q)
    (U : Y.Opens) (hp : p ∈ U) (hq : q ∈ U) :
    Y.presheaf.germ U p hp ≫ s = Y.presheaf.germ U q hq ≫ t := by
  subst q
  have hs : s = t := Spec.map_injective ((cancel_mono (Y.fromSpecStalk p)).mp h)
  rw [hs]

private lemma extLocal {X Y : Scheme.{0}} (f g : X ⟶ Y)
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (p : Spec (.of R) ⟶ X),
      p ≫ f = p ≫ g) : f = g := by
  have hs (x : X) : X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g :=
    @h (X.presheaf.stalk x) _ (X.toLocallyRingedSpace.isLocalRing x) (X.fromSpecStalk x)
  have hp (x : X) : f x = g x := by
    let y : Spec (X.presheaf.stalk x) := closedPoint (X.presheaf.stalk x)
    have hy : X.fromSpecStalk x y = x := Scheme.fromSpecStalk_closedPoint
    have he := congrArg (fun a : Spec (X.presheaf.stalk x) ⟶ Y => a y) (hs x)
    change f (X.fromSpecStalk x y) = g (X.fromSpecStalk x y) at he
    rwa [hy] at he
  have hb : f.base = g.base := TopCat.ext hp
  apply Scheme.Hom.ext hb
  intro U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  refine TopCat.Presheaf.section_ext X.sheaf (g ⁻¹ᵁ U) _ _ ?_
  intro x hx
  have hfx : f x ∈ U := (hp x).symm ▸ (show g x ∈ U from hx)
  have he := eqGermsOfLocal (hp x) (f.stalkMap x) (g.stalkMap x)
    (by rw [Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk, hs]) U hfx hx
  let i : (g ⁻¹ᵁ U) ⟶ (f ⁻¹ᵁ U) := eqToHom congr((TopologicalSpace.Opens.map $hb.symm).obj U)
  have he' : (f.app U ≫ X.presheaf.map i.op) ≫ X.presheaf.germ (g ⁻¹ᵁ U) x hx =
      g.app U ≫ X.presheaf.germ (g ⁻¹ᵁ U) x hx := by
    rw [Category.assoc, TopCat.Presheaf.germ_res]
    exact (f.germ_stalkMap U x hfx).symm.trans (he.trans (g.germ_stalkMap U x hx))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he') a
end

section
open Polynomial

private lemma localEmbedding {L C R : Type} [Field L] [CharZero L] [Field C] [Algebra L C]
    [IsAlgClosure L C] [CommRing R] [IsLocalRing R] (u v : C →+* R)
    (h : u.comp (algebraMap L C) = v.comp (algebraMap L C)) :
    ∃ e : C →ₐ[L] C, u.comp e.toRingHom = v := by
  classical
  let _ : IsAlgClosed C := IsAlgClosure.isAlgClosed L
  have point : ∀ a : C, ∃ b : C, u b = v a := by
    intro a
    let p := (minpoly L a).map (algebraMap L C)
    have hmon : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _
    have hsep : p.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable L a)
    let s : Finset C := ⟨p.roots, nodup_roots hsep⟩
    have hfac : p = ∏ b ∈ s, (X - Polynomial.C b) :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hmon
    have hroot : p.eval₂ u (v a) = 0 := by
      dsimp only [p]
      rw [eval₂_map, h, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
    have hprod : ∏ b ∈ s, (v a - u b) = 0 := by
      change eval₂RingHom u (v a) p = 0 at hroot
      rw [hfac, map_prod] at hroot
      simpa only [map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C] using hroot
    obtain ⟨b, hb, hnu⟩ : ∃ b ∈ s, ¬ IsUnit (v a - u b) := by
      by_contra! hn
      exact (Finset.prod_induction (fun c => v a - u c) IsUnit
        (fun _ _ => IsUnit.mul) isUnit_one hn).ne_zero hprod
    have hu : IsUnit (∏ c ∈ s.erase b, (v a - u c)) := by
      refine Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one ?_
      intro c hc
      have hcb := (Finset.mem_erase.mp hc).1
      have hd : IsUnit (v a - u b + -(v a - u c)) := by
        rw [← sub_eq_add_neg, sub_sub_sub_cancel_left, ← map_sub]
        exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hcb)).map u
      simpa only [neg_neg] using
        ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add hd).resolve_left hnu).neg
    refine ⟨b, Eq.symm (sub_eq_zero.mp (hu.mul_right_cancel ?_))⟩
    rw [← Finset.mul_prod_erase s (fun c => v a - u c) hb] at hprod
    rw [zero_mul]
    exact hprod
  choose e he using point
  refine ⟨{ toFun := e
            map_zero' := u.injective (by rw [he, map_zero, map_zero])
            map_one' := u.injective (by rw [he, map_one, map_one])
            map_add' := fun a b => u.injective (by rw [he, map_add, map_add, he, he])
            map_mul' := fun a b => u.injective (by rw [he, map_mul, map_mul, he, he])
            commutes' := fun a => u.injective (by
              rw [he]
              exact DFunLike.congr_fun h.symm a) }, RingHom.ext he⟩
end

section
open CategoryTheory AlgebraicGeometry Limits

namespace DescentAV

variable {S : Scheme.{0}} {Q B X T : Over S}

variable {L C : Type} [Field L] [CharZero L] [Field C] [Algebra L C] [IsAlgClosure L C]

private lemma localAut
    {γ : Spec (.of C) ⟶ S} {β : Spec (.of L) ⟶ S} (v : Over.mk γ ⟶ Over.mk β)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L C)))
    {R : Type} [CommRing R] [IsLocalRing R] (a b : Spec (.of R) ⟶ Spec (.of C))
    (he : a ≫ v.left = b ≫ v.left) :
    ∃ h : Over.mk γ ⟶ Over.mk γ, h ≫ v = v ∧ a ≫ h.left = b := by
  let k := CommRingCat.ofHom (algebraMap L C)
  have hh : k ≫ Spec.preimage a = k ≫ Spec.preimage b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    rw [hv] at he
    exact he
  obtain ⟨e, e'⟩ := localEmbedding (Spec.preimage a).hom (Spec.preimage b).hom
    (congrArg CommRingCat.Hom.hom hh)
  let φ := CommRingCat.ofHom e.toRingHom
  have hk : k ≫ φ = k := by
    change CommRingCat.ofHom (algebraMap L C) ≫ CommRingCat.ofHom e.toRingHom = _
    rw [← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom e.comp_algebraMap
  have hw : Spec.map φ ≫ v.left = v.left := by
    rw [hv, ← Spec.map_comp, hk]
  let h : Over.mk γ ⟶ Over.mk γ := Over.homMk (Spec.map φ) (by
    rw [← Over.w v, ← Category.assoc, hw])
  refine ⟨h, by ext1; exact hw, ?_⟩
  have hφ : φ ≫ Spec.preimage a = Spec.preimage b := by
    exact congrArg CommRingCat.ofHom e'
  change a ≫ Spec.map φ = b
  rw [← Spec.map_preimage a, ← Spec.map_comp, hφ, Spec.map_preimage]

private lemma independence
    {γ : Spec (.of C) ⟶ S} {β : Spec (.of L) ⟶ S} (v : Over.mk γ ⟶ Over.mk β)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L C)))
    (f : Op (Over.mk γ) X) (hf : NatOp f) (hi : Inv v f) : Indep v f := by
  intro U a b he x
  ext1
  apply extLocal
  intro R _ _ p
  let W : Over S := Over.mk (p ≫ U.hom)
  let i : W ⟶ U := Over.homMk p rfl
  have eq : (p ≫ a.left) ≫ v.left = (p ≫ b.left) ≫ v.left := by
    have h : a.left ≫ v.left = b.left ≫ v.left := congrArg (fun g => g.left) he
    rw [Category.assoc, Category.assoc, h]
  obtain ⟨h, hh, h'⟩ := localAut v hv _ _ eq
  have hz : (i ≫ a) ≫ h = i ≫ b := by ext1; exact h'
  have htot : i ≫ f U a x = i ≫ f U b x := by
    unfold NatOp at hf
    rw [hf, hf, ← hz, hi h hh]
  exact congrArg (fun g => g.left) htot

end DescentAV
end

section
open CategoryTheory AlgebraicGeometry DescentAV

private lemma descendOp {S : Scheme.{0}} {X : Over S}
    [G : ∀ Y : Over S, AddCommGroup (Y ⟶ X)]
    {L C : Type} [Field L] [CharZero L] [Field C] [Algebra L C] [IsAlgClosure L C]
    {γ : Spec (.of C) ⟶ S} {β : Spec (.of L) ⟶ S} (v : Over.mk γ ⟶ Over.mk β)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L C)))
    (hN : NaturalAdd X) (f : Op (Over.mk γ) X) (hf : NatOp f) (ha : AddOp f)
    (hi : Inv v f) :
    ∃ r : Op (Over.mk β) X, (NatOp r ∧ AddOp r) ∧
      ∀ (T : Over S) (p : T ⟶ Over.mk γ) (x : T ⟶ X), r T (p ≫ v) x = f T p x := by
  have : Flat v.left := by
    rw [hv]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat L C)))
  have : Surjective v.left := by
    rw [hv]
    constructor
    intro x
    exact ⟨IsLocalRing.closedPoint C, Subsingleton.elim (α := PrimeSpectrum L) _ _⟩
  have : QuasiCompact v.left := by
    rw [hv]
    exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap L C))))
  exact liftOp v hN f hf ha (independence v hv f hf hi)

theorem Conjectures.Erdos.MerelFixedFieldDescent : (by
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
    ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
    ∀ v : H q B, v.left = AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
    ∀ f : E q, lin q f →
    (∀ h : H q q, m h v = v →
    ∀ (T : O) (p : H T q) (x : H T X), f T (m p h) x = f T p x) →
    ∃ r : E B, lin B r ∧
      ∀ (T : O) (p : H T q) (x : H T X), r T (m p v) x = f T p x) := by
  classical
  intro K _ _ g _ S O H m pt AV X G hAV _ q E lin L _ B v hv f hf hi
  have : IsAlgClosure L (AlgebraicClosure K) := by
    exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  exact descendOp (X := X) (L := L) (C := AlgebraicClosure K) v hv
    hAV.2.2.2 f hf.1 hf.2 hi
end
