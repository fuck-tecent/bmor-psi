import Mathlib
import Conjectures.Erdos.MerelLevelFieldDegree
import Conjectures.Erdos.MerelGeometricTorsion

open CategoryTheory AlgebraicGeometry

namespace MerelThird

lemma fieldOf {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed F]
    [Algebra.IsAlgebraic K F] {M : Type} [Finite M] (e : (F →ₐ[K] F) → M) :
    ∃ L : IntermediateField K F, FiniteDimensional K L ∧ Module.finrank K L ≤ Nat.card M ∧
      ∀ x : F, x ∈ L ↔ ∀ σ τ : F →ₐ[K] F, e σ = e τ → σ x = τ x := by
  classical
  let D : Set F := {x | ∀ σ τ : F →ₐ[K] F, e σ = e τ → σ x = τ x}
  let L := IntermediateField.adjoin K D
  have hm (x : F) : x ∈ L ↔ ∀ σ τ : F →ₐ[K] F, e σ = e τ → σ x = τ x := by
    refine ⟨?_,fun h => IntermediateField.subset_adjoin K D h⟩
    intro hx σ τ he
    refine IntermediateField.adjoin_induction K (motive := fun z _ => σ z = τ z)
      (fun (x : F) (h : x ∈ D) => h σ τ he) (fun k => (σ.commutes k).trans (τ.commutes k).symm) ?_ ?_ ?_ hx
    · intro a b _ _ ha hb
      rw [map_add,map_add,ha,hb]
    · intro a _ ha
      rw [map_inv₀,map_inv₀,ha]
    · intro a b _ _ ha hb
      rw [map_mul,map_mul,ha,hb]
  have extend (σ : L →ₐ[K] F) : ∃ τ : F →ₐ[K] F, τ.domRestrict L = σ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := F) σ
  choose g hg using extend
  have hi : Function.Injective (fun σ => e (g σ)) := by
    intro σ τ h
    rw [← hg σ,← hg τ]
    apply AlgHom.ext
    intro x
    exact (hm _).mp x.property (g σ) (g τ) h
  have _ : Finite (L →ₐ[K] F) := Finite.of_injective _ hi
  have _ : Nonempty (L →ₐ[K] F) := ⟨L.val⟩
  have hc : Module.finrank K L = Nat.card (L →ₐ[K] F) :=
    (Field.finSepDegree_eq_finrank_of_isSeparable K L).symm.trans
      (Field.finSepDegree_eq_of_isAlgClosed K L F)
  refine ⟨L, Module.finite_of_finrank_pos ?_, ?_, hm⟩
  · rw [hc]
    exact Nat.card_pos
  · rw [hc]
    exact Nat.card_le_card_of_injective _ hi

lemma coordinates {F : Type} [Field F] {X : Scheme.{0}} (x : Spec (CommRingCat.of F) ⟶ X) :
    ∃ (A : CommRingCat.{0}) (r : A ⟶ CommRingCat.of F),
      ∀ s t : CommRingCat.of F ⟶ CommRingCat.of F,
        Spec.map s ≫ x = Spec.map t ≫ x ↔ r ≫ s = r ≫ t := by
  let U := X.affineOpenCover
  let a := IsLocalRing.closedPoint F
  let i := U.idx (x a)
  have hs : Set.range x ⊆ Set.range (U.f i) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z a]
    exact U.covers (x a)
  let p := IsOpenImmersion.lift (U.f i) x hs
  obtain ⟨r,hr⟩ := Spec.map_surjective p
  have hw : Spec.map r ≫ U.f i = x := by
    rw [hr]
    exact IsOpenImmersion.lift_fac _ _ hs
  refine ⟨U.X i,r,?_⟩
  intro s t
  rw [← hw,← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    cancel_mono,Spec.map_inj]

lemma epi_spec_ring {F : Type} [Field F] (u : F →+* F) :
    Epi (Spec.map (CommRingCat.ofHom u)) := by
  have _ : Surjective (Spec.map (CommRingCat.ofHom u)) := by
    apply (surjective_iff _).mpr
    intro y
    exact ⟨IsLocalRing.closedPoint F, Subsingleton.elim _ _⟩
  exact Flat.epi_of_flat_of_surjective _

end MerelThird

set_option maxHeartbeats 6000000 in
theorem Conjectures.Erdos.MerelThreeDivisionField : (by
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
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Module.finrank K L ≤ ∏ j : Fin (2*g), (3^(2*g) - 3^j.val) ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        ∀ h : H q q, m h v = v →
    ∀ x : H q X, 3 • x = 0 → m h x = x) := by
  classical
  intro K _ _ g hg S O H m _pt _ X G hX hx q
  let _ : AddCommGroup (H q X) := G q
  let F := AlgebraicClosure K
  let T : AddSubgroup (H q X) :=
    (AddMonoidHom.mk' (fun x : H q X => (3:ℕ) • x) (smul_add (3:ℕ))).ker
  have hc : (T : Set (H q X)).encard = ((3^(2*g) : ℕ) : ENat) :=
    Conjectures.Erdos.MerelGeometricTorsion K g 3 hg (by decide) X G hX hx
  let _ : Fintype T := (Set.finite_of_encard_eq_coe hc).fintype
  let _ : Module (ZMod 3) T := AddCommGroup.zmodModule (n := 3) fun x =>
    Subtype.ext (show (3 : ℕ) • (x : H q X) = 0 from x.property)
  have ht : Fintype.card T = 3^(2*g) := by
    change ENat.card T = _ at hc
    rw [ENat.card_eq_coe_fintype_card] at hc
    exact_mod_cast hc
  have hd : Module.finrank (ZMod 3) T = 2*g := by
    have hz : Fintype.card T = Fintype.card (ZMod 3)^Module.finrank (ZMod 3) T :=
      Module.card_eq_pow_finrank
    rw [ht,ZMod.card] at hz
    exact (pow_right_strictMono₀ (show 1 < (3 : ℕ) by decide)).injective hz.symm
  let b := Module.finBasisOfFinrankEq (ZMod 3) T hd
  let toMat := (Matrix.GeneralLinearGroup.toLin' b).symm
  let ι := CommRingCat.ofHom (algebraMap K F)
  let rc (σ : F →ₐ[K] F) := CommRingCat.ofHom σ.toRingHom
  let s (σ : F →ₐ[K] F) : H q q :=
    Over.homMk (Spec.map (rc σ)) (by
      change Spec.map (rc σ) ≫ Spec.map ι = Spec.map ι
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => σ.commutes x)))
  let act (σ : F →ₐ[K] F) : H q X →+ H q X :=
    AddMonoidHom.mk' (fun z => s σ ≫ z) (hX.2.2.2 q q (s σ))
  have tors (σ : F →ₐ[K] F) (x : T) : act σ x.val ∈ T := by
    change (3 : ℕ) • act σ x.val = 0
    rw [← map_nsmul,show (3 : ℕ) • x.val = 0 from x.property,map_zero]
  let actT (σ : F →ₐ[K] F) : T →+ T :=
    AddMonoidHom.mk' (fun x => ⟨act σ x.val,tors σ x⟩)
      (fun x y => Subtype.ext (map_add (act σ) x.val y.val))
  have inj (σ : F →ₐ[K] F) : Function.Injective (actT σ) := by
    have _ : Epi (s σ).left := MerelThird.epi_spec_ring σ.toRingHom
    have _ : Epi (s σ) := Over.epi_of_epi_left _
    intro x y he
    exact Subtype.ext ((cancel_epi (s σ)).mp (congrArg (fun z : T => z.val) he))
  let rep (σ : F →ₐ[K] F) := toMat (LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofBijective ((actT σ).toZModLinearMap 3)
      ⟨inj σ,Finite.surjective_of_injective (inj σ)⟩))
  obtain ⟨L,hL,hcard,hmem⟩ := MerelThird.fieldOf rep
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3)) =
      ∏ i : Fin (2*g), (3^(2*g) - 3^i.val) := by
    simpa only [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod 3) (2*g)
  refine ⟨L,hL,hcard.trans_eq hGL,?_⟩
  intro B
  let j := CommRingCat.ofHom (algebraMap L F)
  let v : H q B := Over.homMk (Spec.map j) (by
    change Spec.map j ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map ι
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
      (IsScalarTower.algebraMap_apply K L F x).symm)))
  refine ⟨v,rfl,?_⟩
  intro h hh x hy
  let xT : T := ⟨x,hy⟩
  obtain ⟨A,r,hr⟩ := MerelThird.coordinates (F := F) x.left
  have hin (a : A) : r.hom a ∈ L := by
    apply (hmem _).mpr
    intro σ τ he
    have hs : s σ ≫ x = s τ ≫ x :=
      congrArg (fun u : LinearMap.GeneralLinearGroup (ZMod 3) T =>
        (u.toLinearEquiv xT).val) (toMat.injective he)
    have hh' := (hr (rc σ) (rc τ)).mp (congrArg (fun t : H q X => t.left) hs)
    exact congrArg (fun t : A ⟶ CommRingCat.of F => t.hom a) hh'
  let u : CommRingCat.of F ⟶ CommRingCat.of F := Spec.preimage h.left
  have hu : Spec.map u = h.left := Spec.map_preimage _
  have huj : j ≫ u = j := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,hu]
    exact congrArg (fun t : H q B => t.left) hh
  have hur : r ≫ u = r := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact congrArg (fun t : CommRingCat.of L ⟶ CommRingCat.of F => t.hom ⟨r.hom a,hin a⟩) huj
  apply Over.OverMorphism.ext
  change h.left ≫ x.left = x.left
  have hv := (hr u (𝟙 (CommRingCat.of F))).mpr (hur.trans (Category.comp_id r).symm)
  rwa [hu,Spec.map_id,Category.id_comp] at hv
