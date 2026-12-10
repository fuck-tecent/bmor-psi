import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B2Alg
import Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart.Base

/-! Scheme side of block B2. -/

namespace PluriRank.B2

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

section Gen

variable {F E : Type} [Field F] [Field E] [Algebra F E] {C D : Scheme.{0}} [IsIntegral C] [IsIntegral D]
  (t : C ⟶ Spec (.of F)) (u : D ⟶ Spec (.of E)) (p : D ⟶ C)

lemma gen_map (sq : IsPullback p u t (Spec.map (CommRingCat.ofHom (algebraMap F E)))) :
    p (genericPoint D) = genericPoint C := by
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F E))) := by
    constructor
    intro x
    exact ⟨⟨⊥, inferInstance⟩, Subsingleton.elim _ _⟩
  have hp : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsurj
  have h1 := (genericPoint_spec D).image p.continuous
  rw [Set.image_univ_of_surjective hp.surj, closure_univ] at h1
  exact h1.eq (genericPoint_spec C)

/-- the map of function fields -/
def phi (h : p (genericPoint D) = genericPoint C) : C.functionField →+* D.functionField :=
  (C.presheaf.stalkSpecializes (show p (genericPoint D) ⤳ genericPoint C by rw [h]) ≫
    p.stalkMap (genericPoint D)).hom

lemma phi_germ (h : p (genericPoint D) = genericPoint C) (U : C.Opens) (hU : genericPoint C ∈ U)
    (a : Γ(C, U)) :
    phi p h (C.presheaf.germ U _ hU a) = D.presheaf.germ (p ⁻¹ᵁ U) (genericPoint D)
      (show p (genericPoint D) ∈ U by rw [h]; exact hU) (p.app U a) := by
  unfold phi
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    Scheme.Hom.germ_stalkMap_apply]

lemma phi_alg (sq : IsPullback p u t (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (h : p (genericPoint D) = genericPoint C) (r : F) :
    letI : Algebra F C.functionField := (((Scheme.ΓSpecIso (.of F)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    letI : Algebra E D.functionField := (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appTop) ≫ D.presheaf.germ ⊤ (genericPoint D) trivial).hom.toAlgebra
    phi p h (algebraMap F C.functionField r) = algebraMap E D.functionField (algebraMap F E r) := by
  change phi p h (C.presheaf.germ ⊤ (genericPoint C) trivial (t.appTop ((Scheme.ΓSpecIso (.of F)).inv r))) =
    D.presheaf.germ ⊤ (genericPoint D) trivial (u.appTop ((Scheme.ΓSpecIso (.of E)).inv (algebraMap F E r)))
  refine (phi_germ p h ⊤ trivial _).trans ?_
  have hw := congrArg Scheme.Hom.appTop sq.w
  simp only [Scheme.Hom.comp_appTop] at hw
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap F E))
  have h2 : (Scheme.ΓSpecIso (.of E)).inv (algebraMap F E r) =
      (Spec.map (CommRingCat.ofHom (algebraMap F E))).appTop ((Scheme.ΓSpecIso (.of F)).inv r) := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of E)).hom).injective
    have h' : (Scheme.ΓSpecIso (.of E)).hom ((Spec.map (CommRingCat.ofHom (algebraMap F E))).appTop
        ((Scheme.ΓSpecIso (.of F)).inv r)) = algebraMap F E r := by
      have := congrArg (fun f => f ((Scheme.ΓSpecIso (.of F)).inv r)) hnat
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at this
      rw [this]
      simp
    rw [h']
    simp
  rw [h2]
  have h3 := congrArg (fun f => f ((Scheme.ΓSpecIso (.of F)).inv r)) hw
  simp only [CommRingCat.comp_apply] at h3
  rw [← h3]
  rfl

end Gen

section Pushout

variable {F E : Type} [Field F] [Field E] [Algebra F E] {C D : Scheme.{0}}
  (t : C ⟶ Spec (.of F)) (u : D ⟶ Spec (.of E)) (p : D ⟶ C)

/-- the affine pieces of the base change are tensor products -/
lemma affine_pushout (sq : IsPullback p u t (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (U : C.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (p ⁻¹ᵁ U) ∧
      letI : Algebra Γ(Spec (.of F), ⊤) Γ(C, U) := (t.appLE ⊤ U (fun _ _ => trivial)).hom.toAlgebra
      letI : Algebra Γ(Spec (.of F), ⊤) E :=
        (((Spec.map (CommRingCat.ofHom (algebraMap F E))).appLE ⊤ ⊤ (fun _ _ => trivial) ≫
          (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
      letI : Algebra E Γ(D, p ⁻¹ᵁ U) :=
        (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appLE ⊤ (p ⁻¹ᵁ U) (fun _ _ => trivial)).hom).toAlgebra
      ∃ eAlg : (E ⊗[Γ(Spec (.of F), ⊤)] Γ(C, U)) ≃ₐ[E] Γ(D, p ⁻¹ᵁ U),
        ∀ b : Γ(C, U), eAlg (1 ⊗ₜ[Γ(Spec (.of F), ⊤)] b) = p.app U b := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have hVtop : (⊤ : (Spec (.of E)).Opens) ≤ g ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hUV : U ≤ t ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hUY : p ⁻¹ᵁ U = p ⁻¹ᵁ U ⊓ u ⁻¹ᵁ ⊤ := by simp
  have hiso := isIso_pushoutSection_of_isAffineOpen sq hVtop hUV hUY (isAffineOpen_top _)
    (isAffineOpen_top _) hU
  have hpush : IsPushout (t.appLE ⊤ U hUV) (g.appLE ⊤ ⊤ hVtop)
      (p.appLE U (p ⁻¹ᵁ U) le_rfl) (u.appLE ⊤ (p ⁻¹ᵁ U) (by simp)) :=
    (isIso_pushoutSection_iff sq hVtop hUV hUY).mp hiso
  have hAff : IsAffineOpen (p ⁻¹ᵁ U) := by
    have : IsAffine ((⊤ : (Spec (.of F)).Opens) : Scheme.{0}) := isAffineOpen_top _
    have : IsAffine ((⊤ : (Spec (.of E)).Opens) : Scheme.{0}) := isAffineOpen_top _
    have : IsAffine (U : Scheme.{0}) := hU
    exact .of_isIso (Scheme.Hom.isPullback_resLE sq hVtop hUV hUY).isoPullback.hom
  refine ⟨hAff, ?_⟩
  let A := Γ(Spec (.of F), ⊤)
  let B := Γ(C, U)
  let CU := Γ(D, p ⁻¹ᵁ U)
  let : Algebra A B := (t.appLE ⊤ U hUV).hom.toAlgebra
  let : Algebra A E := ((g.appLE ⊤ ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  let : Algebra E CU := (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appLE ⊤ (p ⁻¹ᵁ U) (by simp)).hom).toAlgebra
  have hpushE : IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A E))
      (p.appLE U (p ⁻¹ᵁ U) le_rfl)
      ((Scheme.ΓSpecIso (.of E)).inv ≫ u.appLE ⊤ (p ⁻¹ᵁ U) (by simp)) := by
    refine IsPushout.of_iso hpush (Iso.refl _) (Iso.refl _) (Scheme.ΓSpecIso (.of E))
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp; rfl
    · simp; rfl
    · simp
    · simp
  let hp := (CommRingCat.isPushout_tensorProduct A E B).flip
  let iso : CommRingCat.of (E ⊗[A] B) ≅ CU :=
    hp.isoPushout.trans hpushE.isoPushout.symm
  let eTensor : (E ⊗[A] B) ≃+* CU :=
    { toFun := iso.hom
      invFun := iso.inv
      left_inv := fun x => congrArg (fun φ => φ x) iso.hom_inv_id
      right_inv := fun x => congrArg (fun φ => φ x) iso.inv_hom_id
      map_mul' := iso.hom.hom.map_mul
      map_add' := iso.hom.hom.map_add }
  have heTensor_inr : ∀ b : B, eTensor (1 ⊗ₜ[A] b) = p.app U b := by
    intro b
    have h3 : (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := E) (B := B)).toRingHom ≫
        (hp.isoPushout.hom ≫ hpushE.isoPushout.inv)) = p.appLE U (p ⁻¹ᵁ U) le_rfl := by
      rw [← Category.assoc, hp.inl_isoPushout_hom, hpushE.inl_isoPushout_inv]
    have h4 : (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := E) (B := B)).toRingHom ≫
        (hp.isoPushout.hom ≫ hpushE.isoPushout.inv)) b = (p.appLE U (p ⁻¹ᵁ U) le_rfl) b :=
      congrArg (fun φ : B ⟶ CU => φ b) h3
    exact h4.trans (by simp [Scheme.Hom.appLE])
  have heTensor_inl : ∀ e : E, eTensor (e ⊗ₜ[A] 1) = algebraMap E CU e := by
    intro e
    have h3 : (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := E) (B := B)) ≫
        (hp.isoPushout.hom ≫ hpushE.isoPushout.inv)) =
        (Scheme.ΓSpecIso (.of E)).inv ≫ u.appLE ⊤ (p ⁻¹ᵁ U) (by simp) := by
      rw [← Category.assoc, hp.inr_isoPushout_hom, hpushE.inr_isoPushout_inv]
    exact congrArg (fun φ : CommRingCat.of E ⟶ CU => φ e) h3
  exact ⟨AlgEquiv.ofRingEquiv (f := eTensor) fun e => heTensor_inl e, heTensor_inr⟩

end Pushout

section Local

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y] [Algebra k Y.functionField]

lemma stalk_germ_eq (W : Y.Opens) (hgen : genericPoint Y ∈ W) (y : Y) (hy : y ∈ W) (r : Γ(Y, W)) :
    algebraMap (Y.presheaf.stalk y) Y.functionField (Y.presheaf.germ W y hy r) =
      Y.presheaf.germ W (genericPoint Y) hgen r := by
  have := TopCat.Presheaf.germ_stalkSpecializes Y.presheaf (U := W) hy
    ((genericPoint_spec Y).specializes trivial)
  show (Y.presheaf.germ W y hy ≫ Y.presheaf.stalkSpecializes
    ((genericPoint_spec Y).specializes trivial)).hom r = _
  rw [this]

lemma germ_range_subset (W : Y.Opens) (hgen : genericPoint Y ∈ W) (y : Y) (hy : y ∈ W) :
    Set.range (Y.presheaf.germ W (genericPoint Y) hgen) ⊆
      ((algebraMap (Y.presheaf.stalk y) Y.functionField).range : Set Y.functionField) := by
  rintro _ ⟨r, rfl⟩
  exact ⟨_, stalk_germ_eq W hgen y hy r⟩

/-- on an affine open, regularity at all points equals regularity of the sections -/
lemma loc_iInf (δ : Derivation k Y.functionField Y.functionField) (m : ℕ) (W : Y.Opens)
    (hW : IsAffineOpen W) (hgen : genericPoint Y ∈ W) :
    ⨅ (y : Y) (_ : y ∈ W), P k δ m ((algebraMap (Y.presheaf.stalk y) Y.functionField).range : Set _) =
      P k δ m (Set.range (Y.presheaf.germ W (genericPoint Y) hgen)) := by
  set γ := (Y.presheaf.germ W (genericPoint Y) hgen).hom with hγ
  have hA : ∀ a ∈ Set.range γ, ∀ b ∈ Set.range γ, a * b ∈ Set.range γ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, map_mul γ a b⟩
  apply le_antisymm
  · intro v hv
    simp only [Submodule.mem_iInf] at hv
    let I : Ideal Γ(Y, W) :=
      { carrier := {d | γ d * v ∈ P k δ m (Set.range γ)}, add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq, map_add, add_mul] at *
          exact add_mem hx hy
        zero_mem' := by simp
        smul_mem' := by
          intro c x hx
          simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] at *
          exact P_mul_mem _ _ hA m ⟨c, rfl⟩ hx }
    by_cases hI : I = ⊤
    · have h1 : (1 : Γ(Y, W)) ∈ I := hI ▸ Submodule.mem_top
      have h2 : γ 1 * v ∈ P k δ m (Set.range γ) := h1
      simpa using h2
    obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
    let q : Spec Γ(Y, W) := ⟨M, hM.isPrime⟩
    have hq : hW.fromSpec q ∈ W := by
      have : hW.fromSpec q ∈ Set.range hW.fromSpec := ⟨q, rfl⟩
      rwa [hW.range_fromSpec] at this
    let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hW.fromSpec q, hq⟩
    have hloc : IsLocalization.AtPrime (Y.presheaf.stalk (hW.fromSpec q)) q.asIdeal :=
      hW.isLocalization_stalk' q hq
    have key : ∀ x : Γ(Y, W), algebraMap (Y.presheaf.stalk (hW.fromSpec q)) Y.functionField
        (algebraMap Γ(Y, W) _ x) = γ x := fun x => stalk_germ_eq W hgen _ hq x
    let G : Submonoid Y.functionField := q.asIdeal.primeCompl.map γ
    obtain ⟨g, hg, hgv⟩ := P_clear δ m (Set.range γ) _ hA G
      (by rintro _ ⟨d, _, rfl⟩; exact ⟨d, rfl⟩)
      (by
        rintro _ ⟨s, rfl⟩
        obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl s
        refine ⟨γ d, ⟨d, d.2, rfl⟩, a, ?_⟩
        rw [← key, ← key, ← map_mul]
        congr 1
        exact (IsLocalization.mk'_spec _ _ _).symm)
      v (hv _ hq)
    obtain ⟨d, hd, rfl⟩ := hg
    exact (hd (hIM hgv)).elim
  · exact le_iInf fun y => le_iInf fun hy => P_mono _ _ (germ_range_subset W hgen y hy)

end Local

section Piece

variable {F E : Type} [Field F] [Field E] [Algebra F E] {C D : Scheme.{0}} [IsIntegral C] [IsIntegral D]
  (t : C ⟶ Spec (.of F)) (u : D ⟶ Spec (.of E)) (p : D ⟶ C) [Algebra E D.functionField]
  (hE : ∀ e, algebraMap E D.functionField e =
    D.presheaf.germ ⊤ (genericPoint D) trivial (u.appTop ((Scheme.ΓSpecIso (.of E)).inv e)))
  (sq : IsPullback p u t (Spec.map (CommRingCat.ofHom (algebraMap F E))))
  (hη : p (genericPoint D) = genericPoint C)

include hη in
lemma gen_mem_preimage (U : C.Opens) (hgU : genericPoint C ∈ U) : genericPoint D ∈ p ⁻¹ᵁ U :=
  show p (genericPoint D) ∈ U by rw [hη]; exact hgU

include hE in
lemma germ_algebraMap (U : C.Opens) (hgD : genericPoint D ∈ p ⁻¹ᵁ U) (e : E) :
    D.presheaf.germ (p ⁻¹ᵁ U) (genericPoint D) hgD
      (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appLE ⊤ (p ⁻¹ᵁ U) (fun _ _ => trivial)) e) =
      algebraMap E D.functionField e := by
  rw [hE]
  have := ParshinPointwiseHelper.appLE_top_germ_eq u (p ⁻¹ᵁ U) (fun _ _ => trivial) hgD
  have h2 := congrArg (fun f => f ((Scheme.ΓSpecIso (.of E)).inv e)) this
  simp only [CommRingCat.comp_apply] at h2
  rw [CommRingCat.comp_apply, h2]

include hE sq in
lemma piece_tmul (U : C.Opens) (hU : IsAffineOpen U) (hgU : genericPoint C ∈ U) :
    letI : Algebra Γ(Spec (.of F), ⊤) Γ(C, U) := (t.appLE ⊤ U (fun _ _ => trivial)).hom.toAlgebra
    letI : Algebra Γ(Spec (.of F), ⊤) E :=
      (((Spec.map (CommRingCat.ofHom (algebraMap F E))).appLE ⊤ ⊤ (fun _ _ => trivial) ≫
        (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
    ∃ Φ : (E ⊗[Γ(Spec (.of F), ⊤)] Γ(C, U)) → D.functionField, Function.Injective Φ ∧
      Set.range (D.presheaf.germ (p ⁻¹ᵁ U) (genericPoint D) (gen_mem_preimage p hη U hgU)) = Set.range Φ ∧
      (∀ x y, Φ (x + y) = Φ x + Φ y) ∧ Φ 0 = 0 ∧
      ∀ e a, Φ (e ⊗ₜ a) = algebraMap E D.functionField e *
        phi p hη (C.presheaf.germ U (genericPoint C) hgU a) := by
  letI : Algebra Γ(Spec (.of F), ⊤) Γ(C, U) := (t.appLE ⊤ U (fun _ _ => trivial)).hom.toAlgebra
  letI : Algebra Γ(Spec (.of F), ⊤) E :=
    (((Spec.map (CommRingCat.ofHom (algebraMap F E))).appLE ⊤ ⊤ (fun _ _ => trivial) ≫
      (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  letI : Algebra E Γ(D, p ⁻¹ᵁ U) :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appLE ⊤ (p ⁻¹ᵁ U) (fun _ _ => trivial)).hom).toAlgebra
  obtain ⟨_, eAlg, heAlg⟩ := affine_pushout t u p sq U hU
  let γ := (D.presheaf.germ (p ⁻¹ᵁ U) (genericPoint D) (gen_mem_preimage p hη U hgU)).hom
  refine ⟨fun x => γ (eAlg x), ?_, ?_, ?_, ?_, ?_⟩
  · exact (germ_injective_of_isIntegral D _ (gen_mem_preimage p hη U hgU)).comp eAlg.injective
  · ext z
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨eAlg.symm b, by simp [γ]⟩
    · rintro ⟨x, rfl⟩; exact ⟨eAlg x, rfl⟩
  · intro x y; simp [γ]
  · simp [γ]
  · intro e a
    have h1 : e ⊗ₜ[Γ(Spec (.of F), ⊤)] a = (algebraMap E _ e) * (1 ⊗ₜ a) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    simp only [γ]
    rw [h1, map_mul, map_mul, AlgEquiv.commutes, heAlg, phi_germ]
    congr 1
    exact germ_algebraMap u p hE U _ e

end Piece

end

end PluriRank.B2
