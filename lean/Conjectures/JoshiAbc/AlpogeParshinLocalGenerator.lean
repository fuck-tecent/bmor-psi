import Mathlib

namespace ParshinLocalGenHelper

noncomputable section

open CategoryTheory AlgebraicGeometry Module MvPolynomial KaehlerDifferential
open scoped TensorProduct

/-! ### Block 1 & 2: Affine pullback pushout, injectivity of `res`, and scalar compatibility -/

section PullbackInjectivity

variable {E R : Type} [Field E] [CommRing R] [IsDomain R] [Algebra R E] [IsFractionRing R E]
variable {C X : Scheme.{0}} [IsIntegral C]
variable (t : C ⟶ Spec (.of E)) (f : X ⟶ Spec (.of R)) (i : C ⟶ X)

private abbrev baseMap (R E : Type) [CommRing R] [Field E] [Algebra R E] :
    Spec (.of E) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R E))

lemma baseMap_apply_eq_genericPoint (q : Spec (.of E)) :
    baseMap R E q = genericPoint (Spec (.of R)) := by
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R E) q.asIdeal = ⊥
  have : q.asIdeal.IsPrime := q.isPrime
  have hq : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
  rw [hq, ← RingHom.ker_eq_comap_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro r hr
  exact (IsFractionRing.injective R E) (by simpa using hr)

lemma spec_top_le_preimage_of_nonempty
    (V : (Spec (.of R)).Opens) (hVne : (V : Set (Spec (.of R))).Nonempty) :
    ⊤ ≤ (baseMap R E) ⁻¹ᵁ V := by
  intro q _
  have hgen : genericPoint (Spec (.of R)) ∈ V :=
    ((genericPoint_spec (Spec (.of R))).mem_open_set_iff V.isOpen).mpr (by simpa using hVne)
  simpa [baseMap_apply_eq_genericPoint (E := E) (R := R) q] using hgen

lemma baseMap_appLE_injective
    (V : (Spec (.of R)).Opens) (hVtop : ⊤ ≤ (baseMap R E) ⁻¹ᵁ V) :
    Function.Injective ((baseMap R E).appLE V ⊤ hVtop) := by
  let g := baseMap R E
  let pt : Spec (.of E) := genericPoint (Spec (.of E))
  have hgenV : g pt ∈ V := hVtop trivial
  have hpt_top : pt ∈ (⊤ : (Spec (.of E)).Opens) := trivial
  have hcomm : g.appLE V ⊤ hVtop ≫ (Spec (.of E)).presheaf.germ ⊤ pt hpt_top =
      (Spec (.of R)).presheaf.germ V (g pt) hgenV ≫ g.stalkMap pt := by
    rw [Scheme.Hom.appLE, Category.assoc]
    change g.app V ≫ (Spec (.of E)).presheaf.map (homOfLE hVtop).op ≫
        (Spec (.of E)).presheaf.germ ⊤ pt hpt_top = _
    rw [TopCat.Presheaf.germ_res]
    exact (g.germ_stalkMap V pt hgenV).symm
  have h1 : Function.Injective ((Spec (.of R)).presheaf.germ V (g pt) hgenV) :=
    germ_injective_of_isIntegral (Spec (.of R)) (g pt) hgenV
  have h2 : Function.Injective (g.stalkMap pt) := by
    have hgp : g pt = genericPoint (Spec (.of R)) := baseMap_apply_eq_genericPoint (E := E) (R := R) pt
    have hfield : IsField ((Spec (.of R)).presheaf.stalk (g pt)) := by
      rw [hgp]
      exact Field.toIsField (Spec (.of R)).functionField
    let : Field ((Spec (.of R)).presheaf.stalk (g pt)) := hfield.toField
    exact (g.stalkMap pt).hom.injective
  have hcomp : Function.Injective
      (g.appLE V ⊤ hVtop ≫ (Spec (.of E)).presheaf.germ ⊤ pt hpt_top) := by
    rw [hcomm]
    exact h2.comp h1
  exact Function.Injective.of_comp hcomp

/-- The pullback square gives an `E`-algebra isomorphism `E ⊗[A] B ≃ₐ[E] Γ(C, i ⁻¹ᵁ U)`,
together with `IsAffineOpen (i ⁻¹ᵁ U)` and injectivity of `i.app U`. -/
lemma pullback_affine_pushout_data
    (sq : IsPullback i t f (baseMap R E)) [Flat f]
    (U : X.Opens) (V : (Spec (.of R)).Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUne : U ≠ ⊥) :
    ∃ (hVtop : ⊤ ≤ (baseMap R E) ⁻¹ᵁ V),
      IsAffineOpen (i ⁻¹ᵁ U) ∧
      Function.Injective (i.app U) ∧
      (genericPoint C ∈ i ⁻¹ᵁ U) ∧
      letI : Algebra Γ(Spec (.of R), V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
      letI : Algebra Γ(Spec (.of R), V) E :=
        (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
      letI : Algebra E Γ(C, i ⁻¹ᵁ U) :=
        (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
      Nonempty ((E ⊗[Γ(Spec (.of R), V)] Γ(X, U)) ≃ₐ[E] Γ(C, i ⁻¹ᵁ U)) := by
  have hUne_set : (U : Set X).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hUne
    exact SetLike.coe_injective h
  have hVne_set : (V : Set (Spec (.of R))).Nonempty := by
    obtain ⟨x, hx⟩ := hUne_set
    exact ⟨f x, hUV hx⟩
  have hVtop : ⊤ ≤ (baseMap R E) ⁻¹ᵁ V := spec_top_le_preimage_of_nonempty V hVne_set
  have hUY : i ⁻¹ᵁ U = i ⁻¹ᵁ U ⊓ t ⁻¹ᵁ ⊤ := by simp
  have hiso := isIso_pushoutSection_of_isAffineOpen sq hVtop hUV hUY hV (isAffineOpen_top _) hU
  have hpush : IsPushout (f.appLE V U hUV) ((baseMap R E).appLE V ⊤ hVtop)
      (i.appLE U (i ⁻¹ᵁ U) le_rfl) (t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)) :=
    (isIso_pushoutSection_iff sq hVtop hUV hUY).mp hiso
  have hAff_iU : IsAffineOpen (i ⁻¹ᵁ U) := by
    have : IsAffine (V : Scheme.{0}) := hV
    have : IsAffine ((⊤ : (Spec (.of E)).Opens) : Scheme.{0}) := isAffineOpen_top _
    have : IsAffine (U : Scheme.{0}) := hU
    exact .of_isIso (Scheme.Hom.isPullback_resLE sq hVtop hUV hUY).isoPullback.hom
  let A := Γ(Spec (.of R), V)
  let B := Γ(X, U)
  let CU := Γ(C, i ⁻¹ᵁ U)
  let : Algebra A B := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra A E :=
    (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
  let : Algebra E CU :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
  have hpushE : IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A E))
      (i.appLE U (i ⁻¹ᵁ U) le_rfl)
      ((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)) := by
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
  have heTensor_inr : ∀ b : B, eTensor (1 ⊗ₜ[A] b) = i.app U b := by
    intro b
    have h3 : (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := E) (B := B)).toRingHom ≫
        (hp.isoPushout.hom ≫ hpushE.isoPushout.inv)) = i.appLE U (i ⁻¹ᵁ U) le_rfl := by
      rw [← Category.assoc, hp.inl_isoPushout_hom, hpushE.inl_isoPushout_inv]
    have h4 : (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := E) (B := B)).toRingHom ≫
        (hp.isoPushout.hom ≫ hpushE.isoPushout.inv)) b = (i.appLE U (i ⁻¹ᵁ U) le_rfl) b :=
      congrArg (fun φ : B ⟶ CU => φ b) h3
    exact h4.trans (by simp [Scheme.Hom.appLE])
  have heTensor_inl : ∀ e : E, eTensor (e ⊗ₜ[A] 1) = algebraMap E CU e := by
    intro e
    have h3 : (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := E) (B := B)) ≫
        (hp.isoPushout.hom ≫ hpushE.isoPushout.inv)) =
        (Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp) := by
      rw [← Category.assoc, hp.inr_isoPushout_hom, hpushE.inr_isoPushout_inv]
    exact congrArg (fun φ : CommRingCat.of E ⟶ CU => φ e) h3
  let eAlg : (E ⊗[A] B) ≃ₐ[E] CU :=
    AlgEquiv.ofRingEquiv (f := eTensor) fun e => heTensor_inl e
  have hflat : Module.Flat A B := Flat.flat_appLE f hV hU hUV
  have hinjAE : Function.Injective (algebraMap A E) := by
    change Function.Injective (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom)
    have h1 := baseMap_appLE_injective (E := E) (R := R) V hVtop
    have h2 : Function.Injective ((Scheme.ΓSpecIso (.of E)).hom) :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of E)).hom).injective
    exact h2.comp h1
  have hinj_inr : Function.Injective (Algebra.TensorProduct.includeRight (R := A) (A := E) (B := B)) :=
    Algebra.TensorProduct.includeRight_injective hinjAE
  have hinj_iapp : Function.Injective (i.app U) := by
    have hcomp : Function.Injective (eTensor ∘ Algebra.TensorProduct.includeRight (R := A) (A := E) (B := B)) :=
      eTensor.injective.comp hinj_inr
    intro b₁ b₂ hb
    apply hcomp
    simpa [Function.comp, heTensor_inr] using hb
  have hNontrivB : Nontrivial B := by
    obtain ⟨x, hx⟩ := hUne_set
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (hU.isoSpec.hom ⟨x, hx⟩).isPrime.ne_top (Subsingleton.elim _ _)
  have hNontrivCU : Nontrivial CU := hinj_iapp.nontrivial
  have hNonempty_iU : (i ⁻¹ᵁ U : Set C).Nonempty := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal CU
    let p : Spec CU := ⟨m, hm.isPrime⟩
    exact ⟨(hAff_iU.isoSpec.inv p).1, (hAff_iU.isoSpec.inv p).2⟩
  have hgen : genericPoint C ∈ i ⁻¹ᵁ U :=
    ((genericPoint_spec C).mem_open_set_iff (i ⁻¹ᵁ U).isOpen).mpr (by simpa using hNonempty_iU)
  exact ⟨hVtop, hAff_iU, hinj_iapp, hgen, ⟨eAlg⟩⟩

private lemma appLE_top_germ_eq
    {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E)) (W : C.Opens) (hW : W ≤ t ⁻¹ᵁ ⊤) (hgen : genericPoint C ∈ W) :
    t.appLE ⊤ W hW ≫ C.presheaf.germ W (genericPoint C) hgen =
      t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial := by
  change t.app ⊤ ≫ C.presheaf.map (homOfLE hW).op ≫ C.presheaf.germ W (genericPoint C) hgen =
    t.app ⊤ ≫ C.presheaf.germ ⊤ (genericPoint C) trivial
  rw [TopCat.Presheaf.germ_res]
  rfl

omit [IsDomain R] [IsFractionRing R E] in
/-- Scalar compatibility: `A → B → C.field` agrees with `A → E → C.field`. -/
lemma res_comp_appLE_eq
    (sq : IsPullback i t f (baseMap R E))
    (U : X.Opens) (V : (Spec (.of R)).Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hVtop : ⊤ ≤ (baseMap R E) ⁻¹ᵁ V) (hgen : genericPoint C ∈ i ⁻¹ᵁ U) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    ∀ a : Γ(Spec (.of R), V),
      (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hgen).hom ((f.appLE V U hUV).hom a) =
        algebraMap E C.functionField
          (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom a) := by
  intro a
  change ((f.appLE V U hUV ≫ i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hgen) a) =
    (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom ≫
      (Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial) a)
  rw [Iso.hom_inv_id_assoc]
  have h1 : f.appLE V U hUV ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl =
      (baseMap R E).appLE V ⊤ hVtop ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp) := by
    simp only [Scheme.Hom.appLE_comp_appLE, sq.w]
    exact (Scheme.Hom.appLE_comp_appLE t (baseMap R E) V ⊤ (i ⁻¹ᵁ U) hVtop (by simp)).symm
  have h2 : i.appLE U (i ⁻¹ᵁ U) le_rfl = i.app U := by simp [Scheme.Hom.appLE]
  rw [h2] at h1
  rw [← Category.assoc, h1, Category.assoc, appLE_top_germ_eq t (i ⁻¹ᵁ U) (by simp) hgen]

omit [IsDomain R] [IsFractionRing R E] in
/-- Scalar compatibility on `Γ(C, i ⁻¹ᵁ U)`: `E → Γ(C, i ⁻¹ᵁ U) → C.field` is `alg t`. -/
lemma germ_comp_tAppLE_eq
    (U : X.Opens) (hgen : genericPoint C ∈ i ⁻¹ᵁ U) :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    ∀ e : E,
      (C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hgen).hom
        (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom e) =
        algebraMap E C.functionField e := by
  intro e
  change (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp) ≫
      C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hgen) e) =
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial) e)
  rw [appLE_top_germ_eq t (i ⁻¹ᵁ U) (by simp) hgen]

end PullbackInjectivity

/-! ### Block 3: `SmoothOfRelativeDimension 1 t` ⇒ `Nontrivial Ω[C.field⁄E]` -/

section SmoothNontrivial

/-- Quotient-rule extension of an `E`-derivation `δ : Derivation E S S` to a fraction field `K`. -/
def extendDerivationToFractionField
    {E S : Type} (K : Type) [Field E] [CommRing S] [IsDomain S] [Field K]
    [Algebra E S] [Algebra S K] [Algebra E K] [IsScalarTower E S K]
    [IsFractionRing S K] (δ : Derivation E S S) : Derivation E K K := by
  classical
  let ι : S →+* K := algebraMap S K
  have hι_inj : Function.Injective ι := IsFractionRing.injective S K
  have hι_ne : ∀ s : S, s ≠ 0 → ι s ≠ 0 := fun s hs => by
    intro h0; exact hs (hι_inj (h0.trans ι.map_zero.symm))
  let val (a s : S) : K := (ι s * ι (δ a) - ι a * ι (δ s)) / (ι s) ^ 2
  have hval_eq : ∀ a₁ s₁ a₂ s₂ : S, s₁ ≠ 0 → s₂ ≠ 0 →
      ι a₁ / ι s₁ = ι a₂ / ι s₂ → val a₁ s₁ = val a₂ s₂ := by
    intro a₁ s₁ a₂ s₂ hs₁ hs₂ heq
    have hs₁' : ι s₁ ≠ 0 := hι_ne s₁ hs₁
    have hs₂' : ι s₂ ≠ 0 := hι_ne s₂ hs₂
    have hcross : a₁ * s₂ = a₂ * s₁ := by
      apply hι_inj
      rw [map_mul, map_mul]
      field_simp [hs₁', hs₂'] at heq
      rw [heq, mul_comm]
    have hderiv := congrArg (fun x => ι (δ x)) hcross
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hderiv
    dsimp [val]
    field_simp [hs₁', hs₂']
    have hcross' : ι a₁ * ι s₂ = ι a₂ * ι s₁ := by
      rw [← map_mul, ← map_mul, hcross]
    linear_combination ι s₁ * ι s₂ * hderiv -
      (ι s₂ * ι (δ s₁) + ι s₁ * ι (δ s₂)) * hcross'
  have hex : ∀ x : K, ∃ a s : S, s ≠ 0 ∧ x = ι a / ι s := by
    intro x
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) x
    refine ⟨a, s, mem_nonZeroDivisors_iff_ne_zero.mp hs, ?_⟩
    dsimp
    rw [IsFractionRing.mk'_eq_div]
  let f : K → K := fun x => val (hex x).choose (hex x).choose_spec.choose
  have hf_spec : ∀ a s : S, s ≠ 0 → f (ι a / ι s) = val a s := by
    intro a s hs
    have h := (hex (ι a / ι s)).choose_spec.choose_spec
    exact hval_eq _ _ a s h.1 hs h.2.symm
  have hf_add : ∀ x y : K, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨a, s, hs, rfl⟩ := hex x
    obtain ⟨b, t, ht, rfl⟩ := hex y
    have hs' : ι s ≠ 0 := hι_ne s hs
    have ht' : ι t ≠ 0 := hι_ne t ht
    have hst : s * t ≠ 0 := mul_ne_zero hs ht
    have hsum : ι a / ι s + ι b / ι t = ι (a * t + b * s) / ι (s * t) := by
      rw [map_add, map_mul, map_mul, map_mul]
      field_simp [hs', ht']
    rw [hsum, hf_spec _ _ hst, hf_spec a s hs, hf_spec b t ht]
    dsimp [val]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [hs', ht']
    ring
  have hf_mul : ∀ x y : K, f (x * y) = x * f y + y * f x := by
    intro x y
    obtain ⟨a, s, hs, rfl⟩ := hex x
    obtain ⟨b, t, ht, rfl⟩ := hex y
    have hs' : ι s ≠ 0 := hι_ne s hs
    have ht' : ι t ≠ 0 := hι_ne t ht
    have hst : s * t ≠ 0 := mul_ne_zero hs ht
    have hprod : (ι a / ι s) * (ι b / ι t) = ι (a * b) / ι (s * t) := by
      rw [map_mul, map_mul]
      field_simp [hs', ht']
    rw [hprod, hf_spec _ _ hst, hf_spec a s hs, hf_spec b t ht]
    dsimp [val]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp [hs', ht']
    ring
  have hf_smul : ∀ (e : E) (x : K), f (e • x) = e • f x := by
    intro e x
    rw [Algebra.smul_def, Algebra.smul_def, hf_mul]
    have hzero : f (algebraMap E K e) = 0 := by
      have he : algebraMap E K e = ι (algebraMap E S e) / ι 1 := by
        rw [map_one, div_one, IsScalarTower.algebraMap_apply E S K]
      rw [he, hf_spec _ 1 one_ne_zero]
      dsimp [val]
      simp [Derivation.map_algebraMap]
    rw [hzero, mul_zero, add_zero]
  have hf_one : f 1 = 0 := by
    have h1 : (1 : K) = ι 1 / ι 1 := by simp
    rw [h1, hf_spec 1 1 one_ne_zero]
    dsimp [val]
    simp
  exact
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul
      map_one_eq_zero' := hf_one
      leibniz' := fun x y => by
        change f (x * y) = x * f y + y * f x
        exact hf_mul x y }

lemma extendDerivationToFractionField_apply_algebraMap
    {E S : Type} (K : Type) [Field E] [CommRing S] [IsDomain S] [Field K]
    [Algebra E S] [Algebra S K] [Algebra E K] [IsScalarTower E S K]
    [IsFractionRing S K] (δ : Derivation E S S) (s : S) :
    extendDerivationToFractionField K δ (algebraMap S K s) = algebraMap S K (δ s) := by
  dsimp [extendDerivationToFractionField]
  generalize_proofs h_ex pf
  have h := pf.choose_spec
  set a := h_ex.choose
  set t := pf.choose
  have ht : t ≠ 0 := h.1
  have ht' : algebraMap S K t ≠ 0 := fun h0 =>
    ht (IsFractionRing.injective S K (h0.trans (map_zero _).symm))
  have heq : a = s * t := by
    apply IsFractionRing.injective S K
    rw [map_mul]
    have h2 : algebraMap S K s = algebraMap S K a / algebraMap S K t := h.2
    field_simp [ht'] at h2
    exact h2.symm
  have hd : δ a = s * δ t + t * δ s := by
    rw [heq, Derivation.leibniz]
    simp [smul_eq_mul, mul_comm]
  rw [show h_ex.choose = a from rfl, hd, heq]
  simp only [map_add, map_mul]
  field_simp [ht']
  ring

/-- A smooth curve over a field `E` has nontrivial Kähler differentials on its function field. -/
lemma nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one
    {E : Type} [Field E] {C : Scheme.{0}} [IsIntegral C]
    (t : C ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 t] :
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    Nontrivial Ω[C.functionField⁄E] := by
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  obtain ⟨W₀, hW₀, W, hW, hgenW, e, hsmooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := t) (genericPoint C)
  have hW₀top : W₀ = ⊤ := by
    apply SetLike.coe_injective
    apply Set.eq_univ_of_forall
    intro q
    have hq : q = t (genericPoint C) := Subsingleton.elim _ _
    rw [hq]
    exact e hgenW
  subst hW₀top
  let E' := Γ(Spec (.of E), ⊤)
  let S := Γ(C, W)
  have : Nonempty W := ⟨⟨genericPoint C, hgenW⟩⟩
  let : Algebra E E' := (Scheme.ΓSpecIso (.of E)).inv.hom.toAlgebra
  let : Algebra E' S := (t.appLE ⊤ W e).hom.toAlgebra
  let : Algebra E S := (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ W e).hom).toAlgebra
  have : IsScalarTower E E' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E S C.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial) a) =
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ W e ≫
        C.presheaf.germ W (genericPoint C) hgenW) a)
    rw [appLE_top_germ_eq t W e hgenW]
  have : IsFractionRing S C.functionField :=
    functionField_isFractionRing_of_isAffineOpen (X := C) W hW
  have : IsDomain S :=
    Function.Injective.isDomain (algebraMap S C.functionField) (IsFractionRing.injective S C.functionField)
  have hsmooth_alg : Algebra.IsStandardSmoothOfRelativeDimension 1 E' S := hsmooth
  have : Algebra.IsStandardSmooth E' S := hsmooth_alg.isStandardSmooth
  have : Module.Free S Ω[S⁄E'] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  have hrank : Module.rank S Ω[S⁄E'] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := E') (S := S) 1
  let B_basis := Module.Free.chooseBasis S Ω[S⁄E']
  have hcard : Nonempty (Module.Free.ChooseBasisIndex S Ω[S⁄E']) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hr0 : Module.rank S Ω[S⁄E'] = 0 := by
      rw [← B_basis.mk_eq_rank'', Cardinal.mk_eq_zero]
    rw [hr0] at hrank
    exact zero_ne_one hrank
  obtain ⟨idx⟩ := hcard
  let φ : Ω[S⁄E'] →ₗ[S] S := B_basis.coord idx
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : φ (B_basis idx) = 1 := by simp [φ, Module.Basis.coord_apply]
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  let δ₀' : Derivation E' S S := KaehlerDifferential.linearMapEquivDerivation E' S φ
  have hδ₀'_ne : ∃ s₀ : S, δ₀' s₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hδ0 : δ₀' = 0 := Derivation.ext h
    apply hφ_ne
    exact (KaehlerDifferential.linearMapEquivDerivation E' S).injective (by simpa [δ₀'] using hδ0)
  obtain ⟨s₀, hs₀⟩ := hδ₀'_ne
  let δ₀ : Derivation E S S :=
    { toFun := δ₀'
      map_add' := δ₀'.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E E' S,
          ← Algebra.smul_def, ← Algebra.smul_def]
        exact δ₀'.map_smul (algebraMap E E' c) x
      map_one_eq_zero' := δ₀'.map_one_eq_zero
      leibniz' := δ₀'.leibniz }
  let δK : Derivation E C.functionField C.functionField :=
    extendDerivationToFractionField C.functionField δ₀
  have hδK_ne : δK (algebraMap S C.functionField s₀) ≠ 0 := by
    rw [extendDerivationToFractionField_apply_algebraMap]
    intro h0
    exact hs₀ (IsFractionRing.injective S C.functionField (h0.trans (map_zero _).symm))
  let ψ : Ω[C.functionField⁄E] →ₗ[C.functionField] C.functionField :=
    (KaehlerDifferential.linearMapEquivDerivation E C.functionField).symm δK
  refine ⟨⟨D E C.functionField (algebraMap S C.functionField s₀), 0, ?_⟩⟩
  intro h0
  apply hδK_ne
  have hψ : ψ (D E C.functionField (algebraMap S C.functionField s₀)) =
      δK (algebraMap S C.functionField s₀) := by
    change (KaehlerDifferential.linearMapEquivDerivation E C.functionField ψ) _ = _
    simp [ψ]
  rw [← hψ, h0, map_zero]

end SmoothNontrivial

/-! ### Block 4: Jacobian derivation and `Matrix.adjugate_mul` proportionality -/

section JacobianProportionality

private abbrev jacPoly {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det

/-- Chain rule for an `A`-derivation on `B` applied to `aeval v p`. -/
lemma derivation_aeval_eq_sum
    {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {σ : Type} [Fintype σ] [DecidableEq σ] (v : σ → B)
    (δ : Derivation A B M) (p : MvPolynomial σ A) :
    δ (aeval v p) = ∑ j : σ, aeval v (pderiv j p) • δ (v j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    simp [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, Finset.smul_sum]
    have hmul : ∀ j : σ,
        aeval v (pderiv j (p * X i)) • δ (v j) =
          (aeval v (pderiv j p) * v i) • δ (v j) +
          (if j = i then aeval v p • δ (v i) else 0) := by
      intro j
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases hji : j = i
      · subst hji
        simp [add_smul, add_comm, mul_comm]
      · simp [hji, mul_comm]
    simp_rw [hmul, Finset.sum_add_distrib]
    have hite : ∑ j : σ, (if j = i then aeval v p • δ (v i) else 0) = aeval v p • δ (v i) := by
      simp
    rw [hite, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, mul_smul]

/-- Core linear algebra identity via `Matrix.adjugate_mul`:
for any Jacobian derivation `d` of a presentation `P` and any `A`-derivation `D_B : B → M`
into a `K`-vector space `M`, we have `ρ (d b) • D_B a = ρ (d a) • D_B b`. -/
lemma jacobian_proportional
    {A B K M : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B]
    [AddCommGroup M] [Module K M]
    (ρ : B →+* K)
    {n : ℕ} (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))
    (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (jacPoly P.relation p))
    (D_B : B → M)
    (hD_add : ∀ x y, D_B (x + y) = D_B x + D_B y)
    (hD_mul : ∀ x y, D_B (x * y) = ρ x • D_B y + ρ y • D_B x)
    (hD_alg : ∀ a : A, D_B (algebraMap A B a) = 0) :
    ∀ a b : B, ρ (d b) • D_B a = ρ (d a) • D_B b := by
  let : Algebra A K := (ρ.comp (algebraMap A B)).toAlgebra
  let : Algebra B K := ρ.toAlgebra
  let : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module A M := Module.compHom M (algebraMap A K)
  let : Module B M := Module.compHom M ρ
  let : IsScalarTower A B M :=
    ⟨fun a b m => by
      rw [Algebra.smul_def]
      change ρ (algebraMap A B a * b) • m = ρ (algebraMap A B a) • (ρ b • m)
      rw [map_mul, mul_smul]⟩
  let D_der : Derivation A B M :=
    { toFun := D_B
      map_add' := hD_add
      map_smul' := fun a b => by
        rw [Algebra.smul_def, hD_mul, hD_alg, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := by
        simpa using hD_alg 1
      leibniz' := fun x y => by
        change D_B (x * y) = ρ x • D_B y + ρ y • D_B x
        exact hD_mul x y }
  let v : Fin (n + 1) → M := fun j => D_B (P.val j)
  let Mmat : Fin n → Fin (n + 1) → K :=
    fun k j => ρ (aeval P.val (pderiv j (P.relation k)))
  have hrel : ∀ k : Fin n, ∑ j : Fin (n + 1), Mmat k j • v j = 0 := by
    intro k
    have h0 : aeval P.val (P.relation k) = 0 := P.aeval_val_relation k
    have h1 := derivation_aeval_eq_sum P.val D_der (P.relation k)
    rw [h0, map_zero] at h1
    exact h1.symm
  let Amat (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun r j => Fin.cons (α := fun _ => Fin (n + 1) → K) (Pi.single i (1 : K)) Mmat r j
  have hdet_eq : ∀ i : Fin (n + 1), ρ (d (P.val i)) = (Amat i).det := by
    intro i
    let φ : MvPolynomial (Fin (n + 1)) A →+* K := ρ.comp (aeval P.val).toRingHom
    have hXi : P.val i = aeval P.val (X i : MvPolynomial (Fin (n + 1)) A) := (aeval_X P.val i).symm
    rw [hXi, hd (X i : MvPolynomial (Fin (n + 1)) A)]
    change φ (jacPoly P.relation (X i)) = (Amat i).det
    rw [jacPoly]
    refine (φ.map_det _).trans ?_
    congr 1
    ext r j
    cases r using Fin.cases with
    | zero =>
      simp only [Matrix.of_apply, Fin.cons_zero, Amat, φ, AlgHom.toRingHom_eq_coe]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne (Ne.symm hji)]
    | succ k =>
      simp [Amat, Mmat, φ]
  have hpair : ∀ i l : Fin (n + 1), (Amat i).det • v l = (Amat l).det • v i := by
    intro i l
    have hadj : ∀ j : Fin (n + 1),
        ∑ r : Fin (n + 1), (Amat i).adjugate l r * (Amat i) r j =
          if l = j then (Amat i).det else 0 := by
      intro j
      have h := congrFun (congrFun (Matrix.adjugate_mul (Amat i)) l) j
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
    have hLHS : (Amat i).det • v l =
        ∑ r : Fin (n + 1), (Amat i).adjugate l r • ∑ j : Fin (n + 1), (Amat i) r j • v j := by
      calc (Amat i).det • v l
          = ∑ j : Fin (n + 1), (if l = j then (Amat i).det else 0) • v j := by
              simp [ite_smul]
        _ = ∑ j : Fin (n + 1), (∑ r : Fin (n + 1), (Amat i).adjugate l r * (Amat i) r j) • v j := by
              congr 1; ext j; rw [hadj j]
        _ = ∑ j : Fin (n + 1), ∑ r : Fin (n + 1), (Amat i).adjugate l r • ((Amat i) r j • v j) := by
              congr 1; ext j; rw [Finset.sum_smul]; congr 1; ext r; rw [mul_smul]
        _ = ∑ r : Fin (n + 1), ∑ j : Fin (n + 1), (Amat i).adjugate l r • ((Amat i) r j • v j) :=
              Finset.sum_comm
        _ = ∑ r : Fin (n + 1), (Amat i).adjugate l r • ∑ j : Fin (n + 1), (Amat i) r j • v j := by
              congr 1; ext r; rw [Finset.smul_sum]
    rw [hLHS, Fin.sum_univ_succ]
    have hsucc : ∑ k : Fin n,
        (Amat i).adjugate l k.succ • ∑ j : Fin (n + 1), (Amat i) k.succ j • v j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : ∑ j : Fin (n + 1), (Amat i) k.succ j • v j = 0 := hrel k
      rw [hk, smul_zero]
    rw [hsucc, add_zero]
    have hrow0 : ∑ j : Fin (n + 1), (Amat i) 0 j • v j = v i := by
      change ∑ j : Fin (n + 1), (Pi.single i (1 : K) : Fin (n + 1) → K) j • v j = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hrow0]
    congr 1
    rw [Matrix.adjugate_apply]
    congr 1
    ext r j
    cases r using Fin.cases with
    | zero => simp [Amat, Matrix.updateRow_self]
    | succ k => simp [Amat]
  intro a b
  obtain ⟨p, rfl⟩ := P.algebraMap_surjective a
  obtain ⟨q, rfl⟩ := P.algebraMap_surjective b
  rw [P.algebraMap_apply, P.algebraMap_apply]
  have hDa : D_B (aeval P.val p) = ∑ l : Fin (n + 1), ρ (aeval P.val (pderiv l p)) • v l :=
    derivation_aeval_eq_sum P.val D_der p
  have hDb : D_B (aeval P.val q) = ∑ j : Fin (n + 1), ρ (aeval P.val (pderiv j q)) • v j :=
    derivation_aeval_eq_sum P.val D_der q
  have hda : ρ (d (aeval P.val p)) = ∑ l : Fin (n + 1), ρ (aeval P.val (pderiv l p)) * (Amat l).det := by
    rw [derivation_aeval_eq_sum P.val d p, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_eq_mul, map_mul, hdet_eq l]
  have hdb : ρ (d (aeval P.val q)) = ∑ j : Fin (n + 1), ρ (aeval P.val (pderiv j q)) * (Amat j).det := by
    rw [derivation_aeval_eq_sum P.val d q, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_mul, map_mul, hdet_eq j]
  rw [hDa, hDb, hda, hdb, Finset.sum_smul, Finset.sum_smul]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  calc (ρ (aeval P.val (pderiv j q)) * (Amat j).det) • (ρ (aeval P.val (pderiv l p)) • v l)
      = (ρ (aeval P.val (pderiv j q)) * ρ (aeval P.val (pderiv l p))) • ((Amat j).det • v l) := by
          rw [mul_smul, smul_comm (Amat j).det, ← mul_smul]
    _ = (ρ (aeval P.val (pderiv l p)) * ρ (aeval P.val (pderiv j q))) • ((Amat l).det • v j) := by
          rw [hpair j l, mul_comm (ρ (aeval P.val (pderiv j q)))]
    _ = (ρ (aeval P.val (pderiv l p)) * (Amat l).det) • (ρ (aeval P.val (pderiv j q)) • v j) := by
          simp only [← mul_smul]
          congr 1
          ring

end JacobianProportionality

/-! ### Block 5: Non-vanishing of `d` via `FormallyUnramified` and unique generator `ϑ` -/

section MainHelper

lemma exists_unique_local_generator
    {E : Type} [Field E] [NumberField E]
    (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of (NumberField.RingOfIntegers E))) (i : C ⟶ X)
    (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers E) E))))
    [Flat f]
    (U : X.Opens) (δ : Γ(X, U) → Γ(X, U))
    (V : (Spec (.of (NumberField.RingOfIntegers E))).Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUne : U ≠ ⊥)
    (d : letI := (f.appLE V U hUV).hom.toAlgebra; Derivation Γ(Spec (.of (NumberField.RingOfIntegers E)), V) Γ(X, U) Γ(X, U))
    (hd_eq : ∀ a, d a = δ a)
    (n : ℕ)
    (P : letI := (f.appLE V U hUV).hom.toAlgebra; Algebra.Presentation Γ(Spec (.of (NumberField.RingOfIntegers E)), V) Γ(X, U) (Fin (n + 1)) (Fin n))
    (hd_jac : letI := (f.appLE V U hUV).hom.toAlgebra; ∀ p, d (aeval P.val p) = aeval P.val (jacPoly P.relation p))
    (hnodal : letI := (f.appLE V U hUV).hom.toAlgebra; Algebra.FormallyUnramified Γ(Spec (.of (NumberField.RingOfIntegers E)), V) (Γ(X, U) ⧸ Ideal.span (Set.range d))) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra E C.functionField :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
    ∃ h : genericPoint C ∈ i ⁻¹ᵁ U,
      Function.Injective (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom ∧
      ∃! ϑ : Ω[C.functionField⁄E],
        ∀ a : Γ(X, U),
          D E C.functionField ((i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom a) =
            (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) h).hom (δ a) • ϑ := by
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appTop ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom).toAlgebra
  let R := NumberField.RingOfIntegers E
  obtain ⟨hVtop, hAff_iU, hinj_iapp, hgen, ⟨eAlg⟩⟩ :=
    pullback_affine_pushout_data (E := E) (R := R) t f i sq U V hUV hU hV hUne
  let ρ : Γ(X, U) →+* C.functionField :=
    (i.app U ≫ C.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C) hgen).hom
  have hinj_ρ : Function.Injective ρ :=
    (germ_injective_of_isIntegral C (genericPoint C) hgen).comp hinj_iapp
  refine ⟨hgen, hinj_ρ, ?_⟩
  let A := Γ(Spec (.of R), V)
  let B := Γ(X, U)
  let : Algebra A B := (f.appLE V U hUV).hom.toAlgebra
  have hprop : ∀ a b : B, ρ (d b) • D E C.functionField (ρ a) = ρ (d a) • D E C.functionField (ρ b) := by
    apply jacobian_proportional (A := A) (B := B) (K := C.functionField) (M := Ω[C.functionField⁄E])
      ρ P d hd_jac (fun b => D E C.functionField (ρ b))
    · intro x y; rw [map_add, map_add]
    · intro x y; rw [map_mul, Derivation.leibniz]
    · intro a
      have hcompat := res_comp_appLE_eq (E := E) (R := R) t f i sq U V hUV hVtop hgen a
      change D E C.functionField (ρ ((f.appLE V U hUV).hom a)) = 0
      rw [hcompat, Derivation.map_algebraMap]
  have hex_ne : ∃ a₀ : B, ρ (d a₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hd0 : ∀ a : B, d a = 0 := fun a => hinj_ρ ((hall a).trans (map_zero ρ).symm)
    have hspan : Ideal.span (Set.range d) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨a, rfl⟩
      exact hd0 a
    have hquot : B ≃ₐ[A] (B ⧸ Ideal.span (Set.range d)) := by
      refine AlgEquiv.ofBijective (Ideal.Quotient.mkₐ A (Ideal.span (Set.range d))) ⟨?_, Ideal.Quotient.mk_surjective⟩
      intro x y hxy
      have hsub : x - y ∈ Ideal.span (Set.range d) := Ideal.Quotient.eq.mp hxy
      rw [hspan, Ideal.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    have : Algebra.FormallyUnramified A B :=
      Algebra.FormallyUnramified.of_equiv hquot.symm
    let : Algebra A E :=
      (((baseMap R E).appLE V ⊤ hVtop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
    let : Algebra E Γ(C, i ⁻¹ᵁ U) :=
      (((Scheme.ΓSpecIso (.of E)).inv ≫ t.appLE ⊤ (i ⁻¹ᵁ U) (by simp)).hom).toAlgebra
    have : Algebra.FormallyUnramified E (E ⊗[A] B) :=
      Algebra.FormallyUnramified.base_change E
    have : Algebra.FormallyUnramified E Γ(C, i ⁻¹ᵁ U) :=
      Algebra.FormallyUnramified.of_equiv eAlg
    have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨genericPoint C, hgen⟩⟩
    have : IsFractionRing Γ(C, i ⁻¹ᵁ U) C.functionField :=
      functionField_isFractionRing_of_isAffineOpen (X := C) (i ⁻¹ᵁ U) hAff_iU
    have : IsScalarTower E Γ(C, i ⁻¹ᵁ U) C.functionField :=
      IsScalarTower.of_algebraMap_eq fun e => (germ_comp_tAppLE_eq t i U hgen e).symm
    have : Algebra.FormallyUnramified Γ(C, i ⁻¹ᵁ U) C.functionField :=
      Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors Γ(C, i ⁻¹ᵁ U))
    have : Algebra.FormallyUnramified E C.functionField :=
      Algebra.FormallyUnramified.comp E Γ(C, i ⁻¹ᵁ U) C.functionField
    have : Subsingleton Ω[C.functionField⁄E] := inferInstance
    have : Nontrivial Ω[C.functionField⁄E] :=
      nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one t
    exact false_of_nontrivial_of_subsingleton Ω[C.functionField⁄E]
  obtain ⟨a₀, ha₀⟩ := hex_ne
  refine ⟨(ρ (d a₀))⁻¹ • D E C.functionField (ρ a₀), ?_, ?_⟩
  · intro a
    rw [← hd_eq a, smul_comm, ← hprop a a₀, inv_smul_smul₀ ha₀]
  · intro ϑ' hϑ'
    have h0 := hϑ' a₀
    rw [← hd_eq a₀] at h0
    calc ϑ' = (ρ (d a₀))⁻¹ • (ρ (d a₀) • ϑ') := (inv_smul_smul₀ ha₀ ϑ').symm
      _ = (ρ (d a₀))⁻¹ • D E C.functionField (ρ a₀) := by rw [h0]

end MainHelper

end

end ParshinLocalGenHelper

theorem Conjectures.JoshiAbc.AlpogeParshinLocalGenerator : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let ints := (fun (E : Type) [Field E] => NumberField.RingOfIntegers E);
let alg := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (t : C ⟶ AlgebraicGeometry.Spec (.of E)) => ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra);
let res := (fun {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) => (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom);
(∀ (E : Type) [Field E] [NumberField E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra E C.functionField := alg t; model t f i → 0 < m → (∀ U δ, chart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (res i U h) ∧ ∃! ϑ : KaehlerDifferential E C.functionField, ∀ a, KaehlerDifferential.D E C.functionField (res i U h a) = res i U h (δ a) • ϑ))) := by
  intro jac sec pre chart model ints alg res E _ _ C t _ _ _ X f i m hmodel _ U δ hchart hUne
  rcases hmodel with ⟨sq, _, hflat, _, _⟩
  let : AlgebraicGeometry.Flat f := hflat
  rcases hchart with ⟨V, hUV, hU, hV, d, hd_eq, ⟨n, P, hd_jac⟩, hnodal⟩
  exact ParshinLocalGenHelper.exists_unique_local_generator C t X f i sq U δ V hUV hU hV hUne
    d hd_eq n P hd_jac hnodal
