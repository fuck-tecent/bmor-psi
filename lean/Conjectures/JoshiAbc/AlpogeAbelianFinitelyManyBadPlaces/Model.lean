import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AbelianBadPlaces

/-- Coordinates of a point `Spec B ⟶ X` landing in an open `U`. -/
noncomputable def coord {B : CommRingCat.{0}} {X : Scheme.{0}} (f : Spec B ⟶ X) (U : X.Opens)
    (h : f ⁻¹ᵁ U = ⊤) : Γ(X, U) ⟶ B :=
  f.appLE U ⊤ h.ge ≫ (Scheme.ΓSpecIso B).hom

theorem point_eq {B : CommRingCat.{0}} {X : Scheme.{0}} (f : Spec B ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (h : f ⁻¹ᵁ U = ⊤) : Spec.map (coord f U h) ≫ hU.fromSpec = f := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top _) h.ge
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  rw [coord, Spec.map_comp, Category.assoc, this, ← Spec.map_comp_assoc, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem coord_injective {B : CommRingCat.{0}} {X : Scheme.{0}} {f g : Spec B ⟶ X} {U : X.Opens}
    (hU : IsAffineOpen U) (hf : f ⁻¹ᵁ U = ⊤) (hg : g ⁻¹ᵁ U = ⊤)
    (e : coord f U hf = coord g U hg) : f = g := by
  rw [← point_eq f hU hf, ← point_eq g hU hg, e]

theorem preimage_fromSpec_comp {B : CommRingCat.{0}} {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (φ : Γ(X, U) ⟶ B) : (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤ := by
  rw [Scheme.Hom.comp_preimage, IsAffineOpen.fromSpec_preimage_self]
  rfl

theorem coord_fromSpec {B : CommRingCat.{0}} {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (φ : Γ(X, U) ⟶ B) :
    coord (Spec.map φ ≫ hU.fromSpec) U (preimage_fromSpec_comp hU φ) = φ := by
  have h := point_eq (Spec.map φ ≫ hU.fromSpec) hU (preimage_fromSpec_comp hU φ)
  have h2 := (cancel_mono hU.fromSpec).mp h
  exact Spec.map_injective h2

theorem coord_comp {B : CommRingCat.{0}} {X Y : Scheme.{0}} (f : Spec B ⟶ X) (g : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hle : U ≤ g ⁻¹ᵁ V) (hf : f ⁻¹ᵁ U = ⊤)
    (hfg : (f ≫ g) ⁻¹ᵁ V = ⊤) :
    coord (f ≫ g) V hfg = g.appLE V U hle ≫ coord f U hf := by
  simp only [coord]
  rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]

theorem coord_SpecMap {B B' : CommRingCat.{0}} {X : Scheme.{0}} (ψ : B ⟶ B') (f : Spec B ⟶ X)
    {U : X.Opens} (hf : f ⁻¹ᵁ U = ⊤) (hψ : (Spec.map ψ ≫ f) ⁻¹ᵁ U = ⊤) :
    coord (Spec.map ψ ≫ f) U hψ = coord f U hf ≫ ψ := by
  have hle : (⊤ : (Spec B').Opens) ≤ Spec.map ψ ⁻¹ᵁ ⊤ := le_top
  rw [coord_comp (Spec.map ψ) f hf.ge (by rfl) hψ]
  simp only [coord, Category.assoc]
  congr 1
  rw [← Scheme.ΓSpecIso_naturality]
  rfl

end AbelianBadPlaces

namespace AbelianBadPlaces
theorem sq_zero_mul {B : Type} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥) {a b : B}
    (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have : a * b ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha hb
  rw [hI] at this
  exact (Submodule.mem_bot B).mp this

/-- The ring hom `ζ - χ₁ - χ₂ + 2 ζ₀` attached to three first order deformations of `ζ₀`. -/
def deform {w B : Type} [CommRing w] [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ζ₀ ζ χ₁ χ₂ : w →+* B) (h : ∀ x, ζ x - ζ₀ x ∈ I) (h₁ : ∀ x, χ₁ x - ζ₀ x ∈ I)
    (h₂ : ∀ x, χ₂ x - ζ₀ x ∈ I) : w →+* B where
  toFun x := ζ x - χ₁ x - χ₂ x + 2 * ζ₀ x
  map_one' := by simp; ring
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring
  map_mul' x y := by
    have e1 := sq_zero_mul I hI (h x) (h y)
    have e2 := sq_zero_mul I hI (h₁ x) (h₁ y)
    have e3 := sq_zero_mul I hI (h₂ x) (h₂ y)
    have hE : ∀ z, ζ z - χ₁ z - χ₂ z + ζ₀ z ∈ I := fun z => by
      have := I.sub_mem (I.sub_mem (h z) (h₁ z)) (h₂ z)
      convert this using 1; ring
    have e4 := sq_zero_mul I hI (hE x) (hE y)
    simp only [map_mul]
    linear_combination e1 - e2 - e3 - e4

end AbelianBadPlaces

namespace AbelianBadPlaces

theorem coord_congr {B : CommRingCat.{0}} {X : Scheme.{0}} {f g : Spec B ⟶ X} {U : X.Opens}
    (e : f = g) (hf : f ⁻¹ᵁ U = ⊤) (hg : g ⁻¹ᵁ U = ⊤) : coord f U hf = coord g U hg := by
  subst e; rfl

theorem preimage_comp_top {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {V : Z.Opens}
    (h : g ⁻¹ᵁ V = ⊤) : (f ≫ g) ⁻¹ᵁ V = ⊤ := by
  rw [Scheme.Hom.comp_preimage, h]; rfl

theorem preimage_comp_top_of_le {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {W : Y.Opens}
    {V : Z.Opens} (hf : f ⁻¹ᵁ W = ⊤) (hle : W ≤ g ⁻¹ᵁ V) : (f ≫ g) ⁻¹ᵁ V = ⊤ := by
  rw [Scheme.Hom.comp_preimage, eq_top_iff, ← hf]
  exact (TopologicalSpace.Opens.map f.base).monotone hle

theorem quot_surjective {B : CommRingCat.{0}} (I : Ideal B) (hI : I ^ 2 = ⊥) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  intro x
  have hx : x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    intro a ha
    have h2 : a * a ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha ha
    rw [hI] at h2
    have h3 : a * a ∈ x.asIdeal := by
      rw [(Submodule.mem_bot _).mp h2]; exact x.asIdeal.zero_mem
    exact (x.isPrime.mem_or_mem h3).elim id id
  exact hx

theorem preimage_top_of_comp_eq {B B' : CommRingCat.{0}} {X : Scheme.{0}}
    (ι : Spec B' ⟶ Spec B) (hι : Function.Surjective ι) {a b : Spec B ⟶ X}
    (h : ι ≫ a = ι ≫ b) {V : X.Opens} (hb : b ⁻¹ᵁ V = ⊤) : a ⁻¹ᵁ V = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hι x
  have e : a (ι y) = b (ι y) := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  have hy : ι y ∈ b ⁻¹ᵁ V := by rw [hb]; trivial
  change a (ι y) ∈ V
  rw [e]
  exact hy

theorem coord_sub_mem {B : CommRingCat.{0}} (I : Ideal B) {X : Scheme.{0}} {a b : Spec B ⟶ X}
    {V : X.Opens} (ha : a ⁻¹ᵁ V = ⊤) (hb : b ⁻¹ᵁ V = ⊤)
    (h : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ a =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ b) (x : Γ(X, V)) :
    (coord a V ha).hom x - (coord b V hb).hom x ∈ I := by
  have e1 := coord_SpecMap (CommRingCat.ofHom (Ideal.Quotient.mk I)) a ha
    (preimage_comp_top _ _ ha)
  have e2 := coord_SpecMap (CommRingCat.ofHom (Ideal.Quotient.mk I)) b hb
    (preimage_comp_top _ _ hb)
  have e3 := coord_congr (U := V) h (preimage_comp_top _ _ ha) (preimage_comp_top _ _ hb)
  rw [e1, e2] at e3
  have e4 := congrArg (fun φ => φ.hom x) e3
  simp only at e4
  rw [← Ideal.Quotient.eq]
  exact e4

section Kernel

variable {S : Scheme.{0}} {G : Scheme.{0}} (p : G ⟶ S) (η : S ⟶ G)
  (μ : pullback p p ⟶ G)

theorem coord_fst_lift {B : CommRingCat.{0}} {U : G.Opens} {W : (pullback p p).Opens}
    (hW1 : W ≤ pullback.fst p p ⁻¹ᵁ U) (x y : Spec B ⟶ G) (h : x ≫ p = y ≫ p)
    (hP : pullback.lift x y h ⁻¹ᵁ W = ⊤) (hx : x ⁻¹ᵁ U = ⊤) :
    (pullback.fst p p).appLE U W hW1 ≫ coord (pullback.lift x y h) W hP = coord x U hx := by
  rw [← coord_comp _ _ hW1 hP (preimage_comp_top_of_le _ _ hP hW1)]
  exact coord_congr (pullback.lift_fst _ _ _) _ _

theorem coord_snd_lift {B : CommRingCat.{0}} {U : G.Opens} {W : (pullback p p).Opens}
    (hW2 : W ≤ pullback.snd p p ⁻¹ᵁ U) (x y : Spec B ⟶ G) (h : x ≫ p = y ≫ p)
    (hP : pullback.lift x y h ⁻¹ᵁ W = ⊤) (hy : y ⁻¹ᵁ U = ⊤) :
    (pullback.snd p p).appLE U W hW2 ≫ coord (pullback.lift x y h) W hP = coord y U hy := by
  rw [← coord_comp _ _ hW2 hP (preimage_comp_top_of_le _ _ hP hW2)]
  exact coord_congr (pullback.lift_snd _ _ _) _ _

/-- Additivity of coordinates on the kernel of reduction modulo a square zero ideal. -/
theorem kernel_add (hη : η ≫ p = 𝟙 _)
    (hr : ∀ {T : Scheme.{0}} (x y : T ⟶ G) (h : x ≫ p = y ≫ p), y = x ≫ p ≫ η →
      pullback.lift x y h ≫ μ = x)
    (hl : ∀ {T : Scheme.{0}} (x y : T ⟶ G) (h : x ≫ p = y ≫ p), x = y ≫ p ≫ η →
      pullback.lift x y h ≫ μ = y)
    {U : G.Opens} (hU : IsAffineOpen U) {W : (pullback p p).Opens} (hW : IsAffineOpen W)
    (hWμ : W ≤ μ ⁻¹ᵁ U) (hW1 : W ≤ pullback.fst p p ⁻¹ᵁ U) (hW2 : W ≤ pullback.snd p p ⁻¹ᵁ U)
    {B : CommRingCat.{0}} (I : Ideal B) (hI : I ^ 2 = ⊥) (t : Spec B ⟶ S)
    (hWt : (t ≫ pullback.lift η η rfl) ⁻¹ᵁ W = ⊤)
    (z₁ z₂ : Spec B ⟶ G) (hz₁ : z₁ ≫ p = t) (hz₂ : z₂ ≫ p = t)
    (h₁ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z₁ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t ≫ η)
    (h₂ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z₂ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t ≫ η)
    (h12 : (pullback.lift z₁ z₂ (hz₁.trans hz₂.symm) ≫ μ) ⁻¹ᵁ U = ⊤)
    (he : (t ≫ η) ⁻¹ᵁ U = ⊤) (hu₁ : z₁ ⁻¹ᵁ U = ⊤) (hu₂ : z₂ ⁻¹ᵁ U = ⊤) (a : Γ(G, U)) :
    (coord (pullback.lift z₁ z₂ (hz₁.trans hz₂.symm) ≫ μ) U h12).hom a +
      (coord (t ≫ η) U he).hom a = (coord z₁ U hu₁).hom a + (coord z₂ U hu₂).hom a := by
  set ι₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hsurj : Function.Surjective ι₀ := quot_surjective I hI
  set e := t ≫ η with he_def
  have hep : e ≫ p = t := by rw [he_def, Category.assoc, hη, Category.comp_id]
  have hee : ι₀ ≫ e = ι₀ ≫ t ≫ η := rfl
  -- the four points of the fibre product
  have k12 : z₁ ≫ p = z₂ ≫ p := hz₁.trans hz₂.symm
  have k1e : z₁ ≫ p = e ≫ p := hz₁.trans hep.symm
  have ke2 : e ≫ p = z₂ ≫ p := hep.trans hz₂.symm
  have kee : e ≫ p = e ≫ p := rfl
  have hbase := hWt
  have red : ∀ (x y : Spec B ⟶ G) (k : x ≫ p = y ≫ p), ι₀ ≫ x = ι₀ ≫ t ≫ η →
      ι₀ ≫ y = ι₀ ≫ t ≫ η → ι₀ ≫ pullback.lift x y k = ι₀ ≫ t ≫ pullback.lift η η rfl := by
    intro x y k hx hy
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]; exact hx
    · simp only [Category.assoc, pullback.lift_snd]; exact hy
  have hP : ∀ (x y : Spec B ⟶ G) (k : x ≫ p = y ≫ p), ι₀ ≫ x = ι₀ ≫ t ≫ η →
      ι₀ ≫ y = ι₀ ≫ t ≫ η → pullback.lift x y k ⁻¹ᵁ W = ⊤ := fun x y k hx hy =>
    preimage_top_of_comp_eq ι₀ hsurj ((red x y k hx hy).trans (Category.assoc _ _ _).symm) hbase
  have p12 := hP z₁ z₂ k12 h₁ h₂
  have p1e := hP z₁ e k1e h₁ hee
  have pe2 := hP e z₂ ke2 hee h₂
  have pee := hP e e kee hee hee
  set ζ := (coord (pullback.lift z₁ z₂ k12) W p12).hom
  set χ₁ := (coord (pullback.lift z₁ e k1e) W p1e).hom
  set χ₂ := (coord (pullback.lift e z₂ ke2) W pe2).hom
  set ζ₀ := (coord (pullback.lift e e kee) W pee).hom
  have md : ∀ (x y : Spec B ⟶ G) (k : x ≫ p = y ≫ p) (hx : ι₀ ≫ x = ι₀ ≫ t ≫ η)
      (hy : ι₀ ≫ y = ι₀ ≫ t ≫ η) (w : Γ(pullback p p, W)),
      (coord (pullback.lift x y k) W (hP x y k hx hy)).hom w - ζ₀ w ∈ I := by
    intro x y k hx hy w
    apply coord_sub_mem
    rw [red x y k hx hy, red e e kee hee hee]
  let d := deform I hI ζ₀ ζ χ₁ χ₂ (md z₁ z₂ k12 h₁ h₂) (md z₁ e k1e h₁ hee) (md e z₂ ke2 hee h₂)
  let dp := Spec.map (CommRingCat.ofHom d) ≫ hW.fromSpec
  have hdp : dp ⁻¹ᵁ W = ⊤ := preimage_fromSpec_comp hW _
  have cdp : coord dp W hdp = CommRingCat.ofHom d := coord_fromSpec hW _
  -- the deformation point is the unit pair
  have hdpe : dp = pullback.lift e e kee := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply coord_injective hU (preimage_comp_top_of_le _ _ hdp hW1) he
      rw [coord_comp _ _ hW1 hdp, cdp]
      ext a
      have c1 := congrArg (fun φ => φ.hom a) (coord_fst_lift p hW1 z₁ z₂ k12 p12 hu₁)
      have c2 := congrArg (fun φ => φ.hom a) (coord_fst_lift p hW1 z₁ e k1e p1e hu₁)
      have c3 := congrArg (fun φ => φ.hom a) (coord_fst_lift p hW1 e z₂ ke2 pe2 he)
      have c4 := congrArg (fun φ => φ.hom a) (coord_fst_lift p hW1 e e kee pee he)
      simp only [CommRingCat.comp_apply] at c1 c2 c3 c4
      simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom]
      change ζ _ - χ₁ _ - χ₂ _ + 2 * ζ₀ _ = _
      rw [c1, c2, c3, c4]; ring
    · rw [pullback.lift_snd]
      apply coord_injective hU (preimage_comp_top_of_le _ _ hdp hW2) he
      rw [coord_comp _ _ hW2 hdp, cdp]
      ext a
      have c1 := congrArg (fun φ => φ.hom a) (coord_snd_lift p hW2 z₁ z₂ k12 p12 hu₂)
      have c2 := congrArg (fun φ => φ.hom a) (coord_snd_lift p hW2 z₁ e k1e p1e he)
      have c3 := congrArg (fun φ => φ.hom a) (coord_snd_lift p hW2 e z₂ ke2 pe2 hu₂)
      have c4 := congrArg (fun φ => φ.hom a) (coord_snd_lift p hW2 e e kee pee he)
      simp only [CommRingCat.comp_apply] at c1 c2 c3 c4
      simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom]
      change ζ _ - χ₁ _ - χ₂ _ + 2 * ζ₀ _ = _
      rw [c1, c2, c3, c4]; ring
  have hd : ∀ w, d w = ζ₀ w := by
    intro w
    have := congrArg (fun φ => φ.hom w) ((cdp.symm.trans (coord_congr hdpe hdp pee)))
    simpa using this
  -- push through the multiplication
  have mu : ∀ (x y : Spec B ⟶ G) (k : x ≫ p = y ≫ p) (hx : ι₀ ≫ x = ι₀ ≫ t ≫ η)
      (hy : ι₀ ≫ y = ι₀ ≫ t ≫ η) (hm : (pullback.lift x y k ≫ μ) ⁻¹ᵁ U = ⊤),
      (coord (pullback.lift x y k) W (hP x y k hx hy)).hom (μ.appLE U W hWμ a) =
        (coord (pullback.lift x y k ≫ μ) U hm).hom a := by
    intro x y k hx hy hm
    rw [coord_comp _ _ hWμ (hP x y k hx hy) hm]
    rfl
  have m12 := mu z₁ z₂ k12 h₁ h₂ h12
  have m1e := mu z₁ e k1e h₁ hee (by rw [hr z₁ e k1e (by rw [← Category.assoc, hz₁])]; exact hu₁)
  have me2 := mu e z₂ ke2 hee h₂ (by rw [hl e z₂ ke2 (by rw [← Category.assoc, hz₂])]; exact hu₂)
  have mee := mu e e kee hee hee (by rw [hr e e kee (by rw [← Category.assoc, hep])]; exact he)
  rw [coord_congr (hr z₁ e k1e (by rw [← Category.assoc, hz₁])) _ hu₁] at m1e
  rw [coord_congr (hl e z₂ ke2 (by rw [← Category.assoc, hz₂])) _ hu₂] at me2
  rw [coord_congr (hr e e kee (by rw [← Category.assoc, hep])) _ he] at mee
  have key := hd (μ.appLE U W hWμ a)
  change ζ _ - χ₁ _ - χ₂ _ + 2 * ζ₀ _ = ζ₀ _ at key
  change ζ _ = _ at m12
  change χ₁ _ = _ at m1e
  change χ₂ _ = _ at me2
  change ζ₀ _ = _ at mee
  rw [m12, m1e, me2, mee] at key
  linear_combination key

/-- S3b, raw form: a point of the kernel of reduction modulo a square zero ideal whose
n-th power is trivial is trivial when n is invertible. -/
theorem kernel_pow (hη : η ≫ p = 𝟙 _)
    (hr : ∀ {T : Scheme.{0}} (x y : T ⟶ G) (h : x ≫ p = y ≫ p), y = x ≫ p ≫ η →
      pullback.lift x y h ≫ μ = x)
    (hl : ∀ {T : Scheme.{0}} (x y : T ⟶ G) (h : x ≫ p = y ≫ p), x = y ≫ p ≫ η →
      pullback.lift x y h ≫ μ = y)
    {U : G.Opens} (hU : IsAffineOpen U)
    {W : (pullback p p).Opens} (hW : IsAffineOpen W)
    (hWμ : W ≤ μ ⁻¹ᵁ U) (hW1 : W ≤ pullback.fst p p ⁻¹ᵁ U) (hW2 : W ≤ pullback.snd p p ⁻¹ᵁ U)
    {B : CommRingCat.{0}} (I : Ideal B) (hI : I ^ 2 = ⊥) (t : Spec B ⟶ S)
    (he : (t ≫ η) ⁻¹ᵁ U = ⊤) (hWt : (t ≫ pullback.lift η η rfl) ⁻¹ᵁ W = ⊤)
    (z : Spec B ⟶ G) (hz : z ≫ p = t)
    (h0 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t ≫ η)
    (w : ℕ → (Spec B ⟶ G)) (hw0 : w 0 = t ≫ η) (hwp : ∀ k, w k ≫ p = t)
    (hws : ∀ k, w (k + 1) = pullback.lift (w k) z ((hwp k).trans hz.symm) ≫ μ)
    (n : ℕ) (hn : IsUnit (n : B)) (hwn : w n = t ≫ η) : z = t ≫ η := by
  set ι₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hsurj : Function.Surjective ι₀ := quot_surjective I hI
  have hzU : z ⁻¹ᵁ U = ⊤ := preimage_top_of_comp_eq ι₀ hsurj h0 he
  have hηη : pullback.lift η η rfl ≫ μ = η := hr η η rfl (by rw [← Category.assoc, hη, Category.id_comp])
  have mulred : ∀ (x y : Spec B ⟶ G) (k : x ≫ p = y ≫ p), ι₀ ≫ x = ι₀ ≫ t ≫ η →
      ι₀ ≫ y = ι₀ ≫ t ≫ η → ι₀ ≫ pullback.lift x y k ≫ μ = ι₀ ≫ t ≫ η := by
    intro x y k hx hy
    have : ι₀ ≫ pullback.lift x y k = ι₀ ≫ t ≫ pullback.lift η η rfl := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]; exact hx
      · simp only [Category.assoc, pullback.lift_snd]; exact hy
    rw [← Category.assoc, this, Category.assoc, Category.assoc, hηη]
  have claim : ∀ k, ι₀ ≫ w k = ι₀ ≫ t ≫ η ∧ ∃ hk : w k ⁻¹ᵁ U = ⊤, ∀ a,
      (coord (w k) U hk).hom a = (coord (t ≫ η) U he).hom a +
        (k : B) * ((coord z U hzU).hom a - (coord (t ≫ η) U he).hom a) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [hw0], by rw [hw0]; exact he, fun a => ?_⟩
      rw [coord_congr hw0 _ he]
      simp
    | succ k ih =>
      obtain ⟨hk0, hkU, hkc⟩ := ih
      have hred : ι₀ ≫ w (k + 1) = ι₀ ≫ t ≫ η := by
        rw [hws k]; exact mulred _ _ _ hk0 h0
      have hk1 : w (k + 1) ⁻¹ᵁ U = ⊤ := preimage_top_of_comp_eq ι₀ hsurj hred he
      refine ⟨hred, hk1, fun a => ?_⟩
      have hm : (pullback.lift (w k) z ((hwp k).trans hz.symm) ≫ μ) ⁻¹ᵁ U = ⊤ := by
        rw [← hws k]; exact hk1
      have ka := kernel_add p η μ hη hr hl hU hW hWμ hW1 hW2 I hI t hWt (w k) z (hwp k) hz
        hk0 h0 hm he hkU hzU a
      rw [← coord_congr (hws k) hk1 hm] at ka
      rw [hkc a] at ka
      push_cast
      linear_combination ka
  obtain ⟨_, hnU, hnc⟩ := claim n
  apply coord_injective hU hzU he
  ext a
  have h1 := hnc a
  rw [coord_congr hwn hnU he] at h1
  have h2 : (n : B) * ((coord z U hzU).hom a - (coord (t ≫ η) U he).hom a) = 0 := by
    linear_combination -h1
  exact sub_eq_zero.mp ((hn.mul_right_eq_zero).mp h2)

theorem lift_precomp {X Y Z T T' : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (j : T' ⟶ T)
    (x : T ⟶ X) (y : T ⟶ Y) (h : x ≫ f = y ≫ g) :
    j ≫ pullback.lift x y h = pullback.lift (j ≫ x) (j ≫ y)
      (by rw [Category.assoc, Category.assoc, h]) := by
  apply pullback.hom_ext <;> simp

/-- S3b without choosing affine opens: the kernel statement over an arbitrary base. -/
theorem kernel_pow_glob (hη : η ≫ p = 𝟙 _)
    (hr : ∀ {T : Scheme.{0}} (x y : T ⟶ G) (h : x ≫ p = y ≫ p), y = x ≫ p ≫ η →
      pullback.lift x y h ≫ μ = x)
    (hl : ∀ {T : Scheme.{0}} (x y : T ⟶ G) (h : x ≫ p = y ≫ p), x = y ≫ p ≫ η →
      pullback.lift x y h ≫ μ = y)
    {B : CommRingCat.{0}} (I : Ideal B) (hI : I ^ 2 = ⊥) (t : Spec B ⟶ S)
    (z : Spec B ⟶ G) (hz : z ≫ p = t)
    (h0 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t ≫ η)
    (w : ℕ → (Spec B ⟶ G)) (hw0 : w 0 = t ≫ η) (hwp : ∀ k, w k ≫ p = t)
    (hws : ∀ k, w (k + 1) = pullback.lift (w k) z ((hwp k).trans hz.symm) ≫ μ)
    (n : ℕ) (hn : IsUnit (n : B)) (hwn : w n = t ≫ η) : z = t ≫ η := by
  have hηη : pullback.lift η η rfl ≫ μ = η := hr η η rfl (by rw [← Category.assoc, hη, Category.id_comp])
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    G.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (η (t x))) isOpen_univ
  let O := μ ⁻¹ᵁ U ⊓ pullback.fst p p ⁻¹ᵁ U ⊓ pullback.snd p p ⁻¹ᵁ U
  have hyO : pullback.lift η η rfl (t x) ∈ O := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (pullback.lift η η rfl ≫ μ) (t x) ∈ U
      rw [hηη]; exact hxU
    · change (pullback.lift η η rfl ≫ pullback.fst p p) (t x) ∈ U
      rw [pullback.lift_fst]; exact hxU
    · change (pullback.lift η η rfl ≫ pullback.snd p p) (t x) ∈ U
      rw [pullback.lift_snd]; exact hxU
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
    (pullback p p).isBasis_affineOpens.exists_subset_of_mem_open hyO O.isOpen
  have hWO : W ≤ O := hWO
  let V := (t ≫ η) ⁻¹ᵁ U ⊓ (t ≫ pullback.lift η η rfl) ⁻¹ᵁ W
  have hxV : x ∈ V := ⟨hxU, hxW⟩
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfV⟩ :=
    (PrimeSpectrum.isBasis_basic_opens (R := B)).exists_subset_of_mem_open hxV V.isOpen
  let j := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f)))
  have hjr : j.opensRange = PrimeSpectrum.basicOpen f := Scheme.Hom.opensRange_localizationAway f
  refine ⟨j.opensRange, by rw [hjr]; exact hxf, ?_⟩
  rw [← cancel_epi j.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
    Scheme.Hom.isoOpensRange_hom_ι_assoc]
  have hjV : ∀ {Y : Scheme.{0}} (g : Spec B ⟶ Y) (Q : Y.Opens), V ≤ g ⁻¹ᵁ Q →
      (j ≫ g) ⁻¹ᵁ Q = ⊤ := by
    intro Y g Q hQ
    rw [eq_top_iff]
    intro y _
    have : j y ∈ j.opensRange := ⟨y, rfl⟩
    rw [hjr] at this
    exact hQ (hfV this)
  let B' := CommRingCat.of (Localization.Away f)
  let I' : Ideal B' := I.map (algebraMap B (Localization.Away f))
  have hI' : I' ^ 2 = ⊥ := by
    change (I.map (algebraMap B (Localization.Away f))) ^ 2 = ⊥
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  let ψ := Ideal.quotientMap I' (algebraMap B (Localization.Away f)) Ideal.le_comap_map
  have hψ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I')) ≫ j =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hwp' : ∀ k, (j ≫ w k) ≫ p = j ≫ t := fun k => by rw [Category.assoc, hwp k]
  have hz' : (j ≫ z) ≫ p = j ≫ t := by rw [Category.assoc, hz]
  refine kernel_pow p η μ hη hr hl hU hW (hWO.trans (inf_le_left.trans inf_le_left))
    (hWO.trans (inf_le_left.trans inf_le_right)) (hWO.trans inf_le_right) I' hI' (j ≫ t)
    (by rw [Category.assoc]; exact hjV _ _ inf_le_left)
    (by rw [Category.assoc]; exact hjV _ _ inf_le_right) (j ≫ z) hz' ?_
    (fun k => j ≫ w k) (by rw [hw0, Category.assoc]) hwp' ?_ n ?_ (by rw [hwn, Category.assoc])
  · rw [← Category.assoc, hψ, Category.assoc, h0, Category.assoc, ← Category.assoc _ j, hψ]
    simp only [Category.assoc]
  · intro k
    rw [hws k, ← Category.assoc, lift_precomp]
  · have := hn.map (algebraMap B (Localization.Away f))
    simpa using this

end Kernel

end AbelianBadPlaces

namespace AbelianBadPlaces

section OverGrp

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S : Scheme.{0}} (G : Over S) [GrpObj G]

theorem over_one_left {T : Over S} : (1 : T ⟶ G).left = T.hom ≫ η[G].left := rfl

theorem over_mul_left {T : Over S} (f g : T ⟶ G) :
    (f * g).left = pullback.lift f.left g.left (f.w.trans g.w.symm) ≫ μ[G].left := rfl

theorem over_hη : η[G].left ≫ G.hom = 𝟙 S := by
  simpa using Over.w η[G]

theorem over_hr {T : Scheme.{0}} (x y : T ⟶ G.left) (h : x ≫ G.hom = y ≫ G.hom)
    (hy : y = x ≫ G.hom ≫ η[G].left) : pullback.lift x y h ≫ μ[G].left = x := by
  let X : Over.mk (x ≫ G.hom) ⟶ G := Over.homMk x rfl
  let Y : Over.mk (x ≫ G.hom) ⟶ G := Over.homMk y h.symm
  have hY : Y = 1 := by
    ext
    rw [over_one_left]
    simp [Y, hy]
  have := congrArg Over.Hom.left (show X * Y = X by rw [hY, MulOneClass.mul_one])
  rw [over_mul_left] at this
  exact this

theorem over_hl {T : Scheme.{0}} (x y : T ⟶ G.left) (h : x ≫ G.hom = y ≫ G.hom)
    (hx : x = y ≫ G.hom ≫ η[G].left) : pullback.lift x y h ≫ μ[G].left = y := by
  let X : Over.mk (y ≫ G.hom) ⟶ G := Over.homMk x h
  let Y : Over.mk (y ≫ G.hom) ⟶ G := Over.homMk y rfl
  have hX : X = 1 := by
    ext
    rw [over_one_left]
    simp [X, hx]
  have := congrArg Over.Hom.left (show X * Y = Y by rw [hX, MulOneClass.one_mul])
  rw [over_mul_left] at this
  exact this

/-- S3c: the n-torsion of a commutative group scheme is formally unramified when n is
invertible on the base. -/
theorem torsion_eq (G : Over S) [GrpObj G] [IsCommMonObj G] (n : ℕ)
    {B S' : CommRingCat.{0}} (φ : B ⟶ S') (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥)
    (g₁ g₂ : Spec B ⟶ pullback ((𝟙 G) ^ n).left η[G].left)
    (hφg : Spec.map φ ≫ g₁ = Spec.map φ ≫ g₂)
    (hgf : g₁ ≫ pullback.snd _ _ = g₂ ≫ pullback.snd _ _) (hunit : IsUnit (n : B)) :
    g₁ = g₂ := by
  let t : Spec B ⟶ S := g₁ ≫ pullback.snd _ _
  have hη := over_hη G
  have hx : ∀ g : Spec B ⟶ pullback ((𝟙 G) ^ n).left η[G].left,
      (g ≫ pullback.fst _ _) ≫ G.hom = g ≫ pullback.snd _ _ := by
    intro g
    have w1 : ((𝟙 G) ^ n).left ≫ G.hom = G.hom := Over.w _
    rw [← w1, Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition,
      Category.assoc]
    erw [hη, Category.comp_id]
  have ht₂ : g₂ ≫ pullback.snd _ _ = t := hgf.symm
  let X₁ : Over.mk t ⟶ G := Over.homMk (g₁ ≫ pullback.fst _ _) (hx g₁)
  let X₂ : Over.mk t ⟶ G := Over.homMk (g₂ ≫ pullback.fst _ _) ((hx g₂).trans ht₂)
  have hpow : ∀ (X : Over.mk t ⟶ G) (g : Spec B ⟶ pullback ((𝟙 G) ^ n).left η[G].left),
      X.left = g ≫ pullback.fst _ _ → g ≫ pullback.snd _ _ = t → X ^ n = 1 := by
    intro X g hX hg
    have e1 : X ^ n = X ≫ (𝟙 G) ^ n := by rw [MonObj.comp_pow, Category.comp_id]
    rw [e1]
    ext
    rw [over_one_left, Over.comp_left, hX, Category.assoc, pullback.condition, ← Category.assoc,
      hg]
    rfl
  have hX₁ : X₁ ^ n = 1 := hpow X₁ g₁ rfl rfl
  have hX₂ : X₂ ^ n = 1 := hpow X₂ g₂ rfl ht₂
  let Z := X₁ * X₂⁻¹
  have hZn : Z ^ n = 1 := by
    change (X₁ * X₂⁻¹) ^ n = 1
    rw [mul_pow, inv_pow, hX₁, hX₂, inv_one, MulOneClass.mul_one]
  let I := RingHom.ker φ.hom
  let ι₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have hι₀ : ι₀ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map φ := by
    rw [← Spec.map_comp]
    change Spec.map _ = _
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change Ideal.Quotient.mk I b = e.symm (φ b)
    rw [RingEquiv.eq_symm_apply]
    rfl
  let r : Over.mk (ι₀ ≫ t) ⟶ Over.mk t := Over.homMk ι₀ rfl
  have hr12 : r ≫ X₁ = r ≫ X₂ := by
    ext
    simp only [Over.comp_left, r, X₁, X₂, Over.homMk_left]
    rw [hι₀]
    have := congrArg (fun q => Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ q ≫
      pullback.fst ((𝟙 G) ^ n).left η[G].left) hφg
    simpa using this
  have hrZ : r ≫ Z = 1 := by
    change r ≫ (X₁ * X₂⁻¹) = 1
    rw [MonObj.comp_mul, GrpObj.comp_inv, hr12, mul_inv_cancel]
  have hZ0 : ι₀ ≫ Z.left = ι₀ ≫ t ≫ η[G].left := by
    have := congrArg Over.Hom.left hrZ
    rw [over_one_left] at this
    simpa [r] using this
  have hZt : Z.left ≫ G.hom = t := Over.w Z
  have key := kernel_pow_glob G.hom η[G].left μ[G].left hη
    (fun x y h hy => over_hr G x y h hy) (fun x y h hx => over_hl G x y h hx) I hker t
    Z.left hZt hZ0 (fun k => (Z ^ k).left) (by rw [pow_zero, over_one_left]; rfl)
    (fun k => Over.w (Z ^ k)) (fun k => by rw [pow_succ, over_mul_left]) n hunit
    (by rw [hZn, over_one_left]; rfl)
  have hZ1 : Z = 1 := by
    ext
    rw [over_one_left]
    exact key
  have hX : X₁ = X₂ := mul_inv_eq_one.mp hZ1
  apply pullback.hom_ext
  · exact congrArg Over.Hom.left hX
  · exact hgf

theorem isUnit_of_SpecHom {R B : CommRingCat.{0}} (t : Spec B ⟶ Spec R) (n : ℕ)
    (hn : IsUnit (n : R)) : IsUnit (n : B) := by
  have := hn.map (Spec.preimage t).hom
  simpa using this

/-- S3c: the n-torsion of a commutative group scheme is formally unramified when n is
invertible on the base. -/
theorem formallyUnramified_torsion {R : CommRingCat.{0}} (G : Over (Spec R)) [GrpObj G]
    [IsCommMonObj G] (n : ℕ) (hn : IsUnit (n : R)) :
    FormallyUnramified (pullback.snd ((𝟙 G) ^ n).left η[G].left) := by
  apply FormallyUnramified.of_hom_ext
  intro B S' φ hφ hker g₁ g₂ hφg hgf
  exact torsion_eq G n φ hφ hker g₁ g₂ hφg hgf
    (isUnit_of_SpecHom (g₁ ≫ pullback.snd _ _) n hn)

/-- The n-torsion, base changed along any map from a spectrum where n is invertible,
is formally unramified. -/
theorem formallyUnramified_torsion_base (G : Over S) [GrpObj G] [IsCommMonObj G] (n : ℕ)
    {O : CommRingCat.{0}} (u : Spec O ⟶ S) (hn : IsUnit (n : O)) :
    FormallyUnramified (pullback.snd (pullback.snd ((𝟙 G) ^ n).left η[G].left) u) := by
  apply FormallyUnramified.of_hom_ext
  intro B S' φ hφ hker g₁ g₂ hφg hgf
  apply pullback.hom_ext
  · apply torsion_eq G n φ hφ hker
    · rw [← Category.assoc, hφg, Category.assoc]
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        ← Category.assoc, hgf]
    · exact isUnit_of_SpecHom (g₁ ≫ pullback.snd _ _) n hn
  · exact hgf

end OverGrp

end AbelianBadPlaces

namespace AbelianBadPlaces

/-- Two sections of a formally unramified, locally finite type morphism over the spectrum of a
local ring agree as soon as they agree after composing with some map hitting the closed point. -/
theorem sections_eq_of_closedPoint {R : Type} [CommRing R] [IsLocalRing R] {Z : Scheme.{0}}
    (f : Z ⟶ Spec (.of R)) [FormallyUnramified f] [LocallyOfFiniteType f]
    (σ₁ σ₂ : Spec (.of R) ⟶ Z) (h₁ : σ₁ ≫ f = 𝟙 _) (h₂ : σ₂ ≫ f = 𝟙 _)
    {T : Scheme.{0}} (ι : T ⟶ Spec (.of R)) (t : T) (ht : ι t = IsLocalRing.closedPoint R)
    (hι : ι ≫ σ₁ = ι ≫ σ₂) : σ₁ = σ₂ := by
  let d : Spec (.of R) ⟶ pullback f f := pullback.lift σ₁ σ₂ (by rw [h₁, h₂])
  let Δ := pullback.diagonal f
  have hd : ι ≫ d = ι ≫ σ₁ ≫ Δ := by
    apply pullback.hom_ext <;> simp [d, Δ, hι]
  have hmem : d (IsLocalRing.closedPoint R) ∈ Δ.opensRange := by
    rw [← ht]
    change (ι ≫ d) t ∈ Δ.opensRange
    rw [hd]
    exact ⟨(ι ≫ σ₁) t, rfl⟩
  have htop : d ⁻¹ᵁ Δ.opensRange = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem d hmem
  have hrange : Set.range d ⊆ Set.range Δ := by
    rintro _ ⟨x, rfl⟩
    have : x ∈ d ⁻¹ᵁ Δ.opensRange := by rw [htop]; trivial
    exact this
  let h := IsOpenImmersion.lift Δ d hrange
  have hfac : h ≫ Δ = d := IsOpenImmersion.lift_fac Δ d hrange
  have e₁ : σ₁ = h := by
    have := congrArg (· ≫ pullback.fst f f) hfac
    simpa [d, Δ] using this.symm
  have e₂ : σ₂ = h := by
    have := congrArg (· ≫ pullback.snd f f) hfac
    simpa [d, Δ] using this.symm
  rw [e₁, e₂]

end AbelianBadPlaces

namespace AbelianBadPlaces

section Inertia

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsCommMonObj G]

theorem torsion_cond {T : Over S} (n : ℕ) (X : T ⟶ G) (hX : X ^ n = 1) :
    X.left ≫ ((𝟙 G) ^ n).left = T.hom ≫ η[G].left := by
  have e1 : X ≫ (𝟙 G) ^ n = 1 := by rw [MonObj.comp_pow, Category.comp_id, hX]
  have := congrArg Over.Hom.left e1
  rw [over_one_left] at this
  exact this

/-- Section of the base changed n-torsion attached to an n-torsion point. -/
noncomputable def torsionSection {O : Type} [CommRing O] (u : Spec (.of O) ⟶ S) (n : ℕ)
    (X : Over.mk u ⟶ G) (hX : X ^ n = 1) :
    Spec (.of O) ⟶ pullback (pullback.snd ((𝟙 G) ^ n).left η[G].left) u :=
  pullback.lift (pullback.lift X.left u (torsion_cond G n X hX)) (𝟙 _)
    (by rw [pullback.lift_snd, Category.id_comp])

/-- Step 4: an inertia-type automorphism of a local ring fixes the integral n-torsion points
of a commutative group scheme of locally finite type when n is invertible. -/
theorem inertia_fixes_torsion [LocallyOfFiniteType G.hom] {O : Type} [CommRing O]
    [IsLocalRing O] (u : Spec (.of O) ⟶ S) (σ : O →+* O)
    (hσ : Spec.map (CommRingCat.ofHom σ) ≫ u = u)
    (hres : ∀ x : O, σ x - x ∈ IsLocalRing.maximalIdeal O) (n : ℕ) (hn : IsUnit (n : O))
    (P : Over.mk u ⟶ G) (hP : P ^ n = 1) :
    Over.homMk (Spec.map (CommRingCat.ofHom σ)) hσ ≫ P = P := by
  set Q := Over.homMk (U := Over.mk u) (V := Over.mk u) (Spec.map (CommRingCat.ofHom σ)) hσ ≫ P with hQdef
  have hQ : Q ^ n = 1 := by
    rw [hQdef, ← MonObj.comp_pow, hP, MonObj.comp_one]
  have i1 : LocallyOfFiniteType (((𝟙 G) ^ n).left ≫ G.hom) := by
    rw [Over.w]; infer_instance
  have i2 : LocallyOfFiniteType ((𝟙 G) ^ n).left :=
    locallyOfFiniteType_of_comp _ G.hom
  have i3 : FormallyUnramified (pullback.snd (pullback.snd ((𝟙 G) ^ n).left η[G].left) u) :=
    formallyUnramified_torsion_base G n u hn
  let ρ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))
  have hισ : ρ ≫ Spec.map (CommRingCat.ofHom σ) = ρ := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change IsLocalRing.residue O (σ x) = IsLocalRing.residue O x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hres x
  have hpt : ρ (IsLocalRing.closedPoint (IsLocalRing.ResidueField O)) =
      IsLocalRing.closedPoint O := IsLocalRing.comap_closedPoint (IsLocalRing.residue O)
  have hs : ∀ (X : Over.mk u ⟶ G) (hX : X ^ n = 1),
      torsionSection G u n X hX ≫ pullback.snd _ _ = 𝟙 _ := fun X hX => pullback.lift_snd _ _ _
  have key := sections_eq_of_closedPoint (pullback.snd _ u) (torsionSection G u n P hP)
    (torsionSection G u n Q hQ) (hs P hP) (hs Q hQ) ρ _ hpt (by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [torsionSection, Category.assoc, pullback.lift_fst]
          change ρ ≫ P.left = ρ ≫ Spec.map (CommRingCat.ofHom σ) ≫ P.left
          rw [← Category.assoc, hισ]
        · simp only [torsionSection, Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · simp only [torsionSection, Category.assoc, pullback.lift_snd])
  have := congrArg (fun q => q ≫ pullback.fst _ _ ≫ pullback.fst _ _) key
  simp only [torsionSection, pullback.lift_fst_assoc, pullback.lift_fst] at this
  ext
  exact this.symm

end Inertia

end AbelianBadPlaces

open IsLocalRing

namespace AbelianBadPlaces

section ValRing

variable {p : ℕ} [Fact p.Prime] (e : AlgebraicClosure ℚ →+* PadicAlgCl p)

/-- The valuation on the algebraic closure induced by the embedding `e`. -/
noncomputable def normVal : Valuation (AlgebraicClosure ℚ) NNReal where
  toFun x := ‖e x‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' x y := by
    simp only [map_add]
    exact IsUltrametricDist.nnNorm_add_le_max _ _

/-- The valuation ring of the embedding `e`. -/
noncomputable abbrev intRing : ValuationSubring (AlgebraicClosure ℚ) := (normVal e).valuationSubring

theorem mem_intRing_iff (x : AlgebraicClosure ℚ) : x ∈ intRing e ↔ ‖e x‖ ≤ 1 := by
  change ‖e x‖₊ ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]
  simp

theorem mem_maximalIdeal_intRing_iff (x : intRing e) :
    x ∈ maximalIdeal (intRing e) ↔ ‖e (x : AlgebraicClosure ℚ)‖ < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff,
    ← ((normVal e).isEquiv_valuation_valuationSubring).lt_one_iff_lt_one]
  change ‖e (x : AlgebraicClosure ℚ)‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe]
  simp

theorem isUnit_intRing_of_norm (x : intRing e) (h : ‖e (x : AlgebraicClosure ℚ)‖ = 1) :
    IsUnit x := by
  by_contra hx
  have := (mem_maximalIdeal_intRing_iff e x).mp hx
  linarith

/-- The restriction of an automorphism preserving `intRing e`. -/
noncomputable def restrictAut (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hs : ∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) : intRing e →+* intRing e where
  toFun x := ⟨s x, by
    rw [mem_intRing_iff]
    have hx := (mem_intRing_iff e x).mp x.2
    have h1 := hs x hx
    have : s x = (s x - x) + x := by ring
    rw [this, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hx)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem restrictAut_sub_mem (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hs : ∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) (x : intRing e) :
    restrictAut e s hs x - x ∈ maximalIdeal (intRing e) := by
  rw [mem_maximalIdeal_intRing_iff]
  exact hs x ((mem_intRing_iff e x).mp x.2)

/-- Algebraic integers have norm at most one. -/
theorem norm_le_one_of_isIntegral {y : PadicAlgCl p} (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨f, hmon, hf⟩ := hy
  have hd : f.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hf
    have : f.coeff 0 = 1 := by
      have := hmon.coeff_natDegree; rwa [h0] at this
    simp [this] at hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree] at hf
  have hlast : y ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree,
      (algebraMap ℤ (PadicAlgCl p)) (f.coeff i) * y ^ i := by
    rw [map_one, one_mul] at hf
    linear_combination hf
  have hbound : ∀ i ∈ Finset.range f.natDegree,
      ‖(algebraMap ℤ (PadicAlgCl p)) (f.coeff i) * y ^ i‖ ≤ ‖y‖ ^ (f.natDegree - 1) := by
    intro i hi
    rw [norm_mul, norm_pow]
    have h1 : ‖(algebraMap ℤ (PadicAlgCl p)) (f.coeff i)‖ ≤ 1 := by
      rw [eq_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ _
    have h2 : ‖y‖ ^ i ≤ ‖y‖ ^ (f.natDegree - 1) :=
      pow_le_pow_right₀ hlt.le (by have := Finset.mem_range.mp hi; omega)
    calc _ ≤ 1 * ‖y‖ ^ (f.natDegree - 1) :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = _ := one_mul _
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hbound
  have : ‖y ^ f.natDegree‖ ≤ ‖y‖ ^ (f.natDegree - 1) := by
    rw [hlast, norm_neg]; exact hsum
  rw [norm_pow] at this
  have h3 : ‖y‖ ^ (f.natDegree - 1) < ‖y‖ ^ f.natDegree :=
    pow_lt_pow_right₀ hlt (by omega)
  linarith

variable (K : IntermediateField ℚ (AlgebraicClosure ℚ))

theorem norm_int_le_one (z : NumberField.RingOfIntegers K) :
    ‖e ((z : K) : AlgebraicClosure ℚ)‖ ≤ 1 :=
  norm_le_one_of_isIntegral
    ((NumberField.RingOfIntegers.isIntegral_coe z).map
      ((e.comp (algebraMap K (AlgebraicClosure ℚ))).toIntAlgHom))

/-- Integers of `K` land in the valuation ring. -/
noncomputable def intToRing : NumberField.RingOfIntegers K →+* intRing e where
  toFun z := ⟨((z : K) : AlgebraicClosure ℚ), (mem_intRing_iff e _).mpr (norm_int_le_one e K z)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem norm_eq_one_of_not_mem (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hw : ∀ z : NumberField.RingOfIntegers K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1)
    (a : NumberField.RingOfIntegers K) (ha : a ∉ w.asIdeal) :
    ‖e ((a : K) : AlgebraicClosure ℚ)‖ = 1 := by
  have h1 := norm_int_le_one e K a
  have h2 : ¬ ‖e ((a : K) : AlgebraicClosure ℚ)‖ < 1 := fun h => ha ((hw a).mpr h)
  linarith [not_lt.mp h2]

theorem isUnit_intToRing (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hw : ∀ z : NumberField.RingOfIntegers K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1)
    (a : NumberField.RingOfIntegers K) (ha : a ∉ w.asIdeal) : IsUnit (intToRing e K a) :=
  isUnit_intRing_of_norm e _ (norm_eq_one_of_not_mem e K w hw a ha)

/-- The map from `O_K[1/a]` to the valuation ring at a place not dividing `a`. -/
noncomputable def awayToRing (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hw : ∀ z : NumberField.RingOfIntegers K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1)
    (a : NumberField.RingOfIntegers K) (ha : a ∉ w.asIdeal) :
    Localization.Away a →+* intRing e :=
  IsLocalization.Away.lift a (isUnit_intToRing e K w hw a ha)

theorem isUnit_natCast_intRing (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hw : ∀ z : NumberField.RingOfIntegers K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1)
    (n : ℕ) (hn : (n : NumberField.RingOfIntegers K) ∉ w.asIdeal) : IsUnit (n : intRing e) := by
  have := isUnit_intToRing e K w hw _ hn
  simpa using this

end ValRing

end AbelianBadPlaces

namespace AbelianBadPlaces

theorem val_unique {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f] {O : Type} [CommRing O]
    [IsDomain O] [ValuationRing O] {L : Type} [Field L] [Algebra O L] [IsFractionRing O L]
    (l₁ l₂ : Spec (.of O) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l₂) (h' : l₁ ≫ f = l₂ ≫ f) :
    l₁ = l₂ := by
  let S : ValuativeCommSq f :=
    { R := O, K := L, i₁ := Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l₁,
      i₂ := l₁ ≫ f, commSq := ⟨Category.assoc _ _ _⟩ }
  have := IsSeparated.valuativeCriterion f S
  have e := Subsingleton.elim (⟨l₁, rfl, rfl⟩ : S.commSq.LiftStruct) ⟨l₂, h.symm, h'.symm⟩
  exact congrArg CommSq.LiftStruct.l e

theorem val_exists {X Y : Scheme.{0}} (f : X ⟶ Y) [UniversallyClosed f] {O : Type} [CommRing O]
    [IsDomain O] [ValuationRing O] {L : Type} [Field L] [Algebra O L] [IsFractionRing O L]
    (i₁ : Spec (.of L) ⟶ X) (i₂ : Spec (.of O) ⟶ Y)
    (w : i₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ i₂) :
    ∃ l : Spec (.of O) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = i₁ ∧
      l ≫ f = i₂ := by
  have hf : (ValuativeCriterion.Existence ⊓ @QuasiCompact) f := by
    rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
  let S : ValuativeCommSq f := { R := O, K := L, i₁ := i₁, i₂ := i₂, commSq := ⟨w⟩ }
  obtain ⟨⟨l, h1, h2⟩⟩ := hf.1 S
  exact ⟨l, h1, h2⟩

section Assembly

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- L6: a proper commutative group model over `O_K[1/a]` gives good places away from `a`. -/
theorem good_of_model {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    (A : Grp (Over (Spec (.of K)))) (a : NumberField.RingOfIntegers K)
    (G : Over (Spec (.of (Localization.Away a)))) [GrpObj G] [IsCommMonObj G]
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom]
    (κ : Localization.Away a →+* K) (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
    (j : A.X.left ⟶ G.left) (hj : j ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ))
    (hinj : ∀ {T : Scheme.{0}} (x y : T ⟶ A.X.left), x ≫ A.X.hom = y ≫ A.X.hom →
      x ≫ j = y ≫ j → x = y)
    (hmul : ∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
      (h : (x.left ≫ j) ≫ G.hom = (y.left ≫ j) ≫ G.hom),
      (x * y).left ≫ j = pullback.lift (x.left ≫ j) (y.left ≫ j) h ≫ μ[G].left)
    (hone : ∀ {T : Over (Spec (.of K))},
      (1 : T ⟶ A.X).left ≫ j = T.hom ≫ Spec.map (CommRingCat.ofHom κ) ≫ η[G].left)
    (hext : ∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
      (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
      (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
      ∃ l : Spec (.of O) ⟶ G.left, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
        l ≫ G.hom = Spec.map (CommRingCat.ofHom φ))
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (ha : a ∉ w.asIdeal)
    (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hs : ∀ x : K, s x = x)
    {p : ℕ} [Fact p.Prime] (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (hw : ∀ z : NumberField.RingOfIntegers K,
      z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1)
    (hin : ∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) (n : ℕ)
    (P : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ)))) ⟶ A.X)
    (hn : (n : NumberField.RingOfIntegers K) ∉ w.asIdeal) (hP : P ^ n = 1)
    (hsK : Spec.map (CommRingCat.ofHom (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ)))) :
    Over.homMk (Spec.map (CommRingCat.ofHom (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)))
      hsK ≫ P = P := by
  let O := intRing e
  let gen := Spec.map (CommRingCat.ofHom (algebraMap O (AlgebraicClosure ℚ)))
  let φ := awayToRing e K w hw a ha
  let u := Spec.map (CommRingCat.ofHom φ)
  have hring : (algebraMap O (AlgebraicClosure ℚ)).comp φ =
      (algebraMap K (AlgebraicClosure ℚ)).comp κ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext z
    simp only [RingHom.comp_apply, φ, awayToRing, IsLocalization.Away.lift, IsLocalization.lift_eq]
    rw [hι]
    rfl
  have hsq : gen ≫ u = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))) ≫
      Spec.map (CommRingCat.ofHom κ) := by
    simp only [gen, u, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
  have hw1 : (P.left ≫ j) ≫ G.hom = gen ≫ u := by
    rw [Category.assoc, hj, ← Category.assoc, Over.w P, hsq]
    rfl
  obtain ⟨l, hl1, hl2⟩ := hext (intRing e) (algebraMap K (AlgebraicClosure ℚ)) P.left (Over.w P) φ hring
  let Pt : Over.mk u ⟶ G := Over.homMk l hl2
  -- transport of points along j
  let T₀ := Over.mk (gen ≫ u)
  have hΦ : ∀ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ)))) ⟶ A.X,
      (x.left ≫ j) ≫ G.hom = T₀.hom := fun x => by
    rw [Category.assoc, hj, ← Category.assoc, Over.w x]; exact hsq.symm
  let Φ := fun x => (Over.homMk (U := T₀) (x.left ≫ j) (hΦ x) : T₀ ⟶ G)
  have Φmul : ∀ x y, Φ (x * y) = Φ x * Φ y := by
    intro x y
    ext
    rw [over_mul_left]
    exact hmul x y _
  have Φone : Φ 1 = 1 := by
    ext
    rw [over_one_left]
    refine (hone (T := Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure ℚ)))))).trans ?_
    rw [← Category.assoc]
    change (Spec.map _ ≫ Spec.map _) ≫ _ = (gen ≫ u) ≫ _
    rw [hsq]
  have Φpow : ∀ (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))))
      ⟶ A.X) (k : ℕ), Φ (x ^ k) = Φ x ^ k := by
    intro x k
    induction k with
    | zero => rw [pow_zero, pow_zero, Φone]
    | succ k ih => rw [pow_succ, pow_succ, Φmul, ih]
  let r : T₀ ⟶ Over.mk u := Over.homMk gen rfl
  have hrP : r ≫ Pt = Φ P := by
    ext
    exact hl1
  have hPt : Pt ^ n = 1 := by
    apply Over.OverMorphism.ext
    apply val_unique G.hom (L := AlgebraicClosure ℚ)
    · have e1 : r ≫ Pt ^ n = 1 := by
        rw [MonObj.comp_pow, hrP, ← Φpow, hP, Φone]
      have e2 := congrArg Over.Hom.left e1
      rw [over_one_left] at e2
      rw [over_one_left]
      change gen ≫ (Pt ^ n).left = gen ≫ u ≫ η[G].left
      rw [← Category.assoc]
      exact e2
    · rw [Over.w, Over.w]
  let σ := restrictAut e s hin
  have hσ : Spec.map (CommRingCat.ofHom σ) ≫ u = u := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext z
    simp only [RingHom.comp_apply, φ, awayToRing, IsLocalization.Away.lift, IsLocalization.lift_eq]
    exact hs _
  have key := inertia_fixes_torsion G u σ hσ (restrictAut_sub_mem e s hin) n
    (isUnit_natCast_intRing e K w hw n hn) Pt hPt
  have hkey : Spec.map (CommRingCat.ofHom σ) ≫ l = l := congrArg Over.Hom.left key
  have hgen : gen ≫ Spec.map (CommRingCat.ofHom σ) =
      Spec.map (CommRingCat.ofHom (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)) ≫ gen := by
    simp only [gen, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hfin : Spec.map (CommRingCat.ofHom (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)) ≫
      P.left ≫ j = P.left ≫ j := by
    rw [← hl1, ← Category.assoc, ← hgen, Category.assoc, hkey]
  ext
  apply hinj
  · exact (Over.w (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))))) (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))))) _ hsK ≫ P)).trans (Over.w P).symm
  · simpa using hfin

end Assembly

end AbelianBadPlaces

namespace AbelianBadPlaces

open MonoidalCategory CartesianMonoidalCategory MonObj

theorem finite_places_containing {F : Type} [Field F] [NumberField F]
    (a : NumberField.RingOfIntegers F) (ha : a ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) |
      a ∈ v.asIdeal}.Finite := by
  have h := Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)
  exact h.subset fun v hv => Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr hv))

/-- The output required from step 1: a separated commutative group model, with valuative extension of `A`-points, over `O_K[1/a]`. -/
structure GoodModel (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : Grp (Over (Spec (.of K)))) where
  a : NumberField.RingOfIntegers K
  ha : a ≠ 0
  G : Over (Spec (.of (Localization.Away a)))
  [grp : GrpObj G]
  [comm : IsCommMonObj G]
  [sep : IsSeparated G.hom]
  [lft : LocallyOfFiniteType G.hom]
  κ : Localization.Away a →+* K
  hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)
  j : A.X.left ⟶ G.left
  hj : j ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ)
  hinj : ∀ {T : Scheme.{0}} (x y : T ⟶ A.X.left), x ≫ A.X.hom = y ≫ A.X.hom →
      x ≫ j = y ≫ j → x = y
  hmul : ∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
      (h : (x.left ≫ j) ≫ G.hom = (y.left ≫ j) ≫ G.hom),
      (x * y).left ≫ j = pullback.lift (x.left ≫ j) (y.left ≫ j) h ≫ μ[G].left
  hone : ∀ {T : Over (Spec (.of K))},
      (1 : T ⟶ A.X).left ≫ j = T.hom ≫ Spec.map (CommRingCat.ofHom κ) ≫ η[G].left
  hext : ∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
      (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
      (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
      ∃ l : Spec (.of O) ⟶ G.left, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
        l ≫ G.hom = Spec.map (CommRingCat.ofHom φ)

/-- The frozen statement, assuming the model theorem of step 1. -/
theorem final_of_model
    (hM : ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (A : Grp (Over (Spec (.of K)))), IsProper A.X.hom → GeometricallyIntegral A.X.hom →
      Nonempty (GoodModel K A)) :
    (let specMap : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → (AlgebraicGeometry.Spec (CommRingCat.of S) ⟶ AlgebraicGeometry.Spec (CommRingCat.of R)) := (fun {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) => AlgebraicGeometry.Spec.map (CommRingCat.ofHom i));
let Point : ∀ {F : Type} [Field F] {R : Type} [CommRing R] (_A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of F)))), (F →+* R) → Type := (fun {F : Type} [Field F] {R : Type} [CommRing R] (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of F)))) (i : F →+* R) => CategoryTheory.Over.mk (specMap i) ⟶ A.X);
let arithmeticAction : ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of K)))) (_s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), (∀ x : K, _s x = x) → Point A (algebraMap K (AlgebraicClosure ℚ)) → Point A (algebraMap K (AlgebraicClosure ℚ)) := (fun {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of K)))) (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hs : ∀ x : K, s x = x) (P : Point A (algebraMap K (AlgebraicClosure ℚ))) => CategoryTheory.CategoryStruct.comp (CategoryTheory.Over.homMk (specMap (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)) (Eq.trans (Eq.trans (Eq.symm (AlgebraicGeometry.Spec.map_comp (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))) (CommRingCat.ofHom (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)))) (congrArg AlgebraicGeometry.Spec.map (Eq.symm (CommRingCat.ofHom_comp (algebraMap K (AlgebraicClosure ℚ)) (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ))))) (congrArg (fun f : K →+* AlgebraicClosure ℚ => AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)) (RingHom.ext hs : (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp (algebraMap K (AlgebraicClosure ℚ)) = algebraMap K (AlgebraicClosure ℚ)))) : CategoryTheory.Over.mk (specMap (algebraMap K (AlgebraicClosure ℚ))) ⟶ CategoryTheory.Over.mk (specMap (algebraMap K (AlgebraicClosure ℚ)))) P);
let Q := AlgebraicClosure ℚ;
let Ground := IntermediateField ℚ Q;
let integers := (fun (K : Ground) => NumberField.RingOfIntegers K);
let Place := (fun (K : Ground) => IsDedekindDomain.HeightOneSpectrum (integers K));
let good := (fun {K : Ground} (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (.of K)))) (w : Place K) => letI : Monoid (Point A (algebraMap K Q)) := CategoryTheory.Hom.monoid; ∀ (s : Q ≃ₐ[ℚ] Q) (hs : ∀ x : K, s x = x), (∃ (p : ℕ) (_ : Fact p.Prime) (e : Q →+* PadicAlgCl p), (∀ z : integers K, z ∈ w.asIdeal ↔ ‖e ((z : K) : Q)‖ < 1) ∧ ∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → ∀ (n : ℕ) (P : Point A (algebraMap K Q)), (n : integers K) ∉ w.asIdeal → P ^ n = 1 → arithmeticAction A s hs P = P);
(∀ (K : Ground) [NumberField K] (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (.of K)))) (_ : AlgebraicGeometry.IsProper A.X.hom) (hi : AlgebraicGeometry.GeometricallyIntegral A.X.hom), (∃ S : Finset (Place K), ∀ w ∉ S, good A w))) := by
  dsimp only
  intro K _ A hp hgi
  obtain ⟨M⟩ := hM K A hp hgi
  letI := M.grp
  letI := M.comm
  letI := M.sep
  letI := M.lft
  refine ⟨(finite_places_containing M.a M.ha).toFinset, ?_⟩
  intro w hw s hs hex n P hn hP
  obtain ⟨p, hp, e, hwe, hin⟩ := hex
  have ha : M.a ∉ w.asIdeal := fun h => hw ((Set.Finite.mem_toFinset _).mpr h)
  exact good_of_model A M.a M.G M.κ M.hι M.j M.hj M.hinj M.hmul M.hone M.hext w ha s hs e hwe hin n
    P hn hP _

end AbelianBadPlaces
