import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Model

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsLocalRing

namespace AbelianBadPlaces

/-- If finitely many elements `r b` of a subring `E` of `D` generate a proper ideal of `E`,
there is a field `F`, a ring map `ψ : D → F` and a valuation subring `V` of `F` containing
`ψ E` in which every `ψ (r b)` is a nonunit. -/
theorem exists_valuation_of_span_ne_top {D : Type} [CommRing D] (E : Subring D) {β : Type}
    (r : β → E) (hr : Ideal.span (Set.range r) ≠ ⊤) :
    ∃ (F : Type) (_ : Field F) (ψ : D →+* F) (V : ValuationSubring F),
      (∀ e ∈ E, ψ e ∈ V) ∧ ∀ b, ψ (r b) ∈ V.nonunits := by
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hr
  let M : Submonoid D := p.primeCompl.map E.subtype
  have h0 : Disjoint ((⊥ : Ideal D) : Set D) M := by
    rw [Set.disjoint_left]
    rintro x hx ⟨e, he, rfl⟩
    have : e = 0 := Subtype.ext (by simpa using hx)
    exact he (this ▸ p.zero_mem)
  obtain ⟨Q, hQ, -, hQM⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal D) M h0
  let F := FractionRing (D ⧸ Q)
  let ψ : D →+* F := (algebraMap (D ⧸ Q) F).comp (Ideal.Quotient.mk Q)
  have hker : ∀ x, ψ x = 0 ↔ x ∈ Q := by
    intro x
    simp only [ψ, RingHom.comp_apply]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let A : Subring F := E.map ψ
  let φ : E →+* A := (ψ.comp E.subtype).codRestrict A (fun e => ⟨e, e.2, rfl⟩)
  have hφ : Function.Surjective φ := by
    rintro ⟨_, e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  have hkerp : RingHom.ker φ ≤ p := by
    intro e he
    by_contra hep
    have h1 : ψ e = 0 := by
      exact congrArg Subtype.val (RingHom.mem_ker.mp he)
    have h2 : (e : D) ∈ Q := (hker e).mp h1
    exact Set.disjoint_left.mp hQM h2 ⟨e, hep, rfl⟩
  have hmax : p.map φ ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ p.map φ := htop ▸ Submodule.mem_top
    obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp h1
    have : x - 1 ∈ p := hkerp (by rw [RingHom.mem_ker, map_sub, hx1, map_one, sub_self])
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using p.sub_mem hx this))
  let I : Ideal A := Ideal.span (Set.range fun b => φ (r b))
  have hI : I ≠ ⊤ := by
    intro htop
    apply hmax
    rw [eq_top_iff, ← htop]
    rw [show I = (Ideal.span (Set.range r)).map φ by
      rw [Ideal.map_span, ← Set.range_comp]; rfl]
    exact Ideal.map_mono hle
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨F, inferInstance, ψ, V, fun e he => hAV ⟨e, he, rfl⟩, fun b => ?_⟩
  exact hIV ⟨φ (r b), Ideal.subset_span ⟨b, rfl⟩, rfl⟩

end AbelianBadPlaces

namespace AbelianBadPlaces

variable {K : Type} [Field K]

/-- The structure ring map `K → Γ(X, V)`. -/
noncomputable def kap {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (V : X.Opens) : K →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top).hom

theorem fromSpec_comp_eq {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) {V : X.Opens}
    (hV : IsAffineOpen V) : hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (kap f V)) := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  rw [← this, kap, CommRingCat.ofHom_hom, Spec.map_comp]

theorem open_eq_top_iff {L : Type} [Field L] (W : (Spec (.of L)).Opens) (y : Spec (.of L)) :
    W = ⊤ ↔ y ∈ W := by
  constructor
  · rintro rfl; trivial
  · intro hy
    ext z
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    have : z = y := Subsingleton.elim _ _
    exact this ▸ hy

theorem preimage_basicOpen_eq_top_iff {L : Type} [Field L] {X : Scheme.{0}}
    (x : Spec (.of L) ⟶ X) {V : X.Opens} (hV : IsAffineOpen V) (h : x ⁻¹ᵁ V = ⊤)
    (g : Γ(X, V)) : x ⁻¹ᵁ X.basicOpen g = ⊤ ↔ (coord x V h).hom g ≠ 0 := by
  obtain ⟨y⟩ : Nonempty (Spec (.of L)) := inferInstance
  rw [open_eq_top_iff _ y]
  conv_lhs => rw [← point_eq x hV h]
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen]
  change (Spec.map (coord x V h)).base y ∈ PrimeSpectrum.basicOpen g ↔ _
  rw [Spec.map_base]
  let y' : PrimeSpectrum L := y
  change (coord x V h).hom g ∉ y'.asIdeal ↔ _
  have hy : y'.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [hy, Ideal.mem_bot]

end AbelianBadPlaces

namespace AbelianBadPlaces

variable {K : Type} [Field K]

theorem val_exists' {X Y : Scheme.{0}} (f : X ⟶ Y) [UniversallyClosed f] {O : Type} [CommRing O]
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

theorem coord_res {B : CommRingCat.{0}} {X : Scheme.{0}} (x : Spec B ⟶ X) {U V : X.Opens}
    (hle : V ≤ U) (hV : x ⁻¹ᵁ V = ⊤) (hU : x ⁻¹ᵁ U = ⊤) (a : Γ(X, U)) :
    (coord x U hU).hom a = (coord x V hV).hom (X.presheaf.map (homOfLE hle).op a) := by
  simp only [coord]
  rw [← Scheme.Hom.map_appLE x hV.ge (homOfLE hle).op]
  rfl

section Chart

variable {X : Scheme.{0}} {ι : Type} [DecidableEq ι] (U : ι → X.Opens) {n : ι → ℕ}
  (g : (i : ι) → Fin (n i) → Γ(X, U i))

/-- Chart coordinates with the constant `1` adjoined (as `none`). -/
noncomputable def coordX (i : ι) : Option (Fin (n i)) → Γ(X, U i)
  | none => 1
  | some k => g i k

/-- Restriction of the chart coordinates to `⋂_{i ∈ J} U i`. -/
noncomputable def ychart (J : Finset ι) (i : ι) (k : Option (Fin (n i))) : Γ(X, J.inf U) :=
  if hi : i ∈ J then X.presheaf.map (homOfLE (Finset.inf_le hi)).op (coordX U g i k) else 1

theorem ychart_none (J : Finset ι) (i : ι) : ychart U g J i none = 1 := by
  unfold ychart coordX
  split_ifs <;> simp

noncomputable def sprod (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) : Γ(X, J.inf U) :=
  ∏ i ∈ J, ychart U g J i (j i)

/-- Sections on `⋂_{i ∈ J} U i` whose nonvanishing locus lies in the charts outside `J`. -/
noncomputable def Ibad (J : Finset ι) : Ideal Γ(X, J.inf U) :=
  Ideal.span {h | X.basicOpen h ≤ ⨆ i, ⨆ (_ : i ∉ J), U i}

abbrev Dq (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) :=
  Localization.Away (sprod U g J j) ⧸
    (Ibad U J).map (algebraMap Γ(X, J.inf U) (Localization.Away (sprod U g J j)))

noncomputable def toDq (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) :
    Γ(X, J.inf U) →+* Dq U g J j :=
  (Ideal.Quotient.mk _).comp (algebraMap _ _)

noncomputable def ratio (J : Finset ι) (j : (i : ι) → Option (Fin (n i)))
    (b : Σ i : J, Option (Fin (n i))) : Dq U g J j :=
  toDq U g J j (ychart U g J b.1 b.2) * Ring.inverse (toDq U g J j (ychart U g J b.1 (j b.1)))

noncomputable def kapD (f : X ⟶ Spec (.of K)) (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) :
    K →+* Dq U g J j :=
  (toDq U g J j).comp (kap f (J.inf U))

theorem isUnit_toDq (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) {i : ι} (hi : i ∈ J) :
    IsUnit (toDq U g J j (ychart U g J i (j i))) := by
  have hs : IsUnit (algebraMap _ (Localization.Away (sprod U g J j)) (sprod U g J j)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have key : algebraMap _ (Localization.Away (sprod U g J j)) (ychart U g J i (j i)) *
      algebraMap _ (Localization.Away (sprod U g J j)) (∏ x ∈ J.erase i, ychart U g J x (j x)) =
      algebraMap _ (Localization.Away (sprod U g J j)) (sprod U g J j) := by
    rw [← map_mul, Finset.mul_prod_erase J (fun x => ychart U g J x (j x)) hi]; rfl
  rw [← key] at hs
  exact (isUnit_of_mul_isUnit_left hs).map (Ideal.Quotient.mk ((Ibad U J).map
    (algebraMap Γ(X, J.inf U) (Localization.Away (sprod U g J j)))))

theorem ratio_none_mul (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) (i : J) :
    ratio U g J j ⟨i, none⟩ * toDq U g J j (ychart U g J i (j i)) = 1 := by
  rw [ratio, ychart_none, map_one, one_mul]
  exact Ring.inverse_mul_cancel _ (isUnit_toDq U g J j i.2)

/-- The certificate for `(J, j)`. -/
def Cert (f : X ⟶ Spec (.of K)) (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) : Prop :=
  ∃ p : J → MvPolynomial (Σ i : J, Option (Fin (n i))) K,
    ∑ i, MvPolynomial.eval₂ (kapD U g f J j) (ratio U g J j) (p i) * ratio U g J j ⟨i, none⟩ = 1

end Chart

end AbelianBadPlaces

namespace AbelianBadPlaces

variable {K : Type} [Field K]


section Chart2

variable {X : Scheme.{0}} {ι : Type} [DecidableEq ι] (U : ι → X.Opens) {n : ι → ℕ}
  (g : (i : ι) → Fin (n i) → Γ(X, U i))

theorem toDq_Ibad (J : Finset ι) (j : (i : ι) → Option (Fin (n i))) {h : Γ(X, J.inf U)}
    (hh : X.basicOpen h ≤ ⨆ i, ⨆ (_ : i ∉ J), U i) : toDq U g J j h = 0 := by
  simp only [toDq, RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span hh)

theorem cert_exists (f : X ⟶ Spec (.of K)) [UniversallyClosed f] (hcov : ∀ p : X, ∃ i, p ∈ U i)
    (J : Finset ι) (hV : IsAffineOpen (J.inf U)) (j : (i : ι) → Option (Fin (n i))) :
    Cert U g f J j := by
  classical
  let _ : Algebra K (Dq U g J j) := (kapD U g f J j).toAlgebra
  let E := Algebra.adjoin K (Set.range (ratio U g J j))
  let r : J → E.toSubring := fun i => ⟨ratio U g J j ⟨i, none⟩, Algebra.subset_adjoin ⟨_, rfl⟩⟩
  by_cases hspan : Ideal.span (Set.range r) = ⊤
  · have h1 : (1 : E.toSubring) ∈ Ideal.span (Set.range r) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    have hp : ∀ i, ∃ p : MvPolynomial (Σ i : J, Option (Fin (n i))) K,
        MvPolynomial.aeval (ratio U g J j) p = (c i : Dq U g J j) := by
      intro i
      have := (c i).2
      change (c i : Dq U g J j) ∈ Algebra.adjoin K (Set.range (ratio U g J j)) at this
      rw [Algebra.adjoin_range_eq_range_aeval] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨p, hp⟩
    choose p hp using hp
    refine ⟨p, ?_⟩
    have h2 := congrArg Subtype.val hc
    push_cast at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hp i, MvPolynomial.aeval_def]
    rfl
  · exfalso
    obtain ⟨F, _, ψ, V, hEV, hnon⟩ := exists_valuation_of_span_ne_top E.toSubring r hspan
    let φ : Γ(X, J.inf U) →+* F := ψ.comp (toDq U g J j)
    let z : Spec (.of F) ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec
    have hzV : z ⁻¹ᵁ J.inf U = ⊤ := preimage_fromSpec_comp hV _
    have hcz : coord z (J.inf U) hzV = CommRingCat.ofHom φ := coord_fromSpec hV _
    have hκ : ∀ c : K, ψ (kapD U g f J j c) ∈ V := fun c =>
      hEV _ (Subalgebra.algebraMap_mem E c)
    let κV : K →+* V := (ψ.comp (kapD U g f J j)).codRestrict V hκ
    have hsq : z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫
        Spec.map (CommRingCat.ofHom κV) := by
      simp only [z, Category.assoc, fromSpec_comp_eq, ← Spec.map_comp]
      rfl
    obtain ⟨l, hl1, -⟩ := val_exists' f z (Spec.map (CommRingCat.ofHom κV)) hsq
    obtain ⟨i, hi⟩ := hcov (l (IsLocalRing.closedPoint V))
    have hl : l ⁻¹ᵁ U i = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem l hi
    have hz' : (Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫ l) ⁻¹ᵁ U i = ⊤ := by
      rw [Scheme.Hom.comp_preimage, hl]; rfl
    have hz : z ⁻¹ᵁ U i = ⊤ := hl1 ▸ hz'
    obtain ⟨y⟩ : Nonempty (Spec (.of F)) := inferInstance
    have hiJ : i ∈ J := by
      by_contra hiJ
      have h1 : z y ∈ U i := (open_eq_top_iff _ y).mp hz
      have h2 : z y ∈ J.inf U := (open_eq_top_iff _ y).mp hzV
      obtain ⟨h, hh1, hh2⟩ := hV.exists_basicOpen_le (V := U i) ⟨z y, h1⟩ h2
      have hbad : X.basicOpen h ≤ ⨆ i, ⨆ (_ : i ∉ J), U i :=
        hh1.trans (le_iSup₂_of_le i hiJ le_rfl)
      have h3 : z ⁻¹ᵁ X.basicOpen h = ⊤ := (open_eq_top_iff _ y).mpr hh2
      rw [preimage_basicOpen_eq_top_iff z hV hzV, hcz] at h3
      apply h3
      change ψ (toDq U g J j h) = 0
      rw [toDq_Ibad U g J j hbad, map_zero]
    have hcoordl : ∀ a, (coord z (U i) hz).hom a ∈ V := by
      intro a
      rw [coord_congr hl1.symm hz hz', coord_SpecMap _ l hl hz']
      exact ((coord l (U i) hl).hom a).2
    have key : φ (ychart U g J i (j i)) ∈ V := by
      have := hcoordl (coordX U g i (j i))
      rw [coord_res z (Finset.inf_le hiJ) hzV hz, hcz] at this
      rw [ychart, dite_eq_left_of_eq_true (eq_true hiJ)]
      exact this
    have hmul := congrArg ψ (ratio_none_mul U g J j ⟨i, hiJ⟩)
    rw [map_mul, map_one] at hmul
    have hlt := (ValuationSubring.mem_nonunits_iff V).mp (hnon ⟨i, hiJ⟩)
    have hle := (V.valuation_le_one_iff _).mpr key
    have : V.valuation (1 : F) < 1 := by
      rw [← hmul, map_mul]
      calc V.valuation (ψ (ratio U g J j ⟨⟨i, hiJ⟩, none⟩)) *
            V.valuation (ψ (toDq U g J j (ychart U g J i (j i))))
          ≤ V.valuation (ψ (ratio U g J j ⟨⟨i, hiJ⟩, none⟩)) * 1 := by gcongr; exact hle
        _ < 1 := by rw [mul_one]; exact hlt
    rw [map_one] at this
    exact lt_irrefl _ this

end Chart2

end AbelianBadPlaces

namespace AbelianBadPlaces

variable {K : Type} [Field K]

theorem eval₂_mem_valuationSubring {L : Type} [Field L] (O : ValuationSubring L) {σ : Type}
    (φ : K →+* L) (w : σ → L) (p : MvPolynomial σ K) (hc : ∀ c ∈ p.coeffs, φ c ∈ O)
    (hw : ∀ b, w b ∈ O) : MvPolynomial.eval₂ φ w p ∈ O := by
  rw [MvPolynomial.eval₂_eq]
  refine sum_mem fun d hd => mul_mem (hc _ (MvPolynomial.coeff_mem_coeffs d
    (MvPolynomial.mem_support_iff.mp hd))) (prod_mem fun i _ => pow_mem (hw i) _)

section Chart3

variable {X : Scheme.{0}} {ι : Type} [DecidableEq ι] (U : ι → X.Opens) {n : ι → ℕ}
  (g : (i : ι) → Fin (n i) → Γ(X, U i))

theorem eval_cert (f : X ⟶ Spec (.of K)) (J : Finset ι) (hV : IsAffineOpen (J.inf U))
    (j : (i : ι) → Option (Fin (n i)))
    (p : J → MvPolynomial (Σ i : J, Option (Fin (n i))) K)
    (hp : ∑ i, MvPolynomial.eval₂ (kapD U g f J j) (ratio U g J j) (p i) *
      ratio U g J j ⟨i, none⟩ = 1)
    {L : Type} [Field L] [Algebra K L] (O : ValuationSubring L)
    (hT : ∀ i, ∀ c ∈ (p i).coeffs, algebraMap K L c ∈ O)
    (x : Spec (.of L) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (hxV : x ⁻¹ᵁ J.inf U = ⊤) (hout : ∀ i ∉ J, x ⁻¹ᵁ U i ≠ ⊤)
    (hmax : ∀ i ∈ J, ∀ k, O.valuation ((coord x (J.inf U) hxV).hom (ychart U g J i k)) ≤
      O.valuation ((coord x (J.inf U) hxV).hom (ychart U g J i (j i)))) :
    ∃ i ∈ J, ∀ k, (coord x (J.inf U) hxV).hom (ychart U g J i k) ∈ O := by
  classical
  set ev := (coord x (J.inf U) hxV).hom with hev
  obtain ⟨y⟩ : Nonempty (Spec (.of L)) := inferInstance
  have hone : ∀ i ∈ J, 1 ≤ O.valuation (ev (ychart U g J i (j i))) := by
    intro i hi
    have := hmax i hi none
    rwa [ychart_none, map_one, map_one] at this
  have hne : ∀ i ∈ J, ev (ychart U g J i (j i)) ≠ 0 := by
    intro i hi h0
    have := hone i hi
    rw [h0, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hs : IsUnit (ev (sprod U g J j)) := by
    rw [sprod, map_prod]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hne)
  let evL := IsLocalization.Away.lift (S := Localization.Away (sprod U g J j)) _ hs
  have hevL : ∀ a, evL (algebraMap _ _ a) = ev a := IsLocalization.Away.lift_eq _ hs
  have hkill0 : Ibad U J ≤ RingHom.ker ev := by
    rw [Ibad, Ideal.span_le]
    intro h hh
    by_contra hne'
    have h1 := (preimage_basicOpen_eq_top_iff x hV hxV h).mpr hne'
    have h2 : x y ∈ X.basicOpen h := (open_eq_top_iff _ y).mp h1
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hh h2)
    obtain ⟨hiJ, hi'⟩ := TopologicalSpace.Opens.mem_iSup.mp hi
    exact hout i hiJ ((open_eq_top_iff _ y).mpr hi')
  have hkill : (Ibad U J).map (algebraMap Γ(X, J.inf U) (Localization.Away (sprod U g J j))) ≤
      RingHom.ker evL := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, hevL]
    exact hkill0 ha
  let evD : Dq U g J j →+* L := Ideal.Quotient.lift _ evL hkill
  have hevD : ∀ a, evD (toDq U g J j a) = ev a := by
    intro a
    exact (Ideal.Quotient.lift_mk _ _ _).trans (hevL a)
  have hratio : ∀ b : Σ i : J, Option (Fin (n i)), evD (ratio U g J j b) =
      ev (ychart U g J b.1 b.2) * (ev (ychart U g J b.1 (j b.1)))⁻¹ := by
    intro b
    rw [ratio, map_mul, hevD]
    congr 1
    have hu := isUnit_toDq U g J j b.1.2
    have h1 : evD (toDq U g J j (ychart U g J b.1 (j b.1))) *
        evD (Ring.inverse (toDq U g J j (ychart U g J b.1 (j b.1)))) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
    rw [hevD] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hpos : ∀ i ∈ J, 0 < O.valuation (ev (ychart U g J i (j i))) :=
    fun i hi => lt_of_lt_of_le zero_lt_one (hone i hi)
  have hratioO : ∀ b, evD (ratio U g J j b) ∈ O := by
    intro b
    rw [hratio, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hmax _ b.1.2 _) (hpos _ b.1.2).le
  have hkap : ∀ c, ev (kap f (J.inf U) c) = algebraMap K L c := by
    have e : Spec.map (CommRingCat.ofHom (kap f (J.inf U)) ≫ coord x (J.inf U) hxV) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [Spec.map_comp, ← fromSpec_comp_eq f hV, ← Category.assoc, point_eq x hV hxV, hx]
    have e2 := Spec.map_injective e
    intro c
    exact congrArg (fun φ => φ.hom c) e2
  have hpO : ∀ i, evD (MvPolynomial.eval₂ (kapD U g f J j) (ratio U g J j) (p i)) ∈ O := by
    intro i
    rw [MvPolynomial.eval₂_comp_left]
    refine eval₂_mem_valuationSubring O _ _ _ (fun c hc => ?_) (fun b => hratioO b)
    change evD (toDq U g J j (kap f (J.inf U) c)) ∈ O
    rw [hevD, hkap]
    exact hT i c hc
  by_contra hcon
  push Not at hcon
  have hbig : ∀ i : J, 1 < O.valuation (ev (ychart U g J i (j i))) := by
    intro i
    obtain ⟨k, hk⟩ := hcon i i.2
    rw [← O.valuation_le_one_iff, not_le] at hk
    exact lt_of_lt_of_le hk (hmax i i.2 k)
  have hsum := congrArg (fun a => O.valuation (evD a)) hp
  simp only [map_one, map_sum, map_mul] at hsum
  have hlt : O.valuation (∑ i : J, evD (MvPolynomial.eval₂ (kapD U g f J j) (ratio U g J j) (p i)) *
      evD (ratio U g J j ⟨i, none⟩)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]
    have h1 := (O.valuation_le_one_iff _).mpr (hpO i)
    have h2 : O.valuation (evD (ratio U g J j ⟨i, none⟩)) < 1 := by
      rw [hratio, map_mul, ychart_none, map_one, map_one, one_mul, map_inv₀]
      exact (inv_lt_one₀ (hpos i i.2)).mpr (hbig i)
    calc O.valuation (evD (MvPolynomial.eval₂ (kapD U g f J j) (ratio U g J j) (p i))) *
          O.valuation (evD (ratio U g J j ⟨i, none⟩))
        ≤ 1 * O.valuation (evD (ratio U g J j ⟨i, none⟩)) := by gcongr
      _ < 1 := by rw [one_mul]; exact h2
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

end Chart3

end AbelianBadPlaces

namespace AbelianBadPlaces

variable {K : Type} [Field K]

theorem affine_finset_inf {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [IsSeparated f] {ι : Type}
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (J : Finset ι) (hJ : J.Nonempty) :
    IsAffineOpen (J.inf U) := by
  have e : terminal.from X = f ≫ terminal.from _ := terminal.hom_ext _ _
  have : IsSeparated (terminal.from X) := by rw [e]; infer_instance
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => rw [Finset.inf_singleton]; exact hU a
  | cons a s ha hs ih => rw [Finset.inf_cons]; exact (hU a).inf ih

/-- **Integral chart theorem.** For `X` proper over a field `K` with a finite affine cover and
finitely many sections on each chart, there is a finite set `T ⊆ K` such that for every
valuation ring `O` (of a field `L ⊇ K`) containing `T`, every `L`-point of `X` lies in a chart
on which all the given sections take values in `O`. -/
theorem integral_chart {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [UniversallyClosed f]
    [IsSeparated f] {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens) {n : ι → ℕ}
    (g : (i : ι) → Fin (n i) → Γ(X, U i)) (hU : ∀ i, IsAffineOpen (U i))
    (hcov : ∀ p : X, ∃ i, p ∈ U i) :
    ∃ T : Finset K, ∀ (L : Type) [Field L] [Algebra K L] (O : ValuationSubring L),
      (∀ t ∈ T, algebraMap K L t ∈ O) →
      ∀ x : Spec (.of L) ⟶ X, x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      ∃ i, ∃ h : x ⁻¹ᵁ U i = ⊤, ∀ k, (coord x (U i) h).hom (g i k) ∈ O := by
  classical
  have hcert : ∀ Jj : Finset ι × ((i : ι) → Option (Fin (n i))), Jj.1.Nonempty →
      Cert U g f Jj.1 Jj.2 := fun Jj hJ =>
    cert_exists U g f hcov Jj.1 (affine_finset_inf f U hU Jj.1 hJ) Jj.2
  choose P hP using hcert
  refine ⟨Finset.univ.biUnion (fun Jj => if hJ : Jj.1.Nonempty then
    Finset.univ.biUnion (fun i => (P Jj hJ i).coeffs) else ∅), ?_⟩
  intro L _ _ O hT x hx
  obtain ⟨y⟩ : Nonempty (Spec (.of L)) := inferInstance
  let J : Finset ι := Finset.univ.filter (fun i => x y ∈ U i)
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hcov (x y)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hmemJ : ∀ i, i ∈ J ↔ x y ∈ U i := fun i => by simp [J]
  have hxV : x ⁻¹ᵁ J.inf U = ⊤ := by
    rw [open_eq_top_iff _ y]
    change x y ∈ J.inf U
    refine Finset.inf_induction (p := fun W : X.Opens => x y ∈ W) trivial
      (fun a ha b hb => TopologicalSpace.Opens.mem_inf.mpr ⟨ha, hb⟩) ?_
    intro i hi
    exact (hmemJ i).mp hi
  have hout : ∀ i ∉ J, x ⁻¹ᵁ U i ≠ ⊤ := by
    intro i hi h
    exact hi ((hmemJ i).mpr ((open_eq_top_iff _ y).mp h))
  let ev := (coord x (J.inf U) hxV).hom
  have hj : ∀ i, ∃ k₀ : Option (Fin (n i)), ∀ k, O.valuation (ev (ychart U g J i k)) ≤
      O.valuation (ev (ychart U g J i k₀)) := by
    intro i
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ
      (fun k => O.valuation (ev (ychart U g J i k))) Finset.univ_nonempty
    exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ _)⟩
  choose j hjmax using hj
  have hT' : ∀ i, ∀ c ∈ (P (J, j) hJ i).coeffs, algebraMap K L c ∈ O := by
    intro i c hc
    apply hT
    refine Finset.mem_biUnion.mpr ⟨(J, j), Finset.mem_univ _, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hJ)]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩
  obtain ⟨i, hiJ, hi⟩ := eval_cert U g f J (affine_finset_inf f U hU J hJ) j _ (hP (J, j) hJ)
    O hT' x hx hxV hout (fun i _ k => hjmax i k)
  have hUi : x ⁻¹ᵁ U i = ⊤ := (open_eq_top_iff _ y).mpr ((hmemJ i).mp hiJ)
  refine ⟨i, hUi, fun k => ?_⟩
  rw [coord_res x (Finset.inf_le hiJ) hxV hUi]
  have := hi (some k)
  rw [ychart, dite_eq_left_of_eq_true (eq_true hiJ)] at this
  exact this

end AbelianBadPlaces

namespace AbelianBadPlaces

/-- The structure ring map `R → Γ(G, W)`. -/
noncomputable def kapR {R : Type} [CommRing R] {G : Scheme.{0}} (gh : G ⟶ Spec (.of R))
    (W : G.Opens) : R →+* Γ(G, W) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ gh.appLE ⊤ W le_top).hom

theorem fromSpec_comp_eqR {R : Type} [CommRing R] {G : Scheme.{0}} (gh : G ⟶ Spec (.of R))
    {W : G.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ≫ gh = Spec.map (CommRingCat.ofHom (kapR gh W)) := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec gh (isAffineOpen_top _) hW le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  rw [← this, kapR, CommRingCat.ofHom_hom, Spec.map_comp]

/-- Valuative extension of points of the generic fibre, from integral charts. -/
theorem hext_of_charts {K R : Type} [Field K] [CommRing R] (κ : R →+* K)
    {X G : Scheme.{0}} (f : X ⟶ Spec (.of K)) (gh : G ⟶ Spec (.of R)) (j : X ⟶ G)
    (hj : j ≫ gh = f ≫ Spec.map (CommRingCat.ofHom κ))
    {ι : Type} (U : ι → X.Opens) (W : ι → G.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (hUW : ∀ i, U i ≤ j ⁻¹ᵁ W i) {n : ι → ℕ} (t : (i : ι) → Fin (n i) → Γ(G, W i))
    (hgen : ∀ i, ∀ a : Γ(G, W i),
      a ∈ Subring.closure (Set.range (t i) ∪ Set.range (kapR gh (W i))))
    (hInt : ∀ (L : Type) [Field L] [Algebra K L] (O : ValuationSubring L),
      (∀ r, algebraMap K L (κ r) ∈ O) →
      ∀ x : Spec (.of L) ⟶ X, x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      ∃ i, ∃ h : x ⁻¹ᵁ U i = ⊤, ∀ k,
        (coord x (U i) h).hom (j.appLE (W i) (U i) (hUW i) (t i k)) ∈ O)
    {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
    (x : Spec (.of L) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom κL))
    (φ : R →+* O) (hφ : (algebraMap O L).comp φ = κL.comp κ) :
    ∃ l : Spec (.of O) ⟶ G, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
      l ≫ gh = Spec.map (CommRingCat.ofHom φ) := by
  let _ : Algebra K L := κL.toAlgebra
  have hO : ∀ r, algebraMap K L (κ r) ∈ O := fun r => by
    change κL (κ r) ∈ O
    rw [← RingHom.comp_apply, ← hφ]
    exact (φ r).2
  obtain ⟨i, hi, hk⟩ := hInt L O hO x hx
  have hy : (x ≫ j) ⁻¹ᵁ W i = ⊤ := by
    rw [Scheme.Hom.comp_preimage, eq_top_iff, ← hi]
    exact Scheme.Hom.preimage_mono x (hUW i)
  have hcy := coord_comp x j (hUW i) hi hy
  have hR : ∀ r, (coord (x ≫ j) (W i) hy).hom (kapR gh (W i) r) = κL (κ r) := by
    have e : Spec.map (CommRingCat.ofHom (kapR gh (W i)) ≫ coord (x ≫ j) (W i) hy) =
        Spec.map (CommRingCat.ofHom (κL.comp κ)) := by
      rw [Spec.map_comp, ← fromSpec_comp_eqR gh (hW i), ← Category.assoc,
        point_eq (x ≫ j) (hW i) hy, Category.assoc, hj, ← Category.assoc, hx, ← Spec.map_comp]
      rfl
    intro r
    exact congrArg (fun φ => φ.hom r) (Spec.map_injective e)
  have hmem : ∀ a, (coord (x ≫ j) (W i) hy).hom a ∈ O := by
    intro a
    induction hgen i a using Subring.closure_induction with
    | mem b hb =>
      rcases hb with ⟨k, rfl⟩ | ⟨r, rfl⟩
      · rw [hcy]; exact hk k
      · rw [hR]; exact hO r
    | zero => rw [map_zero]; exact zero_mem O
    | one => rw [map_one]; exact one_mem O
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let ψ : Γ(G, W i) →+* O := (coord (x ≫ j) (W i) hy).hom.codRestrict O hmem
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ (hW i).fromSpec, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap O L) =
        coord (x ≫ j) (W i) hy := by
      ext a; rfl
    rw [this, point_eq]
  · rw [Category.assoc, fromSpec_comp_eqR gh (hW i), ← Spec.map_comp]
    congr 1
    ext r
    change (coord (x ≫ j) (W i) hy).hom (kapR gh (W i) r) = algebraMap O L (φ r)
    rw [hR, ← RingHom.comp_apply, ← RingHom.comp_apply, hφ]

end AbelianBadPlaces

/-!
任务 B（Gemini Lemma 0.1）：φ : A → B，s 有限，φ(s) 生成单位理想，且每个 A_f → B_(φ f) 双射，
则 Spec B → Spec A 是开浸入。附带 range_SpecMap_of_cover：像中的点恰是某个 f ∈ s 不在其中的素理想
（即像等于 ⋃_(f∈s) D(f)，写成逐点形式以避免 Spec 载体与 PrimeSpectrum 的类型转换）。
证明：用 IsOpenImmersion.of_forall_source_exists；D(φ f) 上的复合等于 iso 接 Spec A_f → Spec A；单射由 D(φ f) 覆盖得到。
-/

open AlgebraicGeometry CategoryTheory

namespace AbelianBadPlaces

theorem isOpenImmersion_SpecMap_of_cover {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (s : Finset A) (hspan : Ideal.span ((φ : A → B) '' s) = ⊤)
    (hloc : ∀ f ∈ s, Function.Bijective (Localization.awayMap φ f)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by
  have hsq : ∀ f : A,
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f)))) ≫
        Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (Localization.awayMap φ f)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) := by
    intro f
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact (IsLocalization.map_comp _).symm
  have hopen : ∀ f ∈ s, IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f)))) ≫
        Spec.map (CommRingCat.ofHom φ)) := by
    intro f hf
    rw [hsq]
    have : IsIso (CommRingCat.ofHom (Localization.awayMap φ f)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hloc f hf)
    have := IsOpenImmersion.of_isLocalization (S := Localization.Away f) f
    infer_instance
  have hrange : ∀ (f : A) (x : PrimeSpectrum B),
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f))))) ↔
        φ f ∉ x.asIdeal := by
    intro f x
    have h := PrimeSpectrum.localization_away_comap_range (Localization.Away (φ f)) (φ f)
    rw [← PrimeSpectrum.mem_basicOpen, ← SetLike.mem_coe, ← h]
    rfl
  have hcov : ∀ x : PrimeSpectrum B, ∃ f ∈ s, φ f ∉ x.asIdeal := by
    intro x
    by_contra hx
    push Not at hx
    apply x.isPrime.ne_top
    rw [eq_top_iff, ← hspan, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact hx f hf
  have hinj : Function.Injective (Spec.map (CommRingCat.ofHom φ)) := by
    intro x y hxy
    obtain ⟨f, hf, hxf⟩ := hcov x
    have hyf : φ f ∉ y.asIdeal := by
      have hc : (Ideal.comap φ x.asIdeal) = Ideal.comap φ y.asIdeal :=
        congrArg PrimeSpectrum.asIdeal hxy
      intro hy
      apply hxf
      have : f ∈ Ideal.comap φ y.asIdeal := hy
      rw [← hc] at this
      exact this
    obtain ⟨x', rfl⟩ := (hrange f x).mpr hxf
    obtain ⟨y', rfl⟩ := (hrange f y).mpr hyf
    have := hopen f hf
    have hi := (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f)))) ≫
        Spec.map (CommRingCat.ofHom φ)).isOpenEmbedding.injective
    congr 1
    apply hi
    simpa using hxy
  refine IsOpenImmersion.of_forall_source_exists _ hinj ?_
  intro x
  obtain ⟨f, hf, hxf⟩ := hcov x
  refine ⟨_, Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f)))),
    IsOpenImmersion.of_isLocalization (φ f), ?_, hopen f hf⟩
  exact (hrange f x).mpr hxf

theorem range_SpecMap_of_cover {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (s : Finset A) (hspan : Ideal.span ((φ : A → B) '' s) = ⊤)
    (hloc : ∀ f ∈ s, Function.Bijective (Localization.awayMap φ f)) :
    ∀ x : PrimeSpectrum A, x ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ↔
      ∃ f ∈ s, f ∉ x.asIdeal := by
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    by_contra hx
    push Not at hx
    apply (y : PrimeSpectrum B).isPrime.ne_top
    rw [eq_top_iff, ← hspan, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact hx f hf
  · rintro ⟨f, hf, hxf⟩
    have hsq : Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f)))) ≫
          Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom (Localization.awayMap φ f)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact (IsLocalization.map_comp _).symm
    have : IsIso (CommRingCat.ofHom (Localization.awayMap φ f)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hloc f hf)
    have h := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
    have hx : x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← SetLike.mem_coe, ← h] at hxf
      exact hxf
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := (Spec.map (CommRingCat.ofHom (Localization.awayMap φ f))).surjective z
    refine ⟨Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ f)))) w, ?_⟩
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]

end AbelianBadPlaces

namespace AbelianBadPlaces

section SubGlue

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]

theorem awaySub_mul (C : Subalgebra R F) (f : F) {x y : F}
    (hx : ∃ n : ℕ, f ^ n * x ∈ C) (hy : ∃ n : ℕ, f ^ n * y ∈ C) :
    ∃ n : ℕ, f ^ n * (x * y) ∈ C := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n + m, ?_⟩
  have := C.mul_mem hn hm
  rw [pow_add]
  convert this using 1
  ring

theorem awaySub_add (C : Subalgebra R F) (f : F) (hf : f ∈ C) {x y : F}
    (hx : ∃ n : ℕ, f ^ n * x ∈ C) (hy : ∃ n : ℕ, f ^ n * y ∈ C) :
    ∃ n : ℕ, f ^ n * (x + y) ∈ C := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n + m, ?_⟩
  have h1 := C.mul_mem (C.pow_mem hf m) hn
  have h2 := C.mul_mem (C.pow_mem hf n) hm
  have := C.add_mem h1 h2
  rw [pow_add]
  convert this using 1
  ring

/-- The elements of `F` that become elements of `C` after multiplying by a power of `f`. -/
def awaySub (C : Subalgebra R F) (f : F) (hf : f ∈ C) : Subalgebra R F :=
  { carrier := {x | ∃ n : ℕ, f ^ n * x ∈ C},
    mul_mem' := fun hx hy => awaySub_mul C f hx hy,
    algebraMap_mem' := fun r => ⟨0, by simpa using C.algebraMap_mem r⟩, add_mem' :=
      fun hx hy => awaySub_add C f hf hx hy }

theorem le_awaySub (C : Subalgebra R F) (f : F) (hf : f ∈ C) : C ≤ awaySub C f hf :=
  fun x hx => ⟨0, by simpa using hx⟩

theorem inv_mem_awaySub (C : Subalgebra R F) (f : F) (hf : f ∈ C) (h0 : f ≠ 0) :
    f⁻¹ ∈ awaySub C f hf :=
  ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact C.one_mem⟩

/-- `awaySub C f` is the localization of `C` away from `f`. -/
theorem isLocalization_awaySub (C : Subalgebra R F) (f : F) (hf : f ∈ C) (h0 : f ≠ 0) :
    letI : Algebra C (awaySub C f hf) := (Subalgebra.inclusion (le_awaySub C f hf)).toRingHom.toAlgebra
    IsLocalization.Away (⟨f, hf⟩ : C) (awaySub C f hf) := by
  letI : Algebra C (awaySub C f hf) := (Subalgebra.inclusion (le_awaySub C f hf)).toRingHom.toAlgebra
  constructor
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨f⁻¹ ^ n, Subalgebra.pow_mem _ (inv_mem_awaySub C f hf h0) n⟩, ?_⟩
    apply Subtype.ext
    change (f ^ n) * f⁻¹ ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  · rintro ⟨x, n, hn⟩
    refine ⟨⟨⟨_, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change x * f ^ n = f ^ n * x
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : F) = y := by have h' := congrArg Subtype.val hxy; exact h'
    rw [Subtype.ext this]

/-- Open immersion criterion for an inclusion of subalgebras of a field. -/
theorem isOpenImmersion_inclusion {C D : Subalgebra R F} (h : C ≤ D) (s : Finset F)
    (hs : ∀ f ∈ s, f ∈ C) (h0 : ∀ f ∈ s, f ≠ 0)
    (hspan : ∃ c : F → F, (∀ f ∈ s, c f ∈ D) ∧ ∑ f ∈ s, c f * f = 1)
    (hloc : ∀ f ∈ s, ∀ d ∈ D, ∃ n : ℕ, f ^ n * d ∈ C) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)) := by
  classical
  let φ : C →+* D := (Subalgebra.inclusion h).toRingHom
  let s' : Finset C := s.attach.image fun f => ⟨f.1, hs f.1 f.2⟩
  have hφinj : Function.Injective φ := Subalgebra.inclusion_injective h
  apply isOpenImmersion_SpecMap_of_cover φ s'
  · obtain ⟨c, hc, hsum⟩ := hspan
    rw [Ideal.eq_top_iff_one]
    have : (1 : D) = ∑ f ∈ s.attach, (⟨c f.1, hc f.1 f.2⟩ : D) * φ ⟨f.1, hs f.1 f.2⟩ := by
      apply Subtype.ext
      change (1 : F) = D.val _
      rw [map_sum]
      simp only [map_mul]
      rw [← hsum, ← Finset.sum_attach s (fun f => c f * f)]
      rfl
    rw [this]
    refine Ideal.sum_mem _ fun f _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    exact ⟨⟨f.1, hs f.1 f.2⟩, Finset.mem_image.mpr ⟨f, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · intro g hg
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hg
    have hf0 : (f.1 : F) ≠ 0 := h0 f.1 f.2
    constructor
    · rw [Localization.awayMap_injective_iff]
      intro a ha
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      exact hφinj (by rw [ha, map_zero])
    · rw [Localization.awayMap_surjective_iff]
      intro d
      obtain ⟨n, hn⟩ := hloc f.1 f.2 d d.2
      refine ⟨⟨_, hn⟩, n, ?_⟩
      apply Subtype.ext
      rfl

end SubGlue

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits

section Glue

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]

theorem exists_not_mem_of_comap {C D : Subalgebra R F} (h : C ≤ D) (s : Finset F)
    (hs : ∀ f ∈ s, f ∈ C) (hspan : ∃ c : F → F, (∀ f ∈ s, c f ∈ D) ∧ ∑ f ∈ s, c f * f = 1)
    (y : PrimeSpectrum D) :
    ∃ f, ∃ hf : f ∈ s, (⟨f, hs f hf⟩ : C) ∉ (PrimeSpectrum.comap (Subalgebra.inclusion h).toRingHom y).asIdeal := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, hc, hsum⟩ := hspan
  apply y.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have : (1 : D) = ∑ f ∈ s.attach, (⟨c f.1, hc f.1 f.2⟩ : D) * ⟨f.1, h (hs f.1 f.2)⟩ := by
    apply Subtype.ext
    change (1 : F) = D.val _
    rw [map_sum]
    simp only [map_mul]
    rw [← hsum, ← Finset.sum_attach s (fun f => c f * f)]
    rfl
  rw [this]
  exact Ideal.sum_mem _ fun f _ => Ideal.mul_mem_left _ _ (hcon f.1 f.2)

theorem exists_prime_lift {C D : Subalgebra R F} (h : C ≤ D) (f : F) (hf : f ∈ C) (h0 : f ≠ 0)
    (hD : D ≤ awaySub C f hf) (p : PrimeSpectrum C) (hp : (⟨f, hf⟩ : C) ∉ p.asIdeal) :
    ∃ q : PrimeSpectrum D, PrimeSpectrum.comap (Subalgebra.inclusion h).toRingHom q = p := by
  letI : Algebra C (awaySub C f hf) :=
    (Subalgebra.inclusion (le_awaySub C f hf)).toRingHom.toAlgebra
  have := isLocalization_awaySub C f hf h0
  have hr := PrimeSpectrum.localization_away_comap_range (awaySub C f hf) (⟨f, hf⟩ : C)
  have hpm : p ∈ Set.range (PrimeSpectrum.comap (algebraMap C (awaySub C f hf))) := by
    rw [hr]; exact hp
  obtain ⟨qE, hqE⟩ := hpm
  refine ⟨PrimeSpectrum.comap (Subalgebra.inclusion hD).toRingHom qE, ?_⟩
  rw [← hqE, ← PrimeSpectrum.comap_comp_apply]
  rfl

variable {ι : Type} [DecidableEq ι] (S : ι → Finset F)

/-- The chart algebra `R[S_i : i ∈ J] ⊆ F`. -/
def chart (J : Finset ι) : Subalgebra R F := Algebra.adjoin R (⋃ i ∈ J, (S i : Set F))

theorem chart_mono {J J' : Finset ι} (h : J ≤ J') : chart (R := R) S J ≤ chart S J' :=
  Algebra.adjoin_mono (Set.biUnion_subset_biUnion_left h)

theorem subset_chart {J : Finset ι} {i : ι} (hi : i ∈ J) {s : F} (hs : s ∈ S i) :
    s ∈ chart (R := R) S J :=
  Algebra.subset_adjoin (Set.mem_biUnion hi hs)

/-- Index category: nonempty finite sets of charts. -/
abbrev NE (ι : Type) := {J : Finset ι // J.Nonempty}

/-- The chart rings as a functor. -/
noncomputable def ringFunctor : NE ι ⥤ CommRingCat.{0} where
  obj J := CommRingCat.of (chart (R := R) S J.1)
  map h := CommRingCat.ofHom (Subalgebra.inclusion (chart_mono S (leOfHom h))).toRingHom

/-- The chart schemes as a functor. -/
noncomputable def schFunctor : (NE ι)ᵒᵖ ⥤ Scheme.{0} :=
  (ringFunctor (R := R) S).op ⋙ Scheme.Spec

/-- The gluing hypotheses. -/
structure GlueHyp where
  fs : Finset ι → Finset ι → Finset F
  mem : ∀ J J', J.Nonempty → J ⊆ J' → ∀ f ∈ fs J J', f ∈ chart (R := R) S J
  ne : ∀ J J' : Finset ι, ∀ f ∈ fs J J', f ≠ 0
  span : ∀ J J', J.Nonempty → J ⊆ J' → ∃ c : F → F,
    (∀ f ∈ fs J J', c f ∈ chart (R := R) S J') ∧ ∑ f ∈ fs J J', c f * f = 1
  loc : ∀ J J', J.Nonempty → J ⊆ J' → ∀ f ∈ fs J J', ∀ i ∈ J', ∀ s ∈ S i, ∃ n : ℕ,
    f ^ n * s ∈ chart (R := R) S J

variable {S}

theorem GlueHyp.loc' (H : GlueHyp (R := R) S) {J J' : Finset ι} (hJ : J.Nonempty) (h : J ⊆ J')
    {f : F} (hf : f ∈ H.fs J J') :
    chart (R := R) S J' ≤ awaySub (chart S J) f (H.mem J J' hJ h f hf) := by
  rw [chart, Algebra.adjoin_le_iff]
  intro s hs
  obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.mp hs
  exact H.loc J J' hJ h f hf i hi s hs

theorem GlueHyp.isOpenImmersion (H : GlueHyp (R := R) S) {J J' : Finset ι} (hJ : J.Nonempty)
    (h : J ⊆ J') :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (chart_mono (R := R) S h)).toRingHom)) :=
  isOpenImmersion_inclusion _ (H.fs J J') (H.mem J J' hJ h) (H.ne J J') (H.span J J' hJ h)
    (fun f hf d hd => H.loc' hJ h hf hd)

variable (R S) in
/-- Existence of gluing hypotheses, as a class. -/
class GlueOK : Prop where
  ok : Nonempty (GlueHyp (R := R) S)

/-- A chosen witness of the gluing hypotheses. -/
noncomputable def GlueOK.hyp [h : GlueOK R S] : GlueHyp (R := R) S := Classical.choice h.ok

instance [GlueOK R S] {i j : (NE ι)ᵒᵖ} (f : i ⟶ j) :
    IsOpenImmersion ((schFunctor (R := R) S).map f) :=
  (GlueOK.hyp (R := R) (S := S)).isOpenImmersion j.unop.2 (leOfHom f.unop)

end Glue

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

section Glue3

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]
variable {ι : Type} [DecidableEq ι] {S : ι → Finset F}

theorem comap_inclusion_inj [GlueOK R S] {J J' : Finset ι} (hJ : J.Nonempty) (h : J ⊆ J')
    {x y : PrimeSpectrum (chart (R := R) S J')}
    (hxy : PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S h)).toRingHom x =
      PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S h)).toRingHom y) : x = y := by
  have := (GlueOK.hyp (R := R) (S := S)).isOpenImmersion hJ h
  exact (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (chart_mono (R := R) S h)).toRingHom)).isOpenEmbedding.injective hxy

theorem exists_common_lift [GlueOK R S] {I J K : Finset ι} (hK : K.Nonempty) (hKI : K ⊆ I)
    (hKJ : K ⊆ J)
    (xi : PrimeSpectrum (chart (R := R) S I)) (xj : PrimeSpectrum (chart (R := R) S J))
    (heq : PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S hKI)).toRingHom xi =
      PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S hKJ)).toRingHom xj) :
    ∃ x : PrimeSpectrum (chart (R := R) S (I ∪ J)),
      PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S
        (Finset.subset_union_left (s₂ := J)))).toRingHom x = xi ∧
      PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S
        (Finset.subset_union_right (s₁ := I)))).toRingHom x = xj := by
  let H := GlueOK.hyp (R := R) (S := S)
  obtain ⟨f1, hf1, hn1⟩ := exists_not_mem_of_comap (chart_mono (R := R) S hKI) (H.fs K I)
    (H.mem K I hK hKI) (H.span K I hK hKI) xi
  obtain ⟨f2, hf2, hn2⟩ := exists_not_mem_of_comap (chart_mono (R := R) S hKJ) (H.fs K J)
    (H.mem K J hK hKJ) (H.span K J hK hKJ) xj
  rw [← heq] at hn2
  have hm1 := H.mem K I hK hKI f1 hf1
  have hm2 := H.mem K J hK hKJ f2 hf2
  have hm : f1 * f2 ∈ chart (R := R) S K := Subalgebra.mul_mem _ hm1 hm2
  have h0 : f1 * f2 ≠ 0 := mul_ne_zero (H.ne K I f1 hf1) (H.ne K J f2 hf2)
  have hKU : K ⊆ I ∪ J := hKI.trans Finset.subset_union_left
  have hD : chart (R := R) S (I ∪ J) ≤ awaySub (chart S K) (f1 * f2) hm := by
    rw [chart, Algebra.adjoin_le_iff]
    intro s hs
    obtain ⟨m, hm', hs⟩ := Set.mem_iUnion₂.mp hs
    rcases Finset.mem_union.mp hm' with hmI | hmJ
    · obtain ⟨n, hn⟩ := H.loc K I hK hKI f1 hf1 m hmI s hs
      refine ⟨n, ?_⟩
      have := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hm2 n) hn
      convert this using 1; ring
    · obtain ⟨n, hn⟩ := H.loc K J hK hKJ f2 hf2 m hmJ s hs
      refine ⟨n, ?_⟩
      have := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hm1 n) hn
      convert this using 1; ring
  have hp : (⟨f1 * f2, hm⟩ : chart (R := R) S K) ∉
      (PrimeSpectrum.comap (Subalgebra.inclusion (chart_mono (R := R) S hKI)).toRingHom xi).asIdeal := by
    have e : (⟨f1 * f2, hm⟩ : chart (R := R) S K) = ⟨f1, hm1⟩ * ⟨f2, hm2⟩ := rfl
    rw [e]
    exact Ideal.IsPrime.mul_notMem (PrimeSpectrum.isPrime _) hn1 hn2
  obtain ⟨q, hq⟩ := exists_prime_lift (chart_mono (R := R) S hKU) _ hm h0 hD _ hp
  refine ⟨q, ?_, ?_⟩
  · apply comap_inclusion_inj hK hKI
    rw [← hq]; rfl
  · apply comap_inclusion_inj hK hKJ
    rw [← heq, ← hq]; rfl

instance [GlueOK R S] : (schFunctor (R := R) S ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k fi fj xi xj heq
    obtain ⟨x, h1, h2⟩ := exists_common_lift k.unop.2 (leOfHom fi.unop) (leOfHom fj.unop) xi xj heq
    exact ⟨op ⟨i.unop.1 ∪ j.unop.1, i.unop.2.mono Finset.subset_union_left⟩,
      (homOfLE (Finset.subset_union_left : i.unop.1 ⊆ _)).op,
      (homOfLE (Finset.subset_union_right : j.unop.1 ⊆ _)).op, x, h1, h2⟩

end Glue3

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

section Glue4

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]
variable {ι : Type} [DecidableEq ι] [Fintype ι] (S : ι → Finset F) [GlueOK R S]

variable (R) in
/-- The glued model. -/
noncomputable abbrev glued : Scheme.{0} := colimit (schFunctor (R := R) S)

/-- The structure maps of the charts, as a cocone. -/
noncomputable def baseCocone : Cocone (schFunctor (R := R) S) where
  pt := Spec (.of R)
  ι :=
    { app J := Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J.unop.1)))
      naturality := by
        intro J J' h
        change Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
            (chart_mono (R := R) S (leOfHom h.unop))).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J'.unop.1))) =
          Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J.unop.1))) ≫ 𝟙 _
        rw [Category.comp_id, ← Spec.map_comp]
        rfl }

variable (R) in
/-- The structure map of the glued model. -/
noncomputable def toBase : glued R S ⟶ Spec (.of R) := colimit.desc _ (baseCocone S)

@[simp]
theorem ι_toBase (J : (NE ι)ᵒᵖ) :
    colimit.ι (schFunctor (R := R) S) J ≫ toBase R S =
      Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J.unop.1))) :=
  colimit.ι_desc _ _

instance (J : (NE ι)ᵒᵖ) : IsAffine ((schFunctor (R := R) S).obj J) := by
  dsimp [schFunctor]; infer_instance

theorem finiteType_chart (J : Finset ι) :
    (algebraMap R (chart (R := R) S J)).FiniteType := by
  classical
  have : (chart (R := R) S J).FG := by
    rw [chart]
    have : (⋃ i ∈ J, (S i : Set F)) = ((J.biUnion S : Finset F) : Set F) := by simp
    rw [this]
    exact Subalgebra.fg_adjoin_finset _
  exact RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType _).mp this)

instance : LocallyOfFiniteType (toBase R S) := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply IsZariskiLocalAtSource.of_openCover (P := (@LocallyOfFiniteType : MorphismProperty Scheme.{0}))
    (Scheme.IsLocallyDirected.openCover (schFunctor (R := R) S))
  intro J
  change LocallyOfFiniteType (colimit.ι (schFunctor (R := R) S) (J : (NE ι)ᵒᵖ) ≫ toBase R S)
  rw [ι_toBase S (J : (NE ι)ᵒᵖ)]
  have h := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap R (chart (R := R) S (J : (NE ι)ᵒᵖ).unop.1)))).mpr
    (finiteType_chart S _)
  exact h

theorem range_ι_cover (x : glued R S) :
    ∃ J : (NE ι)ᵒᵖ, x ∈ Set.range (colimit.ι (schFunctor (R := R) S) J) := by
  obtain ⟨J, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective _ x
  exact ⟨J, y, hy⟩

instance : CompactSpace (glued R S) := by
  constructor
  have : (Set.univ : Set (glued R S)) =
      ⋃ J : (NE ι)ᵒᵖ, Set.range (colimit.ι (schFunctor (R := R) S) J) := by
    ext x; simpa using range_ι_cover S x
  rw [this]
  exact isCompact_iUnion fun J => isCompact_range (colimit.ι (schFunctor (R := R) S) J).continuous

instance : QuasiCompact (toBase R S) :=
  (quasiCompact_iff_compactSpace _).mpr inferInstance

instance [IsNoetherianRing R] : QuasiSeparated (toBase R S) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toBase R S)
  infer_instance

end Glue4

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

section Glue5

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → Finset F} [GlueOK R S]

/-- The index of a finite set of charts. -/
def ix (J : Finset ι) (hJ : J.Nonempty) : (NE ι)ᵒᵖ := op ⟨J, hJ⟩

/-- The chart inclusion as a ring map. -/
noncomputable abbrev incl {J J' : Finset ι} (h : J ⊆ J') :
    chart (R := R) S J →+* chart (R := R) S J' :=
  (Subalgebra.inclusion (chart_mono (R := R) S h)).toRingHom

variable (R S) in
/-- The chart open immersions. -/
noncomputable def ιc (J : Finset ι) (hJ : J.Nonempty) :
    Spec (.of (chart (R := R) S J)) ⟶ glued R S :=
  colimit.ι (schFunctor (R := R) S) (ix J hJ)

instance (J : Finset ι) (hJ : J.Nonempty) : IsOpenImmersion (ιc R S J hJ) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (schFunctor (R := R) S) (ix J hJ)))

theorem ιc_toBase (J : Finset ι) (hJ : J.Nonempty) :
    ιc R S J hJ ≫ toBase R S = Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J))) :=
  ι_toBase (R := R) S (ix J hJ)

theorem ι_eq_map_ι {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) (h : J ⊆ J') :
    ιc R S J' hJ' = Spec.map (CommRingCat.ofHom (incl (R := R) (S := S) h)) ≫ ιc R S J hJ := by
  have := colimit.w (schFunctor (R := R) S) (show ix J' hJ' ⟶ ix J hJ from (homOfLE h).op)
  exact this.symm

theorem range_ι_subset {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) (h : J ⊆ J') :
    Set.range (ιc R S J' hJ') ⊆
      Set.range (ιc R S J hJ) := by
  rintro _ ⟨x, rfl⟩
  rw [ι_eq_map_ι hJ hJ' h, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

theorem exists_singleton_mem (x : glued R S) :
    ∃ i : ι, x ∈ Set.range (ιc R S {i} (Finset.singleton_nonempty i)) := by
  obtain ⟨J, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (schFunctor (R := R) S) x
  obtain ⟨i, hi⟩ := J.unop.2
  exact ⟨i, range_ι_subset (S := S) (Finset.singleton_nonempty i) J.unop.2
    (Finset.singleton_subset_iff.mpr hi) ⟨y, hy⟩⟩


/-- A morphism into the glued scheme whose image lies in a chart factors through it. -/
theorem factor_chart {O : Type} [CommRing O] (l : Spec (.of O) ⟶ glued R S)
    {J : Finset ι} (hJ : J.Nonempty)
    (hl : Set.range l ⊆ Set.range (ιc R S J hJ)) :
    ∃ ψ : chart (R := R) S J →+* O,
      l = Spec.map (CommRingCat.ofHom ψ) ≫ ιc R S J hJ := by
  let m := IsOpenImmersion.lift (ιc R S J hJ) l hl
  refine ⟨(Spec.preimage (R := CommRingCat.of (chart (R := R) S J)) (S := CommRingCat.of O) m).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact (IsOpenImmersion.lift_fac _ _ _).symm

/-- Morphisms from a local scheme factor through a single chart. -/
theorem factor_local {O : Type} [CommRing O] [IsLocalRing O] (l : Spec (.of O) ⟶ glued R S) :
    ∃ i : ι, ∃ ψ : chart (R := R) S {i} →+* O,
      l = Spec.map (CommRingCat.ofHom ψ) ≫
        ιc R S {i} (Finset.singleton_nonempty i) := by
  obtain ⟨i, hi⟩ := exists_singleton_mem (S := S) (l (IsLocalRing.closedPoint O))
  refine ⟨i, factor_chart l _ ?_⟩
  have htop := Scheme.preimage_eq_top_of_closedPoint_mem l
    (U := (ιc R S {i} (Finset.singleton_nonempty i)).opensRange) hi
  rintro _ ⟨y, rfl⟩
  have : y ∈ l ⁻¹ᵁ (ιc R S {i} (Finset.singleton_nonempty i)).opensRange := by rw [htop]; trivial
  exact this

end Glue5

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

theorem specMap_comp' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]; rfl

theorem ringHom_eq_of_specMap {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

section Glue6

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → Finset F} [GlueOK R S]

theorem range_mem_of_two {X : Scheme.{0}} (x : X ⟶ glued R S) {i k : ι}
    (a : X ⟶ Spec (.of (chart (R := R) S {i}))) (b : X ⟶ Spec (.of (chart (R := R) S {k})))
    (ha : x = a ≫ ιc R S {i} (Finset.singleton_nonempty i))
    (hb : x = b ≫ ιc R S {k} (Finset.singleton_nonempty k)) :
    Set.range x ⊆ Set.range (ιc R S ({i} ∪ {k})
      ((Finset.singleton_nonempty i).mono Finset.subset_union_left)) := by
  rintro _ ⟨p, rfl⟩
  have e : colimit.ι (schFunctor (R := R) S) (ix {i} (Finset.singleton_nonempty i)) (a p) =
      colimit.ι (schFunctor (R := R) S) (ix {k} (Finset.singleton_nonempty k)) (b p) := by
    change ιc R S {i} _ (a p) = ιc R S {k} _ (b p)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← ha, ← hb]
  obtain ⟨m, fi, fk, y, hy1, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff _).mp e
  have hsub : {i} ∪ {k} ⊆ m.unop.1 :=
    Finset.union_subset (leOfHom fi.unop) (leOfHom fk.unop)
  have hx : x p = colimit.ι (schFunctor (R := R) S) m y := by
    rw [ha, Scheme.Hom.comp_apply]
    change colimit.ι (schFunctor (R := R) S) (ix {i} _) (a p) = _
    rw [← hy1, ← Scheme.Hom.comp_apply, colimit.w]
  rw [hx]
  exact range_ι_subset (S := S) _ m.unop.2 hsub ⟨y, rfl⟩

theorem lifts_eq {O L : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field L]
    [Algebra O L] [IsFractionRing O L] (l1 l2 : Spec (.of O) ⟶ glued R S)
    (h : Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l1 =
      Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l2) : l1 = l2 := by
  obtain ⟨i, ψ1, rfl⟩ := factor_local (S := S) l1
  obtain ⟨k, ψ2, rfl⟩ := factor_local (S := S) l2
  have hinj : Function.Injective (algebraMap O L) := IsFractionRing.injective O L
  have hI : ({i} ∪ {k} : Finset ι).Nonempty :=
    (Finset.singleton_nonempty i).mono Finset.subset_union_left
  have hr := range_mem_of_two (S := S)
    (Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ Spec.map (CommRingCat.ofHom ψ1) ≫
      ιc R S {i} (Finset.singleton_nonempty i)) _ _ (Category.assoc _ _ _).symm
    (by rw [h, ← Category.assoc])
  obtain ⟨χ, hχ⟩ := factor_chart _ hI hr
  have hsi : ({i} : Finset ι) ⊆ {i} ∪ {k} := Finset.subset_union_left
  have hsk : ({k} : Finset ι) ⊆ {i} ∪ {k} := Finset.subset_union_right
  have c1 : χ.comp (incl (R := R) (S := S) hsi) = (algebraMap O L).comp ψ1 := by
    apply ringHom_eq_of_specMap
    rw [← specMap_comp', ← specMap_comp']
    rw [← cancel_mono (ιc R S {i} (Finset.singleton_nonempty i)), Category.assoc,
      ← ι_eq_map_ι (Finset.singleton_nonempty i) hI hsi, ← hχ, Category.assoc]
  have c2 : χ.comp (incl (R := R) (S := S) hsk) = (algebraMap O L).comp ψ2 := by
    apply ringHom_eq_of_specMap
    rw [← specMap_comp', ← specMap_comp']
    rw [← cancel_mono (ιc R S {k} (Finset.singleton_nonempty k)), Category.assoc,
      ← ι_eq_map_ι (Finset.singleton_nonempty k) hI hsk, ← hχ, h, Category.assoc]
  have hgen : ∀ y : chart (R := R) S ({i} ∪ {k}), χ y ∈ (algebraMap O L).range := by
    rintro ⟨y, hy⟩
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨m, hm, hz⟩ := Set.mem_iUnion₂.mp hz
      rcases Finset.mem_union.mp hm with hm | hm
      · rw [Finset.mem_singleton.mp hm] at hz
        have := congrArg (fun φ => φ ⟨z, subset_chart S (Finset.mem_singleton_self i) hz⟩) c1
        exact ⟨ψ1 _, this.symm⟩
      · rw [Finset.mem_singleton.mp hm] at hz
        have := congrArg (fun φ => φ ⟨z, subset_chart S (Finset.mem_singleton_self k) hz⟩) c2
        exact ⟨ψ2 _, this.symm⟩
    | algebraMap r =>
      have := congrArg (fun φ => φ (algebraMap R (chart (R := R) S {i}) r)) c1
      exact ⟨ψ1 _, this.symm⟩
    | add y z hy hz ihy ihz =>
      have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : chart (R := R) S ({i} ∪ {k})) =
        ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]; exact Subring.add_mem _ ihy ihz
    | mul y z hy hz ihy ihz =>
      have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : chart (R := R) S ({i} ∪ {k})) =
        ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]; exact Subring.mul_mem _ ihy ihz
  let eO : O ≃+* (algebraMap O L).range := RingEquiv.ofBijective (algebraMap O L).rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), RingHom.rangeRestrict_surjective (algebraMap O L)⟩
  let χ' : chart (R := R) S ({i} ∪ {k}) →+* O :=
    eO.symm.toRingHom.comp (χ.codRestrict (algebraMap O L).range hgen)
  have hχ' : (algebraMap O L).comp χ' = χ := by
    ext y
    change ((eO (eO.symm _)) : L) = χ y
    rw [RingEquiv.apply_symm_apply]; rfl
  have d1 : χ'.comp (incl (R := R) (S := S) hsi) = ψ1 := by
    ext y; apply hinj
    have := congrArg (fun φ => φ y) c1
    rw [← hχ'] at this; exact this
  have d2 : χ'.comp (incl (R := R) (S := S) hsk) = ψ2 := by
    ext y; apply hinj
    have := congrArg (fun φ => φ y) c2
    rw [← hχ'] at this; exact this
  rw [← d1, ← d2, ← specMap_comp' (incl (R := R) (S := S) hsi) χ',
    ← specMap_comp' (incl (R := R) (S := S) hsk) χ', Category.assoc, Category.assoc,
    ← ι_eq_map_ι (Finset.singleton_nonempty i) hI hsi,
    ← ι_eq_map_ι (Finset.singleton_nonempty k) hI hsk]

theorem uniqueness_toBase : ValuativeCriterion.Uniqueness (toBase R S) := by
  intro Sq
  constructor
  intro l1 l2
  have := lifts_eq (S := S) (L := Sq.K) l1.l l2.l (by rw [l1.fac_left, l2.fac_left])
  cases l1; cases l2
  simp only at this
  subst this
  rfl

instance [IsNoetherianRing R] : IsSeparated (toBase R S) :=
  IsSeparated.of_valuativeCriterion _ uniqueness_toBase

end Glue6

end AbelianBadPlaces

open AlgebraicGeometry CategoryTheory Limits

namespace AbelianBadPlaces

theorem isAffineOpen_inf_of_sep {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [IsSeparated f] {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) :=
  isAffineHom_diagonal_iff (f := f) |>.mp inferInstance ⊤ (isAffineOpen_top _)
    U (by simp) V (by simp) hU hV

theorem sep_gen {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [IsSeparated f] {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Γ(X, U ⊓ V)) :
    x ∈ Subring.closure
      (Set.range (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom ∪
       Set.range (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom) := by
  have hUV : IsAffineOpen (U ⊓ V) := isAffineOpen_inf_of_sep f hU hV
  set rU : Γ(X, U) ⟶ Γ(X, U ⊓ V) := X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
    with hrU
  set rV : Γ(X, V) ⟶ Γ(X, U ⊓ V) := X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    with hrV
  let φU : CommRingCat.of K ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ f)
  let φV : CommRingCat.of K ⟶ Γ(X, V) := Spec.preimage (hV.fromSpec ≫ f)
  have hφU : Spec.map φU = hU.fromSpec ≫ f := Spec.map_preimage _
  have hφV : Spec.map φV = hV.fromSpec ≫ f := Spec.map_preimage _
  have hcomp : φU ≫ rU = φV ≫ rV := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hφU, hφV, hrU, hrV,
      IsAffineOpen.map_fromSpec_assoc hU hUV, IsAffineOpen.map_fromSpec_assoc hV hUV]
  letI : Algebra K Γ(X, U) := φU.hom.toAlgebra
  letI : Algebra K Γ(X, V) := φV.hom.toAlgebra
  letI : Algebra K Γ(X, U ⊓ V) := (φU ≫ rU).hom.toAlgebra
  let aU : Γ(X, U) →ₐ[K] Γ(X, U ⊓ V) :=
    { toRingHom := rU.hom, commutes' := fun _ => rfl }
  let aV : Γ(X, V) →ₐ[K] Γ(X, U ⊓ V) :=
    { toRingHom := rV.hom, commutes' := fun k => by
        change (φV ≫ rV).hom k = (φU ≫ rU).hom k
        rw [hcomp] }
  let θ := Algebra.TensorProduct.productMap aU aV
  -- the pullback square of opens, in Spec form
  have H : IsPullback (Spec.map rU) (Spec.map rV) hU.fromSpec hV.fromSpec := by
    refine (isPullback_opens_inf U V).of_iso hUV.isoSpec hU.isoSpec hV.isoSpec (Iso.refl _)
      ?_ ?_ ?_ ?_
    · rw [← cancel_mono hU.fromSpec]
      simp only [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_hom_fromSpec]
      rw [IsAffineOpen.map_fromSpec hU hUV, IsAffineOpen.isoSpec_hom_fromSpec]
    · rw [← cancel_mono hV.fromSpec]
      simp only [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_hom_fromSpec]
      rw [IsAffineOpen.map_fromSpec hV hUV, IsAffineOpen.isoSpec_hom_fromSpec]
    · simp
    · simp
  have h1 : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := hφU.symm
  have h2 : hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, V))) := hφV.symm
  let n : Spec Γ(X, U ⊓ V) ⟶ Spec (.of (TensorProduct K Γ(X, U) Γ(X, V))) :=
    H.isoPullback.hom ≫ pullback.mapDesc hU.fromSpec hV.fromSpec f ≫
      (pullback.congrHom h1 h2).hom ≫ (pullbackSpecIso K Γ(X, U) Γ(X, V)).hom
  have hn : IsClosedImmersion n := by
    dsimp only [n]
    infer_instance
  have hnθ : n = Spec.map (CommRingCat.ofHom θ.toRingHom) := by
    rw [← cancel_mono (pullbackSpecIso K Γ(X, U) Γ(X, V)).inv]
    apply pullback.hom_ext
    · simp only [n, Category.assoc, Iso.hom_inv_id_assoc, pullbackSpecIso_inv_fst,
        ← Spec.map_comp]
      simp only [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
        pullback.mapDesc, pullback.lift_fst_assoc, IsPullback.isoPullback_hom_fst]
      rw [pullbackSpecIso_hom_fst]
      simp only [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
        IsPullback.isoPullback_hom_fst]
      congr 1
      ext a
      simp [θ, aU, aV]
    · simp only [n, Category.assoc, Iso.hom_inv_id_assoc, pullbackSpecIso_inv_snd,
        ← Spec.map_comp]
      simp only [pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
        pullback.mapDesc, pullback.lift_snd_assoc, IsPullback.isoPullback_hom_snd]
      rw [pullbackSpecIso_hom_snd]
      simp only [pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id,
        IsPullback.isoPullback_hom_snd]
      congr 1
      ext b
      simp [θ, aU, aV]
  have hsurj : Function.Surjective θ := by
    have h := (IsClosedImmersion.isAffine_surjective_of_isAffine n).2
    rw [hnθ] at h
    have key : CommRingCat.ofHom θ.toRingHom =
        (Scheme.ΓSpecIso (.of (TensorProduct K Γ(X, U) Γ(X, V)))).inv ≫
          (Spec.map (CommRingCat.ofHom θ.toRingHom)).appTop ≫
          (Scheme.ΓSpecIso Γ(X, U ⊓ V)).hom := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    intro y
    obtain ⟨z, hz⟩ := h ((Scheme.ΓSpecIso Γ(X, U ⊓ V)).inv y)
    refine ⟨(Scheme.ΓSpecIso (.of (TensorProduct K Γ(X, U) Γ(X, V)))).hom z, ?_⟩
    change (CommRingCat.ofHom θ.toRingHom).hom _ = y
    rw [key]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    erw [Iso.hom_inv_id_apply, hz, Iso.inv_hom_id_apply]
  obtain ⟨t, rfl⟩ := hsurj x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨a, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨b, rfl⟩))
  | add s t hs ht =>
    rw [map_add]
    exact Subring.add_mem _ hs ht

end AbelianBadPlaces

open AlgebraicGeometry CategoryTheory Limits

namespace AbelianBadPlaces

theorem isPullback_of_cover {X Y S S' : Scheme.{0}} (j : X ⟶ Y) (f : X ⟶ S') (g : Y ⟶ S)
    (h : S' ⟶ S) (w : j ≫ g = f ≫ h) {ι : Type} (V : ι → Y.Opens) (hV : ⨆ i, V i = ⊤)
    (hloc : ∀ i, IsPullback (j ∣_ V i) ((j ⁻¹ᵁ V i).ι ≫ f) ((V i).ι ≫ g) h) :
    IsPullback j f g h := by
  refine Scheme.isPullback_of_openCover j f g h (Y.openCoverOfIsOpenCover V hV) fun i ↦ ?_
  refine (hloc i).of_iso (pullbackRestrictIsoRestrict j (V i)).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom]
    rfl
  · simp only [Iso.symm_hom]
    exact (pullbackRestrictIsoRestrict_inv_fst_assoc j (V i) f).symm
  · exact (Category.id_comp _).symm
  · simp

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

section KSetup

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens)

theorem inf_nonempty (hne : ∀ i, (U i : Set X).Nonempty) (J : Finset ι) (hJ : J.Nonempty) :
    ((J.inf U : X.Opens) : Set X).Nonempty := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => rw [Finset.inf_singleton]; exact hne a
  | cons a s ha hs ih =>
    rw [Finset.inf_cons]
    exact nonempty_preirreducible_inter (U a).isOpen (s.inf U).isOpen (hne a) ih

/-- The germ of a section on `J.inf U` in the function field. -/
noncomputable def gam (hne : ∀ i, (U i : Set X).Nonempty) (J : Finset ι) (hJ : J.Nonempty) :
    Γ(X, J.inf U) →+* X.functionField :=
  haveI : Nonempty (J.inf U : X.Opens) :=
    ⟨⟨_, (inf_nonempty U hne J hJ).some_mem⟩⟩
  (X.germToFunctionField (J.inf U)).hom

theorem gam_injective (hne : ∀ i, (U i : Set X).Nonempty) (J : Finset ι) (hJ : J.Nonempty) :
    Function.Injective (gam U hne J hJ) :=
  haveI : Nonempty (J.inf U : X.Opens) :=
    ⟨⟨_, (inf_nonempty U hne J hJ).some_mem⟩⟩
  X.germToFunctionField_injective (J.inf U)

theorem gam_res (hne : ∀ i, (U i : Set X).Nonempty) {J J' : Finset ι} (hJ : J.Nonempty)
    (hJ' : J'.Nonempty) (h : J ⊆ J') (a : Γ(X, J.inf U)) :
    gam U hne J' hJ' (X.presheaf.map (homOfLE (Finset.inf_mono h)).op a) = gam U hne J hJ a := by
  simp only [gam, Scheme.germToFunctionField]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

/-- The structure map `K → F`. -/
noncomputable def kapF (f : X ⟶ Spec (.of K)) : K →+* X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  (X.germToFunctionField ⊤).hom.comp (kap f ⊤)

theorem gam_kap (f : X ⟶ Spec (.of K)) (hne : ∀ i, (U i : Set X).Nonempty) (J : Finset ι)
    (hJ : J.Nonempty) (c : K) : gam U hne J hJ (kap f (J.inf U) c) = kapF f c := by
  have : kap f (J.inf U) c = X.presheaf.map (homOfLE le_top).op (kap f ⊤ c) := by
    change _ = (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ (⊤ : X.Opens) (by exact le_top)) ≫
      X.presheaf.map (homOfLE (le_top : J.inf U ≤ ⊤)).op) c
    simp only [kap, Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
    rfl
  rw [this]
  simp only [gam, kapF, RingHom.comp_apply, Scheme.germToFunctionField]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

end KSetup

end AbelianBadPlaces
