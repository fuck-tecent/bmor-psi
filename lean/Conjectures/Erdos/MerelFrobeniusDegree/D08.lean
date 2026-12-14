import Conjectures.Erdos.MerelFrobeniusDegree.D03

-- Intersection.TranslateFlat
section

/-!
# Finite flat neighbourhoods of a prescribed fibre

For a finite algebra, flatness at the source points above a given prime implies
freeness of the localized module at that prime. Openness of the free locus then
gives a neighbourhood of this particular parameter.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private theorem local_flat_iff (q : Ideal S) [q.IsPrime] :
    (Localization.localRingHom _ q (algebraMap R S) rfl).Flat ↔
      Module.Flat R (Localization.AtPrime q) := by
  let _ := (Localization.localRingHom _ q (algebraMap R S) rfl).toAlgebra
  have : IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q) :=
    .of_algebraMap_eq fun x => (Localization.localRingHom_to_map _ _ _ rfl x).symm
  exact Module.flat_iff_of_isLocalization (Localization.AtPrime (q.under R))
    (q.under R).primeCompl _

private theorem flat_above_iff_free [Module.Finite R S] (p : PrimeSpectrum R) :
    (∀ q : PrimeSpectrum S, q.comap (algebraMap R S) = p →
      Module.Flat R (Localization.AtPrime q.asIdeal)) ↔ p ∈ Module.freeLocus R S := by
  let M := Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl
  let T := Localization M
  let Rp := Localization.AtPrime p.asIdeal
  have : Module.Finite Rp T := Module.Finite.of_isLocalization R S p.asIdeal.primeCompl
  rw [Module.mem_freeLocus_of_isLocalization p Rp T (IsScalarTower.toAlgHom R S T).toLinearMap]
  constructor
  · intro h
    have hT : Module.Flat R T := by
      refine Module.flat_of_isLocalized_maximal T T
        (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap T _) ?_
      intro q hq
      have hm : (q.under Rp).IsMaximal :=
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
      have he : (q.under S).under R = p.asIdeal := by
        rw [Ideal.under_under, ← Ideal.under_under (B := Rp),
          IsLocalRing.eq_maximalIdeal hm, Localization.AtPrime.under_maximalIdeal]
      have : Module.Flat R (Localization.AtPrime (q.under S)) :=
        h ⟨q.under S, inferInstance⟩ (PrimeSpectrum.ext he)
      let e := IsLocalization.algEquiv (q.under S).primeCompl
        (Localization.AtPrime q) (Localization.AtPrime (q.under S))
      exact Module.Flat.of_linearEquiv (e.toLinearEquiv.restrictScalars R)
    have : Module.Flat Rp T :=
      (Module.flat_iff_of_isLocalization Rp p.asIdeal.primeCompl T).mpr hT
    exact Module.free_of_flat_of_isLocalRing
  · intro h q hq
    have hle : M ≤ q.asIdeal.primeCompl := by
      rintro _ ⟨r, hr, rfl⟩
      change r ∈ (q.comap (algebraMap R S)).asIdeal.primeCompl
      rwa [hq]
    let D := Localization.AtPrime q.asIdeal
    let _ : Algebra T D :=
      IsLocalization.localizationAlgebraOfSubmonoidLe T D _ _ hle
    have : IsScalarTower S T D :=
      IsLocalization.localization_isScalarTower_of_submonoid_le T D _ _ hle
    have : IsScalarTower R T D := IsScalarTower.to₁₃₄ R S T D
    have : IsLocalization (q.asIdeal.primeCompl.map (algebraMap S T)) D :=
      IsLocalization.isLocalization_of_submonoid_le T D M _ hle
    have : Module.Flat T D := IsLocalization.flat D (q.asIdeal.primeCompl.map (algebraMap S T))
    have : Module.Flat R T := Module.Flat.trans R Rp T
    exact Module.Flat.trans R T D

end Algebra

private theorem open_flat_spec {R S : CommRingCat.{u}} [IsNoetherianRing R] (a : R ⟶ S)
    (ha : a.hom.Finite) :
    IsOpen {p : Spec R | ∀ q : Spec S, Spec.map a q = p →
      ((Spec.map a).stalkMap q).hom.Flat} := by
  let _ : Algebra R S := a.hom.toAlgebra
  have : Module.Finite R S := ha
  have := Module.finitePresentation_of_finite R S
  suffices h : {p : Spec R | ∀ q : Spec S, Spec.map a q = p →
      ((Spec.map a).stalkMap q).hom.Flat} = Module.freeLocus R S by
    rw [h]
    exact Module.isOpen_freeLocus
  ext p
  refine Iff.trans ?_ (flat_above_iff_free (R := R) (S := S) p)
  change (∀ q : PrimeSpectrum S, q.comap (algebraMap R S) = p →
    ((Spec.map a).stalkMap q).hom.Flat) ↔ _
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso a q)).trans (local_flat_iff q.asIdeal)

variable {Z B : Scheme.{u}}

private theorem open_flat_affine [IsLocallyNoetherian B] [IsAffine B]
    (f : Z ⟶ B) [IsFinite f] :
    IsOpen {b : B | ∀ z : Z, f z = b → (f.stalkMap z).hom.Flat} := by
  have : IsAffine Z := isAffine_of_isAffineHom f
  have : IsNoetherianRing Γ(B, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top B⟩
  let g := Spec.map f.appTop
  have eg : g = Z.isoSpec.inv ≫ f ≫ B.isoSpec.hom := by
    rw [← Category.assoc, ← Scheme.isoSpec_inv_naturality]
    simp [g]
  have hg (w : Spec Γ(Z, ⊤)) :
      (g.stalkMap w).hom.Flat ↔ (f.stalkMap (Z.isoSpec.inv w)).hom.Flat := by
    rw [eg, Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
    exact (RingHom.Flat.respectsIso.cancel_right_isIso
      (B.isoSpec.hom.stalkMap (f (Z.isoSpec.inv w)) ≫ f.stalkMap (Z.isoSpec.inv w))
      (Z.isoSpec.inv.stalkMap w)).trans
        (RingHom.Flat.respectsIso.cancel_left_isIso
          (B.isoSpec.hom.stalkMap (f (Z.isoSpec.inv w))) (f.stalkMap (Z.isoSpec.inv w)))
  convert (open_flat_spec f.appTop f.finite_appTop).preimage B.isoSpec.hom.continuous using 1
  ext b
  change (∀ z : Z, f z = b → (f.stalkMap z).hom.Flat) ↔
    (∀ w, g w = B.isoSpec.hom b → (g.stalkMap w).hom.Flat)
  constructor
  · intro h w hw
    apply (hg w).mpr
    apply h
    have e := congrArg B.isoSpec.inv hw
    simpa [eg, Scheme.Hom.comp_apply] using e
  · intro h z hz
    have e : g (Z.isoSpec.hom z) = B.isoSpec.hom b := by
      simp [eg, hz]
    have h' := (hg _).mp (h _ e)
    exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (f.arrowStalkMapIsoOfEq (show Z.isoSpec.inv (Z.isoSpec.hom z) = z by simp))).mp h'

private theorem flat_over_restrict_iff (f : Z ⟶ B) (U : B.Opens) (b : U) :
    (∀ z, (f ∣_ U) z = b → ((f ∣_ U).stalkMap z).hom.Flat) ↔
      (∀ z, f z = b.val → (f.stalkMap z).hom.Flat) := by
  constructor
  · intro h z hz
    let w : f ⁻¹ᵁ U := ⟨z, show f z ∈ U from hz.symm ▸ b.property⟩
    have hw : (f ∣_ U) w = b := Subtype.ext ((morphismRestrict_base_coe f U w).trans hz)
    exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (morphismRestrictStalkMap f U w)).mp (h w hw)
  · intro h w hw
    apply (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (morphismRestrictStalkMap f U w)).mpr
    exact h w.val ((morphismRestrict_base_coe f U w).symm.trans (congrArg Subtype.val hw))

/-- For a finite map over a locally Noetherian base, the parameters above which
all stalk maps are flat form an open set. -/
theorem isOpen_flat_fibres [IsLocallyNoetherian B] (f : Z ⟶ B) [IsFinite f] :
    IsOpen {b : B | ∀ z : Z, f z = b → (f.stalkMap z).hom.Flat} := by
  refine isOpen_iff_forall_mem_open.mpr fun b hb => ?_
  obtain ⟨U₀, hU, hbU, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    B.isBasis_affineOpens (TopologicalSpace.Opens.mem_top b)
  let U : B.Opens := U₀
  have : IsAffine U := hU
  let W : U.toScheme.Opens := ⟨_, open_flat_affine (f ∣_ U)⟩
  refine ⟨U.ι ''ᵁ W, ?_, (U.ι ''ᵁ W).isOpen, ⟨⟨b, hbU⟩, ?_, rfl⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (flat_over_restrict_iff f U w).mp hw
  · exact (flat_over_restrict_iff f U ⟨b, hbU⟩).mpr hb

/-- A proper morphism is finite flat near a finite fibre on which each stalk
map is flat. The neighbourhood contains the prescribed point. -/
theorem exists_finite_flat_neighbourhood_of_stalk [IsLocallyNoetherian B]
    (f : Z ⟶ B) [IsProper f] (b : B) (hf : (f ⁻¹' {b}).Finite)
    (hr : ∀ z : Z, f z = b → (f.stalkMap z).hom.Flat) :
    ∃ U : B.Opens, b ∈ U ∧ IsFinite (f ∣_ U) ∧ Flat (f ∣_ U) := by
  obtain ⟨V, hbV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f b hf
  let W : V.toScheme.Opens := ⟨_, isOpen_flat_fibres (f ∣_ V)⟩
  have hw : (⟨b, hbV⟩ : V) ∈ W := (flat_over_restrict_iff f V ⟨b, hbV⟩).mpr hr
  let U := V.ι ''ᵁ W
  refine ⟨U, ⟨⟨b, hbV⟩, hw, rfl⟩, ?_, ?_⟩
  · have e : U ≤ V := by
      rintro _ ⟨w, _, rfl⟩
      exact w.property
    have h : IsPullback (Z.homOfLE (f.preimage_mono e)) (f ∣_ U) (f ∣_ V) (B.homOfLE e) := by
      refine IsPullback.of_right ?_ (morphismRestrict_homOfLE f U V e).symm
        (isPullback_morphismRestrict f V).flip
      simpa only [Scheme.homOfLE_ι] using (isPullback_morphismRestrict f U).flip
    rw [← h.isoPullback_hom_snd]
    infer_instance
  · apply Flat.of_stalkMap
    intro z
    apply (RingHom.Flat.respectsIso.arrow_mk_iso_iff (morphismRestrictStalkMap f U z)).mpr
    obtain ⟨w, hw', he⟩ := (show f z.val ∈ U from z.property)
    exact (flat_over_restrict_iff f V w).mp hw' z.val he.symm

/-- It suffices to supply regular presentations on the specified fibre. -/
theorem exists_finite_flat_neighbourhood [IsLocallyNoetherian B]
    (f : Z ⟶ B) [IsProper f] (b : B) (hf : (f ⁻¹' {b}).Finite)
    (hr : ∀ z : Z, f z = b → HasRegularPresentation (f.stalkMap z).hom) :
    ∃ U : B.Opens, b ∈ U ∧ IsFinite (f ∣_ U) ∧ Flat (f ∣_ U) :=
  exists_finite_flat_neighbourhood_of_stalk f b hf
    (fun z hz => flat_of_presentation (hr z hz))

end MerelFD.Intersection

end

-- Intersection.TranslateCompare
section

/-!
# Comparing degrees at two specified parameters

Finite field-valued fibres and flat stalk maps above the two parameters suffice.
No condition on the other fibres is imposed beyond properness of the family.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {Z B X Y : Scheme.{u}} {K L : Type u} [Field K] [Field L]

private theorem finite_parameter_fibre {f : Z ⟶ B}
    {i : X ⟶ Z} {q : X ⟶ Spec (.of K)} [IsFinite q] {s : Spec (.of K) ⟶ B}
    (hs : IsPullback i q f s) :
    (f ⁻¹' {s (IsLocalRing.closedPoint K)}).Finite := by
  have hX : (Set.univ : Set X).Finite := by
    simpa only [Set.preimage_univ] using q.finite_preimage Set.finite_univ
  refine (hX.image i).subset ?_
  intro z hz
  have hmem : z ∈ Set.range (pullback.fst f s) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨IsLocalRing.closedPoint K, (show f z = _ from hz).symm⟩
  obtain ⟨w, rfl⟩ := hmem
  exact ⟨hs.isoPullback.inv w, Set.mem_univ _, by
    rw [← Scheme.Hom.comp_apply, hs.isoPullback_inv_fst]⟩

private theorem finiteDegree_restrict_parameter {f : Z ⟶ B}
    {i : X ⟶ Z} {q : X ⟶ Spec (.of K)} [IsFinite q] {s : Spec (.of K) ⟶ B}
    (hs : IsPullback i q f s) (U : B.Opens) [IsFinite (f ∣_ U)] [Flat (f ∣_ U)]
    (hb : s (IsLocalRing.closedPoint K) ∈ U) :
    finiteDegree q = ((f ∣_ U).finrank ⟨s (IsLocalRing.closedPoint K), hb⟩ : ℕ∞) := by
  have hm : Set.range s ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact ⟨⟨_, hb⟩, rfl⟩
  let t := IsOpenImmersion.lift U.ι s hm
  have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have h := (isPullback_morphismRestrict f U).flip
  obtain ⟨j, hj, hj'⟩ := h.exists_lift i (q ≫ t) (by rw [Category.assoc, ht, hs.w])
  have hp : IsPullback j q (f ∣_ U) t := by
    refine IsPullback.of_right ?_ hj' h
    rwa [hj, ht]
  have he : t (IsLocalRing.closedPoint K) = ⟨s (IsLocalRing.closedPoint K), hb⟩ := by
    apply Subtype.ext
    exact congrArg (fun u : Spec (.of K) ⟶ B => u (IsLocalRing.closedPoint K)) ht
  exact congrArg (Nat.cast : ℕ → ℕ∞)
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ hp (IsLocalRing.closedPoint K)).trans
      (congrArg (f ∣_ U).finrank he))

/-- In a proper family over a locally Noetherian preirreducible base, two
finite fibres with flat stalks above their parameters have equal degree. -/
theorem family_endpoint_eq [PreirreducibleSpace B] [IsLocallyNoetherian B]
    (f : Z ⟶ B) [IsProper f] {i : X ⟶ Z} {j : Y ⟶ Z}
    {q : X ⟶ Spec (.of K)} {r : Y ⟶ Spec (.of L)} [IsFinite q] [IsFinite r]
    {s : Spec (.of K) ⟶ B} {t : Spec (.of L) ⟶ B}
    (hs : IsPullback i q f s) (ht : IsPullback j r f t)
    (hsf : ∀ z : Z, f z = s (IsLocalRing.closedPoint K) → (f.stalkMap z).hom.Flat)
    (htf : ∀ z : Z, f z = t (IsLocalRing.closedPoint L) → (f.stalkMap z).hom.Flat) :
    finiteDegree q = finiteDegree r := by
  obtain ⟨U, hu, hU, hfu⟩ := exists_finite_flat_neighbourhood_of_stalk f _
    (finite_parameter_fibre hs) hsf
  obtain ⟨V, hv, hV, hfv⟩ := exists_finite_flat_neighbourhood_of_stalk f _
    (finite_parameter_fibre ht) htf
  rw [finiteDegree_restrict_parameter hs U hu, finiteDegree_restrict_parameter ht V hv]
  exact congrArg (Nat.cast : ℕ → ℕ∞) (finrank_eq_of_two_opens f U V _ _)

end MerelFD.Intersection

end
