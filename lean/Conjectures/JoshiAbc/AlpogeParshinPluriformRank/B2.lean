import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B2Scheme
import Conjectures.JoshiAbc.AlpogeParshinSectionsPointwiseChart.Base
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Curve

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace PluriRank

noncomputable section

namespace B2

lemma iInf_stalks_eq {k : Type} [Field k] (Y : Scheme.{0}) [IsIntegral Y] [Algebra k Y.functionField]
    (δ : Derivation k Y.functionField Y.functionField) (m : ℕ) {I : Type} (W : I → Y.Opens)
    (hW : ∀ i, IsAffineOpen (W i)) (hg : ∀ i, genericPoint Y ∈ W i) (hcov : ∀ y, ∃ i, y ∈ W i) :
    ⨅ y : Y, P k δ m ((algebraMap (Y.presheaf.stalk y) Y.functionField).range : Set Y.functionField) =
      ⨅ i, P k δ m (Set.range (Y.presheaf.germ (W i) (genericPoint Y) (hg i))) := by
  rw [← iInf_congr fun i => loc_iInf δ m (W i) (hW i) (hg i)]
  apply le_antisymm
  · exact le_iInf fun i => le_iInf fun y => le_iInf fun _ => iInf_le _ y
  · refine le_iInf fun y => ?_
    obtain ⟨i, hi⟩ := hcov y
    exact (iInf_le _ i).trans ((iInf_le _ y).trans (iInf_le _ hi))

lemma exists_affine (Y : Scheme.{0}) [IsIntegral Y] (y : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ genericPoint Y ∈ U ∧ y ∈ U := by
  obtain ⟨U, hU, hy, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from trivial)
  exact ⟨U, hU, ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨y, Set.mem_univ _, hy⟩, hy⟩

lemma ne_zero_of_span {K M : Type} [Field K] [AddCommGroup M] [Module K M] [Nontrivial M] (ω : M)
    (h : ∀ x : M, ∃ c : K, x = c • ω) : ω ≠ 0 := by
  intro h0
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  obtain ⟨a, rfl⟩ := h x
  obtain ⟨b, rfl⟩ := h y
  simp [h0] at hxy

end B2

open B2 in
theorem B2_baseChange (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (C : Scheme.{0}) (t : C ⟶ Spec (.of F)) [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (D : Scheme.{0}) (u : D ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 u] [IsProper u] [GeometricallyIntegral u]
    (p : D ⟶ C) (m : ℕ) :
    letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
    letI : Algebra F C.functionField := (((Scheme.ΓSpecIso (.of F)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
    letI : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton u
    letI : Algebra E D.functionField := (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appTop) ≫ D.presheaf.germ ⊤ (genericPoint D) trivial).hom.toAlgebra
    IsPullback p u t (Spec.map (CommRingCat.ofHom (algebraMap F E))) →
    Module.finrank E (regPluri E D m) = Module.finrank F (regPluri F C m) := by
  intro hpb
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  let : Algebra F C.functionField := (((Scheme.ΓSpecIso (.of F)).inv ≫ t.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  let : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton u
  let : Algebra E D.functionField := (((Scheme.ΓSpecIso (.of E)).inv ≫ u.appTop) ≫ D.presheaf.germ ⊤ (genericPoint D) trivial).hom.toAlgebra
  have hη := gen_map t u p hpb
  let φ := phi p hη
  have hc : ∀ r : F, φ (algebraMap F C.functionField r) =
      algebraMap E D.functionField (algebraMap F E r) := phi_alg t u p hpb hη
  have hE : ∀ e, algebraMap E D.functionField e = D.presheaf.germ ⊤ (genericPoint D) trivial
      (u.appTop ((Scheme.ΓSpecIso (.of E)).inv e)) := fun e => rfl
  -- a generator of the differentials of `C`
  obtain ⟨⟨ω0, hω⟩, -⟩ := ParshinGSFS.smooth_curve_data (E := F) t
  have hnt : Nontrivial (KaehlerDifferential F C.functionField) :=
    ParshinPointwiseHelper.nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one t
  have h0 : ω0 ≠ 0 := ne_zero_of_span ω0 hω
  let δC := coordD ω0 h0
  -- the induced differential on `D`
  let : Algebra C.functionField D.functionField := φ.toAlgebra
  let : Algebra F D.functionField := ((algebraMap E D.functionField).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E D.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F C.functionField D.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => (hc r).symm
  let ω1 : KaehlerDifferential E D.functionField :=
    KaehlerDifferential.map F E C.functionField D.functionField ω0
  have hDφ : ∀ a, KaehlerDifferential.D E D.functionField (φ a) = φ (δC a) • ω1 := by
    intro a
    have e1 : KaehlerDifferential.D E D.functionField (φ a) =
        KaehlerDifferential.map F E C.functionField D.functionField
          (KaehlerDifferential.D F C.functionField a) :=
      (KaehlerDifferential.map_D F E C.functionField D.functionField a).symm
    rw [e1, D_eq ω0 h0 hω a, LinearMap.map_smul]
    exact (algebraMap_smul D.functionField (δC a) ω1).symm
  -- the cover by affine opens
  let I := {U : C.Opens // IsAffineOpen U ∧ genericPoint C ∈ U}
  obtain ⟨U0, hU0, hg0, -⟩ := exists_affine C (genericPoint C)
  have : Nonempty I := ⟨⟨U0, hU0, hg0⟩⟩
  have hpc := fun i : I => piece_tmul t u p hE hpb hη i.1 i.2.1 i.2.2
  -- differentials of `D` are multiples of `ω1`
  have hspan1 : ∀ x : D.functionField,
      KaehlerDifferential.D E D.functionField x ∈ Submodule.span D.functionField {ω1} := by
    obtain ⟨Φ, -, hΦr, hΦa, hΦ0, hΦt⟩ := hpc ⟨U0, hU0, hg0⟩
    have : Nonempty (p ⁻¹ᵁ U0) := ⟨⟨_, gen_mem_preimage p hη U0 hg0⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen D (p ⁻¹ᵁ U0)
      (affine_pushout t u p hpb U0 hU0).1
    have hB : ∀ b : Γ(D, p ⁻¹ᵁ U0), KaehlerDifferential.D E D.functionField
        (algebraMap Γ(D, p ⁻¹ᵁ U0) D.functionField b) ∈ Submodule.span D.functionField {ω1} := by
      intro b
      have hb : algebraMap Γ(D, p ⁻¹ᵁ U0) D.functionField b ∈ Set.range Φ := by
        rw [← hΦr]; exact ⟨b, rfl⟩
      obtain ⟨x, hx⟩ := hb
      rw [← hx]
      clear hx
      induction x using TensorProduct.induction_on with
      | zero => rw [hΦ0, map_zero]; exact Submodule.zero_mem _
      | tmul e a =>
        rw [hΦt, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, hDφ, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω1)
      | add x y hx hy => rw [hΦa, map_add]; exact add_mem hx hy
    intro x
    obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(D, p ⁻¹ᵁ U0)) x
    rw [Derivation.leibniz_div]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (hB b)) (Submodule.smul_mem _ _ (hB s)))
  have hω1 : ∀ ω : KaehlerDifferential E D.functionField, ∃ c : D.functionField, ω = c • ω1 := by
    intro ω
    have hmem : ω ∈ Submodule.span D.functionField {ω1} := by
      have htop := KaehlerDifferential.span_range_derivation E D.functionField
      have : ω ∈ Submodule.span D.functionField
          (Set.range (KaehlerDifferential.D E D.functionField)) := htop ▸ Submodule.mem_top
      exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hspan1 x) this
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc'.symm⟩
  have hntD : Nontrivial (KaehlerDifferential E D.functionField) :=
    ParshinPointwiseHelper.nontrivial_kaehlerDifferential_of_smoothOfRelativeDimension_one u
  have h1 : ω1 ≠ 0 := ne_zero_of_span ω1 hω1
  let δD := coordD ω1 h1
  have hδ : ∀ a, δD (φ a) = φ (δC a) := by
    intro a
    show coord ω1 h1 (KaehlerDifferential.D E D.functionField (φ a)) = _
    rw [hDφ, map_smul, coord_self, smul_eq_mul, mul_one]
  -- a basis of `E` over `F`
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let b := Module.Free.chooseBasis F E
  -- linear disjointness
  have hLD : ∀ n : Module.Free.ChooseBasisIndex F E → C.functionField,
      ∑ i, algebraMap E D.functionField (b i) * φ (n i) = 0 → ∀ i, n i = 0 := by
    intro n hn i
    have : Nonempty U0 := ⟨⟨_, hg0⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen C U0 hU0
    let : Algebra Γ(Spec (.of F), ⊤) Γ(C, U0) := (t.appLE ⊤ U0 (fun _ _ => trivial)).hom.toAlgebra
    let : Algebra Γ(Spec (.of F), ⊤) E :=
      (((Spec.map (CommRingCat.ofHom (algebraMap F E))).appLE ⊤ ⊤ (fun _ _ => trivial) ≫
        (Scheme.ΓSpecIso (.of E)).hom).hom).toAlgebra
    obtain ⟨Φ, hΦi, -, hΦa, hΦ0, hΦt⟩ := hpc ⟨U0, hU0, hg0⟩
    obtain ⟨⟨d, hd⟩, hdint⟩ :=
      IsLocalization.exist_integer_multiples (nonZeroDivisors Γ(C, U0)) Finset.univ n
    choose a ha using fun j => hdint j (Finset.mem_univ j)
    have hgerm : ∀ x : Γ(C, U0), C.presheaf.germ U0 (genericPoint C) hg0 x =
        algebraMap Γ(C, U0) C.functionField x := fun x => rfl
    let ΦA : (E ⊗[Γ(Spec (.of F), ⊤)] Γ(C, U0)) →+ D.functionField := AddMonoidHom.mk' Φ hΦa
    have hsum : Φ (∑ j, b j ⊗ₜ a j) = 0 := by
      change ΦA (∑ j, b j ⊗ₜ a j) = 0
      rw [map_sum]
      simp only [ΦA, AddMonoidHom.mk'_apply, hΦt, hgerm, ha]
      simp only [Submonoid.smul_def, Algebra.smul_def, map_mul]
      have : ∑ j, algebraMap E D.functionField (b j) *
          (φ (algebraMap Γ(C, U0) C.functionField d) * φ (n j)) =
          φ (algebraMap Γ(C, U0) C.functionField d) *
            ∑ j, algebraMap E D.functionField (b j) * φ (n j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hn, mul_zero]
    have h0' : (∑ j, b j ⊗ₜ[Γ(Spec (.of F), ⊤)] a j) = 0 := hΦi (hsum.trans hΦ0.symm)
    let σ : F ≃+* Γ(Spec (.of F), ⊤) := (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv
    have hσ : ∀ (c : F) (x : E), σ c • x = c • x := by
      intro c x
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change ((Spec.map (CommRingCat.ofHom (algebraMap F E))).appLE ⊤ ⊤ (fun _ _ => trivial) ≫
        (Scheme.ΓSpecIso (.of E)).hom) ((Scheme.ΓSpecIso (.of F)).inv c) = algebraMap F E c
      have e2 : (Spec.map (CommRingCat.ofHom (algebraMap F E))).appLE ⊤ ⊤ (fun _ _ => trivial) =
          (Spec.map (CommRingCat.ofHom (algebraMap F E))).appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl
      rw [e2, Scheme.ΓSpecIso_naturality]
      simp
    let b' := b.mapCoeffs σ hσ
    have hfin := TensorProduct.sum_tmul_basis_left_eq_zero b' (Finsupp.equivFunOnFinite.symm a) (by
      rw [Finsupp.sum_fintype _ _ (fun j => TensorProduct.tmul_zero _ _)]
      simpa [b'] using h0')
    have hai : a i = 0 := by
      have := congrArg (fun f => f i) hfin
      simpa using this
    have hi := ha i
    rw [hai, map_zero] at hi
    change (0 : C.functionField) = d • n i at hi
    rw [Algebra.smul_def] at hi
    have hd0 : algebraMap Γ(C, U0) C.functionField d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    exact (mul_eq_zero.mp hi.symm).resolve_left hd0
  -- the comparison of the intersections
  have hcovC : ∀ y : C, ∃ i : I, y ∈ i.1 := fun y => by
    obtain ⟨U, hU, hg, hy⟩ := exists_affine C y
    exact ⟨⟨U, hU, hg⟩, hy⟩
  have hcovD : ∀ y : D, ∃ i : I, y ∈ p ⁻¹ᵁ i.1 := fun y => by
    obtain ⟨U, hU, hg, hy⟩ := exists_affine C (p y)
    exact ⟨⟨U, hU, hg⟩, hy⟩
  have hVD : (⨅ y : D, P E δD m ((algebraMap (D.presheaf.stalk y) D.functionField).range :
      Set D.functionField)) = Submodule.span E (φ '' ((⨅ i : I, P F δC m
        (Set.range (C.presheaf.germ i.1 (genericPoint C) i.2.2)) : Submodule F C.functionField) :
          Set C.functionField)) := by
    rw [iInf_stalks_eq D δD m (fun i : I => p ⁻¹ᵁ i.1)
      (fun i => (affine_pushout t u p hpb i.1 i.2.1).1) (fun i => gen_mem_preimage p hη i.1 i.2.2) hcovD]
    rw [← iInf_span φ hc b hLD]
    refine iInf_congr fun i => ?_
    obtain ⟨Φ, -, hΦr, hΦa, hΦ0, hΦt⟩ := hpc i
    refine P_baseChange φ hc δC δD hδ m
      (Set.range (C.presheaf.germ i.1 (genericPoint C) i.2.2)) ?_ ⟨1, map_one _⟩ _ ?_ ?_
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ x y⟩
    · intro z hz
      rw [hΦr] at hz
      obtain ⟨x, rfl⟩ := hz
      induction x using TensorProduct.induction_on with
      | zero => rw [hΦ0]; exact Submodule.zero_mem _
      | tmul e a =>
        rw [hΦt, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩)
      | add x y hx hy => rw [hΦa]; exact add_mem hx hy
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨p.app i.1 a, (phi_germ p hη i.1 i.2.2 a).symm⟩
  calc Module.finrank E (regPluri E D m)
      = Module.finrank E ↥(⨅ y : D, P E δD m ((algebraMap (D.presheaf.stalk y) D.functionField).range :
          Set D.functionField)) := finrank_iInf_eq ω1 h1 hω1 m _
    _ = Module.finrank F ↥(⨅ i : I, P F δC m
          (Set.range (C.presheaf.germ i.1 (genericPoint C) i.2.2))) := by
        rw [hVD]; exact finrank_span_eq φ hc b hLD _
    _ = Module.finrank F ↥(⨅ y : C, P F δC m ((algebraMap (C.presheaf.stalk y) C.functionField).range :
          Set C.functionField)) := by
        rw [iInf_stalks_eq C δC m (fun i : I => i.1) (fun i => i.2.1) (fun i => i.2.2) hcovC]
    _ = Module.finrank F (regPluri F C m) := (finrank_iInf_eq ω0 h0 hω m _).symm

end

end PluriRank
