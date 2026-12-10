import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ModelData
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.MarkedBaseChange

namespace PsiFibre.Model
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial PsiFibreCoordinates
noncomputable section
local instance : IsIntegral L := line_integral ℚ

/-- The residue-field construction of PsiFibreMarkedLocus.marked_locus also gives a reduced source. -/
theorem reducedMarkedLocus {F : Type} [Field F] [CharZero F] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] (D : Finset X)
    (hc : ∀ y ∈ D, IsClosed {y}) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ X), IsReduced Z ∧ IsClosedImmersion z ∧ Etale (z ≫ f) ∧
      Set.range z = D := by
  classical
  let Y (i : D) := Spec (X.residueField i.val)
  let g (i : D) : Y i ⟶ X := X.fromSpecResidueField i.val
  let z := Sigma.desc g
  have e (i : D) (x : Y i) : z (Sigma.ι Y i x) = i.val := by
    change ((Sigma.ι Y i ≫ Sigma.desc g) x) = _
    rw [Sigma.ι_comp_desc]
    exact X.fromSpecResidueField_apply _ _
  have rep (x : ↥(∐ Y)) : ∃ (i : D) (t : Y i), Sigma.ι Y i t = x :=
    ⟨_, (sigmaOpenCover Y).covers x⟩
  have : ∀ i, IsClosedImmersion (g i) := fun i => isClosed_singleton_iff_isClosedImmersion.mp (hc i.val i.property)
  have hs : SurjectiveOnStalks z := IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) (fun i => inferInstanceAs (SurjectiveOnStalks (g i)))
  have hr : Set.range z = D := by
    ext y; constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨i,t,rfl⟩ := rep t
      rw [e]; exact i.prop
    · intro h; let i : D := ⟨y,h⟩
      exact ⟨_, e i (IsLocalRing.closedPoint _)⟩
  have hinj : Function.Injective z := by
    intro x y h
    obtain ⟨i,x,rfl⟩ := rep x
    obtain ⟨j,y,rfl⟩ := rep y
    have hij : i = j := Subtype.ext ((e i x).symm.trans (h.trans (e j y)))
    subst j
    exact congrArg (Sigma.ι Y i) (Subsingleton.elim _ _)
  have hclosed : IsClosedMap z := by
    intro T _
    have hfin : (z '' T).Finite := D.finite_toSet.subset (hr ▸ Set.image_subset_range z T)
    have hmem : z '' T ⊆ (D : Set X) := hr ▸ Set.image_subset_range z T
    simpa only [Set.biUnion_of_singleton] using hfin.isClosed_biUnion (f := fun a => ({a} : Set X))
      (fun a ha => hc a (hmem ha))
  have red : ∀ i, IsReduced ((sigmaOpenCover Y).X i) := fun i => inferInstanceAs (IsReduced (Y i))
  refine ⟨_, z, IsReduced.of_openCover _ (sigmaOpenCover Y), ⟨.of_continuous_injective_isClosedMap z.continuous hinj hclosed⟩, ?_, hr⟩
  have he : Etale (Sigma.desc fun i => g i ≫ f) := by
    let : ∀ i, IsAffine ((sigmaOpenCover Y).X i) := fun i => inferInstanceAs (IsAffine (Y i))
    apply HasRingHomProperty.of_source_openCover (P := @Etale) (sigmaOpenCover Y)
    intro i
    change ↥D at i
    change RingHom.Etale ((Sigma.ι Y i ≫ Sigma.desc fun i => g i ≫ f).appTop).hom
    rw [Sigma.ι_comp_desc (fun i => g i ≫ f) i]
    exact HasRingHomProperty.appTop @Etale _ (PsiFibreMarkedLocus.etale_at_closed_point f i.val (hc i.val i.property))
  have hz : z ≫ f = Sigma.desc fun i => g i ≫ f := by
    apply Sigma.hom_ext; intro i; simp [z]
  rwa [hz]

theorem markedSubscheme : ∃ (Z : Scheme.{0}) (z : Z ⟶ L),
    IsReduced Z ∧ IsClosedImmersion z ∧ Etale (z ≫ π) ∧ Set.range z = markSet ℚ := by
  classical
  let D : Finset L := Finset.univ.image (fun j => centre (standardMark ℚ j))
  have hd : (D : Set L) = markSet ℚ := by simp [D,markSet]
  let _ : SmoothOfRelativeDimension 1 π := line_smooth _
  obtain ⟨Z,z,hr,hc,he,hm⟩ := reducedMarkedLocus π D (by
    intro y hy
    obtain ⟨k,rfl⟩ := hd ▸ (show y ∈ (D : Set L) from hy)
    exact section_closed π (standardMark_over k))
  exact ⟨Z,z,hr,hc,he,hm.trans hd⟩

theorem finite_mark_iff (x : PolySpec ℚ) : A₀.j x ∈ markSet ℚ ↔
    x = centre (evalSpec (0 : ℚ)) ∨ x = centre (evalSpec (1 : ℚ)) := by
  constructor
  · rintro ⟨k,hk⟩
    fin_cases k
    · exact Or.inl (A₀.j.isOpenEmbedding.injective hk.symm)
    · exact Or.inr (A₀.j.isOpenEmbedding.injective hk.symm)
    · exact False.elim (((outside_finite_chart _).2 hk.symm) ⟨x,rfl⟩)
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem inversion_preserves_marks (y : L) : (transform ℚ (inversion ℚ)).hom y ∈ markSet ℚ ↔ y ∈ markSet ℚ := by
  let i := transform ℚ (inversion ℚ)
  let σ := Equiv.swap (0 : Fin 3) 2
  have hs (k : Fin 3) : standardMark ℚ k ≫ i.hom = standardMark ℚ (σ k) := by
    fin_cases k
    · exact inversion_zero
    · change point (1 : ℚ) ≫ _ = point 1
      simpa only [inv_one] using transform_inv_point (1 : ℚ) one_ne_zero
    · exact inversion_infty
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,rfl⟩ := σ.surjective k
    exact ⟨j,i.hom.homeomorph.injective ((congrArg centre (hs j)).trans hk)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨σ k,(congrArg centre (hs k)).symm⟩

theorem reciprocal_mark_iff (x : PolySpec ℚ) : A₁.j x ∈ markSet ℚ ↔
    x = centre (evalSpec (0 : ℚ)) ∨ x = centre (evalSpec (1 : ℚ)) :=
  (inversion_preserves_marks (A₀.j x)).trans (finite_mark_iff x)

theorem dvd_q_iff (p : Polynomial ℚ) : q ∣ p ↔ p.eval 0 = 0 ∧ p.eval 1 = 0 := by
  have h : IsCoprime (X : Polynomial ℚ) (X - 1) := ⟨1,-1,by ring⟩
  constructor
  · rintro ⟨p,rfl⟩
    simp [q]
  · rintro ⟨h₀,h₁⟩
    apply h.mul_dvd
    · rw [X_dvd_iff, coeff_zero_eq_eval_zero,h₀]
    · simpa only [map_one] using (dvd_iff_isRoot (a := (1 : ℚ))).2 h₁

theorem mem_kernel_chart {Z : Scheme.{0}} (z : Z ⟶ L) [IsClosedImmersion z] [IsReduced Z]
    (hz : Set.range z = markSet ℚ) (C : PolyChart ℚ L)
    (hC : ∀ x : PolySpec ℚ, C.j x ∈ markSet ℚ ↔ x = centre (evalSpec (0 : ℚ)) ∨ x = centre (evalSpec (1 : ℚ)))
    (p : Polynomial ℚ) : C.sections.hom p ∈ z.ker.ideal ⟨C.U,C.affineU⟩ ↔ q ∣ p := by
  let s := C.sections.hom p
  have he (x : PolySpec ℚ) : C.j x ∈ L.basicOpen s ↔ p ∉ x.asIdeal := by
    change x ∈ C.j ⁻¹ᵁ L.basicOpen (C.sections.hom p) ↔ _
    rw [C.preimageBasic]
    rfl
  have H : z ⁻¹ᵁ L.basicOpen s = ⊥ ↔ p.eval 0 = 0 ∧ p.eval 1 = 0 := by
    constructor
    · intro h
      have vanish (a : ℚ) (hm : C.j (centre (evalSpec a)) ∈ markSet ℚ) : p.eval a = 0 := by
        obtain ⟨w,hw⟩ := hz.symm ▸ hm
        apply mem_eval_centre.mp
        by_contra hn
        have hv := (he _).2 hn
        rw [← hw] at hv
        exact (show w ∉ (⊥ : Z.Opens) from Set.notMem_empty _) (h ▸ (show w ∈ z ⁻¹ᵁ L.basicOpen s from hv))
      exact ⟨vanish 0 ((hC _).2 (Or.inl rfl)),vanish 1 ((hC _).2 (Or.inr rfl))⟩
    · rintro ⟨h₀,h₁⟩
      apply le_antisymm _ bot_le
      intro w hw
      have hw' : z w ∈ L.basicOpen s := hw
      obtain ⟨x,hx⟩ := L.basicOpen_le s hw'
      have hm := (hC x).1 (hx.symm ▸ (hz ▸ (show z w ∈ Set.range z from ⟨w,rfl⟩)))
      rw [← hx] at hw'
      rcases hm with rfl | rfl
      · exact False.elim ((he _).1 hw' (mem_eval_centre.mpr h₀))
      · exact False.elim ((he _).1 hw' (mem_eval_centre.mpr h₁))
  rw [z.ker_apply, RingHom.mem_ker]
  change z.app C.U s = 0 ↔ _
  rw [← isNilpotent_iff_eq_zero, Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact
    (z.isCompact_preimage C.affineU.isCompact), ← Scheme.preimage_basicOpen, H, dvd_q_iff]

theorem kernel_chart {Z : Scheme.{0}} (z : Z ⟶ L) [IsClosedImmersion z] [IsReduced Z]
    (hz : Set.range z = markSet ℚ) (C : PolyChart ℚ L)
    (hC : ∀ x : PolySpec ℚ, C.j x ∈ markSet ℚ ↔ x = centre (evalSpec (0 : ℚ)) ∨ x = centre (evalSpec (1 : ℚ))) :
    z.ker.ideal ⟨C.U,C.affineU⟩ = Ideal.span {C.sections.hom q} := by
  ext b
  obtain ⟨p,rfl⟩ := C.sections.commRingCatIsoToRingEquiv.surjective b
  rw [Ideal.mem_span_singleton]
  exact (mem_kernel_chart z hz C hC p).trans (map_dvd_iff C.sections.commRingCatIsoToRingEquiv).symm

theorem divisorCharts {Z : Scheme.{0}} (z : Z ⟶ L) [IsClosedImmersion z] [IsReduced Z]
    (hz : Set.range z = markSet ℚ) (y : L) :
    ∃ (U : L.affineOpens) (h : genericPoint L ∈ U.1) (a : Γ(L,U.1)),
      y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, UA w ((L.presheaf.germ U.1 _ h a : L.functionField) / f w) := by
  have build (C : PolyChart ℚ L) (hy : y ∈ C.U) (hi : z.ker.ideal ⟨C.U,C.affineU⟩ = Ideal.span {C.sections.hom q})
      (hf : ∀ w ∈ C.U, UA w (C.value q / f w)) :
      ∃ (U : L.affineOpens) (h : genericPoint L ∈ U.1) (a : Γ(L,U.1)),
        y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, UA w ((L.presheaf.germ U.1 _ h a : L.functionField) / f w) := by
    refine ⟨⟨C.U,C.affineU⟩,C.eta_mem,C.sections.hom q,hy,hi,?_⟩
    have he := congrArg (fun m : CommRingCat.of (Polynomial ℚ) ⟶ CommRingCat.of (RatFunc ℚ) => m q) C.sections_generic
    have eq : L.presheaf.germ C.U _ C.eta_mem (C.sections.hom q) = C.value q := by
      apply C.fieldIso.commRingCatIsoToRingEquiv.injective
      exact he.trans (C.fieldIso.commRingCatIsoToRingEquiv.apply_symm_apply _).symm
    exact fun w hw => eq ▸ hf w hw
  by_cases h : y ∈ A₀.U
  · exact build A₀ h (kernel_chart z hz A₀ finite_mark_iff) (fun _ => f_finite)
  · exact build A₁ (other_chart h) (kernel_chart z hz A₁ reciprocal_mark_iff) (fun _ => f_recip)

end
end PsiFibre.Model
