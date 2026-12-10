import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Atlas

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousIdeal MvPolynomial

noncomputable section
local instance : GradedAlgebra (grade (ULift.{0} ℤ)) := MvPolynomial.gradedAlgebra

def atlasMap (S : Scheme.{0}) : Bool → (affine S ⟶ line S)
  | false => chartZero S
  | true => chartInfinity S

def lineCover (S : Scheme.{0}) : (line S).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => affine S) (atlasMap S)
    (fun x => by
      have h : x ∈ (chartZero S).opensRange ⊔ (chartInfinity S).opensRange := chart_cover S ▸ trivial
      rcases h with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false,y,hy⟩
      · exact ⟨true,y,hy⟩)
    (fun j => by cases j <;> dsimp [atlasMap] <;> infer_instance)

theorem line_smooth (S : Scheme.{0}) : SmoothOfRelativeDimension 1 (line S ↘ S) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)) inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} 1) (lineCover S)
  intro j
  change SmoothOfRelativeDimension 1 (atlasMap S j ≫ line S ↘ S)
  cases j
  · change SmoothOfRelativeDimension 1 (PsiFibreProjectiveSpace.affineChart 1 S ≫ line S ↘ S)
    rw [PsiFibreProjectiveSpace.affineChart_over]
    infer_instance
  · change SmoothOfRelativeDimension 1 (chartInfinity S ≫ line S ↘ S)
    rw [chartInfinity_over]
    infer_instance

def evalOne (S : Scheme.{0}) : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* Γ(S, ⊤) :=
  eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun _ => 1)

theorem evalOne_X (S : Scheme.{0}) (i : Fin 2) : evalOne S (X i) = 1 := eval₂Hom_X' _ _ _

theorem evalOne_irrelevant (S : Scheme.{0}) :
    (irrelevant (grade (ULift.{0} ℤ))).toIdeal.map (evalOne S) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  rw [← evalOne_X S 0]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ Nat.one_pos
    (PsiFibreProjectiveSpace.X_mem_homogeneousSubmodule 1 (ULift.{0} ℤ) 0))

def oneToZ (S : Scheme.{0}) : S ⟶ PsiFibreProjectiveSpaceZ.{0} 1 :=
  Proj.fromOfGlobalSections (grade (ULift.{0} ℤ)) (evalOne S) (evalOne_irrelevant S)

theorem oneToZ_preimage (S : Scheme.{0}) (i : Fin 2) : oneToZ S ⁻¹ᵁ zOpen.{0} i = ⊤ := by
  have h := Proj.fromOfGlobalSections_preimage_basicOpen (grade (ULift.{0} ℤ)) (evalOne S)
    (evalOne_irrelevant S) Nat.one_pos (PsiFibreProjectiveSpace.X_mem_homogeneousSubmodule 1 (ULift.{0} ℤ) i)
  exact h.trans (by rw [evalOne_X]; simp)

def oneSection (S : Scheme.{0}) : S ⟶ line S :=
  pullback.lift (𝟙 _) (oneToZ S) (terminal.hom_ext _ _)

theorem oneSection_base (S : Scheme.{0}) :
    oneSection S ≫ PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S = oneToZ S := pullback.lift_snd _ _ _

theorem oneSection_mem (S : Scheme.{0}) (x : S) (i : Fin 2) :
    (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S) (oneSection S x) ∈ zOpen.{0} i := by
  rw [← Scheme.Hom.comp_apply, oneSection_base]
  change x ∈ oneToZ S ⁻¹ᵁ zOpen.{0} i
  rw [oneToZ_preimage]
  trivial

/- The two-open irreducibility argument is adapted from G6, Quad.lean, main 47fa4090b. -/
theorem irreducibleSpace_of_two {Y : Type*} [TopologicalSpace Y] (W₁ W₂ : Set Y)
    (o₁ : IsOpen W₁) (i₁ : IsPreirreducible W₁) (i₂ : IsPreirreducible W₂)
    (hcov : W₁ ∪ W₂ = Set.univ) (hne : (W₁ ∩ W₂).Nonempty) : IrreducibleSpace Y := by
  have meet : ∀ u : Set Y, IsOpen u → u.Nonempty → (W₁ ∩ u).Nonempty := by
    intro u hu ⟨y, hy⟩
    by_contra hc
    have hy2 : y ∈ W₂ := by
      rcases (hcov ▸ Set.mem_univ y : y ∈ W₁ ∪ W₂) with h1 | h2
      · exact absurd ⟨y, h1, hy⟩ hc
      · exact h2
    obtain ⟨w, hw2, hw1, hwu⟩ := i₂ W₁ u o₁ hu ⟨hne.some, hne.some_mem.2, hne.some_mem.1⟩ ⟨y, hy2, hy⟩
    exact hc ⟨w, hw1, hwu⟩
  have hpre : PreirreducibleSpace Y := by
    refine ⟨?_⟩
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨w, hw1, hwu, hwv⟩ := i₁ u v hu hv (meet u hu ⟨x, hx⟩) (meet v hv ⟨y, hy⟩)
    exact ⟨w, trivial, hwu, hwv⟩
  exact { hpre with toNonempty := ⟨hne.some⟩ }

theorem line_integral (K : Type) [Field K] : IsIntegral (line (Spec (.of K))) := by
  let S := Spec (CommRingCat.of K)
  have : IsIntegral (affine S) := inferInstanceAs (IsIntegral (AffineSpace _ (Spec (.of K))))
  have hcov : Set.range (chartZero S) ∪ Set.range (chartInfinity S) = Set.univ :=
    congrArg SetLike.coe (chart_cover S)
  have irr (f : affine S ⟶ line S) : IsPreirreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image f f.continuous.continuousOn).isPreirreducible
  have hmeet : (Set.range (chartZero S) ∩ Set.range (chartInfinity S)).Nonempty := by
    let x : S := IsLocalRing.closedPoint K
    refine ⟨oneSection S x, ?_, ?_⟩
    · change oneSection S x ∈ (chartZero S).opensRange
      rw [chartZero_range]
      exact oneSection_mem S x 0
    · change oneSection S x ∈ (chartInfinity S).opensRange
      rw [chartInfinity_range]
      exact oneSection_mem S x 1
  have hi := irreducibleSpace_of_two _ _ (chartZero S).isOpenEmbedding.isOpen_range
    (irr _) (irr _) hcov hmeet
  have hr : ∀ x : line S, IsReduced ((line S).presheaf.stalk x) := by
    intro x
    have hx : x ∈ Set.range (chartZero S) ∪ Set.range (chartInfinity S) := hcov ▸ trivial
    rcases hx with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact isReduced_of_injective _ (asIso ((chartZero S).stalkMap x)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective _ (asIso ((chartInfinity S).stalkMap x)).commRingCatIsoToRingEquiv.injective
  have := isReduced_of_isReduced_stalk (line S)
  exact isIntegral_of_irreducibleSpace_of_isReduced (line S)

theorem line_geometricallyIntegral (S : Scheme.{0}) : GeometricallyIntegral (line S ↘ S) := by
  rw [geometricallyIntegral_iff]
  intro K _ g Y fst snd sq
  let e := sq.isoPullback ≪≫ PsiFibreProjectiveSpace.baseChangeIso 1 g
  have : IsIntegral (line (Spec (.of K))) := line_integral K
  exact IsIntegral.of_isIso e.inv

end
end PsiFibre
