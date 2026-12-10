import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.ProjectiveCharts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PsiFibre

noncomputable section
universe u

theorem range_of_pullback {X Y Z S : Scheme.{u}} {a : X ⟶ Y} {b : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (sq : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd f g, ← sq.isoPullback_hom_snd]
  change Set.range ((pullback.snd f g) ∘ sq.isoPullback.hom) = _
  have hs : Function.Surjective sq.isoPullback.hom := sq.isoPullback.hom.homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ]

def zOpen (i : Fin 2) : (PsiFibreProjectiveSpaceZ.{u} 1).Opens := affineOpen (ULift.{u} ℤ) i

abbrev affine (S : Scheme.{u}) := AffineSpace (ULift.{u} (Fin 1)) S

abbrev chartZero (S : Scheme.{u}) : affine S ⟶ line S :=
  PsiFibreProjectiveSpace.affineChart 1 S

def chartInfinity (S : Scheme.{u}) : affine S ⟶ line S :=
  chartZero S ≫ (flipOverIso S).hom

instance (S : Scheme.{u}) : IsOpenImmersion (chartInfinity S) :=
  inferInstanceAs (IsOpenImmersion (chartZero S ≫ (flipOverIso S).hom))

theorem chartZero_range (S : Scheme.{u}) :
    (chartZero S).opensRange =
      (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S) ⁻¹ᵁ zOpen.{u} 0 := by
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) := MvPolynomial.gradedAlgebra
  have h : (PsiFibreProjectiveSpace.affineChartZ.{u} 1).opensRange = zOpen.{u} 0 := by
    let j := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))
      (MvPolynomial.X 0) (PsiFibreProjectiveSpace.X_mem_homogeneousSubmodule 1 (ULift.{u} ℤ) 0) Nat.one_pos
    have H := Scheme.Hom.opensRange_comp_of_isIso
      (Spec.map (PsiFibreProjectiveSpace.awayChartEquivZ.{u} 1).symm.toCommRingCatIso.hom) j
    exact H.trans (Proj.opensRange_awayι ..)
  exact TopologicalSpace.Opens.ext ((range_of_pullback (PsiFibreProjectiveSpace.isPullback_affineChart 1 S)).trans
    (congrArg (fun O : (PsiFibreProjectiveSpaceZ.{u} 1).Opens => ((PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S) ⁻¹ᵁ O : (line S).Opens).carrier) h))

theorem chartInfinity_range (S : Scheme.{u}) :
    (chartInfinity S).opensRange =
      (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S) ⁻¹ᵁ zOpen.{u} 1 := by
  ext x
  change x ∈ Set.range (chartInfinity S) ↔ _
  have hiff : x ∈ Set.range (chartInfinity S) ↔ flipOver S x ∈ (chartZero S).opensRange := by
    have hinv (y : line S) : flipOver S (flipOver S y) = y :=
      congrArg (fun f : line S ⟶ line S => f y) (flipOver_sq S)
    constructor
    · rintro ⟨y, rfl⟩
      change flipOver S (flipOver S (chartZero S y)) ∈ Set.range _
      rw [hinv]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (congrArg (fun z => flipOver S z) hy).trans (hinv x)⟩
  rw [hiff, chartZero_range]
  change (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S) (flipOver S x) ∈ zOpen.{u} 0 ↔
    (PsiFibreProjectiveSpace.toProjectiveSpaceZ 1 S) x ∈ zOpen.{u} 1
  rw [← Scheme.Hom.comp_apply, flipOver_base]
  have ho : flipZ.{u}.hom ⁻¹ᵁ zOpen.{u} 0 = zOpen.{u} 1 := flip_open (ULift.{u} ℤ)
  exact Set.ext_iff.mp (congrArg SetLike.coe ho) _

theorem chart_cover (S : Scheme.{u}) :
    (chartZero S).opensRange ⊔ (chartInfinity S).opensRange = ⊤ := by
  rw [chartZero_range, chartInfinity_range, ← Scheme.Hom.preimage_sup, show zOpen.{u} 0 ⊔ zOpen.{u} 1 = ⊤ from binaryCover (ULift.{u} ℤ)]
  rfl

theorem chartInfinity_over (S : Scheme.{u}) :
    chartInfinity S ≫ line S ↘ S = affine S ↘ S := by
  change (chartZero S ≫ flipOver S) ≫ line S ↘ S = _
  rw [Category.assoc, flipOver_over, PsiFibreProjectiveSpace.affineChart_over]

end
end PsiFibre
