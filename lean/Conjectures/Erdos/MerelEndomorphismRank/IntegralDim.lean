import Mathlib

namespace MerelTower

open CategoryTheory AlgebraicGeometry

private lemma integral_base {X Y Z : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]
    (g : Z ⟶ Y) : IsIntegralHom (Limits.pullback.snd f g) := by
  exact MorphismProperty.of_isPullback (P := @IsIntegralHom)
    (IsPullback.of_hasPullback f g) ‹IsIntegralHom f›

private lemma fiber_t1 {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f] (y : Y) :
    T1Space (f ⁻¹' {y}) := by
  have : IsIntegralHom (f.fiberToSpecResidueField y) := by
    exact integral_base f (Y.fromSpecResidueField y)
  let A := Γ(f.fiber y, ⊤)
  let e := Scheme.isoSpec (f.fiber y)
  obtain ⟨a, ha⟩ := Spec.map_surjective (e.inv ≫ f.fiberToSpecResidueField y)
  have hai : a.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, ha]
    infer_instance
  have : T1Space (Spec A) := by
    change T1Space (PrimeSpectrum A)
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap a.hom hai x.asIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap a.hom x)).mp
        (show IsClosed ({PrimeSpectrum.comap a.hom x} : Set (PrimeSpectrum (Y.residueField y)))
          from isClosed_singleton))
  have : T1Space (f.fiber y) := e.hom.homeomorph.symm.t1Space
  exact (f.fiberHomeo y).t1Space

lemma dim_integral {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let _ : PartialOrder X := specializationOrder X
  let _ : PartialOrder Y := specializationOrder Y
  have hmono : StrictMono f := by
    intro x y h
    refine lt_of_le_of_ne (f.continuous.specialization_monotone h.le) ?_
    intro he
    have : T1Space (f ⁻¹' {f y}) := fiber_t1 f (f y)
    have hc : (⟨y, rfl⟩ : ↥(f ⁻¹' {f y})) ⤳ (⟨x, he⟩ : ↥(f ⁻¹' {f y})) :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp h.le
    exact h.ne' (congrArg Subtype.val hc.eq)
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  exact Order.krullDim_le_of_strictMono f hmono

end MerelTower
