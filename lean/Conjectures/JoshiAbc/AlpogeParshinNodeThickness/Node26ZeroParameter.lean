import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Necessary
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26Contraction
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.FiniteSingularPrimes

open CategoryTheory AlgebraicGeometry GoldbachNode ParshinNodeThickness

namespace ParshinThickness

variable {A : Type} [CommRing A] [IsDomain A] {X : Scheme.{0}}

/-- The origin of the generic fibre of the constant crossing specializes to every
point of its crossing section. An étale neighbourhood meeting that section must
therefore contain a point over the generic origin. -/
theorem generic_node_of_zero {f : X ⟶ Spec (.of A)} {y : X} (hn : Node f y 0) :
    ∃ x : X, f x = (⊥ : PrimeSpectrum A) ∧ Node f x 0 := by
  obtain ⟨Y,u,v,z,hu,hv,hcomm,_,hc⟩ := hn
  have hbot : parameters (0 : A) = ⊥ := by simp [parameters]
  haveI : (parameters (0 : A)).IsPrime := hbot ▸ Ideal.isPrime_bot
  let q : PrimeSpectrum (NodeRing (0 : A)) :=
    ⟨crossing 0, by rw [crossing_eq_ker_origin, RingHom.ker_eq_comap_bot]; infer_instance⟩
  have hle : q ≤ v z := by
    change crossing 0 ≤ (v z).asIdeal
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hc j
  have hs := (PrimeSpectrum.le_iff_specializes q (v z)).mp hle
  obtain ⟨w,hw⟩ := hs.mem_open v.isOpenMap.isOpen_range (Set.mem_range_self z)
  refine ⟨u w, ?_, Y,u,v,w,hu,hv,hcomm,rfl,?_⟩
  · change (u ≫ f) w = _
    rw [hcomm, Scheme.Hom.comp_apply, hw]
    apply PrimeSpectrum.ext
    exact (scalar_comap_crossing (0 : A)).trans hbot
  · intro j
    rw [hw]
    exact Ideal.subset_span (Set.mem_range_self j)

theorem not_node_zero_of_smooth_generic {f : X ⟶ Spec (.of A)} [LocallyOfFinitePresentation f]
    [Smooth (f.fiberToSpecResidueField (⊥ : PrimeSpectrum A))] (y : X) :
    ¬ Node f y 0 := by
  intro hn
  obtain ⟨w,hw,hnw⟩ := generic_node_of_zero hn
  exact not_formallySmooth_of_node hnw (MarkedReduction.generic_fiber_subset_smoothLocus f hw)

end ParshinThickness
