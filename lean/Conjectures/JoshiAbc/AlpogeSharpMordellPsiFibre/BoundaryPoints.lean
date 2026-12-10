import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Inversion

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {F : Type} [Field F]
local instance : IsIntegral (PolyLine F) := line_integral F

abbrev centre {X : Scheme.{0}} (q : SpecK F ⟶ X) := q (IsLocalRing.closedPoint F)

theorem PolyChart.preimageBasic {X : Scheme.{0}} [IsIntegral X] (c : PolyChart F X) (p : Polynomial F) :
    c.j ⁻¹ᵁ X.basicOpen (c.sections.hom p) = PrimeSpectrum.basicOpen p := by
  have h : Spec.map c.sections.inv ≫ c.affineU.fromSpec = c.j := by
    rw [← c.spec_sections_comp, ← Category.assoc, ← Spec.map_comp, c.sections.hom_inv_id, Spec.map_id,
      Category.id_comp]
  rw [← h, Scheme.Hom.comp_preimage, IsAffineOpen.fromSpec_preimage_basicOpen, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen ((c.sections.hom ≫ c.sections.inv) p) = _
  rw [c.sections.hom_inv_id]
  rfl

theorem PolyChart.unit_at_chart {X : Scheme.{0}} [IsIntegral X] (c : PolyChart F X) (z : PolySpec F) (p : Polynomial F) :
    (c.value p ≠ 0 ∧ c.value p ∈ PsiFibreCoordinates.LR (c.j z) ∧ (c.value p)⁻¹ ∈ PsiFibreCoordinates.LR (c.j z)) ↔
      p ∉ z.asIdeal := by
  rw [c.unit_iff (c.j z) ⟨z,rfl⟩]
  change z ∈ c.j ⁻¹ᵁ X.basicOpen (c.sections.hom p) ↔ _
  rw [c.preimageBasic]
  rfl

theorem mem_eval_centre {a : F} {p : Polynomial F} :
    p ∈ (centre (evalSpec a)).asIdeal ↔ p.eval a = 0 := by
  change (Polynomial.evalRingHom a p ∈ IsLocalRing.maximalIdeal F) ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem X_mem_iff_zero (z : PolySpec F) :
    Polynomial.X ∈ z.asIdeal ↔ z = centre (evalSpec (0 : F)) := by
  constructor
  · intro h
    have hi : (centre (evalSpec (0 : F))).asIdeal ≤ z.asIdeal := by
      intro p hp
      have hdiv : Polynomial.X ∣ p := by
        rw [Polynomial.X_dvd_iff]
        exact (p.coeff_zero_eq_eval_zero).trans (mem_eval_centre.mp hp)
      exact Ideal.mem_of_dvd _ hdiv h
    have hh : (centre (evalSpec (0 : F))).asIdeal.IsMaximal := by
      have heq : (centre (evalSpec (0 : F))).asIdeal = RingHom.ker (Polynomial.evalRingHom (0 : F)) := by
        ext p
        exact mem_eval_centre
      rw [heq]
      exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    exact PrimeSpectrum.ext ((hh.eq_of_le z.isPrime.ne_top hi).symm)
  · rintro rfl
    exact mem_eval_centre.mpr Polynomial.eval_X

def infinity (F : Type) [Field F] : SpecK F ⟶ PolyLine F :=
  evalSpec 0 ≫ (reciprocalChart F).j

theorem infinity_over : infinity F ≫ PolyLine F ↘ SpecK F = 𝟙 _ := by
  change (evalSpec 0 ≫ (reciprocalChart F).j) ≫ _ = _
  rw [Category.assoc, reciprocalChart_over]
  rw [← affinePolynomial_over, ← Category.assoc]
  exact point_over (0 : F)

theorem parameter_ne_zero : (finiteChart F).t ≠ 0 := by
  change (fieldChart F).inv (polToField F Polynomial.X) ≠ 0
  rw [map_ne_zero]
  exact RatFunc.X_ne_zero

theorem reciprocal_point_finite (z : PolySpec F) :
    (reciprocalChart F).j z ∈ (finiteChart F).U ↔ Polynomial.X ∉ z.asIdeal := by
  let π := PolyLine F ↘ SpecK F
  have := Scheme.IsSeparated.psiFibre_of_isSeparated π
  have hu := (reciprocalChart F).unit_at_chart z Polynomial.X
  change ((reciprocalChart F).t ≠ 0 ∧ (reciprocalChart F).t ∈ _ ∧ ((reciprocalChart F).t)⁻¹ ∈ _) ↔ _ at hu
  rw [← hu, (finiteChart F).range_iff_regular π (affinePolynomial_over F),
    reciprocal_t, inv_inv]
  have h := (reciprocalChart F).regular Polynomial.X _ ⟨z,rfl⟩
  change (reciprocalChart F).t ∈ _ at h
  rw [reciprocal_t] at h
  exact ⟨fun H => ⟨inv_ne_zero parameter_ne_zero, h, H⟩, fun H => H.2.2⟩

theorem outside_finite_chart (y : PolyLine F) :
    y ∉ (finiteChart F).U ↔ y = centre (infinity F) := by
  constructor
  · intro h
    have hc : y ∈ (finiteChart F).U ⊔ (reciprocalChart F).U := (reciprocal_cover (F := F)) ▸ trivial
    obtain ⟨z,rfl⟩ := Or.resolve_left hc h
    have hz := not_not.mp (fun hn => h ((reciprocal_point_finite z).2 hn))
    rw [(X_mem_iff_zero z).1 hz]
    rfl
  · rintro rfl h
    have hn := (reciprocal_point_finite (centre (evalSpec (0 : F)))).1 h
    exact hn ((X_mem_iff_zero _).2 rfl)

theorem infinity_ne_point (a : F) : infinity F ≠ point a := by
  intro he
  have hin := (outside_finite_chart (F := F) (centre (infinity F))).2 rfl
  rw [he] at hin
  exact hin ⟨_,rfl⟩

theorem rational_section_cases (q : SpecK F ⟶ PolyLine F) (hq : q ≫ PolyLine F ↘ SpecK F = 𝟙 _) :
    (∃ a, q = point a) ∨ q = infinity F := by
  by_cases h : centre q ∈ (finiteChart F).U
  · exact Or.inl (section_of_mem_chart hq (affinePolynomial_over F) h)
  · exact Or.inr (section_ext _ hq infinity_over ((outside_finite_chart _).1 h))

end
end PsiFibre
