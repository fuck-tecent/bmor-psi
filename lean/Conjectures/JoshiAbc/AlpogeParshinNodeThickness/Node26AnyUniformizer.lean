import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Rescale
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Change

open CategoryTheory AlgebraicGeometry GoldbachNode

namespace ParshinThickness

theorem node_iff_scale {A : Type} [CommRing A] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} {y : X} (c b : A) (hc : c ∉ (f y).asIdeal) :
    Node f y b ↔ Node f y (c * b) := by
  let e := scaleNodeAwayEquiv c b
  let i := Scheme.Spec.mapIso e.toCommRingCatIso.op
  apply node_iff_of_open_equiv b (c * b) c hc i
  · change Spec.map _ ≫ Spec.map _ = (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _) ≫ Spec.map _
    simp only [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    change nodeLoc b c (scalar b a) = e (nodeLoc (c*b) c (scalar (c*b) a))
    rw [show e = scaleNodeAwayEquiv c b from rfl, scaleNodeAwayEquiv_apply_algebraMap, scaleNode_scalar]
  · intro w
    have hunit : nodeLoc b c (scalar b c) ∉ w.asIdeal :=
      fun h => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit _))
    have he j : coord (c*b) j ∈ (nodeOpenMap (c*b) c (i.hom w)).asIdeal ↔
        nodeLoc b c (scaleNode c b (coord (c*b) j)) ∈ w.asIdeal := by
      change e (nodeLoc (c*b) c _) ∈ w.asIdeal ↔ _
      rw [show e = scaleNodeAwayEquiv c b from rfl, scaleNodeAwayEquiv_apply_algebraMap]
    have h0 : coord (c*b) 0 ∈ (nodeOpenMap (c*b) c (i.hom w)).asIdeal ↔
        coord b 0 ∈ (nodeOpenMap b c w).asIdeal := by
      refine (he 0).trans ?_
      change (nodeLoc b c) (scaleNode c b (coord (c*b) 0)) ∈ w.asIdeal ↔
        (nodeLoc b c) (coord b 0) ∈ w.asIdeal
      rw [scaleNode_x c b, map_mul]
      exact ⟨fun h => (w.isPrime.mem_or_mem h).resolve_left hunit, Ideal.mul_mem_left _ _⟩
    have h1 : coord (c*b) 1 ∈ (nodeOpenMap (c*b) c (i.hom w)).asIdeal ↔
        coord b 1 ∈ (nodeOpenMap b c w).asIdeal := by
      refine (he 1).trans ?_
      rw [scaleNode_y c b]
      rfl
    constructor
    · intro h j
      fin_cases j
      · exact h0.mpr (h 0)
      · exact h1.mpr (h 1)
    · intro h j
      fin_cases j
      · exact h0.mp (h 0)
      · exact h1.mp (h 1)

/-- Any uniformizer of the base at the point gives a node chart with this same exponent. -/
theorem node_for_every_uniformizer {A : Type} [CommRing A] [IsDedekindDomain A]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of A)} {y : X} {m : ℕ}
    (h : Thick f (f y).asIdeal y m) (τ : A)
    (hτ : τ ∈ (f y).asIdeal) (hτ₂ : τ ∉ (f y).asIdeal ^ 2) : Node f y (τ ^ m) :=
  change_uniformizer_of_local_scaling (fun c b hc => node_iff_scale c b hc) h τ hτ hτ₂

end ParshinThickness
