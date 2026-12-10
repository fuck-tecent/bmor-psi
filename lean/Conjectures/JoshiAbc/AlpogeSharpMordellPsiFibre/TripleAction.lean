import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.BoundaryPoints

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {F : Type} [Field F]

theorem transform_over (a : RatFunc F ≃ₐ[F] RatFunc F) :
    (transform F a).hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F :=
  (realizeAut F a).choose_spec.1

theorem linear_fixes_infinity (a b : F) (ha : a ≠ 0) :
    infinity F ≫ (transform F (linearSubst a b ha)).hom = infinity F := by
  let i := transform F (linearSubst a b ha)
  have ho : i.hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F := transform_over _
  have hs : (infinity F ≫ i.hom) ≫ PolyLine F ↘ SpecK F = 𝟙 _ := by
    rw [Category.assoc, ho, infinity_over]
  rcases rational_section_cases _ hs with ⟨r,hr⟩ | h
  · let w := (r-b)/a
    have hw : w*a+b=r := by dsimp [w]; field_simp; ring
    have hh : point w ≫ i.hom = point r := hw ▸ transform_linear_point a b w ha
    exact False.elim (infinity_ne_point w ((cancel_mono i.hom).mp (hr.trans hh.symm)))
  · exact h

theorem inversion_zero : point (0 : F) ≫ (transform F (inversion F)).hom = infinity F := by
  change (evalSpec 0 ≫ affinePolynomial F) ≫ _ = evalSpec 0 ≫ affinePolynomial F ≫ _
  exact Category.assoc .. 

theorem inversion_infty : infinity F ≫ (transform F (inversion F)).hom = point 0 := by
  let i := transform F (inversion F)
  have hi : i.hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F := transform_over _
  have ho : (point (0 : F) ≫ i.inv) ≫ PolyLine F ↘ SpecK F = 𝟙 _ := by
    rw [Category.assoc, (Iso.inv_comp_eq i).mpr hi.symm, point_over]
  rcases rational_section_cases _ ho with ⟨r,hr⟩ | h
  · have hh : point r ≫ i.hom = point 0 := by rw [← hr]; simp
    by_cases hz : r = 0
    · rw [hz, show point (0 : F) ≫ i.hom = infinity F from inversion_zero] at hh
      exact False.elim (infinity_ne_point _ hh)
    · rw [show point r ≫ i.hom = point r⁻¹ from transform_inv_point r hz] at hh
      exact False.elim (inv_ne_zero hz (point_injective hh))
  · change infinity F ≫ i.hom = _
    rw [← h]
    simp

def standardMark (F : Type) [Field F] : Fin 3 → (SpecK F ⟶ PolyLine F) :=
  ![point 0, point 1, infinity F]

theorem standardMark_over (i : Fin 3) : standardMark F i ≫ PolyLine F ↘ SpecK F = 𝟙 _ := by
  fin_cases i
  · exact point_over 0
  · exact point_over 1
  · exact infinity_over

theorem standardMark_injective : Function.Injective (standardMark F) := by
  intro i j h
  have p : point (0 : F) ≠ point 1 := fun he => zero_ne_one (point_injective he)
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (p h)
  · exact False.elim (infinity_ne_point 0 h.symm)
  · exact False.elim (p h.symm)
  · rfl
  · exact False.elim (infinity_ne_point 1 h.symm)
  · exact False.elim (infinity_ne_point 0 h)
  · exact False.elim (infinity_ne_point 1 h)
  · rfl

theorem normalizeTriple (r : Fin 3 → (SpecK F ⟶ PolyLine F))
    (hs : ∀ k, r k ≫ PolyLine F ↘ SpecK F = 𝟙 _) (hr : Function.Injective r) :
    ∃ e : PolyLine F ≅ PolyLine F, e.hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F ∧
      ∀ k, r k ≫ e.hom = standardMark F k := by
  let π := PolyLine F ↘ SpecK F
  obtain ⟨e, he, h₂⟩ : ∃ e : PolyLine F ≅ PolyLine F,
      e.hom ≫ π = π ∧ r 2 ≫ e.hom = infinity F := by
    rcases rational_section_cases (r 2) (hs 2) with ⟨v,hv⟩ | h
    · let l := transform F (linearSubst 1 (-v) one_ne_zero)
      let i := transform F (inversion F)
      have hl : l.hom ≫ π = π := transform_over _
      have hi : i.hom ≫ π = π := transform_over _
      have h0 : point v ≫ l.hom = point 0 := by simpa [l] using transform_linear_point 1 (-v) v one_ne_zero
      refine ⟨l ≪≫ i, ?_, ?_⟩
      · change (l.hom ≫ i.hom) ≫ π = π
        rw [Category.assoc, hi, hl]
      · change r 2 ≫ l.hom ≫ i.hom = _
        rw [hv, ← Category.assoc, h0]
        exact inversion_zero
    · exact ⟨Iso.refl _, by simp, by simpa using h⟩
  have finite (k : Fin 3) (h : k ≠ 2) : ∃ a, r k ≫ e.hom = point a := by
    apply (rational_section_cases _ (by change (r k ≫ e.hom) ≫ π = 𝟙 _; rw [Category.assoc, he, hs])).resolve_right
    intro eq
    exact h (hr ((cancel_mono e.hom).mp (eq.trans h₂.symm)))
  obtain ⟨v,hv⟩ := finite 0 (by decide)
  obtain ⟨w,hw⟩ := finite 1 (by decide)
  have hne : w-v ≠ 0 := by
    intro h
    have h01 := hr ((cancel_mono e.hom).mp (hw.trans ((sub_eq_zero.mp h) ▸ hv.symm)))
    exact (by decide : (1 : Fin 3) ≠ 0) h01
  let a := (w-v)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hne
  let l := transform F (linearSubst a (-(v*a)) ha)
  have hl : l.hom ≫ π = π := transform_over _
  have h0 : point v ≫ l.hom = point 0 := by simpa [l] using transform_linear_point a (-(v*a)) v ha
  have h1 : point w ≫ l.hom = point 1 := by
    have hp : w*a + -(v*a) = 1 := by rw [← sub_eq_add_neg, ← sub_mul, mul_inv_cancel₀ hne]
    exact (transform_linear_point a (-(v*a)) w ha).trans (congrArg point hp)
  refine ⟨e ≪≫ l, ?_, ?_⟩
  · change (e.hom ≫ l.hom) ≫ π = π
    rw [Category.assoc, hl, he]
  · intro k
    change r k ≫ e.hom ≫ l.hom = _
    rw [← Category.assoc]
    fin_cases k
    · exact hv ▸ h0
    · exact hw ▸ h1
    · change (r 2 ≫ e.hom) ≫ l.hom = infinity F
      rw [h₂]
      exact linear_fixes_infinity .. 

end
end PsiFibre
