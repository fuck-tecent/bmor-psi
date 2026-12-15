import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightSection

noncomputable section
namespace F711.HeightData
open Polynomial Descent Pair

/-- Only a one-sided inequality is needed. Its inputs are four reduced
pairs and two bounded sections, with all conditions stated in the
quadratic algebra. The additive constant may depend on the last pair. -/
def MinorBound (p : K[X]) : Prop :=
  ∀ d : Pair p, ∃ B : ℝ, ∀ (a b c : Pair p) (s t : Coord p),
    Section a b c.bar s → Section b a.bar d.bar t →
    2 * a.weight + 2 * b.weight ≤ c.weight + B

theorem model_of_minor_bound {p : K[X]} (hp : Irreducible p) (hd : p.natDegree = 11)
    (hw : (nsmulAddMonoidHom (α := Jac p) 2).range.FiniteIndex) (h : MinorBound p) :
    Nonempty (Model p) := by
  let := weight_northcott hp hd
  apply model_of_fg
  apply fg_of_translated (h := fun P => (rep hp hd P).weight) hw
  intro g
  obtain ⟨B,H⟩ := h (rep hp hd g)
  refine ⟨B,fun P => ?_⟩
  let a := rep hp hd P
  let b := rep hp hd (g + P)
  let c := rep hp hd (g + 2 • P)
  let d := rep hp hd g
  have h1 : a.point + b.point + c.bar.point = 0 := by
    simp only [a,b,c,bar_point,rep_point,two_smul]
    abel
  have h2 : b.point + a.bar.point + d.bar.point = 0 := by
    simp only [a,b,d,bar_point,rep_point]
    abel
  obtain ⟨s,hs⟩ := section_of_point _ _ _ hp hd h1
  obtain ⟨t,ht⟩ := section_of_point _ _ _ hp hd h2
  have hb := (Height.logHeight_nonneg _).trans b.weight_lower
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) hb)).trans (H a b c s t hs ht)

theorem models_of_minor_bounds (hc : MinorBound c3) (h0 : MinorBound d0) (h4 : MinorBound d4) :
    Nonempty (Model c3) ∧ Nonempty (Model d0) ∧ Nonempty (Model d4) := by
  refine ⟨model_of_minor_bound c3_irreducible c3_degree finite_mod_two hc,?_,?_⟩
  · let := D0.weak_mordell_weil.1
    exact model_of_minor_bound d0_irreducible D0.d0_degree
      AddSubgroup.finiteIndex_of_finite_quotient h0
  · let := D4.weak_mordell_weil.1
    exact model_of_minor_bound d4_irreducible D4.degree
      AddSubgroup.finiteIndex_of_finite_quotient h4

end F711.HeightData
end
