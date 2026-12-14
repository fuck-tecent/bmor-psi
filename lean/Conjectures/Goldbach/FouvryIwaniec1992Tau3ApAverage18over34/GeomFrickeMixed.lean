import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDot
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCrossEntry
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart

/-! Exact expansion of the Fricke pairing in integral cosets.
Only moduli bounded by the support of the vertical factors survive. -/

noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

private theorem cross_large {r : ℕ} {C : ℝ} (hC : 0 < C) (c : CuspC r)
    (hc : c.val ∉ crossMods r C) : 200000 < |(c.val:ℝ) / C| := by
  rw [abs_div, abs_of_pos hC, lt_div_iff₀ hC]
  by_contra! h
  have h' : c.val.natAbs ≤ ⌊200000*C⌋₊ := Nat.le_floor (by
    rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact h)
  apply hc
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),c.property⟩

private theorem cross_tsum {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (hs : Summable (fun γ : Γ r => ∫ w, seed r φ₁ β₁ w *
      conj (seed (C^2) φ₂ β₂ (act (τ r * realSL γ) w)) ∂μ)) :
    (∑' γ : Γ r, ∫ w, seed r φ₁ β₁ w *
      conj (seed (C^2) φ₂ β₂ (act (τ r * realSL γ) w)) ∂μ) =
      crossed r C β₁ β₂ φ₁ φ₂ := by
  let V := fun (c : ℤ) (d : ℕ) =>
    ((C / |(c:ℝ)|:ℝ):ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c:ℝ)/C) (crossX r C c d) (crossY C c d)
  refine ((crossEquiv hr).tsum_eq _).symm.trans ?_
  refine triple_collapse (hs.comp_injective (crossEquiv hr).injective)
    (crossMods r C) (fun c hc => (mem_filter.mp hc).2) V ?_ ?_
  · exact cross_hasSum hr hC hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂
  · intro c hc d _
    unfold V
    rw [mixed_eq_zero hb₁ hb₂ _ _ (cross_large hC c hc),mul_zero]

theorem fricke_mixed {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1) :
    dot r (seed r φ₁ β₁) (seed (C ^ 2) φ₂ β₂ ∘ act (τ r)) =
      crossed r C β₁ β₂ φ₁ φ₂ := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hF := chartTest_seed hr' hb₁ hf₁ (by
    obtain ⟨K,hK⟩ := hI
    exact ⟨K,fun x => (hK x).1⟩)
  have hG := chartTest_seed (T := C^2) (by positivity) hb₂ hf₂ (by
    obtain ⟨K,hK⟩ := hI
    exact ⟨K,fun x => (hK x).2⟩)
  rw [fricke_dot_eq_tsum r hF hG]
  exact cross_tsum hr hC hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂
    (summable_of_hasFiniteSupport (fricke_dot_integral_finite r hF hG))

end Dwork.Tau.Mean.Geom
