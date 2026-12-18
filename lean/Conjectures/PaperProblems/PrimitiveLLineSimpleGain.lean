import Mathlib
import Main
import Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Assembly

/-!
# Simple critical-line zeros of primitive Dirichlet L-functions beyond Montgomery-Taylor

Proves that for every primitive Dirichlet character `χ`, the proportion of simple zeros of
`L(s, χ)` on `Re(s) = 1/2` in `T < Im(s) ≤ 2 T` asymptotically exceeds `2 - C⁻¹`,
where `C = √2 * tan(1 / √2) / (1 + tan(1 / √2) / √2)`.
-/

theorem Conjectures.PaperProblems.PrimitiveLLineSimpleGain : (by
  classical
  exact
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
    let f := DirichletCharacter.LFunction χ
    let Z := fun T : ℝ => {s : ℂ | f s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2*T}
    let N := fun T : ℝ => ∑ᶠ s ∈ Z T, analyticOrderNatAt f s
    let a := Real.tan (1 / Real.sqrt 2)
    let C := Real.sqrt 2 * a / (1+a / Real.sqrt 2)
    ∃ c : ℝ, 2-C⁻¹ < c ∧
    ∃ e : ℝ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ T : ℝ, 0 < T → (c - e T) * (N T : ℝ) ≤
        {s ∈ Z T | s.re = 1/2 ∧ analyticOrderAt f s = 1}.ncard) := by
  classical
  refine Conjectures.PaperProblems.PrimitiveLLineSimpleGain.Assembly.simple_gain_of_grh ?_ ?_
  · intro s hs _ hz
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · have hlt : s.re < 1 := lt_of_not_ge h1
      have hpos : 0 < s.re := by linarith
      have hL : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
        rw [DirichletCharacter.LFunction_modOne_eq]
        exact hz
      have heq := LFunction_eq_zero_re 1 (1 : DirichletCharacter ℂ 1) s hpos hlt hL
      linarith
  · intro m _ χ s hpos hlt hz
    exact LFunction_eq_zero_re m χ s hpos hlt hz
