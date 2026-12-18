import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

open scoped Topology

-- The frozen top regularity requires analyticity, so no such window exists.
theorem Conjectures.TriangleLogSaving.SI17 :
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (s : ℝ) (w : ℝ → ℝ), 11/10 ≤ s → s ≤ 5 → (∀ m : ℕ, s ≠ (m:ℝ)) →
ContDiff ℝ ⊤ w → (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) →
(∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let F : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 K, a n*e (-(Real.log n)*u)/(Real.sqrt n:ℂ)
∀ u b : ℝ,
 let T := Real.pi*(K:ℝ)/(2*s)
 let B : ℝ → ℝ := fun y => b+y*(1-Real.log (s*y/(2*Real.pi)))
 let D : ℝ → ℂ := fun x => F (u+T*(1+x)) - e (B (T*(1+x)))*star (F (u+T*(1+x)))
 c*(∫ x in Set.Icc (0:ℝ) 1, w x) ≤ ∫ x in Set.Icc (0:ℝ) 1, w x * ‖D x‖^2 := by
  intro e s w _ _ _ hw hpos hout
  have ha : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
  have hz : w  =ᶠ[𝓝 (-1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact hout x (fun h => (not_lt_of_ge hx.le) h.1)
  have he : w = fun _ => (0 : ℝ) := ha.eq_of_eventuallyEq analyticOnNhd_const hz
  exact False.elim ((hpos (1/2) (by constructor <;> norm_num)).ne' (congrFun he _))

