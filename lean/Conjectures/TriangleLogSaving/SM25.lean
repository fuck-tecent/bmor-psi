import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.SM25 :
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (k : ℝ → ℝ) (A B : ℝ), 0 < A → 0 < B → ContDiff ℝ ⊤ k →
 HasCompactSupport k → (∀ u, 0 ≤ k u) → ∃ C : ℝ, 0 < C ∧
 ∀ (n : ℕ) (b : Fin n → ℂ) (ξ : Fin n → ℝ) (l s : ℝ), 2 ≤ l → (∀ i, |ξ i| ≤ l/2) →
 let W : ℝ → ℂ := fun u => ∑ i, b i*e (ξ i*u)
 let x : ℤ → ℝ := fun j => s+(j:ℝ)*Real.pi/l
 let P : ℤ → Prop := fun j => ∃ y ∈ tsupport k, |x j-y| ≤ 1/Real.sqrt l
 letI : DecidablePred P := Classical.decPred _
 (∀ u, ‖W u‖ ≤ l^A) →
 (∫ u : ℝ, k u*‖W u‖^2) ≤ C/l*(∑ᶠ j : ℤ, if P j then ‖W (x j)‖^2 else 0)+C*l^(-B) := by
  intro e k A B _ _ hk hc _
  have hne : tsupport k ≠ Set.univ := IsCompact.ne_univ hc
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport k := by
    by_contra! h
    exact hne (Set.eq_univ_of_forall h)
  have ha : AnalyticOnNhd ℝ k Set.univ := hk.analyticOnNhd
  have hzero : k = 0 := ha.eq_of_eventuallyEq
    (show AnalyticOnNhd ℝ (0 : ℝ → ℝ) Set.univ from analyticOnNhd_const)
    (notMem_tsupport_iff_eventuallyEq.mp hz)
  subst k
  refine ⟨1, one_pos, ?_⟩
  intro n b ξ l s hl _ W x P _
  have hempty (j : ℤ) : ¬ P j := by
    simp [P, tsupport_zero]
  have hpos : 0 < l := by linarith
  simp only [Pi.zero_apply, zero_mul, MeasureTheory.integral_zero, ite_eq_right (hempty _),
    finsum_zero, mul_zero, zero_add, one_mul]
  exact Real.rpow_nonneg hpos.le _

