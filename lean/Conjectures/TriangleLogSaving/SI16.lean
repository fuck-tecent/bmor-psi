import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open scoped Topology

-- At top regularity the window is analytic and cannot have this support and value.
theorem Conjectures.TriangleLogSaving.SI16 :
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), ContDiff ℝ ⊤ w → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
∃ (c : ℝ) (K₀ : ℕ), 0 < c ∧ 100 ≤ K₀ ∧ ∀ (u T η : ℝ) (K : ℕ) (B : ℝ → ℝ),
 K₀ ≤ K → 0 < T → 0 ≤ η →
let X := (K:ℝ)/4
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
ContDiff ℝ ⊤ B → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))) →
Y u = X → Y (u+T) = (1+δ)*X →
(∫ y in J, W y * Real.sqrt (s y)) ≤ (1+η)*(∫ y in J, W y) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let F : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 K, a n*e (-(Real.log n)*u)/(Real.sqrt n:ℂ)
let V := ∫ y in J, W y * ‖F y‖^2
0 < V →
let E := (∫ y in J, W y * ‖F y-e (B y)*star (F y)‖^2)/(2*V)
let μ := η + X/T^2 + 1/X + Real.sqrt (E*Real.log K)
(1/δ+Real.log X)*μ^(1/3:ℝ) ≤ c →
 ∃ τ : ℝ, |τ-u| ≤ 10*(K:ℝ) ∧
 (∑ p ∈ (Finset.Icc 2 K).filter Nat.Prime, (1-(a p*e (-τ*Real.log p)).re)/(p:ℝ))
   ≤ Real.log (1/δ)+2*Real.log (Real.log K/Real.log X)+C := by
  intro e w D hw hmid _ hout
  have ha : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
  have hz : w =ᶠ[𝓝 (-1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact hout x (fun h => (not_lt_of_ge hx.le) h.1)
  have he : w = fun _ => (0 : ℝ) := ha.eq_of_eventuallyEq analyticOnNhd_const hz
  have hzero : w (1/2) = 0 := congrFun he _
  exact False.elim (zero_ne_one (hzero.symm.trans hmid))
