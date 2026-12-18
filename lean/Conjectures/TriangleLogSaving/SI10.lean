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
theorem Conjectures.TriangleLogSaving.SI10 :
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), ContDiff ℝ ⊤ w → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
∀ (X u T : ℝ) (K : ℕ) (B : ℝ → ℝ), X₀ ≤ X → 4*X ≤ (K:ℝ) →
 X^((1/2:ℝ)+ε) ≤ T → T ≤ X →
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
ContDiff ℝ ⊤ B → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((2:ℤ)-(j:ℤ))) →
X ≤ Y u → Y (u+T) ≤ 2*X →
∀ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y u) (Y (u+T)), τ x ∈ J ∧ Y (τ x) = x) →
let Θ : ℕ → ℝ := fun k => B (τ k) + τ k*Real.log k
let A : ℝ := ∫ u : ℝ, W u
let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
let inW : ℕ → Prop := fun k => Y u ≤ (k:ℝ) ∧ (k:ℝ) ≤ Y (u+T)
letI : DecidablePred inW := Classical.decPred _
let M : ℕ → ℝ := fun k => if inW k then W (τ k)*Real.sqrt (2*Real.pi/|iteratedDeriv 2 B (τ k)|) else 0
let core := (Finset.Icc 1 K).filter (fun k : ℕ => inW k ∧ 1/4 ≤ W (τ k))
(∀ k ∈ core, ‖I k-(M k:ℂ)*e (Θ k-Real.pi/4)‖ ≤ C*M k*(X/T^2+1/X)) ∧
(∑ k ∈ (Finset.Icc 1 K).filter (fun k => k ∉ core), |‖I k‖-M k|/(Real.sqrt k*A)) ≤ C*(X/T^2+1/X) := by
  intro e w D hw hmid _ hout
  have ha : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
  have hz : w =ᶠ[𝓝 (-1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact hout x (fun h => (not_lt_of_ge hx.le) h.1)
  have he : w = fun _ => (0 : ℝ) := ha.eq_of_eventuallyEq analyticOnNhd_const hz
  have hzero : w (1/2) = 0 := congrFun he _
  exact False.elim (zero_ne_one (hzero.symm.trans hmid))
