import Mathlib

open scoped Topology

-- The window is required to be analytic, vanish for large v and equal 1 at 0, which is impossible.
theorem Conjectures.TriangleLogSaving.SD2 : (RiemannHypothesis →
∀ ω : ℝ → ℝ, ContDiff ℝ ⊤ ω →
 (∀ v : ℝ, ω (-v) = ω v ∧ 0 ≤ ω v ∧ ω v ≤ 1 ∧
   (|v| ≤ 1/4 → ω v = 1) ∧ (1/2 ≤ |v| → ω v = 0)) →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
let B : ℝ → ℝ := fun v => P v*ω v
let W : ℝ → ℂ := fun y => ∫ v : ℝ, (B v:ℂ)*e (y*v)
(∀ y : ℝ, ‖W y-(Real.exp (-|y|/U):ℂ)‖ ≤ C/(U*(1+|y|)^k)) ∧
∀ x : ℝ, 2 ≤ x →
 let D := (∑ n ∈ Finset.Icc 1 ⌊2*x⌋₊,
   let v := Real.log ((n:ℝ)/x)
   ArithmeticFunction.vonMangoldt n * B v * Real.exp (-v/2)/x)
    - (∫ v : ℝ, B v * Real.exp (v/2))
 let Z : ℝ → ℂ := fun y => (mult y:ℂ)*W y*e (y*Real.log x)/(Real.sqrt x:ℂ)
 Summable (fun y => ‖Z y‖) ∧ ‖(D:ℂ) + ∑' y, Z y‖ ≤ C/x^3) := by
  intro _ w hw hwin
  have ha : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
  have hnear : w =ᶠ[𝓝 (-1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -(1 / 2) by norm_num)] with x hx
    exact (hwin x).2.2.2.2 (by linarith [neg_le_abs x])
  have hz : w = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  have h0 : w 0 = 0 := congrFun hz 0
  have h1 : w 0 = 1 := (hwin 0).2.2.2.1 (by norm_num)
  exact (zero_ne_one (h0.symm.trans h1)).elim
