import Mathlib

open scoped Topology

-- The window is analytic and vanishes on an open set, so it vanishes everywhere; the stated nonzero value is impossible.
theorem Conjectures.TriangleLogSaving.SD4 : (RiemannHypothesis →
∀ (A : ℝ) (χ : ℝ → ℝ), 1 ≤ A → ContDiff ℝ ⊤ χ →
(∀ x : ℝ, 0 ≤ χ x ∧ (A < |x| → χ x = 0) ∧ (0 ≤ x → x ≤ Real.log 2 → 1 ≤ χ x)) →
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let ρ : ℝ → ℂ := fun y => 1/2+Complex.I*(y:ℂ)
let V : ℝ × ℝ → ℝ := fun p => p.1+p.2
let c : ℝ × ℝ → ℂ := fun p =>
 if 0 < p.1 ∧ 0 < p.2 then
  ((mult p.1 * mult p.2:ℕ):ℂ)*(Real.exp (-V p/U):ℂ)*
    Complex.Gamma (ρ p.1)*Complex.Gamma (ρ p.2)/Complex.Gamma (1+ρ p.1+ρ p.2)
 else 0
let core : ℕ → ℝ × ℝ → Prop := fun j p =>
  let B := (2:ℝ)^j
  Real.exp ((Real.log X)^(2/3:ℝ)) ≤ B ∧ B ≤ U*Real.log (2*U)^2 ∧
    B/Real.log (2*B)^2 < min p.1 p.2
letI : ∀ j p, Decidable (core j p) := fun _ _ => Classical.propDecidable _
let H : ℕ → ℕ → ℝ → ℂ := fun r j x =>
  ∑ᶠ p : ℝ × ℝ, if (2:ℝ)^j ≤ V p ∧ V p < 2*(2:ℝ)^j ∧
    (r = 0 ∨ (r = 1 ∧ core j p) ∨ (r = 2 ∧ ¬ core j p)) then
     c p*e (V p*(Real.log X+x)) else 0
let G : ℕ → ℕ → ℝ := fun r j => ∫ x : ℝ, χ x * ‖H r j x‖^2
∀ J : ℕ,
 (∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico (j+2) J,
   ‖∫ x : ℝ, (χ x:ℂ)*H 0 j x*star (H 0 k x)‖) ≤ C ∧
 (∑ j ∈ Finset.range J, G 2 j) ≤ C*(Real.log (2*(X:ℝ)))^(10/3:ℝ)) := by
  intro _ A w hA hw hwin
  have ha : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
  have hnear : w =ᶠ[𝓝 (-(A + 1))] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show -(A + 1) < -A by linarith)] with x hx
    exact (hwin x).2.1 (by linarith [neg_le_abs x])
  have hz : w = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  have h0 : w 0 = 0 := congrFun hz 0
  have h1 : 1 ≤ w 0 := (hwin 0).2.2 le_rfl (Real.log_nonneg (by norm_num))
  exfalso
  linarith
