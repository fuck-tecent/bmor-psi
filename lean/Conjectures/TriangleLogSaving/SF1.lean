import Mathlib

open scoped Topology

-- The window is analytic and vanishes on an open set, so it vanishes everywhere; the stated nonzero value is impossible.
theorem Conjectures.TriangleLogSaving.SF1 : (∀ Φ W : ℝ → ℝ, ContDiff ℝ ⊤ Φ → ContDiff ℝ ⊤ W →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : ℝ → ℂ := fun x => ∫ z : ℝ, (Φ z:ℂ)*e (-2*Real.pi*z*x)
let H : ℕ → ℝ → ℝ → ℝ := fun a h y => (a:ℝ)*h/y^2
let k : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ := fun a h Y y q =>
  F (((a:ℝ)*Y/y-q)/H a h y)
let U : ℕ → ℝ → ℝ → ℝ → ℂ := fun a h Y y =>
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)
let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
let divSum : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, if 2 < p then 1 + 1 / ((p:ℝ)-2) else 1
let S : ℕ → ℝ := fun n => if 2 ∣ n then 2*C₂*divSum n else 0
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (z : ℝ), N₀ ≤ N →
 (N:ℝ)^(-1/8:ℝ) ≤ z → z ≤ (N:ℝ)^(-1/16:ℝ) →
 let h := 1/z^2
 let Y := Real.sqrt N/z
 let R : ℝ → ℂ := fun y =>
   ∑ n ∈ Finset.Icc 1 (2*N), ((Φ ((n:ℝ)/(N:ℝ))*(S n-1):ℝ):ℂ)*e (2*Real.pi*(n:ℝ)*y/Y)
 let V : ℝ → ℂ := fun y => ∑ a ∈ Finset.Icc 1 ⌊y*(N:ℝ)^3/Y⌋₊, U a h Y y
 let D : ℝ → ℝ := fun y => W y*‖R y-V y‖^2
 MeasureTheory.Integrable D ∧ h^(3/2:ℝ)*(∫ y : ℝ, D y) ≤ ε) := by
  intro Φ W hΦ _ hsupp hne _
  have ha : AnalyticOnNhd ℝ Φ Set.univ := hΦ.analyticOnNhd
  have hnear : Φ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hsupp x).1 (fun h => by linarith [h.1])
  have hz : Φ = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  obtain ⟨y, hy⟩ := hne
  exact (hy (congrFun hz y)).elim
