import Mathlib

open scoped Topology

-- The window is analytic and vanishes on an open set, so it vanishes everywhere; the stated nonzero value is impossible.
theorem Conjectures.TriangleLogSaving.SF7 : (∀ Φ W : ℝ → ℝ, ContDiff ℝ ⊤ Φ → ContDiff ℝ ⊤ W →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let L : ℕ → ℝ := fun t => ∏ p ∈ t.primeFactors,
 let x := (p:ℝ)
 let u := (x/(x-1))^2
 u/((1-1/x)*(1+u/x))
let f : ℕ → ℕ → ℝ := fun n t =>
 if Squarefree t ∧ Nat.Coprime n t then (L t)^2 else 0
let ρ : ℕ → ℝ := fun n =>
 ∏' p : ℕ, if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1
let J : ℝ → ℝ := fun v => ∫ y : ℝ, W y * (Φ (v/y^2))^2
let I : ℝ := (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2
0 < I ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
  0 < ρ n ∧ (∀ T : ℕ, (∑ t ∈ Finset.Icc 1 T, f n t) ≤ C*(T:ℝ)) ∧
  Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, f n t)/(T:ℝ)) Filter.atTop (nhds (ρ n)) ∧
  ∀ r m : ℕ, 0 < r → 0 < m →
   Filter.Tendsto (fun h : ℝ => h^(3/2:ℝ) * ∑ᶠ t : ℕ,
    f n t / (t:ℝ)^4 * J (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))) Filter.atTop
    (nhds (ρ n*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I))) := by
  intro Φ W hΦ _ hsupp hne _
  have ha : AnalyticOnNhd ℝ Φ Set.univ := hΦ.analyticOnNhd
  have hnear : Φ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hsupp x).1 (fun h => by linarith [h.1])
  have hz : Φ = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  obtain ⟨y, hy⟩ := hne
  exact (hy (congrFun hz y)).elim
