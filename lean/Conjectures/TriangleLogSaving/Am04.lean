import Mathlib

open scoped Topology

-- The kernel k is required to be analytic (ContDiff ℝ ⊤), vanish for x < -0.3, and satisfy k 0 ≥ 1, which is impossible.

theorem Conjectures.TriangleLogSaving.Am04 : (let FZZ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
  let FSS : ℕ → ℝ := fun N =>
    ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - a), FZZ a * FZZ b
  let FW : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j => c * Real.sqrt (t j)
  let FN : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j =>
    FW c t j * Real.log (t j / (2 * Real.pi)) / (2 * Real.pi)
  let FKer : (ℝ → ℝ) → Prop := fun k =>
    ContDiff ℝ ⊤ k ∧ (∀ x, 0 ≤ k x) ∧
    (∀ x, (x < -(0.3 : ℝ) ∨ x > Real.log 2 + (0.3 : ℝ)) → k x = 0) ∧
    (∀ x, 0 ≤ x → x ≤ Real.log 2 → 1 ≤ k x)
  let FWin : ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → Prop := fun c t φ =>
    1 ≤ c ∧ c ≤ 4 ∧ 10 ≤ t 0 ∧
    (∀ j, t (j+1) = t j + FW c t j / 2) ∧
    (∀ j, ContDiff ℝ ⊤ (φ j)) ∧
    (∀ j x, 0 ≤ φ j x) ∧
    (∀ j x, (x < t j ∨ t j + FW c t j < x) → φ j x = 0) ∧
    (∀ j x, |deriv (φ j) x| ≤ 8 / FW c t j) ∧
    (∀ x, t 0 + FW c t 0 ≤ x → ∑' j, (φ j x) ^ 2 = 1)
  let FEnergy : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → ℝ → ℕ → ℝ :=
    fun k c t φ x j =>
      ∫ τ : ℝ, k τ * ‖∑ᶠ γ : ℝ,
        if t j ≤ γ ∧ γ ≤ t j + FW c t j then
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
            (φ j γ : ℂ) *
            Complex.exp (Complex.I * (((Real.log x + τ) * γ : ℝ) : ℂ))
        else 0‖ ^ 2
  let FBD : (ℝ → ℝ) → ℝ → ℝ → ℕ → Prop := fun Δ x u m =>
    let th : ℝ := (1 / 2 : ℝ) * Real.log (u / (2 * Real.pi))
    2 * (m : ℝ) * (th - Real.log 16 - Δ x) - Real.log 2 - (0.3 : ℝ) ≤ Real.log x ∧
      Real.log x ≤ 2 * (m : ℝ) * th + (m : ℝ) / 2 + (0.3 : ℝ)
  let FConD : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → ℝ → ℕ → Prop := fun c t Δ x j =>
    ∃ m : ℕ, 2 ≤ m ∧ ∃ u : ℝ, t j ≤ u ∧ u ≤ t j + FW c t j ∧ FBD Δ x u m
  let FNABD : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → Prop :=
    fun k c t φ Δ =>
      ∃ C1 L0 : ℝ, 0 < C1 ∧ ∀ (x : ℝ) (j : ℕ),
        Real.exp L0 ≤ x → t j + FW c t j < x → ¬ FConD c t Δ x j →
          FEnergy k c t φ x j ≤ C1 * FN c t j

  ∀ (k : ℝ → ℝ), FKer k → ∀ (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ), FWin c t φ →
  RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧ ∀ (Δ : ℝ → ℝ), (∀ x, 0 ≤ Δ x) →
    FNABD k c t φ Δ →
    ∀ (N : ℕ), 2 ≤ N →
      |FSS N| ≤ C * (1 + Δ (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro FZZ FSS FW FN FKer FWin FEnergy FBD FConD FNABD k hk
  have ha : AnalyticOnNhd ℝ k Set.univ := hk.1.analyticOnNhd
  have hnear : k =ᶠ[𝓝 (-1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -(0.3 : ℝ) by norm_num)] with x hx
    exact hk.2.2.1 x (Or.inl hx)
  have hz : k = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  have h0 : k 0 = 0 := congrFun hz 0
  have h1 : 1 ≤ k 0 := hk.2.2.2 0 le_rfl (Real.log_nonneg (by norm_num))
  exfalso
  linarith
