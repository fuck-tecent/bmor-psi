import Mathlib

open scoped Topology

theorem Conjectures.TriangleLogSaving.D065 : (∀ (χ : ℝ → ℝ),
  (∀ t : ℝ, 0 ≤ χ t) → (∀ t ∈ Set.Icc (0 : ℝ) (Real.log 2), 1 ≤ χ t) →
  HasCompactSupport χ → ContDiff ℝ ⊤ χ →
  let χhat : ℝ → ℂ := fun y => ∫ t : ℝ, ((χ t : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * t : ℝ) : ℂ))
  ∃ η2 C : ℝ, 0 < η2 ∧ η2 < 1 ∧ 0 < C ∧
    ∀ (X : ℕ) (J : ℕ) (M : Fin (J + 1) → ℕ)
      (γ1 γ2 : ∀ j : Fin (J + 1), Fin (M j) → ℝ),
      10 ≤ X →
      let U : ℝ := ((X : ℝ) ^ 4)
      (∀ j p, 0 < γ1 j p ∧ 0 < γ2 j p ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ1 j p : ℂ)) = 0 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ2 j p : ℂ)) = 0 ∧
        ((2 ^ j.1 : ℕ) : ℝ) ≤ γ1 j p + γ2 j p ∧ γ1 j p + γ2 j p < ((2 ^ (j.1 + 1) : ℕ) : ℝ)) →
      (∀ (j : Fin (J + 1)) (s1 s2 : ℝ),
        ((Finset.univ.filter (fun p : Fin (M j) =>
          s1 ≤ γ1 j p ∧ γ1 j p < s1 + 1 ∧ s2 ≤ γ2 j p ∧ γ2 j p < s2 + 1)).card : ℝ)
          ≤ 100 * Real.log (|s1| + 3) * Real.log (|s2| + 3)) →
      let cp : ∀ j : Fin (J + 1), Fin (M j) → ℂ := fun j p =>
        Complex.exp (-(((γ1 j p + γ2 j p) / U : ℝ) : ℂ)) *
        Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ1 j p : ℂ)) *
        Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ2 j p : ℂ)) /
        Complex.Gamma ((2 : ℂ) + Complex.I * ((γ1 j p + γ2 j p : ℝ) : ℂ))
      ‖∑ j : Fin (J + 1),
        ∑ p ∈ Finset.univ.filter (fun p : Fin (M j) × Fin (M j) =>
            |(γ1 j p.1 + γ2 j p.1) - (γ1 j p.2 + γ2 j p.2)| ≤ (Real.log (X : ℝ)) ^ 2),
          cp j p.1 * starRingEnd ℂ (cp j p.2) *
            Complex.exp (Complex.I * ((((γ1 j p.1 + γ2 j p.1) - (γ1 j p.2 + γ2 j p.2)) * Real.log (X : ℝ) : ℝ) : ℂ)) *
            χhat ((γ1 j p.1 + γ2 j p.1) - (γ1 j p.2 + γ2 j p.2))‖
        ≤ C * Real.rpow (Real.log (X : ℝ)) (4 - η2)) := by
  intro χ _ hge1 hcs hcd
  have ha : AnalyticOnNhd ℝ χ Set.univ := hcd.analyticOnNhd
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hcs).subset_closedBall (0 : ℝ)
  have hnear : χ =ᶠ[𝓝 (|R| + 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [lt_mem_nhds (show |R| + 1 < |R| + 2 by linarith)] with x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport χ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hle : |x| ≤ |R| := hmem.trans (le_abs_self R)
    have hx0 : 0 ≤ x := by linarith [abs_nonneg R]
    rw [abs_of_nonneg hx0] at hle
    linarith
  have hz : χ = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  have h1 : (1 : ℝ) ≤ χ 0 := hge1 0 ⟨le_rfl, Real.log_nonneg (by norm_num)⟩
  rw [congrFun hz 0] at h1
  linarith
