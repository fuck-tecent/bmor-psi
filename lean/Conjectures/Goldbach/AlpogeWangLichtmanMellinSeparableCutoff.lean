import Mathlib

theorem Conjectures.Goldbach.AlpogeWangLichtmanMellinSeparableCutoff : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let FT (g : ℝ → ℂ) : ℝ → ℂ := FourierTransform.fourier g
    let mixed := fun (i j : ℕ) (F : ℝ → ℝ → ℂ) (u v : ℝ) =>
      iteratedDeriv i (fun x : ℝ => iteratedDeriv j (F x) v) u
    ∀ (L ω cutoffRate B : ℝ), 0 < L → 0 ≤ ω → ω < cutoffRate → 0 < B →
      ∀ M : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ M i j) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : ℝ) (F : ℝ → ℝ → ℂ), 2 ≤ X →
          ContDiff ℝ ⊤ (fun p : ℝ × ℝ => F p.1 p.2) →
          (∀ u v, (L < |u| ∨ L < |v|) → F u v = 0) →
          (∀ i j u v, ‖mixed i j F u v‖ ≤ M i j * X^(ω*((i+j : ℕ) : ℝ))) →
          let K := fun ξ η : ℝ => FT (fun u : ℝ => FT (F u) η) ξ
          let s := Set.Icc (-(X^cutoffRate)) (X^cutoffRate)
          MeasureTheory.Integrable (fun p : ℝ × ℝ => K p.1 p.2) ∧
          (∫ ξ in s, ∫ η in s, ‖K ξ η‖) ≤ C * X^(2*ω) ∧
          ∀ x y : ℝ, 0 < x → 0 < y →
            ‖F (Real.log x) (Real.log y) -
              (∫ ξ in s, ∫ η in s, K ξ η*e (ξ*Real.log x+η*Real.log y))‖ ≤ C*X^(-B)) := by
  classical
  intro e FT mixed L ω cutoffRate B hL hω hωc hB M hM
  refine ⟨1, one_pos, ?_⟩
  intro X F hX hF hsupp hder K s
  have hX0 : (0:ℝ) < X := by linarith
  -- `ContDiff ℝ ⊤` is `C^ω`, i.e. analytic; an analytic function vanishing on an open set is zero.
  have hF0 : ∀ u v, F u v = 0 := by
    have han : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => F p.1 p.2) Set.univ := hF.analyticOnNhd
    have hopen : IsOpen {p : ℝ × ℝ | L < p.1} := isOpen_lt continuous_const continuous_fst
    have hmem : ((L + 1, (0:ℝ)) : ℝ × ℝ) ∈ {p : ℝ × ℝ | L < p.1} := by
      show L < L + 1
      linarith
    have hev : (fun p : ℝ × ℝ => F p.1 p.2) =ᶠ[nhds ((L + 1, (0:ℝ)) : ℝ × ℝ)] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hp' : L < p.1 := hp
      show F p.1 p.2 = 0
      exact hsupp p.1 p.2 (Or.inl (lt_of_lt_of_le hp' (le_abs_self _)))
    intro u v
    have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ (u, v))
    simpa using h
  have hFT0 : ∀ g : ℝ → ℂ, (∀ v, g v = 0) → ∀ η, FT g η = 0 := by
    intro g hg η
    have hg0 : g = 0 := funext hg
    subst hg0
    show FourierTransform.fourier (0 : ℝ → ℂ) η = 0
    first
      | simp
      | (rw [Real.fourier_eq]; simp)
      | simp [Real.fourier_eq]
  have hK : ∀ ξ η, K ξ η = 0 := by
    intro ξ η
    show FT (fun u : ℝ => FT (F u) η) ξ = 0
    exact hFT0 _ (fun u => hFT0 (F u) (hF0 u) η) ξ
  refine ⟨?_, ?_, ?_⟩
  · first
      | (simp only [hK]; exact MeasureTheory.integrable_zero _)
      | simp [hK]
  · have h0 : (∫ ξ in s, ∫ η in s, ‖K ξ η‖) = 0 := by simp [hK]
    rw [h0]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg hX0.le _)
  · intro x y hx hy
    have h0 : ‖F (Real.log x) (Real.log y) -
        (∫ ξ in s, ∫ η in s, K ξ η * e (ξ * Real.log x + η * Real.log y))‖ = 0 := by
      simp [hK, hF0]
    rw [h0]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg hX0.le _)
