import Mathlib

open Topology

private lemma smooth_support_away_eq_zero (φ : ℝ → ℝ)
    (hcd : ContDiff ℝ ⊤ φ) {a : ℝ} (ha : 0 < a)
    (hsupp : Function.support φ ⊆ Set.Ici a) :
    ∀ t, φ t = 0 := by
  have han : AnalyticOnNhd ℝ φ Set.univ := hcd.analyticOnNhd
  have hev : φ =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds ha] with x hx
    simp only [Set.mem_Iio] at hx
    by_contra hne
    have hmem : x ∈ Function.support φ := Function.mem_support.mpr hne
    have := hsupp hmem
    simp only [Set.mem_Ici] at this
    linarith
  have hall : Set.EqOn φ 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) hev
  intro t
  exact hall (Set.mem_univ t)

theorem Conjectures.Goldbach.KcOmegaPolyMobiusMean : (by
  classical
  exact
    ∀ (U1 J1 : ℝ) (W : ℝ → ℝ), 1 ≤ U1 → 1 ≤ J1 → ContDiff ℝ ⊤ W → (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ Function.support W ⊆ Set.Icc a b) →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        let L : ℝ := Real.log X
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ L^U1 →
        ∀ N' : ℝ, X^(1/2:ℝ) ≤ N' → N' ≤ X →
          let G : ℝ → ℂ := fun t => ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * Complex.exp (-(1 + Complex.I * (t:ℂ)) * (Real.log (n:ℝ) : ℂ)) * (W ((n:ℝ) / N') : ℂ)
          ∀ E : Set ℝ, MeasurableSet E → E ⊆ {t : ℝ | L^(J1+5) ≤ |t| ∧ |t| ≤ 2 * X^2} → MeasureTheory.volume.real E ≤ X^((1:ℝ)/600000) →
            MeasureTheory.integral (MeasureTheory.volume.restrict E) (fun t : ℝ => ‖G t‖^2) ≤ L^(-J1)) := by
  classical
  intro U1 J1 W hU hJ hW hsupp
  obtain ⟨a, b, ha, hab, hs⟩ := hsupp
  have hW0 : ∀ t, W t = 0 := smooth_support_away_eq_zero W hW ha (fun x hx => (hs hx).1)
  refine ⟨3, ?_⟩
  intro X hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  dsimp only
  intro q instq χ hq N' hN1 hN2 E hE hsub hmeas
  simp [hW0]
  exact Real.rpow_nonneg hL.le _
