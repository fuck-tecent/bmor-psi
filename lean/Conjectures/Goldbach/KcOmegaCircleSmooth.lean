import Mathlib

open Topology

private lemma analytic_compact_eq_zero (φ : ℝ → ℝ)
    (hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) φ)
    (hsupp : ∃ u0 : ℝ, 0 < u0 ∧ Function.support φ ⊆ Set.Icc u0 ((19 : ℝ) / 10 * u0)) :
    ∀ t : ℝ, φ t = 0 := by
  obtain ⟨u0, hu0, hs⟩ := hsupp
  have han : AnalyticOnNhd ℝ φ Set.univ := hcd.analyticOnNhd
  have hev : φ =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds hu0] with x hx
    change φ x = 0
    by_contra hne
    have hmem : x ∈ Set.Icc u0 ((19 : ℝ) / 10 * u0) := hs (Function.mem_support.mpr hne)
    have hlt : x < u0 := hx
    linarith [hmem.1]
  have hall : Set.EqOn φ 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (0 : ℝ)) hev
  intro t
  exact hall (Set.mem_univ t)

theorem Conjectures.Goldbach.KcOmegaCircleSmooth : (by
  classical
  exact
    let S0 : ℕ → ℂ := fun N => ∑' d : ℕ, ((ArithmeticFunction.moebius d : ℤ) : ℂ)^2 * (∑ a ∈ Finset.range d, if Nat.Coprime a d then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0) / ((Nat.totient d : ℂ) * (Nat.totient d : ℂ))
    ∀ A : ℝ, 0 < A → ∀ κ0 : ℝ, 1 ≤ κ0 → ∀ φ ψ : ℝ → ℝ, ContDiff ℝ ⊤ φ → (∀ t : ℝ, 0 ≤ φ t) → (∃ u0 : ℝ, 0 < u0 ∧ Function.support φ ⊆ Set.Icc u0 ((19 : ℝ) / 10 * u0)) → ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        let L : ℝ := Real.log X
        let L2 : ℝ := Real.log L
        let S : ℝ := 14 * A + 38
        let B : ℝ := 600000 * (8 * S + 10)
        let C : ℝ := 8 * B
        ∀ H Z1 Z2 : ℝ, L^C ≤ H → H ≤ X → L^B ≤ Z1 → Z1 < Z2 → Z2 ≤ min (H^(1/4:ℝ)) (Real.exp (L / L2)) →
        ∀ κ : ℕ → ℝ, (∀ a : ℕ, 0 ≤ κ a ∧ κ a ≤ κ0) → (∀ a : ℕ, κ a ≠ 0 → (a:ℝ) ≤ X^(1/10:ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → L^B < (p:ℝ)) →
        let R : Finset ℕ := (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r:ℝ) ∧ (r:ℝ) ≤ Z2)
        let f : ℕ → ℝ := fun m => if m = 0 then 0 else φ ((m:ℝ) / X) * ∑ r ∈ R, ∑ a ∈ Finset.range (m + 1), if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0
        let g : ℕ → ℝ := fun m => if m = 0 then 0 else ψ ((m:ℝ) / X) * ArithmeticFunction.vonMangoldt m
        let bsum : ℝ := ∑ r ∈ R, 1 / (r:ℝ)
        let ksum : ℝ := ∑ a ∈ Finset.range (Nat.floor (X^(1/10:ℝ)) + 1), κ a / (a:ℝ)
        let J : ℕ → ℝ := fun N => MeasureTheory.integral MeasureTheory.volume (fun t : ℝ => φ (t / X) * ψ (((N:ℝ) - t) / X))
        ∀ a0 : ℝ, 1 ≤ a0 → a0 + H ≤ 4 * X →
          ∃ E : Finset ℕ, (∀ N ∈ E, a0 ≤ (N:ℝ) ∧ (N:ℝ) ≤ a0 + H) ∧ (E.card : ℝ) ≤ C₁ * H / L^A ∧
            ∀ N : ℕ, a0 ≤ (N:ℝ) → (N:ℝ) ≤ a0 + H → N ∉ E →
              ‖((∑ m ∈ Finset.range (N + 1), f m * g (N - m) : ℝ) : ℂ) - S0 N * (J N : ℂ) * (bsum : ℂ) * (ksum : ℂ)‖ ≤ C₁ * X / L^A) := by
  classical
  dsimp only
  intro A hA κ0 hκ0 φ ψ hφcd hφ0 hφsupp hψcd hψcs hψsupp
  have hφzero : ∀ t : ℝ, φ t = 0 := analytic_compact_eq_zero φ hφcd hφsupp
  refine ⟨1, zero_lt_one, 3, fun X hX => ?_⟩
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogX : (1 : ℝ) < Real.log X := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hX)
  have hlogX_pos : (0 : ℝ) < Real.log X := by linarith
  intro H Z1 Z2 hH _ _ _ _ κ _ _ a0 _ _
  have hH0 : (0 : ℝ) ≤ H := le_trans (Real.rpow_nonneg hlogX_pos.le _) hH
  refine ⟨∅, by simp, ?_, ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · intro N _ _ _
    have hf0 : ∀ m : ℕ, (if m = 0 then (0 : ℝ) else φ ((m : ℝ) / X) *
        ∑ r ∈ (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r : ℝ) ∧ (r : ℝ) ≤ Z2),
          ∑ a ∈ Finset.range (m + 1),
            if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0) = 0 := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm, hφzero]
    have hJ0 : MeasureTheory.integral MeasureTheory.volume
        (fun t : ℝ => φ (t / X) * ψ (((N : ℝ) - t) / X)) = 0 := by
      simp [hφzero]
    have hsum0 : (∑ m ∈ Finset.range (N + 1),
        (if m = 0 then (0 : ℝ) else φ ((m : ℝ) / X) *
          ∑ r ∈ (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r : ℝ) ∧ (r : ℝ) ≤ Z2),
            ∑ a ∈ Finset.range (m + 1),
              if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0) *
        (if N - m = 0 then (0 : ℝ) else ψ (((N - m : ℕ) : ℝ) / X) * ArithmeticFunction.vonMangoldt (N - m))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hf0 m, zero_mul]
    rw [hsum0, hJ0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, norm_zero]
    have hX0 : (0 : ℝ) ≤ X := by linarith
    positivity
