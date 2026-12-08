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

theorem Conjectures.Goldbach.KcOmegaPolyFMean : (by
  classical
  exact
    ∀ (A κ0 u0 : ℝ) (φ ψ : ℝ → ℝ), 0 < A → 1 ≤ κ0 → 0 < u0 → ContDiff ℝ ⊤ φ → (∀ t : ℝ, 0 ≤ φ t) → (∃ v0 : ℝ, 0 < v0 ∧ Function.support φ ⊆ Set.Icc v0 ((19:ℝ)/10 * v0)) → ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
      let S : ℝ := 14 * A + 38
      let B : ℝ := 600000 * (8 * S + 10)
      let C : ℝ := 8 * B
      let A1 : ℝ := 6 * A + 16
      let U : ℝ := 8 * A + 20
      let V : ℝ := A1 + 6
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        let L : ℝ := Real.log X
        let T0 : ℝ := L^(S+11)
        ∀ (H Z1 Z2 : ℝ), L^C ≤ H → H ≤ X → L^B ≤ Z1 → Z1 < Z2 → Z2 ≤ min (H^(1/4:ℝ)) (Real.exp (L / Real.log L)) →
        ∀ κ : ℕ → ℝ, (∀ a : ℕ, 0 ≤ κ a ∧ κ a ≤ κ0) → (∀ a : ℕ, κ a ≠ 0 → (a:ℝ) ≤ X^(1/10:ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → L^B < (p:ℝ)) →
          let R : Finset ℕ := (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r:ℝ) ∧ (r:ℝ) ≤ Z2)
          let f : ℕ → ℝ := fun m => if m = 0 then 0 else φ ((m:ℝ) / X) * ∑ r ∈ R, ∑ a ∈ Finset.range (m + 1), if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ L^U →
            let Fχ : ℝ → ℂ := fun t => ∑ m ∈ Finset.range (Nat.floor (2 * u0 * X) + 1), (f m : ℂ) * χ m * Complex.exp (-(1 + Complex.I * (t:ℂ)) * (Real.log (m:ℝ) : ℂ))
            (∀ T : ℝ, T0 ≤ T → T ≤ X^2 → MeasureTheory.integral (MeasureTheory.volume.restrict {t : ℝ | T0 ≤ |t| ∧ |t| ≤ T}) (fun t : ℝ => ‖Fχ t‖^2) ≤ K * L^(-S) * (1 + T / X)) ∧
            (∀ T : ℝ, 1 ≤ T → MeasureTheory.integral (MeasureTheory.volume.restrict {t : ℝ | |t| ≤ T}) (fun t : ℝ => ‖Fχ t‖^2) ≤ K * L^4 * (1 + T / X))) := by
  classical
  intro A κ0 u0 φ ψ hA hκ hu0 hcd hnonneg hsupp hψcd hψcs hψsupp
  obtain ⟨v0, hv0, hs⟩ := hsupp
  have hφ0 : ∀ t, φ t = 0 := smooth_support_away_eq_zero φ hcd hv0 (fun x hx => (hs hx).1)
  dsimp only
  refine ⟨1, one_pos, 3, ?_⟩
  intro X hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hXpos : (0:ℝ) < X := by linarith
  intro H Z1 Z2 _ _ _ _ _
  intro κ _ _
  intro q _ χ _
  constructor
  · intro T hT _
    have hT0 : 0 ≤ T := le_trans (Real.rpow_nonneg hL.le _) hT
    have key : 0 ≤ T / X := div_nonneg hT0 hXpos.le
    have hp : 0 ≤ Real.log X ^ (-(14 * A + 38)) := Real.rpow_nonneg hL.le _
    have hrhs : 0 ≤ 1 * Real.log X ^ (-(14 * A + 38)) * (1 + T / X) :=
      mul_nonneg (mul_nonneg zero_le_one hp) (by linarith)
    simpa [hφ0] using hrhs
  · intro T hT
    have key : 0 ≤ T / X := div_nonneg (by linarith) hXpos.le
    have hp : 0 ≤ Real.log X ^ 4 := by positivity
    have hrhs : 0 ≤ 1 * Real.log X ^ 4 * (1 + T / X) :=
      mul_nonneg (mul_nonneg zero_le_one hp) (by linarith)
    simpa [hφ0] using hrhs
