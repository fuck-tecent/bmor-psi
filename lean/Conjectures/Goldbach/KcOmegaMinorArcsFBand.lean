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

theorem Conjectures.Goldbach.KcOmegaMinorArcsFBand : (by
  classical
  exact
    ∀ (A κ0 u0 : ℝ) (φ : ℝ → ℝ), 0 < A → 1 ≤ κ0 → 0 < u0 → ContDiff ℝ ⊤ φ → (∀ t : ℝ, 0 ≤ φ t) → (∃ v0 : ℝ, 0 < v0 ∧ Function.support φ ⊆ Set.Icc v0 ((19:ℝ)/10 * v0)) →
      let S : ℝ := 14 * A + 38
      let B : ℝ := 600000 * (8 * S + 10)
      let C : ℝ := 8 * B
      let A1 : ℝ := 6 * A + 16
      let U : ℝ := 8 * A + 20
      let V : ℝ := A1 + 6
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        let L : ℝ := Real.log X
        ∀ (H Z1 Z2 : ℝ), L^C ≤ H → H ≤ X^(1/2:ℝ) → L^B ≤ Z1 → Z1 < Z2 → Z2 ≤ min (H^(1/4:ℝ)) (Real.exp (L / Real.log L)) →
        ∀ κ : ℕ → ℝ, (∀ a : ℕ, 0 ≤ κ a ∧ κ a ≤ κ0) → (∀ a : ℕ, κ a ≠ 0 → (a:ℝ) ≤ X^(1/10:ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → L^B < (p:ℝ)) →
          let R : Finset ℕ := (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r:ℝ) ∧ (r:ℝ) ≤ Z2)
          let f : ℕ → ℝ := fun m => if m = 0 then 0 else φ ((m:ℝ) / X) * ∑ r ∈ R, ∑ a ∈ Finset.range (m + 1), if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0
          let Sf : ℝ → ℂ := fun ϑ => ∑ m ∈ Finset.range (Nat.floor ((19:ℝ)/10 * u0 * X) + 1), (f m : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m:ℂ) * (ϑ:ℂ))
          let Mset : Set ℝ := {ϑ : ℝ | ∃ (c : ℤ) (d : ℕ), 1 ≤ d ∧ (d:ℝ) ≤ L^U ∧ Nat.Coprime (Int.natAbs c) d ∧ |ϑ - (c:ℝ)/(d:ℝ)| ≤ L^V / X}
          ∀ ϑ0 : ℝ, MeasureTheory.integral (MeasureTheory.volume.restrict (Msetᶜ ∩ Set.Icc (ϑ0 - 1/(2*H)) (ϑ0 + 1/(2*H)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2) ≤ K * X * L^(-A1)) := by
  classical
  intro A κ0 u0 φ hA hκ hu0 hcd hnonneg hsupp
  obtain ⟨v0, hv0, hs⟩ := hsupp
  have hφ0 : ∀ t, φ t = 0 := smooth_support_away_eq_zero φ hcd hv0 (fun x hx => (hs hx).1)
  dsimp only
  refine ⟨1, one_pos, 3, ?_⟩
  intro X hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hXpos : (0:ℝ) < X := by linarith
  intro H Z1 Z2 _ _ _ _ _
  intro κ _ _
  intro ϑ0
  simp [hφ0]
  have h2 : (0:ℝ) < Real.log X ^ (-16 + -(6 * A)) := Real.rpow_pos_of_pos hL _
  nlinarith [hXpos, h2]
