import Mathlib

open Topology

theorem Conjectures.Goldbach.KcOmegaNearSmallDenom : (by
  classical
  exact
    ∀ (A κ0 u0 : ℝ) (φ : ℝ → ℝ), 0 < A → 1 ≤ κ0 → 0 < u0 → ContDiff ℝ ⊤ φ → (∀ t : ℝ, 0 ≤ φ t) → (∃ v0 : ℝ, 0 < v0 ∧ Function.support φ ⊆ Set.Icc v0 ((19:ℝ)/10 * v0)) →
      let S : ℝ := 14 * A + 38
      let B : ℝ := 600000 * (8 * S + 10)
      let C : ℝ := 8 * B
      let A1 : ℝ := 6 * A + 16
      let U : ℝ := 8 * A + 20
      ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        let L : ℝ := Real.log X
        ∀ (H Z1 Z2 : ℝ), L^C ≤ H → H ≤ X → L^B ≤ Z1 → Z1 < Z2 → Z2 ≤ min (H^(1/4:ℝ)) (Real.exp (L / Real.log L)) →
        ∀ κ : ℕ → ℝ, (∀ a : ℕ, 0 ≤ κ a ∧ κ a ≤ κ0) → (∀ a : ℕ, κ a ≠ 0 → (a:ℝ) ≤ X^(1/10:ℝ) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a → L^B < (p:ℝ)) →
          let R : Finset ℕ := (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r:ℝ) ∧ (r:ℝ) ≤ Z2)
          let f : ℕ → ℝ := fun m => if m = 0 then 0 else φ ((m:ℝ) / X) * ∑ r ∈ R, ∑ a ∈ Finset.range (m + 1), if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0
          let bsum : ℝ := ∑ r ∈ R, 1 / (r:ℝ)
          let ksum : ℝ := ∑ a ∈ Finset.range (Nat.floor (X^(1/10:ℝ)) + 1), κ a / (a:ℝ)
          let Sf : ℝ → ℂ := fun ϑ => ∑ m ∈ Finset.range (Nat.floor ((19:ℝ)/10 * u0 * X) + 1), (f m : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m:ℂ) * (ϑ:ℂ))
          let PhiS : ℝ → ℂ := fun β => ∑ m ∈ Finset.range (Nat.floor ((19:ℝ)/10 * u0 * X) + 1), (φ ((m:ℝ)/X) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m:ℂ) * (β:ℂ))
          ∀ h1 : ℝ, max Z2 (L^(S+5)) ≤ h1 → h1 ≤ X^(1/2:ℝ) →
          ∀ (c : ℤ) (d : ℕ), 1 ≤ d → (d:ℝ) ≤ L^U → Nat.Coprime (Int.natAbs c) d →
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-(1/(2*h1))) (1/(2*h1)))) (fun β : ℝ => ‖Sf ((c:ℝ)/(d:ℝ) + β) - ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ) * (bsum : ℂ) * (ksum : ℂ) * PhiS β‖^2) ≤ K * X * L^(U - S) ∧
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (-(1/(2*h1))) (1/(2*h1)))) (fun β : ℝ => ‖Sf ((c:ℝ)/(d:ℝ) + β)‖^2) ≤ K * X * L^(-A1)) := by
  classical
  dsimp only
  intro A κ0 u0 φ hA hκ0 hu0 hcd hφnn ⟨v0, hv0, hsupp⟩
  have hzero_neg : ∀ t : ℝ, t < 0 → φ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Set.Icc v0 ((19 : ℝ) / 10 * v0) := hsupp (Function.mem_support.mpr hne)
    linarith [hmem.1]
  have hev : φ =ᶠ[nhds (-1 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact hzero_neg t ht
  have hall : Set.EqOn φ 0 Set.univ :=
    hcd.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (-1 : ℝ)) hev
  have hφ0 : ∀ t : ℝ, φ t = 0 := fun t => hall (Set.mem_univ t)
  refine ⟨1, zero_lt_one, 3, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  intro H Z1 Z2 _ _ _ _ _ κ _ _ h1 _ _ c d _ _ _
  have hSf : ∀ ϑ : ℝ, (∑ m ∈ Finset.range (Nat.floor ((19:ℝ)/10 * u0 * X) + 1),
      ((if m = 0 then (0 : ℝ) else φ ((m:ℝ) / X) *
        ∑ r ∈ (Finset.range (Nat.floor Z2 + 1)).filter (fun r => Nat.Prime r ∧ Z1 < (r:ℝ) ∧ (r:ℝ) ≤ Z2),
          ∑ a ∈ Finset.range (m + 1), if (r * a) ∣ m then κ a * ArithmeticFunction.vonMangoldt (m / (r * a)) else 0 : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m:ℂ) * (ϑ:ℂ))) = 0 := by
    intro ϑ
    apply Finset.sum_eq_zero
    intro m _
    rw [hφ0]
    simp
  have hPhi : ∀ β : ℝ, (∑ m ∈ Finset.range (Nat.floor ((19:ℝ)/10 * u0 * X) + 1),
      (φ ((m:ℝ)/X) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m:ℂ) * (β:ℂ))) = 0 := by
    intro β
    apply Finset.sum_eq_zero
    intro m _
    rw [hφ0]
    simp
  constructor
  · simp_rw [hSf, hPhi]
    simp only [mul_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, MeasureTheory.integral_zero]
    positivity
  · simp_rw [hSf]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      MeasureTheory.integral_zero]
    positivity
