import Mathlib
import Conjectures.Goldbach.VanDerWaerden1927MonochromaticArithmeticProgressions

theorem Conjectures.Goldbach.VanDerWaerden1927MonochromaticAp : (letI := Classical.propDecidable;
∀ r k : ℕ, r ≥ 1 → k ≥ 1 → ∃ W : ℕ, W ≥ 1 ∧ ∀ c : ℕ → Fin r,
  ∃ a d : ℕ, a ≥ 1 ∧ d ≥ 1 ∧ a + (k - 1) * d ≤ W ∧
    ∀ i : ℕ, i < k → c (a + i * d) = c a) := by
  intro r k hr hk
  obtain ⟨W,hW,hc⟩ := Conjectures.Goldbach.VanDerWaerden1927MonochromaticArithmeticProgressions r k hr hk
  refine ⟨W,hW,fun c => ?_⟩
  obtain ⟨a,d,hd,ha,hmax,hmono⟩ := hc c
  exact ⟨a,d,ha,hd,hmax,fun i hi => hmono ⟨i,hi⟩⟩
