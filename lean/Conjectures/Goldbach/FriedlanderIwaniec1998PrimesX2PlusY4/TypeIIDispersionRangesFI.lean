import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionAssemblyFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

noncomputable def largeDThreshold (D₁ : ℕ) : ℕ :=
  ⌊(⌈Real.sqrt (D₁ : ℝ)⌉₊ : ℝ) ^ ((101 : ℝ) / 100)⌋₊

def MiddleDDispersionBoundFI : Prop :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ d ≤ largeDThreshold D₁),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤
            (7 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))

def UpperDDispersionBoundFI : Prop :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ largeDThreshold D₁ < d),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤
            (7 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))

private lemma splitRangeFI (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (B : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ s.filter P, f d =
      (∑ d ∈ s.filter (fun d => P d ∧ d ≤ B), f d) +
      (∑ d ∈ s.filter (fun d => P d ∧ B < d), f d) := by
  have h := Finset.sum_filter_add_sum_filter_not (s.filter P) (fun d => d ≤ B) f
  simpa only [Finset.filter_filter, not_le] using h.symm

set_option maxHeartbeats 600000 in
theorem largeD_of_middle_upper (hm : MiddleDDispersionBoundFI)
    (hu : UpperDDispersionBoundFI) : LargeDDispersionBoundFI := by
  intro δ hδ hδ'
  obtain ⟨Xm, hm16, hmid⟩ := hm δ hδ hδ'
  obtain ⟨Xu, _, hupp⟩ := hu δ hδ hδ'
  refine ⟨max Xm Xu, hm16.trans (le_max_left _ _), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  obtain ⟨hxm, hxu⟩ := max_le_iff.mp hx
  have h₁ := hmid x hxm D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  have h₂ := hupp x hxu D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  have hsplit : (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) =
      (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ d ≤ largeDThreshold D₁),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) +
      (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ largeDThreshold D₁ < d),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun zz _ => ?_)
    rw [splitRangeFI _ _ (largeDThreshold D₁), mul_add]
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem frozen_main_of_middle_upper (hm : MiddleDDispersionBoundFI)
    (hu : UpperDDispersionBoundFI) : FrozenMainStatementFI :=
  frozen_main_of_largeD (largeD_of_middle_upper hm hu)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
