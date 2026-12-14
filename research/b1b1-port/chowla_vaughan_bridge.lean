import Conjectures.Goldbach.BinaryChowlaMoebius
import Conjectures.Goldbach.FrontierType2B1B4

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators

namespace B1B1Port.ChowlaBridge

noncomputable section

open DyadicMixedB4LowBand

/-- The Möbius-tail coefficient in the b1-b1 port is exactly the coefficient in
`ChowlaCore.vaughan_exact_on_gt`. -/
theorem lowMoebiusWeight_eq_chowlaCoefficient (U a : ℕ) :
    lowMoebiusWeight U a =
      (if a = 1 then (1 : ℝ) else 0) -
        ∑ d ∈ a.divisors, if d ≤ U then (μ d : ℝ) else 0 := by
  have hsum : (∑ d ∈ a.divisors, (μ d : ℝ)) = if a = 1 then 1 else 0 := by
    have hZ : (∑ d ∈ a.divisors, (μ d : ℤ)) = if a = 1 then 1 else 0 := by
      have h := @ArithmeticFunction.coe_mul_zeta_apply ℤ _ moebius a
      rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
      simpa [ArithmeticFunction.one_apply, ArithmeticFunction.zeta_apply] using h.symm
    exact_mod_cast hZ
  have hsplit := Finset.sum_filter_add_sum_filter_not a.divisors (fun d => U < d) (fun d => (μ d : ℝ))
  rw [hsum] at hsplit
  have hsmall : (∑ d ∈ a.divisors, if d ≤ U then (μ d : ℝ) else 0) =
      ∑ d ∈ a.divisors.filter (fun d => ¬ U < d), (μ d : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : U < d
    · simp [h, show ¬ d ≤ U by omega]
    · simp [h]
  unfold lowMoebiusWeight
  rw [hsmall]
  linarith

/-- The Chowla Type-II sum written with the b1-b1 port's public Möbius-tail weight. -/
def chowlaTypeIICoefficient (U r : ℕ) : ℝ :=
  ∑ c ∈ r.divisors.filter (fun c => U < c ∧ U < r / c),
    lowMoebiusWeight U c * (μ (r / c) : ℝ)

/-- The corresponding direct Goldbach Type-II coefficient.  The Chowla identity applies to
`chowlaTypeIICoefficient`, not to this von Mangoldt-weighted coefficient. -/
def directTypeIICoefficient (U r : ℕ) : ℝ :=
  ∑ c ∈ r.divisors.filter (fun c => U < c ∧ U < r / c),
    lowMoebiusWeight U c * (ArithmeticFunction.vonMangoldt (r / c) : ℝ)

/-- `ChowlaCore.vaughan_exact_on_gt` rewritten with `lowMoebiusWeight`. -/
theorem vaughan_exact_on_gt_public (U r : ℕ) (hr : U < r) :
    (μ r : ℝ) =
      -(∑ d₁ ∈ r.divisors, ∑ d₂ ∈ (r / d₁).divisors,
          if d₁ ≤ U ∧ d₂ ≤ U then (μ d₁ : ℝ) * (μ d₂ : ℝ) else 0) +
        chowlaTypeIICoefficient U r := by
  rw [chowlaTypeIICoefficient, Finset.sum_filter]
  simpa only [lowMoebiusWeight_eq_chowlaCoefficient] using
    ChowlaCore.vaughan_exact_on_gt U r hr

end

#print axioms lowMoebiusWeight_eq_chowlaCoefficient
#print axioms vaughan_exact_on_gt_public

end B1B1Port.ChowlaBridge
