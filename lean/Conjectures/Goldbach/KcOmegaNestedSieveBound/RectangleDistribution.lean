import Conjectures.Goldbach.PandingEndpointBound

namespace KcNestedSieve

open Filter Finset
open scoped BigOperators

noncomputable section

abbrev rectangleSequence (α : ℕ → ℝ) (M L U : ℕ) :=
  Taske724d7d203de1af512de02c5_convSeq α
    (Taske724d7d203de1af512de02c5_primeInd L U) M U

abbrev rectangleDiscrepancy (α : ℕ → ℝ) (M L U : ℕ) :=
  Taske724d7d203de1af512de02c5_convDelta α
    (Taske724d7d203de1af512de02c5_primeInd L U) M U

theorem rectangle_distribution (A : ℝ) (hA : 0 < A) (hA' : A ≤ 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (M L U : ℕ) (α : ℕ → ℝ) (Q : Finset ℕ) (a : ℕ → ℕ),
      (∀ m, M < m → α m = 0) → (∀ m, |α m| ≤ 1) →
      (M : ℝ) * (U : ℝ) ≤ (N : ℝ) →
      Real.log (N : ℝ) ^ (40 : ℕ) ≤ (M : ℝ) →
      Real.log (N : ℝ) ^ (40 : ℕ) ≤ (U : ℝ) →
      (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ) →
      (U : ℝ) ≤ (L : ℝ) * (1 + Real.log (N : ℝ) ^ (-(20 : ℝ))) →
      (U : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ) ^ (-(20 : ℝ))) →
      Q ⊆ Icc 1 (pan_D N) →
      (∀ q ∈ Q, a q < q ∧ (a q).Coprime q) →
      (∑ q ∈ Q, |rectangleDiscrepancy α M L U q (a q)|) ≤
        C * (N : ℝ) * Real.log (N : ℝ) ^ (-A) := by
  obtain ⟨C, hC, hbv⟩ := pan_conv_bv A hA hA'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbv] with N hN
  intro M L U α Q a hα₀ hα hMU hM hU hL hUL hUx hQ ha
  let R : ℕ → ℝ := fun q =>
    (1 / (q.totient : ℝ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
      ‖∑ n ∈ Icc 1 (M * U), (rectangleSequence α M L U n : ℂ) * χ (n : ZMod q)‖
  have hRnn (q : ℕ) : 0 ≤ R q := by
    unfold R
    exact mul_nonneg (by positivity) (sum_nonneg fun χ _ => norm_nonneg _)
  calc
    (∑ q ∈ Q, |rectangleDiscrepancy α M L U q (a q)|) ≤ ∑ q ∈ Q, R q := by
      refine sum_le_sum fun q hq => ?_
      exact Taske724d7d203de1af512de02c5_conv_class_le α
        (Taske724d7d203de1af512de02c5_primeInd L U) M U q (a q)
        (mem_Icc.mp (hQ hq)).1 (ha q hq).1 (ha q hq).2
    _ ≤ ∑ q ∈ Icc 1 (pan_D N), R q :=
      sum_le_sum_of_subset_of_nonneg hQ fun q _ _ => hRnn q
    _ ≤ _ := hN M L U α hα₀ hα hMU hM hU hL hUL hUx

end
end KcNestedSieve

