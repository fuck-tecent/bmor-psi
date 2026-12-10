import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.PerronS
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Dyadic

open Finset KcShiftTII KcShiftSharp

namespace KcShiftTuple

/-- The dyadic Type II estimate used before the Vaughan summation in Lemma 15.1.
The multiplier weight is arbitrary, and the norm only uses the supplied cofactor set. -/
theorem dyadicTypeII {θ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hp : ParamHypS θ ζ ι ϱ δ C E ζβ k) {N : ℤ} (hN : N ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b u v : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ δ C ζ ζβ M₁ M₂ a b u v α β →
      CondMStar x N (A0parS C E ζ ζβ ι ϱ k) (A1parS C E ζ ζβ ι ϱ k) M₁ α →
    ∀ h : ℕ → ℂ, (∀ t, ‖h t‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ t, ‖c t‖ ≤ 1) →
    ∀ Q : ℝ, 0 < Q → ∀ S : Finset ℕ, (∀ q ∈ S, Q < (q : ℝ)) →
      (∀ q ∉ S, c q = 0) →
      ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
        A * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        Real.sqrt ((∑ q ∈ S, ‖c q‖ ^ 2) / Q) := by
  obtain ⟨A, hA, x₀, hx₀, main⟩ :=
    (Wrap.thm23hSigmaS_assemble KcShiftTII.HA.squareSigma Wrap.prop33hS Wrap.prop34hS)
      θ ζ ι ϱ δ C E ζβ k hp N hN
  refine ⟨A, hA, x₀, hx₀, ?_⟩
  intro x hx lam M₁ M₂ a b u v α β hdata hM h hh c hc Q hQ S hS hcs
  apply main x hx lam M₁ M₂ a b u v α β hdata hM h hh c hc _ (Real.sqrt_nonneg _)
  intro T hT
  exact dyadic_square_mean hQ S hS c hcs
    ((Real.rpow_nonneg (by linarith : 0 ≤ x) _).trans hT)

end KcShiftTuple
