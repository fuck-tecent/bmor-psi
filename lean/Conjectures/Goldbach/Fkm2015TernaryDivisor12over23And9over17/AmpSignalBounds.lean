import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSignal
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpGram

/-! Two separate scales for the square-root and constant terms of a finite sum. -/

noncomputable section
namespace Dwork.FKM
open Finset

private theorem split_gram_sum {H P Q x : ℝ}
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hx : 0 ≤ x) :
    H * (P*x+Q) ≤ (Real.sqrt (H*P) * Real.sqrt x + Real.sqrt (H*Q))^2 := by
  rw [add_sq, mul_pow, Real.sq_sqrt (mul_nonneg hH hP), Real.sq_sqrt hx,
    Real.sq_sqrt (mul_nonneg hH hQ), mul_add, ← mul_assoc]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem ampSignal_bound (hc : CorrBound) : ∃ G : ℝ, 1 ≤ G ∧
    ∀ {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
      {C L M T : ℝ} {D : ℕ} {a : ZMod p},
      AmpRange p Cs Ls C L M T D → a ≠ 0 →
      ∀ s : ℤ, |s| = 1 → ∀ A E : ℕ, ∀ b : AmpIndex → ℂ,
      (∀ i ∈ ampSet Cs Ls T D, ‖b i‖ ≤ ampW p M i) →
      (∑ w ∈ Icc 1 (A*E), ‖∑ i ∈ ampSet Cs Ls T D, b i * ampSignal a i (s*w)‖^2) ≤
        (ampL1 G p C L M T D * Real.sqrt ((A:ℝ)*E) + ampL2 G p C L M T D)^2 := by
  obtain ⟨G,hG,hg⟩ := ampSignal_gram hc
  refine ⟨G,hG,?_⟩
  intro p hp Cs Ls C L M T D a h ha s hs A E b hb
  refine (hg h ha s hs (A*E) b hb).trans ((amp_gram h ha hs hG (A*E)).trans ?_)
  rw [Nat.cast_mul]
  have hC := h.hC
  have hL := h.hL
  have hM := h.hM
  have hT := h.hT
  have hlog : 0 ≤ Real.log ((p:ℝ)*(2*C)^2 + D) :=
    Real.log_nonneg (le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast h.hDp))
  exact split_gram_sum (by positivity) (by positivity) (by positivity) (by positivity)

end Dwork.FKM
