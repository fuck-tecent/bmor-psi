import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighEnergy
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxDefs

/-!
SPDX-License-Identifier: Apache-2.0

The trilinear window for a fixed box only needs the factorization at its
particular value of ν. The window proof is adapted from RawSplit565.window
in qswsw's WeakChenLi2026S1SieveLower/Distribution/Shape.lean. The centered
error uses the conventions in nnzphy's PortWangSieveS1BaseCountLowerPremise
and logtrusoul's Dyadic2kLitHighModulusGhClosure.
Source, Goldbach-Proofs, Apache-2.0
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/WeakChenLi2026S1SieveLower/Distribution
-/
noncomputable section
namespace ChenBox
open FIGold WangS1 Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

theorem FixedSplit565.window {J k : ℕ} {c G : ℕ → ℝ} {ν C : ℝ}
    (h : FixedSplit565 J k ν c) (hk : 200 ≤ k) (hC : 0 ≤ C)
    (ht : Trilinear.Test565 (J+J+4) k ν G C) :
    |weightedError (highModuliAbove565 (49999/100000) k) c G| ≤
      (1+(k:ℝ))^(J+J+4)*C := by
  obtain ⟨N,b,α,β,hb,hab,hc⟩ := h
  refine (abs_weightedError_le_of_factorization (fun r hr => hc r ((hb_modulus_ranges565 k).2.2 hr))
    hb (by positivity) (fun i => Trilinear.raw_factor565 (K := J+J+4) (by omega) (hab i).1
      (hab i).2 hC ht)).trans ?_
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (1:ℝ) ≤ 1+k := by simp
  calc
    _ ≤ (1+(k:ℝ))^J * ((1+(k:ℝ)) * (1+k) * ((1+k)^2*C)) := by gcongr; linarith
    _ = (1+(k:ℝ))^(J+4) * C := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₀ (by omega)) hC

theorem Box.weighted_centered {k L : ℕ} (B : Box k L)
    (h₂ : 2 ∈ r3Primes (2^k))
    (hp : R4Physical (2^k) 6 B.longer B.shorter B.bLong B.aShort)
    (T : Finset ℕ) (w : ℕ → ℝ) :
    weightedError (T.filter (fun r => Nat.Coprime L r)) w B.err =
      weightedError T w (fun r => apCentered L r (B.bLong * B.aShort)) := by
  unfold weightedError
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hc : Nat.Coprime L r
  · rw [ite_eq_left hc, ← B.centered_eq h₂ hp]
    simp only [hbCentered,apCentered,apKernel,ite_eq_left hc]
  · simp [apCentered,apKernel,hc]

end ChenBox
end
