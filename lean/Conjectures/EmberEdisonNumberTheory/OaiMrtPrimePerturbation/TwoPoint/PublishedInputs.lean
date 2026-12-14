import Conjectures.EmberEdisonNumberTheory.OaiMrtPrimePerturbation.TwoPoint.Basic
import Conjectures.EmberEdisonNumberTheory.OaiMrtPrimePerturbation.TwoPoint.PretentiousDistance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.PublishedInputs

-/

namespace OAI

namespace TwoPointCorrelations

open scoped BigOperators
open MeasureTheory

noncomputable def additiveCharacter (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def shortExponentialSum (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * additiveCharacter α n

noncomputable def shortExponentialIntegral (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖shortExponentialSum b H α y‖

noncomputable def mrtModulusCutoff (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))

noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))

def MRTDistanceLowerBound (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ mrtModulusCutoff X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X

def MRTShortExponentialInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
    ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
      ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
        shortExponentialIntegral b X H α ≤
          C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + mrtShortError X H)

def MRTLiouvilleShortInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X → ∀ α : ℝ,
    shortExponentialIntegral liouville X H α ≤
      C * (H : ℝ) * (X : ℝ) * mrtShortError X H

theorem UniformlyNonpretentious.bounded_moduli {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (P : Finset ℕ) (Q : ℕ) (K : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q : ℕ, 0 < q → q ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q) (b : ℕ → ℂ), OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) →
        ∀ t : ℝ, |t| ≤ (N : ℝ) → K ≤ squaredDistance b (characterTwist χ t) N := by
  classical
  let ι := (Σ q : Fin Q, DirichletCharacter ℂ (q.val + 1))
  have hfamily := hfnp.finite_family (ι := ι) hf P
    (fun i => i.1.val + 1) (fun _ => Nat.succ_pos _) (fun i => i.2) K
  filter_upwards [hfamily] with N hN
  intro q hq hqQ χ b hb heq t ht
  cases q with
  | zero => omega
  | succ q =>
      exact hN ⟨⟨q, Nat.lt_of_succ_le hqQ⟩, χ⟩ b hb heq t ht

theorem UniformlyNonpretentious.eventually_mrt_lower_bound {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f)
    (P : Finset ℕ) (H : ℕ) (M : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ → ℂ, OneBounded b →
      (∀ p, Nat.Prime p → p ∉ P → b p = f p) → MRTDistanceLowerBound b N H M := by
  have hfinite := hfnp.bounded_moduli hf P (Nat.ceil ((Real.log (H : ℝ)) ^ (5 : ℕ))) M
  filter_upwards [hfinite] with N hN
  intro b hb heq q hq hqCutoff χ t ht
  have hqQ : q ≤ Nat.ceil ((Real.log (H : ℝ)) ^ (5 : ℕ)) := by
    exact_mod_cast hqCutoff.trans ((min_le_right _ _).trans (Nat.le_ceil _))
  exact hN q hq hqQ χ b hb heq t ht

theorem MRTShortExponentialInput.normalized (hMRT : MRTShortExponentialInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
      ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
        ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
          shortExponentialIntegral b X H α / ((H : ℝ) * (X : ℝ)) ≤
            C * (Real.exp (-M / 20) + mrtShortError X H) := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro X H hH hX b hmult hbounded M hM α
  have hHp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply (div_le_iff₀ (mul_pos hHp hXp)).mpr
  convert hbound X H hH hX b hmult hbounded M hM α using 1
  ring

theorem MRTShortExponentialInput.finite_prime_changes
    (hMRT : MRTShortExponentialInput) {f : ℕ → ℂ}
    (hfnp : UniformlyNonpretentious f) (hf : OneBounded f) (P : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ), 10 ≤ H → ∀ M : ℝ,
      ∀ᶠ N : ℕ in Filter.atTop, ∀ b : ℕ → ℂ,
        Multiplicative b → OneBounded b →
        (∀ p, Nat.Prime p → p ∉ P → b p = f p) → ∀ α : ℝ,
          shortExponentialIntegral b N H α / ((H : ℝ) * (N : ℝ)) ≤
            C * (Real.exp (-M / 20) + mrtShortError N H) := by
  obtain ⟨C, hC, hbound⟩ := hMRT.normalized
  refine ⟨C, hC, ?_⟩
  intro H hH M
  filter_upwards [hfnp.eventually_mrt_lower_bound hf P H M,
    Filter.eventually_ge_atTop H] with N hN hHN
  intro b hmult hb heq α
  exact hbound N H hH hHN b hmult hb M (hN b hb heq) α

end TwoPointCorrelations

end OAI
