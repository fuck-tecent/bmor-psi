import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveGaussFareyExactBridge

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingEarlySourceReduction (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators
open Classical

noncomputable section

def panSourceCharacterAmplitude {q : ℕ}
    (g d : ℕ → ℂ) (y A₁ A₂ : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ a ∈ Finset.Ioc A₁ A₂,
    g a * χ.1 (a : ZMod q) *
      ∑ n ∈ Finset.Icc 1 (y / a), d n * χ.1 (n : ZMod q)

def panIymHigh
    (g d : ℕ → ℂ) (y A₁ A₂ D₁ D : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc D₁ D, ((q.totient : ℝ)⁻¹) *
    ∑ χ : PrimitiveCharacter q, ‖panSourceCharacterAmplitude g d y A₁ A₂ χ‖

end

end AnalyticNumberTheory.LargeSieve
