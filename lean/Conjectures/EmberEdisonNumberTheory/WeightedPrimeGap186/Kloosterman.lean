import Mathlib

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/tree/61340d0b74163003b32756bb16e91d9209a5e330
-/

open scoped BigOperators

namespace PrimeGap186
open Classical in

noncomputable def normalizedKloosterman3 (p : ℕ) [Fact p.Prime]
    (c : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ *
    ∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p,
      if u * v * w = c then ZMod.stdAddChar (u + v + w) else 0

noncomputable def unnormalizedKloosterman2 (p : ℕ) [Fact p.Prime]
    (c : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ,
    ZMod.stdAddChar ((u : ZMod p) + c / (u : ZMod p))

end PrimeGap186

def RankThreeKloostermanBound186 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
    c ≠ 0 → ‖PrimeGap186.normalizedKloosterman3 p c‖ ≤ (3 : ℝ)

def RankTwoKloostermanCorrelationBound186 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
    A ≠ 0 → B ≠ 0 →
      ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        PrimeGap186.unnormalizedKloosterman2 p (A / t) *
          PrimeGap186.unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
        8 * (p : ℝ) * Real.sqrt (p : ℝ)
