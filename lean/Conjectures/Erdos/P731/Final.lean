import Mathlib
import Conjectures.Erdos.P731.Part12
import Conjectures.Erdos.P731.Part14
import Conjectures.Erdos.P731.Part42
import Conjectures.Erdos.P731.Part43
import Conjectures.Erdos.P731.Part45

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.Final ===
section
/-!
# Resolution of Erdős Problem 731 under dyadic regularity

This module discharges the last remaining obligation of the moving-base strip
argument.  The four paper packet families — terminal and nonterminal, at the
lower and upper moving strips — now have **unconditional** block-`L²` bounds:

* `lowerStrip_terminal_family_bound`, `upperStrip_terminal_family_bound`
  (`StripConcreteTerminalFamily`), and
* `lowerStrip_nonterminal_family_bound`, `upperStrip_nonterminal_family_bound`
  (`StripConcreteNonterminalSum`).

Feeding these into `concreteStripPacketBound_of_families` yields
`ConcreteStripPacketBound` with **no hypotheses**, and the endgame chain
(`mesoscopicTailBounds_of_packetBound` and friends) then delivers the paper's
main theorems unconditionally:

* `Erdos731.mesoscopicTailBounds_per_z` — the per-`z` corollary of the mesoscopic tail bounds `thm:main`;
* `Erdos731.no_dyadically_regular_equivalent_unconditional` — `thm:no-equivalent`;
* `Erdos731.global_density_tight_unconditional` — the global density corollary
  `cor:global`.

Every result here is free of proof placeholders and uses only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Erdos731

open Filter Topology
open scoped BigOperators Real

/-- **The concrete strip packet `L²` bound, unconditionally.**  Assembled from the
four unconditional paper-family block-`L²` bounds via
`concreteStripPacketBound_of_families`, unifying the two terminal constants and
the two nonterminal constants by taking maxima. -/
theorem concreteStripPacketBound_final : ConcreteStripPacketBound := by
  obtain ⟨CtL, hCtL, htL⟩ := lowerStrip_terminal_family_bound
  obtain ⟨CtU, hCtU, htU⟩ := upperStrip_terminal_family_bound
  obtain ⟨CnL, hCnL, hnL⟩ := lowerStrip_nonterminal_family_bound
  obtain ⟨CnU, hCnU, hnU⟩ := upperStrip_nonterminal_family_bound
  refine concreteStripPacketBound_of_families (max CtL CtU) (max CnL CnU)
    (le_trans hCtL (le_max_left _ _)) (le_trans hCnL (le_max_left _ _)) ?_ ?_ ?_ ?_
  · intro z hz
    filter_upwards [htL z hz] with X hX
    exact le_trans hX (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro z hz
    filter_upwards [hnL z hz] with X hX
    exact le_trans hX (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro z hz
    filter_upwards [htU z hz] with X hX
    exact le_trans hX (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · intro z hz
    filter_upwards [hnU z hz] with X hX
    exact le_trans hX (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- **Per-`z` corollary of the mesoscopic tail bounds (`thm:main`).**

For each fixed `z ≥ 1`, the stated bounds hold eventually in `X`.  This is the
form needed downstream; it does not assert the paper’s stronger uniformity for
`1 ≤ z ≤ Z(X)` with arbitrary `Z = o(L^{1/4})`. -/
theorem mesoscopicTailBounds_per_z : MesoscopicTailBounds :=
  mesoscopicTailBounds_of_packetBound concreteStripPacketBound_final

/-- **No dyadically regular asymptotic equivalent (`thm:no-equivalent`),
unconditionally.**  There is no dyadically regular `f` with `A n / f n → 1` in
natural density. -/
theorem no_dyadically_regular_equivalent_unconditional :
    ¬ ∃ f : ℕ → ℝ, dyadicRegular f ∧ tendstoOneInDensity (fun n => (A n : ℝ) / f n) :=
  no_dyadically_regular_equivalent mesoscopicTailBounds_per_z

/-- **Global density tightness (`cor:global`), unconditionally.** -/
theorem global_density_tight_unconditional :
    Odens (fun n => Real.log (A n)
        - Real.sqrt (cval * Real.log n) - (1 / 4) * Real.log (Real.log n)) :=
  global_density_tight mesoscopicTailBounds_per_z

end Erdos731
end
