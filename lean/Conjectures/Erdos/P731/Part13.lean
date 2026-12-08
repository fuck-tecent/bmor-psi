import Mathlib
import Conjectures.Erdos.P731.Part06
import Conjectures.Erdos.P731.Part07
import Conjectures.Erdos.P731.Part10
import Conjectures.Erdos.P731.Part12

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripTerminalQBound ===
section
/-!
# Incorporating the terminal leading energy `q_d`

The paper has `q_d ≤ 2^{-(d-1)}` rather than exactly `2^{-d}`.  The harmless
factor two is handled here, completing the scalar estimate appearing under the
square root in `eq:terminal-L2`.
-/

namespace Erdos731.TerminalQBound

/-
Shift the real power `2^{-(d-1)}` to `2·2^{-d}`.
-/
theorem two_pow_shift (d : ℝ) :
    (2 : ℝ) ^ (-(d - 1)) = 2 * (2 : ℝ) ^ (-d) := by
  norm_num [ Real.rpow_add, Real.rpow_neg ];
  rw [ Real.rpow_sub ] <;> norm_num;
  grind

/-
Insert the leading-energy bound into the terminal endpoint expression.
-/
theorem q_endpoint_div_le (q L d α : ℝ)
    (hq : q ≤ (2 : ℝ) ^ (-(d - 1))) (hd : 0 < d) :
    q * ((Real.exp (L / (d + α))) ^ (d + 1) / (Real.exp L * d))
      ≤ 2 * ((2 : ℝ) ^ (-d) *
        ((Real.exp (L / (d + α))) ^ (d + 1) / (Real.exp L * d))) := by
  convert mul_le_mul_of_nonneg_right hq ( show 0 ≤ Real.exp ( L / ( d + α ) ) ^ ( d + 1 ) / ( Real.exp L * d ) by positivity ) using 1 ; rw [ two_pow_shift ] ; ring

/-
Full robust terminal scalar bound including `q_d`.
-/
theorem q_terminal_le (q L d α E C : ℝ)
    (hq : q ≤ (2 : ℝ) ^ (-(d - 1)))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 1 ≤ d)
    (hE : |L - Real.log 2 * d ^ 2| ≤ E)
    (hEC : E ≤ C * (d + α)) :
    q * ((Real.exp (L / (d + α))) ^ (d + 1) / (Real.exp L * d))
      ≤ 2 * (Real.exp (C - α * Real.log 2 * d) / d) := by
  exact le_trans ( q_endpoint_div_le q L d α hq ( by linarith ) ) ( mul_le_mul_of_nonneg_left ( TerminalLedger.terminal_product_div_le _ _ _ _ _ hα0 hα1 hd hE hEC ) zero_le_two )

/-
Square-root form used directly in the terminal packet norm.
-/
theorem sqrt_q_terminal_le (q L d α E C : ℝ)
    (hq : q ≤ (2 : ℝ) ^ (-(d - 1)))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 1 ≤ d)
    (hE : |L - Real.log 2 * d ^ 2| ≤ E)
    (hEC : E ≤ C * (d + α)) :
    Real.sqrt (q * ((Real.exp (L / (d + α))) ^ (d + 1) /
      (Real.exp L * d)))
      ≤ Real.sqrt (2 * (Real.exp (C - α * Real.log 2 * d) / d)) := by
  refine Real.sqrt_le_sqrt <| q_terminal_le q L d α E C hq hα0 hα1 hd hE hEC

end Erdos731.TerminalQBound
end

section
namespace RequestProject.PNT
open Filter Topology

theorem tendsto_psi_div_id :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) :=
  Chebyshev.tendsto_psi_div_atTop

end RequestProject.PNT
end

-- === Erdos731.FirstMomentReduction ===
section
/-!
# Union-bound reduction of the lower-tail event to prime powers

The first-moment layer of the paper (`lem:prime-mean`, `prop:higher-powers`)
estimates the probability of the lower-tail event `{A ≤ t}` by summing the
per-prime-power missing probabilities `ℙ_X(q ∤ B)` over prime powers `q ≤ t`.
The combinatorial gateway for that estimate is the exact description of the
lower-tail event as the union, over prime powers `q ≤ t`, of the 'missing'
events `{n : q ∤ B n}`.

This uses two facts already in the project:

* `A_isPrimePow` — the least nondivisor `A n` is a prime power, and
* the minimality of `A n` among positive nondivisors (`A_min`, `A_mem`),

and packages them into the characterization `eventAle_iff_primePow` and the
`Finset`-union form `eventAle_eq_biUnion`, which is exactly the union whose
`PP`-measure the first moment bounds term by term.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Prime-power description of the lower-tail event.**
`A n ≤ t` holds iff some prime power `p^k ≤ t` fails to divide `B n`.

The forward direction uses that `A n` is itself a prime power not dividing
`B n`; the backward direction uses the minimality of `A n` among positive
nondivisors.
-/
theorem eventAle_iff_primePow (t : ℝ) (n : ℕ) :
    n ∈ eventAle t ↔
      ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ ((p ^ k : ℕ) : ℝ) ≤ t ∧ ¬ (p ^ k ∣ B n) := by
  constructor;
  · intro hn;
    obtain ⟨ p, k, hp, hk, h ⟩ := A_isPrimePow n;
    exact ⟨ p, k, hp, hk, mod_cast h ▸ hn, mod_cast h ▸ A_not_dvd n ⟩;
  · rintro ⟨ p, k, hp, hk, ht, h ⟩;
    exact le_trans ( Nat.cast_le.mpr ( A_min n ⟨ Nat.one_le_pow _ _ hp.pos, h ⟩ ) ) ht

/-
**Finite prime-power union form of the lower-tail event.**
For a natural threshold `M`, the lower-tail event `{A ≤ M}` restricted to any
block is the union, over the prime powers `q ∈ [1, M]` that fail to divide
`B n`, of the corresponding 'missing' events.  Concretely, `A n ≤ M` iff there
is a prime power `q ≤ M` with `q ∤ B n`.
-/
theorem eventAle_nat_iff_primePow (M : ℕ) (n : ℕ) :
    (A n ≤ M) ↔
      ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k ≤ M ∧ ¬ (p ^ k ∣ B n) := by
  refine' ⟨ _, fun ⟨ p, k, hp, hk, hkM, h ⟩ => _ ⟩;
  · obtain ⟨ p, k, hp, hk, hk' ⟩ := A_isPrimePow n;
    exact fun h => ⟨ p, k, hp, hk, hk'.symm ▸ h, hk'.symm ▸ A_not_dvd n ⟩;
  · exact le_trans ( A_min n ⟨ Nat.one_le_pow _ _ hp.pos, h ⟩ ) hkM

end Erdos731
end
