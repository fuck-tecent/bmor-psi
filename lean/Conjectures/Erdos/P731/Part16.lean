import Mathlib
import Conjectures.Erdos.P731.Part03
import Conjectures.Erdos.P731.Part08
import Conjectures.Erdos.P731.Part15

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripAvgAlgebra ===
section
/-!
# Algebraic identities for the dyadic block average

Small reusable identities for the block average `avg X f = (1/X)∑_{X≤n<2X} f n`,
used to pass between the second moment `𝔼_X S²`, the mean `𝔼_X S`, and the
variance-around-`M` `𝔼_X|S-M|²` in the strip variance theorem
(arXiv:2606.29062, `sec:strip`).

* `avg_add`, `avg_sub` — linearity of the block average;
* `avg_const` — the average of a constant is the constant (for `X > 0`);
* `avg_sq_eq_var_add` — the mean/variance decomposition
  `𝔼_X S² = 𝔼_X|S-M|² + M(2𝔼_X S - M)`, which converts the strip variance bound
  and the strip mean into a second-moment bound (Paley–Zygmund input).
-/

namespace Erdos731

open scoped BigOperators

/-- **Additivity of the block average.** -/
lemma avg_add (X : ℕ) (f g : ℕ → ℝ) :
    avg X (fun n => f n + g n) = avg X f + avg X g := by
  unfold avg; rw [← add_div]; congr 1; exact Finset.sum_add_distrib

/-
**Subtractivity of the block average.**
-/
lemma avg_sub (X : ℕ) (f g : ℕ → ℝ) :
    avg X (fun n => f n - g n) = avg X f - avg X g := by
  unfold avg; norm_num [ Finset.sum_sub_distrib, sub_div ] ;

/-
**The block average of a constant is the constant** (for `X > 0`).
-/
lemma avg_const (X : ℕ) (hX : 0 < X) (c : ℝ) :
    avg X (fun _ => c) = c := by
  unfold avg;
  norm_num [ two_mul, hX.ne' ]

/-
**Mean/variance decomposition of the second moment.**
`𝔼_X f² = 𝔼_X (f - M)² + M(2 𝔼_X f - M)`.
-/
lemma avg_sq_eq_var_add (X : ℕ) (hX : 0 < X) (f : ℕ → ℝ) (M : ℝ) :
    avg X (fun n => (f n) ^ 2)
      = avg X (fun n => (f n - M) ^ 2) + M * (2 * avg X f - M) := by
  unfold avg;
  norm_num [ sub_sq, Finset.sum_add_distrib, Finset.mul_sum _ _ _, Finset.sum_mul _ _ _, div_eq_mul_inv ] ; ring_nf;
  norm_num [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul, hX.ne', Nat.cast_sub ( show X ≤ X * 2 by linarith ) ] ; ring_nf;
  norm_num [ hX.ne' ]

/-- **The block average only sees values on `[X, 2X)`.**  If `F` and `G` agree on
`Finset.Ico X (2*X)`, their block averages coincide. -/
lemma avg_congr_block (X : ℕ) (F G : ℕ → ℝ)
    (h : ∀ n ∈ Finset.Ico X (2 * X), F n = G n) : avg X F = avg X G := by
  unfold avg; rw [Finset.sum_congr rfl h]

end Erdos731
end

-- === Erdos731.StripL2Norm ===
section
/-!
# The dyadic-block `L²` seminorm and Minkowski's inequality (`sec:strip`)

The packet-energy assembly of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`) repeatedly uses the dyadic-block `L²(ℙ_X)`
seminorm `‖f‖_{2,X} = √(𝔼_X f²)` and its triangle inequality ('Minkowski's
inequality gives').  This file introduces that seminorm on top of the block
average `avg` and proves:

* `l2X_nonneg` — `0 ≤ ‖f‖_{2,X}`.
* `l2X_add_le` — the binary triangle inequality `‖f+g‖_{2,X} ≤ ‖f‖_{2,X}+‖g‖_{2,X}`.
* `l2X_sum_le` — the finite-sum form `‖∑_{i∈s} F i‖_{2,X} ≤ ∑_{i∈s} ‖F i‖_{2,X}`,
  the exact 'Minkowski over the packets' step of `eq:nonterminal-total`.
-/

namespace Erdos731

open scoped BigOperators

/-- The dyadic-block `L²` seminorm `‖f‖_{2,X} = √(𝔼_X f²)`. -/
noncomputable def l2X (X : ℕ) (f : ℕ → ℝ) : ℝ := Real.sqrt (avg X (fun n => (f n) ^ 2))

/-- `‖f‖_{2,X} ≥ 0`. -/
lemma l2X_nonneg (X : ℕ) (f : ℕ → ℝ) : 0 ≤ l2X X f := Real.sqrt_nonneg _

/-
**Binary Minkowski inequality for the block seminorm.**
`‖f+g‖_{2,X} ≤ ‖f‖_{2,X} + ‖g‖_{2,X}`.
-/
theorem l2X_add_le (X : ℕ) (f g : ℕ → ℝ) :
    l2X X (fun n => f n + g n) ≤ l2X X f + l2X X g := by
  by_cases hX : X = 0;
  · unfold l2X avg; norm_num [ hX ] ;
  · convert div_le_div_of_nonneg_right ( Erdos731.ThresholdOpt.sqrt_sum_add_sq_le ( Finset.Ico X ( 2 * X ) ) ( fun n => f n ) ( fun n => g n ) ) ( Real.sqrt_nonneg X ) using 1;
    · unfold l2X avg; aesop;
    · unfold l2X avg; ring_nf;
      norm_num [ mul_comm, hX ]

/-
**Minkowski inequality for a finite sum of functions** (the packet-energy
`eq:nonterminal-total` step).  `‖∑_{i∈s} F i‖_{2,X} ≤ ∑_{i∈s} ‖F i‖_{2,X}`.
-/
theorem l2X_sum_le (X : ℕ) {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) :
    l2X X (fun n => ∑ i ∈ s, F i n) ≤ ∑ i ∈ s, l2X X (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2X, avg]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l2X_add_le X (F a) (fun n => ∑ i ∈ s, F i n)).trans (add_le_add le_rfl ih)

end Erdos731
end

-- === Erdos731.StripMeanAssembly ===
section
/-!
# The strip mean, assembled over primes (`eq:strip-mean`)

The moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`) computes
the block mean of the strip counter `S_d(n) = ∑_{p ∈ 𝒫_d} w_p(n)` by summing the
per-prime estimate `eq:strip-mean-explicit`,
`𝔼_X w_p = \overline{w_p} (1 + O(q/X))`, over the strip primes.  This file proves
that assembly step in reusable abstract form:

* `avg_finset_sum` — linearity of the block average over a finite family;
* `strip_mean_assembly` — for a finite family of nonnegative periodic minorants,
  the block mean is within a `4ρ` relative factor of the sum of the complete
  per-period means, where `ρ` bounds `q_p / X` uniformly.

This is exactly `eq:strip-mean` (`𝔼_X S_d = (1+o(1)) M_d` with
`M_d = ∑_p \overline{w_p}`), reduced to the two proven inputs
`incomplete_period_avg` and the linearity of the average.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Linearity of the dyadic block average over a finite family.**
-/
lemma avg_finset_sum (X : ℕ) (P : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    avg X (fun n => ∑ p ∈ P, w p n) = ∑ p ∈ P, avg X (w p) := by
  unfold avg;
  rw [ ← Finset.sum_div, Finset.sum_comm ]

/-- **The per-prime complete-period mean.** -/
noncomputable def periodMean (q : ℕ) (w : ℕ → ℝ) : ℝ :=
  (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, w r

/-
**Nonnegativity of the complete-period mean.**
-/
lemma periodMean_nonneg {q : ℕ} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    0 ≤ periodMean q w := by
  exact mul_nonneg ( by positivity ) ( Finset.sum_nonneg fun _ _ => hw _ )

/-
**The complete-period mean of a `[0,1]`-valued function is `≤ 1`.**
-/
lemma periodMean_le_one {q : ℕ} (hq : 0 < q) {w : ℕ → ℝ} (hw : ∀ n, w n ≤ 1) :
    periodMean q w ≤ 1 := by
  exact le_trans ( mul_le_mul_of_nonneg_left ( Finset.sum_le_sum fun _ _ => hw _ ) ( by positivity ) ) ( by norm_num [ hq.ne' ] )

/-
**The strip mean, assembled over the strip primes** (`eq:strip-mean`).

For a finite family of nonnegative, `q_p`-periodic minorants `w_p`, the dyadic
block mean of their sum is within a `4ρ` relative error of the sum of the
complete per-period means, where `ρ` uniformly bounds `q_p / X`.  This is the
sum over `p ∈ 𝒫_d` of the per-prime estimate `eq:strip-mean-explicit`.
-/
theorem strip_mean_assembly (X : ℕ) (hX : 0 < X) (P : Finset ℕ)
    (q : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ρ : ℝ)
    (hq : ∀ p ∈ P, 0 < q p)
    (hw : ∀ p ∈ P, ∀ n, 0 ≤ w p n)
    (hper : ∀ p ∈ P, ∀ n, w p (n + q p) = w p n)
    (hqX : ∀ p ∈ P, (q p : ℝ) / X ≤ ρ) :
    |avg X (fun n => ∑ p ∈ P, w p n) - ∑ p ∈ P, periodMean (q p) (w p)|
      ≤ 4 * ρ * ∑ p ∈ P, periodMean (q p) (w p) := by
  rw [ avg_finset_sum, ← Finset.sum_sub_distrib ];
  refine' le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( le_trans ( Finset.sum_le_sum fun p hp => _ ) _ );
  use fun p => 4 * ( q p / X ) * periodMean ( q p ) ( w p );
  · simpa only [avg, periodMean, two_mul, one_div, div_eq_inv_mul, mul_one] using
      incomplete_period_avg (q p) X (hq p hp) hX X (w p) (hw p hp) (hper p hp)
  · rw [ Finset.mul_sum _ _ _ ];
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( hqX p hp ) zero_le_four ) ( periodMean_nonneg ( hw p hp ) )

/-
**Two-sided strip mean bound.**  If moreover `ρ ≤ 1/8` (so the relative
error `4ρ ≤ 1/2`), the block mean of the strip counter is pinned to a constant
factor of `M' = ∑_p \overline{w_p}`:
`(1/2)·M' ≤ 𝔼_X S ≤ (3/2)·M'`.  This provides both the Paley–Zygmund mean lower
bound `(1/2)M_d ≤ avg S` and the mean upper bound (with `K = 3/2`) that feed the
second-moment estimate.
-/
theorem strip_mean_two_sided (X : ℕ) (hX : 0 < X) (P : Finset ℕ)
    (q : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ρ : ℝ) (hρ : ρ ≤ 1 / 8)
    (hq : ∀ p ∈ P, 0 < q p)
    (hw : ∀ p ∈ P, ∀ n, 0 ≤ w p n)
    (hper : ∀ p ∈ P, ∀ n, w p (n + q p) = w p n)
    (hqX : ∀ p ∈ P, (q p : ℝ) / X ≤ ρ) :
    (1 / 2) * (∑ p ∈ P, periodMean (q p) (w p)) ≤ avg X (fun n => ∑ p ∈ P, w p n)
      ∧ avg X (fun n => ∑ p ∈ P, w p n) ≤ (3 / 2) * (∑ p ∈ P, periodMean (q p) (w p)) := by
  have := @strip_mean_assembly X hX P q w ρ hq hw hper hqX;
  constructor <;> nlinarith [ abs_le.mp this, show 0 ≤ ∑ p ∈ P, periodMean ( q p ) ( w p ) from Finset.sum_nonneg fun p hp => periodMean_nonneg ( hw p hp ) ]

/-- **The strip mean scale is at most the number of primes.**
`M = ∑_{p∈P} \overline{w_p} ≤ |P|` for `[0,1]`-valued periodic minorants. -/
lemma sum_periodMean_le_card (P : Finset ℕ) (q : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hq : ∀ p ∈ P, 0 < q p) (hw : ∀ p ∈ P, ∀ n, w p n ≤ 1) :
    (∑ p ∈ P, periodMean (q p) (w p)) ≤ (P.card : ℝ) := by
  calc (∑ p ∈ P, periodMean (q p) (w p)) ≤ ∑ _p ∈ P, (1 : ℝ) :=
        Finset.sum_le_sum (fun p hp => periodMean_le_one (hq p hp) (hw p hp))
    _ = (P.card : ℝ) := by simp

end Erdos731
end

-- === Erdos731.StripBlockLargeSieve ===
section
/-!
# The dyadic-block multiplicity large sieve (`eq:multiplicity-ls`)

This file specializes the arc-multiplicity large sieve `largeSieve_mult_arc` to the
dyadic block `[X, 2X)` at arc length `δ = X⁻¹`, giving the block-average form used
throughout the packet-energy assembly of the strip variance theorem
(arXiv:2606.29062, `sec:strip`, `eq:multiplicity-ls`):

  `(1/X) ∑_{X ≤ n < 2X} |∑_i c_i e(n θ_i)|² ≤ 𝓡 (1 + 2π) ∑_i |c_i|²`,

whenever the frequencies lie in a common window of width `< 1/2` and every
`X⁻¹`-arc contains at most `𝓡` of them.  (Taking `δ = X⁻¹` turns the `δ⁻¹ + 2πN`
constant of `largeSieve_mult_arc`, with `N = X`, into `X(1 + 2π)`, and the `1/X`
normalisation cancels the block length.)
-/

namespace Erdos731.LargeSieve

open scoped BigOperators
open Real Complex

/-
**`eq:multiplicity-ls` (dyadic-block form).**  If all frequencies lie in a
common window `[c, c+w)` of width `w < 1/2` and every `X⁻¹`-arc contains at most
`R` of them, then the block average of the exponential-sum energy is
`≤ R (1 + 2π) ∑_i |c_i|²`.
-/
theorem largeSieve_block_mult (X : ℕ) (hX : 1 ≤ X) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (cc : ι → ℂ) (R : ℕ) (hR : 1 ≤ R)
    (c w : ℝ) (hw : w < 1 / 2) (hmem : ∀ i, c ≤ θ i ∧ θ i < c + w)
    (harc : ∀ a : ℝ,
      (Finset.univ.filter (fun i => a ≤ θ i ∧ θ i < a + (1 / (X : ℝ)))).card ≤ R) :
    (1 / (X : ℝ)) * ∑ n ∈ Finset.Ico X (2 * X), ‖∑ i, cc i * e (n * θ i)‖ ^ 2
      ≤ (R : ℝ) * (1 + 2 * Real.pi) * ∑ i, ‖cc i‖ ^ 2 := by
  -- Apply the arc-multiplicity large sieve theorem.
  have h_arc : (∑ n ∈ Finset.Ico X (X + X), ‖∑ i, cc i * e (n * θ i)‖ ^ 2) ≤ (R : ℝ) * ((1 / (X : ℝ))⁻¹ + 2 * Real.pi * X) * ∑ i, ‖cc i‖ ^ 2 := by
    convert largeSieve_mult_arc X X θ cc ( 1 / ( X : ℝ ) ) ( by positivity ) ( by rw [ div_le_iff₀ ] <;> norm_cast ; linarith ) R hR c w hw hmem _;
    exact harc;
  convert mul_le_mul_of_nonneg_left h_arc ( by positivity : ( 0 : ℝ ) ≤ ( X : ℝ ) ⁻¹ ) using 1 ; ring_nf;
  field_simp

end Erdos731.LargeSieve
end
