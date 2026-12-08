import Mathlib
import Conjectures.Erdos.P731.Part01
import Conjectures.Erdos.P731.Part03
import Conjectures.Erdos.P731.Part16

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripSecondMoment ===
section
/-!
# Second moment from mean and variance (Paley–Zygmund input)

In the moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`), the
`avg S² ≤ C·M_d` conjunct of the analytic strip estimates is obtained from the
strip mean `𝔼_X S ≍ M_d` (`eq:strip-mean`) and the strip variance
`𝔼_X|S-M_d|² ≪ M_d` (`eq:strip-var`) via the mean/variance decomposition of the
second moment, using that `M_d ≤ 1` at the lower edge.

`second_moment_bound` records this reduction in reusable form.
-/

namespace Erdos731

open scoped BigOperators

/-
**Second-moment bound from mean and variance.**

If `𝔼_X (f - M)² ≤ c·M`, `𝔼_X f ≤ K·M`, and `0 ≤ M ≤ 1` (with `0 ≤ K`), then
`𝔼_X f² ≤ (c + 2K)·M`.  This turns the strip mean and strip variance estimates
into the second-moment bound `avg S² ≤ C·M_d`.
-/
theorem second_moment_bound (X : ℕ) (hX : 0 < X) (f : ℕ → ℝ)
    (M c K : ℝ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hK : 0 ≤ K)
    (hvar : avg X (fun n => (f n - M) ^ 2) ≤ c * M)
    (hmean : avg X f ≤ K * M) :
    avg X (fun n => (f n) ^ 2) ≤ (c + 2 * K) * M := by
  rw [ avg_sq_eq_var_add X hX f M ];
  nlinarith [ mul_nonneg hM0 hK, mul_le_mul_of_nonneg_left hmean hM0, sq_nonneg M ]

end Erdos731
end

-- === Erdos731.StripEnergyCompletion ===
section
/-!
# Completion lemmas for the strip packet-energy summation

This file formalizes the remaining functional-analytic bookkeeping in
`eq:nonterminal-total` and `eq:terminal-L2` of arXiv:2606.29062.  The arithmetic
incidence and coefficient estimates enter these statements only through
nonnegative packet weights.
-/

namespace Erdos731.EnergyCompletion

open scoped BigOperators
open Filter Topology

/-
The logarithmically growing packet factors, multiplied by the geometric
weight `2^{-r/2}`, have uniformly bounded finite truncated sums.  This is the
quantitative finite-sum form of `eq:nonterminal-total`.
-/
theorem nonterminal_partial_sums_bounded (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (T : ℕ → ℝ),
      (∀ r, 0 ≤ T r) →
      (∀ r, T r ≤ B * (1 + Real.log ((r : ℝ) + 2))) →
      ∑ r ∈ Finset.Icc 1 d,
          (Real.sqrt (1 / 2)) ^ r * (T r * T (r + 1) + T r) ≤ C := by
  use ( ∑' r : ℕ, Real.sqrt ( 1 / 2 ) ^ r * ( B * ( 1 + Real.log ( r + 2 ) ) * ( B * ( 1 + Real.log ( r + 1 + 2 ) ) ) + B * ( 1 + Real.log ( r + 2 ) ) ) );
  refine' ⟨ tsum_nonneg fun r => by exact mul_nonneg ( pow_nonneg ( Real.sqrt_nonneg _ ) _ ) ( by exact add_nonneg ( mul_nonneg ( mul_nonneg hB ( by exact add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) ) ) ) ( mul_nonneg hB ( by exact add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) ) ) ) ) ( mul_nonneg hB ( by exact add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) ) ) ) ), _ ⟩;
  intro d T hT₁ hT₂; refine' le_trans _ ( Summable.sum_le_tsum ( Finset.Icc 1 d ) ( fun _ _ => _ ) _ );
  · gcongr;
    · exact hT₁ _;
    · exact mul_nonneg hB ( add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) ) );
    · exact hT₂ _;
    · exact_mod_cast hT₂ _;
    · grind +revert;
  · exact mul_nonneg ( pow_nonneg ( Real.sqrt_nonneg _ ) _ ) ( add_nonneg ( mul_nonneg ( mul_nonneg hB ( by linarith [ Real.log_nonneg ( by linarith : ( ( Nat.cast:ℕ →ℝ ) ‹_› ) + 2 ≥ 1 ) ] ) ) ( mul_nonneg hB ( by linarith [ Real.log_nonneg ( by linarith : ( ( Nat.cast:ℕ →ℝ ) ‹_› ) + 1 + 2 ≥ 1 ) ] ) ) ) ( mul_nonneg hB ( by linarith [ Real.log_nonneg ( by linarith : ( ( Nat.cast:ℕ →ℝ ) ‹_› ) + 2 ≥ 1 ) ] ) ) );
  · have := EnergyAssembly.nonterminal_series_summable B ( Real.sqrt ( 1 / 2 ) ) ( by positivity ) ( by rw [ Real.sqrt_lt ] <;> norm_num ) ( fun r => B * ( 1 + Real.log ( r + 2 ) ) ) ( fun r => by exact mul_nonneg hB ( by exact add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) ) ) ) ( fun r => by exact le_rfl );
    convert this using 3 ; push_cast ; ring

/-
The preceding scalar summation bound closes the Minkowski assembly for all
nonterminal packet levels: packet norms with the paper's blockwise majorant sum
to `O(sqrt Md)`, uniformly in the truncation depth.
-/
theorem nonterminal_l2_assembly (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Md : ℝ) (d : ℕ) (T F : ℕ → ℝ),
      0 ≤ Md → (∀ r, 0 ≤ T r) →
      (∀ r, T r ≤ B * (1 + Real.log ((r : ℝ) + 2))) →
      (∀ r ∈ Finset.Icc 1 d, 0 ≤ F r ∧
        F r ≤ Real.sqrt Md * (Real.sqrt (1 / 2)) ^ r *
          (T r * T (r + 1) + T r)) →
      ∑ r ∈ Finset.Icc 1 d, F r ≤ Real.sqrt Md * C := by
  obtain ⟨ C, hC₁, hC₂ ⟩ := nonterminal_partial_sums_bounded B hB;
  refine' ⟨ C, hC₁, fun Md d T F hMd hT hT' hF => le_trans ( Finset.sum_le_sum fun r hr => hF r hr |>.2 ) _ ⟩;
  simpa only [ mul_assoc, Finset.mul_sum _ _ _ ] using mul_le_mul_of_nonneg_left ( hC₂ d T hT hT' ) ( Real.sqrt_nonneg _ )

/-
Abstract terminal-packet assembly.  If the multiplicity large sieve gives
one block a factor `M + H` and its coefficient energy is `Md*q*U M`, then
summing the block norms is bounded by the two terms displayed in
`eq:terminal-L2`.
-/
theorem terminal_packet_sum_le (D : Finset ℕ) (Md q H : ℝ) (U : ℕ → ℝ)
    (hMd : 0 ≤ Md) (hq : 0 ≤ q) (hH : 0 ≤ H) (hU : ∀ M ∈ D, 0 ≤ U M) :
    ∑ M ∈ D, Real.sqrt (((M : ℝ) + H) * (Md * q * U M)) ≤
      Real.sqrt Md *
        (Real.sqrt q * (∑ M ∈ D, Real.sqrt ((M : ℝ) * U M)) +
         Real.sqrt (q * H) * (∑ M ∈ D, Real.sqrt (U M))) := by
  rw [ Finset.mul_sum, Finset.mul_sum ];
  rw [ ← Finset.sum_add_distrib, Finset.mul_sum _ _ _ ];
  refine Finset.sum_le_sum fun M hM => ?_;
  rw [ Real.sqrt_le_iff ];
  refine' ⟨ by positivity, _ ⟩;
  ring_nf;
  repeat rw [ Real.sq_sqrt ( by positivity ) ];
  rw [ Real.sq_sqrt ( by nlinarith [ hU M hM ] ), Real.sq_sqrt ( by nlinarith [ hU M hM ] ), Real.sq_sqrt ( by nlinarith [ hU M hM ] ) ] ; ring_nf;
  exact le_add_of_nonneg_right ( by positivity )

/-
A dominated version of `eq:terminal-first-small`: any nonnegative packet
factor bounded by a fixed multiple of `1 + log(d+2)`, after multiplication by
`2^{-d/2}`, tends to zero.
-/
theorem terminal_first_small_of_bound (C : ℝ) (T : ℕ → ℝ)
    (hT0 : ∀ d, 0 ≤ T d)
    (hT : ∀ d, T d ≤ C * (1 + Real.log ((d : ℝ) + 2))) :
    Tendsto (fun d : ℕ => (Real.sqrt (1 / 2)) ^ d * T d) atTop (nhds 0) := by
  -- By the squeeze theorem, it suffices to show that $0 \leq \sqrt{1/2}^d * T d \leq C * \sqrt{1/2}^d * (1 + \log(d+2))$.
  suffices h_squeeze : ∀ d, 0 ≤ Real.sqrt (1 / 2) ^ d * T d ∧ Real.sqrt (1 / 2) ^ d * T d ≤ C * Real.sqrt (1 / 2) ^ d * (1 + Real.log (d + 2)) by
    refine' squeeze_zero ( fun d => h_squeeze d |>.1 ) ( fun d => h_squeeze d |>.2 ) _;
    convert Erdos731.TerminalSmall.terminal_first_small.const_mul C using 2 ; ring;
    norm_num;
  exact fun d => ⟨ mul_nonneg ( pow_nonneg ( Real.sqrt_nonneg _ ) _ ) ( hT0 _ ), by nlinarith [ hT d, show 0 ≤ Real.sqrt ( 1 / 2 ) ^ d by positivity ] ⟩

/-
The concrete geometric estimate used to replace `sqrt(q_d)` by
`2^{-(d-1)/2}` in the terminal contribution.
-/
theorem sqrt_q_mul_le (q T : ℝ) (d : ℕ)
    (hqbd : q ≤ (1 / 2 : ℝ) ^ d) (hT : 0 ≤ T) :
    Real.sqrt q * T ≤ (Real.sqrt (1 / 2)) ^ d * T := by
  gcongr;
  exact Real.sqrt_le_iff.mpr ⟨ by positivity, by rw [ pow_right_comm, Real.sq_sqrt ( by positivity ) ] ; linarith ⟩

/-
Exponential decay at the terminal saddle dominates the harmless polynomial
factor.  This is the abstract asymptotic core of `eq:terminal-small` after the
paper's exponent estimate has supplied a fixed positive coefficient `a`.
-/
theorem terminal_exponential_small (a C : ℝ) (ha : 0 < a) :
    Tendsto (fun d : ℕ => Real.exp (C - a * (d : ℝ)) / ((d : ℝ) + 1))
      atTop (nhds 0) := by
  have harg : Tendsto (fun d : ℕ => C - a * (d : ℝ)) atTop atBot := by
    refine tendsto_atTop_atBot.mpr fun b => ⟨⌈(C - b) / a⌉₊, fun n hn => ?_⟩
    have hle := (Nat.le_ceil ((C - b) / a)).trans (Nat.cast_le.mpr hn)
    linarith [(div_le_iff₀ ha).mp hle]
  have hden : Tendsto (fun d : ℕ => (d : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (Real.tendsto_exp_atBot.comp harg).div_atTop hden


/-
The square-root form appearing in the terminal `L²` estimate also vanishes.
-/
theorem terminal_exponential_sqrt_small (a C : ℝ) (ha : 0 < a) :
    Tendsto (fun d : ℕ => Real.sqrt
      (Real.exp (C - a * (d : ℝ)) / ((d : ℝ) + 1))) atTop (nhds 0) := by
  simpa using Filter.Tendsto.sqrt ( terminal_exponential_small a C ha )

end Erdos731.EnergyCompletion
end

-- === Erdos731.StripTruncationL2 ===
section
/-!
# Transfer of uniform Fourier-truncation error to block `L²`

The last step from the truncated products `W_p` back to the concrete strip
weights `w_p` uses only the uniform estimate
`|w_p(n)-W_p(n)| ≤ δ`: the block `L²` norm is at most `δ`, and Minkowski then
gives `‖∑_p(w_p-W_p)‖₂ ≤ |P|δ`.  This file proves that passage.
-/

namespace Erdos731

open scoped BigOperators

/-
A pointwise uniform bound controls the dyadic-block `L²` seminorm.
-/
theorem l2X_le_of_abs_le (X : ℕ) (hX : 1 ≤ X) (f : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hf : ∀ n ∈ Finset.Ico X (2 * X), |f n| ≤ δ) :
    l2X X f ≤ δ := by
  refine Real.sqrt_le_iff.mpr ?_;
  exact ⟨ hδ, div_le_iff₀' ( by positivity ) |>.2 <| by simpa [ two_mul ] using Finset.sum_le_sum fun i hi => pow_le_pow_left₀ ( abs_nonneg _ ) ( hf i hi ) 2 ⟩

/-
Uniform errors for a finite family add linearly in block `L²`.
-/
theorem l2X_sum_le_card_mul (X : ℕ) (hX : 1 ≤ X) {ι : Type*}
    (P : Finset ι) (F : ι → ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hF : ∀ i ∈ P, ∀ n ∈ Finset.Ico X (2 * X), |F i n| ≤ δ) :
    l2X X (fun n => ∑ i ∈ P, F i n) ≤ (P.card : ℝ) * δ := by
  refine' le_trans ( l2X_sum_le X P F ) _;
  exact le_trans ( Finset.sum_le_sum fun i hi => l2X_le_of_abs_le X hX _ _ hδ ( hF i hi ) ) ( by simp +decide )

/-
The exact truncation-transfer estimate used after `eq:W-variance`.
-/
theorem strip_truncation_l2 (X : ℕ) (hX : 1 ≤ X) {ι : Type*}
    (P : Finset ι) (w W : ι → ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i ∈ P, ∀ n ∈ Finset.Ico X (2 * X), |w i n - W i n| ≤ δ) :
    l2X X (fun n => (∑ i ∈ P, w i n) - ∑ i ∈ P, W i n)
      ≤ (P.card : ℝ) * δ := by
  convert l2X_sum_le_card_mul X hX P ( fun i n => w i n - W i n ) δ hδ _ using 1;
  · simp +decide only [Finset.sum_sub_distrib];
  · exact hclose

end Erdos731
end

-- === Erdos731.StripVarianceAssembly ===
section
/-!
# The strip variance, assembled over packets (`eq:strip-var`)

The moving-base strip variance theorem (arXiv:2606.29062, `sec:strip`) bounds the
block variance `𝔼_X|S_d - M_d|²` of the strip counter by decomposing
`S_d - M_d = ∑_p (W_p - A_d)` (plus a negligible truncation error), applying
Minkowski's inequality in the block `L²(ℙ_X)` seminorm over the packets, and
summing the packet `L²`-masses.

This file records the elementary reduction that turns an `L²`-seminorm bound into
a variance bound:

* `l2X_sq` — `‖f‖_{2,X}² = 𝔼_X f²` (the seminorm squared is the block mean of the
  square);
* `strip_variance_assembly` — for a finite family of centered summands, the block
  variance is at most the square of the sum of the packet `L²`-masses, i.e.
  `𝔼_X|∑_p (W_p - c_p)|² ≤ (∑_p ‖W_p - c_p‖_{2,X})²`.  This is exactly the
  Minkowski step feeding `eq:strip-var`.
-/

namespace Erdos731

open scoped BigOperators

/-
**The block `L²` seminorm squared is the block mean of the square.**
-/
lemma l2X_sq (X : ℕ) (f : ℕ → ℝ) :
    (l2X X f) ^ 2 = avg X (fun n => (f n) ^ 2) := by
  rw [ l2X, Real.sq_sqrt ];
  exact div_nonneg ( Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ( Nat.cast_nonneg _ )

/-
**The strip variance assembly** (`eq:strip-var`).

For a finite family of summands `W p` centered at constants `c p`, with
`S n = ∑_{p∈P} W p n` and `M = ∑_{p∈P} c p`, the block variance is at most the
square of the sum of the packet `L²`-masses `‖W p - c p‖_{2,X}`.  This is the
Minkowski-over-packets step of the strip variance theorem.
-/
theorem strip_variance_assembly (X : ℕ) (P : Finset ℕ) (W : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) :
    avg X (fun n => ((∑ p ∈ P, W p n) - (∑ p ∈ P, c p)) ^ 2)
      ≤ (∑ p ∈ P, l2X X (fun n => W p n - c p)) ^ 2 := by
  rw [ ← l2X_sq X ];
  gcongr;
  · exact Real.sqrt_nonneg _;
  · simpa only [ ← Finset.sum_sub_distrib ] using Erdos731.l2X_sum_le X P ( fun p n => W p n - c p )

end Erdos731
end
