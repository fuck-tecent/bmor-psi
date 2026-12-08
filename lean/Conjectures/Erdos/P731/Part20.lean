import Mathlib
import Conjectures.Erdos.P731.Part10
import Conjectures.Erdos.P731.Part16
import Conjectures.Erdos.P731.Part17
import Conjectures.Erdos.P731.Part18

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.FirstMomentSaddle ===
section
/-!
# The saddle-point summation core (`lem:prime-mean`)

Front (D) of the paper reduces, after the sharp per-prime carry-word bound
`PP_missing_prime_le_sharp`, to the *saddle-point summation* of the geometric
weight `2^{-⌊L/log p⌋}` over primes `p ≤ e^u`.  Following the paper
(`lem:prime-mean`), one partitions the primes by their *digit depth*
`j = ⌊L/log p⌋`; the tail of the resulting series is dominated by a geometric
series with ratio `≤ 3/5`, so the whole sum is controlled by its first term
`≍ 2^{-D} e^u / u` with `D = ⌊L/u⌋`.

This file isolates and proves — with no proof placeholders — the two analytic ingredients
of that saddle argument:

* `PP_missing_prime_le_rho`: the sharp per-prime bound rewritten in the paper's
  `ρ_p` shorthand, `PP_X(p ∤ B) ≤ 3 ρ_p^{d_p}` with `ρ_p = (p+1)/(2p)` and
  `d_p = ⌊L/log p⌋`;
* `saddle_ratio` and `saddle_tail_geom`: the geometric ratio bound `a_{j+1} ≤
  (3/5) a_j` for the digit-depth weight `a_j = 2^{-j}(j/L)e^{L/j}`, and the
  resulting geometric domination of the tail `∑_{j=D+1}^{J} a_j ≤ (5/2) a_{D+1}`.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Per-prime carry-word bound in `ρ_p` form** (`lem:carry-word`, `k = 1`,
combined with the digit-depth choice `m = d_p`).  For a prime `p`, a block
`[X, 2X)` with `X ≥ 1`, and `d_p = ⌊log(2X)/log p⌋` the digit depth, the block
probability that `p ∤ B n` is at most `3 ρ_p^{d_p}` with `ρ_p = (p+1)/(2p)`.
-/
theorem PP_missing_prime_le_rho (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime) :
    PP X {n | ¬ (p ∣ B n)}
      ≤ 3 * ((p + 1) / (2 * p) : ℝ) ^ (⌊Real.log (2 * X) / Real.log p⌋₊) := by
  have h_bound : p ^ ⌊Real.log (2 * X) / Real.log p⌋₊ ≤ 2 * X := by
    have := Nat.floor_le ( show 0 ≤ Real.log ( 2 * X ) / Real.log p by exact div_nonneg ( Real.log_nonneg ( by norm_cast; linarith ) ) ( Real.log_nonneg ( Nat.one_le_cast.mpr hp.pos ) ) );
    rw [ le_div_iff₀ ( Real.log_pos <| Nat.one_lt_cast.mpr hp.one_lt ) ] at this;
    rw [ ← @Nat.cast_le ℝ ] ; push_cast ; rw [ ← Real.log_le_log_iff ( by exact pow_pos ( Nat.cast_pos.mpr hp.pos ) _ ) ( by positivity ) ] ; simpa using this;
  refine le_trans ( PP_missing_prime_le_sharp X hX hp _ h_bound ) ?_;
  field_simp;
  rw [ div_pow, div_le_div_iff₀ ] <;> norm_cast <;> norm_num [ hp.pos ];
  rw [ ← mul_pow, ← mul_pow ];
  exact Nat.pow_le_pow_left ( by nlinarith [ Nat.div_mul_le_self ( p + 1 ) 2 ] ) _

/-
**Geometric ratio for the digit-depth weight.**  With
`a_j = 2^{-j} (j/L) e^{L/j}`, the ratio `a_{j+1}/a_j ≤ 3/5` for `j ≥ 5` and any
`L > 0`, because `e^{L/(j+1) - L/j} ≤ 1` and `(1 + 1/j) ≤ 6/5`.
-/
theorem saddle_ratio (L : ℝ) (hL : 0 < L) (j : ℕ) (hj : 5 ≤ j) :
    (2:ℝ)^(-((j:ℝ)+1)) * (((j:ℝ)+1)/L) * Real.exp (L/((j:ℝ)+1))
      ≤ (3/5) * ((2:ℝ)^(-(j:ℝ)) * ((j:ℝ)/L) * Real.exp (L/(j:ℝ))) := by
  norm_num [ Real.rpow_add, Real.rpow_neg ];
  field_simp;
  nlinarith [ show ( j : ℝ ) ≥ 5 by norm_cast, Real.exp_pos ( L / ( j + 1 ) ), Real.exp_le_exp.mpr ( show L / ( j + 1 ) ≤ L / j by gcongr ; linarith ), mul_le_mul_of_nonneg_left ( show ( j : ℝ ) ≥ 5 by norm_cast ) ( Real.exp_nonneg ( L / ( j + 1 ) ) ) ]

/-
**Geometric domination of the saddle tail.**  For `D ≥ 4` and any `L > 0`,
the digit-depth tail `∑_{j=D+1}^{J} a_j` is at most `(5/2) a_{D+1}`, where
`a_j = 2^{-j} (j/L) e^{L/j}`.  This is the paper's 'the series is bounded by a
constant multiple of its first term'.
-/
theorem saddle_tail_geom (L : ℝ) (hL : 0 < L) (D J : ℕ) (hD : 4 ≤ D) :
    ∑ j ∈ Finset.Icc (D+1) J, (2:ℝ)^(-(j:ℝ)) * ((j:ℝ)/L) * Real.exp (L/(j:ℝ))
      ≤ (5/2) * ((2:ℝ)^(-((D:ℝ)+1)) * (((D:ℝ)+1)/L) * Real.exp (L/((D:ℝ)+1))) := by
  -- By induction on $j$, we can show that $a_j \leq (3/5)^{j-(D+1)} a_{D+1}$ for all $j \geq D+1$.
  have h_induction : ∀ j ≥ D + 1, (2 : ℝ) ^ (-j : ℝ) * ((j : ℝ) / L) * Real.exp (L / j) ≤ (3 / 5 : ℝ) ^ (j - (D + 1)) * (2 : ℝ) ^ (-(D + 1) : ℝ) * ((D + 1 : ℝ) / L) * Real.exp (L / (D + 1)) := by
    intro j hj
    induction' hj with j hj ih;
    · grind;
    · have := saddle_ratio L hL j ( by linarith [ Nat.succ_le_succ hj ] );
      norm_num [ Nat.succ_sub ( show D + 1 ≤ j from hj ), pow_succ' ] at * ; nlinarith;
  refine' le_trans ( Finset.sum_le_sum fun j hj => h_induction j <| Finset.mem_Icc.mp hj |>.1 ) _;
  erw [ Finset.sum_Ico_eq_sum_range ];
  norm_num [ ← mul_assoc, ← Finset.sum_mul _ _ _ ];
  exact mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_right ( by rw [ geom_sum_eq ] <;> ring_nf <;> norm_num ) ( by positivity ) ) ( by positivity ) ) ( by positivity )

/-
**The saddle first term is `O(2^{-D} e^u / u)`.**  With `D = ⌊L/u⌋`, the
leading term `a_{D+1} = 2^{-(D+1)} ((D+1)/L) e^{L/(D+1)}` of the digit-depth
series is at most `2^{-D} e^u / u`.  Combined with `saddle_tail_geom` this gives
the paper's `S(u) ≪ 2^{-D} e^u / u` (`eq:prime-mean-upper`), since
`L/(D+1) ≤ u` and `(D+1)/L ≤ 2/u`.
-/
theorem saddle_first_term_bound (L u : ℝ) (hu1 : 1 ≤ u) (huL : u ≤ L) :
    (2:ℝ)^(-(((⌊L/u⌋₊ : ℕ) : ℝ))+(-1)) * (((((⌊L/u⌋₊ : ℕ) : ℝ))+1)/L)
        * Real.exp (L/((((⌊L/u⌋₊ : ℕ) : ℝ))+1))
      ≤ (2:ℝ)^(-(((⌊L/u⌋₊ : ℕ) : ℝ))) * Real.exp u / u := by
  -- Let's simplify the inequality.
  suffices h_simp : (((⌊L / u⌋₊ + 1) : ℝ) / L) ≤ (2 / u) ∧ Real.exp (L / (⌊L / u⌋₊ + 1)) ≤ Real.exp u by
    convert mul_le_mul ( mul_le_mul_of_nonneg_left h_simp.1 ( by positivity : ( 0 : ℝ ) ≤ 2 ^ ( - ( ⌊L / u⌋₊ : ℝ ) + -1 ) ) ) h_simp.2 ( by positivity ) ( by positivity ) using 1 ; ring_nf;
    rw [ show ( -1 - ⌊L * u⁻¹⌋₊ : ℝ ) = -⌊L * u⁻¹⌋₊ - 1 by ring, Real.rpow_sub ] <;> norm_num ; ring;
  constructor;
  · rw [ div_le_div_iff₀ ] <;> nlinarith [ Nat.floor_le ( show 0 ≤ L / u by exact div_nonneg ( by linarith ) ( by linarith ) ), Nat.lt_floor_add_one ( L / u ), mul_div_cancel₀ L ( by linarith : u ≠ 0 ) ];
  · exact Real.exp_le_exp.mpr ( by rw [ div_le_iff₀ ] <;> nlinarith [ Nat.lt_floor_add_one ( L / u ), mul_div_cancel₀ L ( by linarith : u ≠ 0 ) ] )

end Erdos731
end

-- === Erdos731.StripTerminalConclusion ===
section
/-!
# Completion of the terminal scalar estimate (`eq:terminal-small`)

The terminal ledger gives a pointwise exponentially decaying majorant.  This
file turns that majorant into the exact limit needed for the terminal packet
contribution, including a square-root version.
-/

namespace Erdos731.TerminalConclusion

open Filter Topology

/-
A nonnegative quantity dominated by the terminal exponential majorant tends
to zero.
-/
theorem dominated_terminal_tendsto (a C : ℝ) (ha : 0 < a) (F : ℕ → ℝ)
    (hF0 : ∀ n, 0 ≤ F n)
    (hF : ∀ n, F n ≤ Real.exp (C - a * (n : ℝ)) / ((n : ℝ) + 1)) :
    Tendsto F atTop (nhds 0) := by
  refine' squeeze_zero ( fun n => hF0 n ) ( fun n => hF n ) _;
  convert Erdos731.EnergyCompletion.terminal_exponential_small a C ha using 1

/-
The same conclusion after taking the nonnegative square root.
-/
theorem dominated_terminal_sqrt_tendsto (a C : ℝ) (ha : 0 < a) (F : ℕ → ℝ)
    (hF0 : ∀ n, 0 ≤ F n)
    (hF : ∀ n, F n ≤ Real.exp (C - a * (n : ℝ)) / ((n : ℝ) + 1)) :
    Tendsto (fun n => Real.sqrt (F n)) atTop (nhds 0) := by
  simpa using Filter.Tendsto.sqrt ( dominated_terminal_tendsto a C ha F hF0 hF )

/-
`eq:terminal-small` for a varying saddle parameter.  Here the depth is
`d=n+1`, avoiding the irrelevant zero-depth endpoint.
-/
theorem terminal_ledger_tendsto (α C : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (L E : ℕ → ℝ)
    (hE : ∀ n, |L n - Real.log 2 * ((n : ℝ) + 1) ^ 2| ≤ E n)
    (hEC : ∀ n, E n ≤ C * ((n : ℝ) + 1 + α)) :
    Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ (-((n : ℝ) + 1)) *
        ((Real.exp (L n / ((n : ℝ) + 1 + α))) ^ ((n : ℝ) + 2) /
          (Real.exp (L n) * ((n : ℝ) + 1)))) atTop (nhds 0) := by
  convert dominated_terminal_tendsto ( α * Real.log 2 ) ( C - α * Real.log 2 ) ( mul_pos hα0 ( Real.log_pos one_lt_two ) ) _ _ _ using 2;
  · exact fun n => by positivity;
  · intro n;
    convert Erdos731.TerminalLedger.terminal_product_div_le ( L n ) ( n + 1 ) α ( E n ) C _ _ _ _ _ using 1 <;> norm_num;
    exacts [ Or.inl <| by ring_nf, by ring_nf, hα0.le, hα1, hE n, hEC n ]

/-
Square-root terminal decay in the form entering the packet `L²` estimate.
-/
theorem terminal_ledger_sqrt_tendsto (α C : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (L E : ℕ → ℝ)
    (hE : ∀ n, |L n - Real.log 2 * ((n : ℝ) + 1) ^ 2| ≤ E n)
    (hEC : ∀ n, E n ≤ C * ((n : ℝ) + 1 + α)) :
    Tendsto (fun n : ℕ => Real.sqrt
      ((2 : ℝ) ^ (-((n : ℝ) + 1)) *
        ((Real.exp (L n / ((n : ℝ) + 1 + α))) ^ ((n : ℝ) + 2) /
          (Real.exp (L n) * ((n : ℝ) + 1))))) atTop (nhds 0) := by
  convert terminal_ledger_tendsto α C hα0 hα1 L E hE hEC |> Filter.Tendsto.sqrt using 2 ; norm_num [ Real.sqrt_eq_zero', abs_of_nonneg, Real.exp_nonneg ]

end Erdos731.TerminalConclusion
end

-- === Erdos731.StripAggregateL2 ===
section
/-!
# Aggregate Fourier-truncation transfer

The packet large sieve estimates the complete truncated exponential sum, while
the strip counter uses the concrete minorants and their exact period means.
This file records the cancellation-sensitive triangle inequality that transfers
between them without replacing the norm of the sum by a sum of primewise norms.
-/

namespace Erdos731

open scoped BigOperators

/-
The block `L²` norm of a constant on a nonempty dyadic block is its absolute
value.
-/
theorem l2X_const (X : ℕ) (hX : 1 ≤ X) (a : ℝ) :
    l2X X (fun _ => a) = |a| := by
  unfold l2X avg; norm_num [ hX, two_mul ] ;
  rw [ mul_div_cancel_left₀ _ ( by positivity ), Real.sqrt_sq_eq_abs ]

/-
Aggregate perturbation bound.  If every concrete factor `w i` is uniformly
within `δ` of its truncation `W i`, then the centered concrete sum is controlled
by the centered truncated sum, the total truncation error, and the discrepancy
between the two chosen centers.
-/
theorem aggregate_centered_truncation_l2
    (X : ℕ) (hX : 1 ≤ X) {ι : Type*} (P : Finset ι)
    (w W : ι → ℕ → ℝ) (mu a : ι → ℝ) (δ A : ℝ)
    (hδ : 0 ≤ δ)
    (hclose : ∀ i ∈ P, ∀ n ∈ Finset.Ico X (2 * X),
      |w i n - W i n| ≤ δ)
    (hpacket : l2X X (fun n =>
      (∑ i ∈ P, W i n) - ∑ i ∈ P, a i) ≤ A) :
    l2X X (fun n => (∑ i ∈ P, w i n) - ∑ i ∈ P, mu i) ≤
      A + (P.card : ℝ) * δ + |(∑ i ∈ P, a i) - ∑ i ∈ P, mu i| := by
  convert le_trans _ ( add_le_add_three hpacket _ _ ) using 1;
  convert l2X_add_le X ( fun n => ∑ i ∈ P, w i n - ∑ i ∈ P, a i ) ( fun n => ( ∑ i ∈ P, a i - ∑ i ∈ P, mu i ) ) using 2 ; ring_nf!;
  exact funext fun n => by ring!;
  rw [ add_sub_cancel ];
  · convert le_trans ( sub_le_sub_right ( l2X_add_le X ( fun n => ∑ i ∈ P, W i n - ∑ i ∈ P, a i ) ( fun n => ∑ i ∈ P, w i n - ∑ i ∈ P, W i n ) ) _ ) _ using 1;
    rotate_left;
    exact l2X X fun n => ∑ i ∈ P, W i n - ∑ i ∈ P, a i;
    · convert strip_truncation_l2 X hX P w W δ hδ hclose using 1 ; ring!;
    · simp +decide [add_comm];
  · convert l2X_const X hX ( ∑ i ∈ P, a i - ∑ i ∈ P, mu i ) |> le_of_eq using 1

/-
A convenient zero-center-discrepancy specialization of
`aggregate_centered_truncation_l2`.
-/
theorem aggregate_centered_truncation_l2_of_sum_eq
    (X : ℕ) (hX : 1 ≤ X) {ι : Type*} (P : Finset ι)
    (w W : ι → ℕ → ℝ) (mu a : ι → ℝ) (δ A : ℝ)
    (hδ : 0 ≤ δ)
    (hclose : ∀ i ∈ P, ∀ n ∈ Finset.Ico X (2 * X),
      |w i n - W i n| ≤ δ)
    (hcenter : ∑ i ∈ P, a i = ∑ i ∈ P, mu i)
    (hpacket : l2X X (fun n =>
      (∑ i ∈ P, W i n) - ∑ i ∈ P, a i) ≤ A) :
    l2X X (fun n => (∑ i ∈ P, w i n) - ∑ i ∈ P, mu i) ≤
      A + (P.card : ℝ) * δ := by
  convert aggregate_centered_truncation_l2 X hX P w W mu a δ A hδ hclose hpacket using 1 ; simp +decide [ hcenter ]

end Erdos731
end

-- === Erdos731.StripLowerEdge ===
section
/-!
# The lower-edge strip moments, assembled (`eq:strip-mean` + `eq:strip-var`)

This file chains the mean assembly, the variance (Minkowski) assembly, and the
mean/variance second-moment reduction into the exact pair of moment bounds that
the lower-edge conjunct of `Erdos731.StripVarianceAnalytic` requires for the
strip counter `S(n) = ∑_{p∈P} w_p(n)`:

* `(1/2)·M ≤ 𝔼_X S`     (the Paley–Zygmund mean lower bound), and
* `𝔼_X S² ≤ (c+3)·M`    (the second-moment upper bound),

where `M = ∑_p \overline{w_p}` is the sum of complete-period means.  The only
remaining analytic inputs, isolated here as hypotheses, are:

* `hqX` : the period-to-block ratio `q_p/X ≤ ρ ≤ 1/8` (incomplete-period control,
  `eq:strip-mean-explicit`);
* `hL2` : the summed packet `L²`-mass `∑_p ‖w_p - \overline{w_p}‖_{2,X} ≤ B`
  (the large-sieve / packet-energy bound, `eq:nonterminal-total`);
* `hBc` : `B² ≤ c·M` (the variance is `≪ M_d`, `eq:strip-var`);
* `hM1` : `M ≤ 1` (the lower-edge scale `M_d ≍ e^{-2z} ≤ 1`).
-/

namespace Erdos731

open scoped BigOperators

/-
**Lower-edge strip moments.**  Combining the strip mean and the strip
variance, the strip counter `S = ∑_{p∈P} w_p` satisfies both the mean lower
bound and the second-moment upper bound needed by the lower-edge conjunct of
`StripVarianceAnalytic`.
-/
theorem strip_lower_edge_moments (X : ℕ) (hX : 0 < X) (P : Finset ℕ)
    (q : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ρ B c : ℝ) (hρ : ρ ≤ 1 / 8)
    (hq : ∀ p ∈ P, 0 < q p)
    (hw : ∀ p ∈ P, ∀ n, 0 ≤ w p n)
    (hper : ∀ p ∈ P, ∀ n, w p (n + q p) = w p n)
    (hqX : ∀ p ∈ P, (q p : ℝ) / X ≤ ρ)
    (hM1 : (∑ p ∈ P, periodMean (q p) (w p)) ≤ 1)
    (hL2 : (∑ p ∈ P, l2X X (fun n => w p n - periodMean (q p) (w p))) ≤ B)
    (hBc : B ^ 2 ≤ c * (∑ p ∈ P, periodMean (q p) (w p))) :
    (1 / 2) * (∑ p ∈ P, periodMean (q p) (w p)) ≤ avg X (fun n => ∑ p ∈ P, w p n)
      ∧ avg X (fun n => (∑ p ∈ P, w p n) ^ 2)
          ≤ (c + 3) * (∑ p ∈ P, periodMean (q p) (w p)) := by
  constructor;
  · convert strip_mean_two_sided X hX P q w ρ hρ hq hw hper hqX |> And.left using 1;
  · convert second_moment_bound X hX ( fun n => ∑ p ∈ P, w p n ) ( ∑ p ∈ P, periodMean ( q p ) ( w p ) ) c ( 3 / 2 ) _ _ _ _ _ using 1 <;> norm_num;
    · exact Finset.sum_nonneg fun p hp => periodMean_nonneg fun n => hw p hp n;
    · linarith;
    · refine le_trans ?_ hBc;
      refine le_trans ?_ ( pow_le_pow_left₀ ?_ hL2 2 );
      · convert strip_variance_assembly X P w ( fun p => periodMean ( q p ) ( w p ) ) using 1;
      · exact Finset.sum_nonneg fun _ _ => l2X_nonneg _ _;
    · linarith [ strip_mean_two_sided X hX P q w ρ hρ hq hw hper hqX ]

/-
**Upper-edge strip variance** (Chebyshev conjunct of
`StripVarianceAnalytic`).  The block variance of the strip counter around its
complete-period-mean sum `M = ∑_p \overline{w_p}` is `≤ C·M`, from the packet
`L²`-mass bound.  This is `eq:strip-var` in the form the upper-edge Chebyshev
argument consumes.
-/
theorem strip_upper_edge_variance (X : ℕ) (P : Finset ℕ) (q : ℕ → ℕ)
    (w : ℕ → ℕ → ℝ) (B C : ℝ)
    (hL2 : (∑ p ∈ P, l2X X (fun n => w p n - periodMean (q p) (w p))) ≤ B)
    (hBC : B ^ 2 ≤ C * (∑ p ∈ P, periodMean (q p) (w p))) :
    avg X (fun n => ((∑ p ∈ P, w p n) - (∑ p ∈ P, periodMean (q p) (w p))) ^ 2)
      ≤ C * (∑ p ∈ P, periodMean (q p) (w p)) := by
  refine' le_trans _ hBC;
  convert strip_variance_assembly X P w ( fun p => periodMean ( q p ) ( w p ) ) |> le_trans <| pow_le_pow_left₀ ( Finset.sum_nonneg fun _ _ => l2X_nonneg _ _ ) hL2 2 using 1

end Erdos731
end
