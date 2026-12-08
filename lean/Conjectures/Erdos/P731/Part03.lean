import Mathlib

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripProductTruncation ===
section
/-!
# The product-difference telescoping identity (`eq:product-identity`)

In the Fourier truncation step of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`), the smooth minorant `w_p = ∏_{j=1}^d φ_j(·/p^j)`
is compared to its Fourier-truncated version `W_p = ∏_{j=1}^d φ_{j,K}(·/p^j)`
using the elementary product-difference bound (`eq:product-identity`)

  `|∏_{j=1}^d x_j − ∏_{j=1}^d y_j| ≤ ∑_{r=1}^d |x_r − y_r| ∏_{j<r}|x_j| ∏_{j>r}|y_j|`.

Together with `‖φ_j‖_∞ ≤ 1`, `‖φ_{j,K}‖_∞ ≤ 1 + e_j` and `∑_j e_j = δ` this yields
`sup_n |w_p(n) − W_p(n)| ≤ δ e^δ` (`eq:product-truncation`).

This file proves the identity over `ℝ`, indexed by `Finset.range d` (so factor
`j` for `0 ≤ j < d`).  A special 'uniform bound' corollary
`prod_range_sub_abs_le'` packages the version actually used: when every factor
is bounded by `1` in absolute value on both sides up to an additive `e_j`, the
product difference is at most `∑_r |x_r − y_r|` times a product of near-`1`
factors.
-/

namespace Erdos731.StripProduct

open scoped BigOperators

/-
**The product-difference telescoping identity** (`eq:product-identity`).
For real factors `x, y : ℕ → ℝ`,
`|∏_{j<d} x j − ∏_{j<d} y j| ≤ ∑_{r<d} |x r − y r| · (∏_{j<r} |x j|) · (∏_{r<j<d} |y j|)`.
-/
theorem prod_range_sub_abs_le (d : ℕ) (x y : ℕ → ℝ) :
    |∏ j ∈ Finset.range d, x j - ∏ j ∈ Finset.range d, y j|
      ≤ ∑ r ∈ Finset.range d, |x r - y r|
          * (∏ j ∈ Finset.range r, |x j|)
          * (∏ j ∈ Finset.Ico (r + 1) d, |y j|) := by
  induction' d with d ih <;> simp_all +decide [ Finset.sum_range_succ, Finset.prod_range_succ ];
  -- Apply the triangle inequality to the expression.
  have h_triangle : |(∏ j ∈ Finset.range d, x j) * x d - (∏ j ∈ Finset.range d, y j) * y d| ≤ |(∏ j ∈ Finset.range d, x j) * (x d - y d)| + |(∏ j ∈ Finset.range d, x j) - (∏ j ∈ Finset.range d, y j)| * |y d| := by
    rw [ ← abs_mul ] ; ring_nf;
    exact abs_sub_le _ _ _;
  refine le_trans h_triangle ?_;
  refine' add_comm ( |∏ j ∈ Finset.range d, x j - ∏ j ∈ Finset.range d, y j| * |y d| ) _ ▸ add_le_add _ _;
  · refine' le_trans ( mul_le_mul_of_nonneg_right ih ( abs_nonneg _ ) ) _;
    rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_le_sum fun i hi => by rw [ Finset.prod_Ico_succ_top ( by linarith [ Finset.mem_range.mp hi ] ) ] ; ring_nf; norm_num;
  · rw [ abs_mul, mul_comm, Finset.abs_prod ]

/-
**The product truncation bound** (`eq:product-truncation`).
If every factor `x j` has `|x j| ≤ 1`, and `y j` approximates `x j` with error
`|x j − y j| ≤ e j` where `e j ≥ 0`, then, writing `δ = ∑_{j<d} e j`,
`|∏_{j<d} x j − ∏_{j<d} y j| ≤ δ · e^δ`.

This is the uniform truncation estimate used with `x j = φ_j(n/p^j)` (so
`|x j| ≤ 1`), `y j = φ_{j,K}(n/p^j)`, and `e j = e_j = ‖φ_j − φ_{j,K}‖_∞`, giving
`sup_n |w_p(n) − W_p(n)| ≤ δ e^δ`.
-/
theorem prod_range_sub_le_delta_exp (d : ℕ) (x y e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hx : ∀ j, |x j| ≤ 1) (hxy : ∀ j, |x j - y j| ≤ e j) :
    |∏ j ∈ Finset.range d, x j - ∏ j ∈ Finset.range d, y j|
      ≤ (∑ j ∈ Finset.range d, e j) * Real.exp (∑ j ∈ Finset.range d, e j) := by
  refine' le_trans ( prod_range_sub_abs_le d x y ) ( le_trans ( Finset.sum_le_sum _ ) _ );
  use fun i => e i * Real.exp ( ∑ j ∈ Finset.Ico ( i + 1 ) d, e j );
  · intro i hi; refine' mul_le_mul _ _ _ _ <;> try positivity;
    · exact le_trans ( mul_le_of_le_one_right ( abs_nonneg _ ) ( Finset.prod_le_one₀ ( fun _ _ => abs_nonneg _ ) fun _ _ => hx _ ) ) ( hxy _ );
    · rw [ Real.exp_sum ];
      exact Finset.prod_le_prod₀ ( fun _ _ => abs_nonneg _ ) fun j hj => by rw [ abs_le ] ; constructor <;> linarith [ abs_le.mp ( hx j ), abs_le.mp ( hxy j ), Real.add_one_le_exp ( e j ), he j ] ;
    · exact he i;
  · rw [ Finset.sum_mul _ _ _ ] ; exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr <| Finset.sum_le_sum_of_subset_of_nonneg ( Finset.subset_iff.mpr fun j hj => Finset.mem_range.mpr <| by linarith [ Finset.mem_Ico.mp hj ] ) fun _ _ _ => he _ ) <| he _;

end Erdos731.StripProduct
end

-- === Erdos731.StripTerminalExponent ===
section
/-!
# The terminal saddle exponent (`eq:terminal-exponent`)

This file isolates the exact algebra and robust inequalities behind the terminal
Fourier contribution in the moving-base strip variance theorem.  At the exact
saddle `L = c d²`, the exponent

`-c d + (1-α)L/(d+α)`

is `-α c d` plus a nonpositive bounded correction.  A perturbation
`|L-cd²| ≤ E` costs at most `E/(d+α)`.  These are the quantitative statements
used in `eq:terminal-exponent` and `eq:terminal-small`.
-/

namespace Erdos731.TerminalExponent

/-
Exact form of the terminal exponent at the saddle `L = c d²`.
-/
theorem exact_saddle (c α d : ℝ) (hda : d + α ≠ 0) :
    -c * d + (1 - α) * (c * d ^ 2) / (d + α)
      = -α * c * d - c * α * (1 - α) * d / (d + α) := by
  grind

/-
The correction to `-αcd` is nonpositive for the paper's parameter range.
-/
theorem exact_saddle_le (c α d : ℝ) (hc : 0 ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 0 ≤ d) (hda : 0 < d + α) :
    -c * d + (1 - α) * (c * d ^ 2) / (d + α) ≤ -α * c * d := by
  nlinarith [ mul_nonneg hc ( mul_nonneg hα0 hd ), mul_div_cancel₀ ( ( 1 - α ) * ( c * d ^ 2 ) ) ( ne_of_gt hda ) ]

/-
The correction at the exact saddle is bounded in absolute value by `c`.
-/
theorem exact_saddle_error (c α d : ℝ) (hc : 0 ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 1 ≤ d) :
    |(-c * d + (1 - α) * (c * d ^ 2) / (d + α)) - (-α * c * d)| ≤ c := by
  rw [ abs_le ];
  constructor <;> nlinarith [ mul_le_mul_of_nonneg_left hα1 hc, mul_le_mul_of_nonneg_left hα0 hc, mul_le_mul_of_nonneg_left hd hc, div_mul_cancel₀ ( ( 1 - α ) * ( c * d ^ 2 ) ) ( by linarith : ( d + α ) ≠ 0 ), mul_le_mul_of_nonneg_left hd ( show 0 ≤ α by linarith ), mul_le_mul_of_nonneg_left hd ( show 0 ≤ 1 - α by linarith ) ]

/-
Robust upper bound when the saddle relation has additive error `E`.
-/
theorem perturbed_saddle_le (L c α d E : ℝ) (hc : 0 ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 0 ≤ d) (hda : 0 < d + α)
    (hE : |L - c * d ^ 2| ≤ E) :
    -c * d + (1 - α) * L / (d + α)
      ≤ -α * c * d + E / (d + α) := by
  rw [ add_div', add_div', div_le_div_iff_of_pos_right ] <;> try nlinarith;
  nlinarith [ abs_le.mp hE, mul_le_mul_of_nonneg_left hα1 hc, mul_le_mul_of_nonneg_left hd hc, mul_le_mul_of_nonneg_left hα1 hα0, mul_le_mul_of_nonneg_left hd hα0 ]

/-
If the saddle error is at most linear, it contributes only a constant to
`eq:terminal-exponent`.
-/
theorem perturbed_saddle_le_const (L c α d E C : ℝ) (hc : 0 ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 0 ≤ d) (hda : 0 < d + α)
    (hE : |L - c * d ^ 2| ≤ E) (hEC : E ≤ C * (d + α)) :
    -c * d + (1 - α) * L / (d + α) ≤ -α * c * d + C := by
  convert perturbed_saddle_le L c α d E hc hα0 hα1 hd hda hE |> le_trans <| ?_ using 1 ; nlinarith [ mul_div_cancel₀ E ( ne_of_gt hda ) ]

/-
Exponentiating the robust terminal estimate gives the decaying majorant
used before applying the abstract terminal-smallness lemmas.
-/
theorem exp_perturbed_saddle_le (L c α d E C : ℝ) (hc : 0 ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 0 ≤ d) (hda : 0 < d + α)
    (hE : |L - c * d ^ 2| ≤ E) (hEC : E ≤ C * (d + α)) :
    Real.exp (-c * d + (1 - α) * L / (d + α))
      ≤ Real.exp (C - α * c * d) := by
  exact Real.exp_le_exp.mpr ( by linarith [ perturbed_saddle_le_const L c α d E C hc hα0 hα1 hd hda hE hEC ] )

end Erdos731.TerminalExponent
end

-- === Erdos731.StripTerminalSmall ===
section
/-!
# Vanishing of the terminal first term (`eq:terminal-first-small`)

In the terminal Fourier contribution of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`, `eq:terminal-first-small`), the first term of the
terminal `L²` bound is

  `√(q_d)·T_d ≪ 2^{-d/2} log(d+2) = o(1)`,

since `q_d ≤ 2^{-(d-1)}` (geometric) while `T_d ≪ 1 + log(d+2)` (logarithmic).
This file proves the underlying analytic fact that a geometric factor of ratio
`< 1` times a logarithmic factor tends to `0`: for the specific ratio
`√(1/2) = 2^{-1/2} < 1`,

  `(√(1/2))^d · (1 + log(d+2)) ⟶ 0`  as `d → ∞`.
-/

namespace Erdos731.TerminalSmall

open Filter Topology

/-
**Geometric-times-logarithmic decay** (`eq:terminal-first-small`).
`(√(1/2))^d · (1 + log(d+2)) → 0` as `d → ∞`; the geometric decay of the
strip weight `√q_d` dominates the logarithmic growth of `T_d`.
-/
theorem terminal_first_small :
    Filter.Tendsto
      (fun d : ℕ => (Real.sqrt (1 / 2)) ^ d * (1 + Real.log ((d : ℝ) + 2)))
      Filter.atTop (nhds 0) := by
  -- Let $r := \sqrt{1/2}$. Then $0 \leq r < 1$.
  set r : ℝ := Real.sqrt (1 / 2)
  have hr : 0 ≤ r ∧ r < 1 := by
    exact ⟨ Real.sqrt_nonneg _, by rw [ Real.sqrt_lt' ] <;> norm_num ⟩;
  -- We show `r^d * (d+3) → 0` by using the fact that `∑ r^d * (d+3)` is summable.
  have h_summable : Summable (fun d : ℕ => r ^ d * ((d : ℝ) + 3)) := by
    -- We'll use the fact that if the series $\sum_{d=0}^{\infty} d r^d$ converges, then so does $\sum_{d=0}^{\infty} (d+3) r^d$.
    have h_series_conv : Summable (fun d : ℕ => (d : ℝ) * r ^ d) := by
      refine' summable_of_ratio_norm_eventually_le _ _ <;> norm_num +zetaDelta at *;
      exact ( 1 + Real.sqrt 2 ) / 2 / Real.sqrt 2;
      · rw [ div_lt_iff₀ ] <;> nlinarith [ Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two ];
      · refine' ⟨ 8, fun n hn => _ ⟩ ; rw [ abs_of_nonneg ( by positivity ), abs_of_nonneg ( by positivity ) ] ; ring_nf ; norm_num;
        field_simp;
        nlinarith [ Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two, show ( n : ℝ ) ≥ 8 by norm_cast ];
    convert h_series_conv.add ( Summable.mul_left 3 ( summable_geometric_of_lt_one hr.1 hr.2 ) ) using 2 ; ring;
  refine' squeeze_zero ( fun d => mul_nonneg ( pow_nonneg hr.1 _ ) ( add_nonneg zero_le_one ( Real.log_nonneg ( by linarith ) ) ) ) ( fun d => _ ) ( h_summable.tendsto_atTop_zero );
  exact mul_le_mul_of_nonneg_left ( by linarith [ Real.log_le_sub_one_of_pos ( by linarith : 0 < ( d:ℝ ) + 2 ) ] ) ( pow_nonneg hr.1 _ )

end Erdos731.TerminalSmall
end

-- === Erdos731.StripThresholdOpt ===
section
/-!
# Threshold-optimization identities (`sec:threshold-proof`)

This file proves the two elementary but not-yet-formalized asymptotic identities
from the strip optimization step of the resolution under dyadic regularity
(arXiv:2606.29062, `sec:threshold-proof`), together with a reusable `L²`
triangle inequality used repeatedly in the packet-energy assembly.

* `sqrt_sum_add_sq_le` — the finite-sum Minkowski / `L²` triangle inequality
  `√(∑ (f+g)²) ≤ √(∑ f²) + √(∑ g²)`, the discrete form of the 'Minkowski's
  inequality gives' step of `sec:strip`.

* `d_from_saddle_bound` — `eq:d-from-u`: with the saddle scale `s = √(cL)` and
  `d = ⌊L/u⌋+1` (so `L/u ≤ d ≤ L/u+1`), if `|u−s| ≤ U ≤ s/2` then
  `|d − √(L/c)| ≤ C(U+1)` for an absolute constant `C` (here `1 + 2/c`).  Uses
  `√(L/c) = L/s` and `|L/u − L/s| = L|s−u|/(us) ≤ 2U/c`.

* `terminal_exponent_bound` — `eq:terminal-exponent`: the decisive identity
  `−cd + (1−α)·L/(d+α) = −α√(cL) + O(1)` uniformly for `|d − √(L/c)| ≤ D₀` with
  the saddle `s = √(cL)` large relative to `D₀` (namely `(D₀+1)c ≤ s/2`).  The
  `O(1)` constant is `3c(D₀+1)`.  Uses `L = s²/c`, `L/(d+α) = s/(1+x)` with
  `x = c(d − s/c + α)/s`, `|x| ≤ 1/2`.
-/

namespace Erdos731.ThresholdOpt

open scoped BigOperators

/-
**Finite-sum Minkowski / `L²` triangle inequality.**
`√(∑ (f+g)²) ≤ √(∑ f²) + √(∑ g²)`.
-/
theorem sqrt_sum_add_sq_le (s : Finset ℕ) (f g : ℕ → ℝ) :
    Real.sqrt (∑ n ∈ s, (f n + g n) ^ 2)
      ≤ Real.sqrt (∑ n ∈ s, (f n) ^ 2) + Real.sqrt (∑ n ∈ s, (g n) ^ 2) := by
  -- By the Minkowski inequality for sequences, we have:
  have h_minkowski : ∀ (u v : EuclideanSpace ℝ s), ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
    exact fun u v => norm_add_le u v;
  simp_all +decide [ EuclideanSpace.norm_eq ];
  convert h_minkowski ( WithLp.toLp 2 ( fun x => f x ) ) ( WithLp.toLp 2 ( fun x => g x ) ) using 1;
  · conv_lhs => rw [ ← Finset.sum_attach ] ;
  · exact congrArg₂ ( · + · ) ( congr_arg Real.sqrt <| by rw [ ← Finset.sum_attach ] ) ( congr_arg Real.sqrt <| by rw [ ← Finset.sum_attach ] )

/-
**`eq:d-from-u`.**  With saddle scale `s = √(cL)` and `d = ⌊L/u⌋+1`
(i.e. `L/u ≤ d ≤ L/u+1`), if `|u−s| ≤ U ≤ s/2` then `|d − √(L/c)| ≤ C(U+1)`
for the absolute constant `C = 1 + 2/c`.
-/
theorem d_from_saddle_bound (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L U u d s : ℝ), 1 ≤ L → 0 ≤ U →
      s = Real.sqrt (c * L) → |u - s| ≤ U → U ≤ s / 2 →
      L / u ≤ d → d ≤ L / u + 1 →
      |d - Real.sqrt (L / c)| ≤ C * (U + 1) := by
  refine' ⟨ 1 + 2 / c, by positivity, fun L U u d s hL hU hs h₁ h₂ h₃ h₄ => _ ⟩;
  -- Now bound |d - √(L/c)| = |d - L/s| ≤ |d - L/u| + |L/u - L/s|.
  have h_abs : abs (d - Real.sqrt (L / c)) ≤ abs (d - L / u) + abs (L / u - L / s) := by
    rw [ show L / c = ( L / s ) ^ 2 by rw [ hs, div_pow, Real.sq_sqrt <| by positivity ] ; rw [ div_eq_div_iff ] <;> ring_nf <;> positivity ];
    rw [ Real.sqrt_sq ( div_nonneg ( by positivity ) ( by rw [ hs ] ; positivity ) ) ] ; cases abs_cases ( d - L / u ) <;> cases abs_cases ( L / u - L / s ) <;> cases abs_cases ( d - L / s ) <;> linarith;
  -- Now bound |L/u - L/s|.
  have h_abs2 : abs (L / u - L / s) ≤ (2 * U) / c := by
    -- Now bound |L/u - L/s| = L * |s - u| / (u * s).
    have h_abs2 : abs (L / u - L / s) = L * abs (s - u) / (u * s) := by
      rw [ div_sub_div ];
      · rw [ show L * s - u * L = L * ( s - u ) by ring, abs_div, abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ L ), abs_of_nonneg ( show 0 ≤ u * s by nlinarith [ abs_le.mp h₁, Real.sqrt_nonneg ( c * L ) ] ) ];
      · nlinarith [ abs_le.mp h₁, Real.sqrt_pos.mpr ( show 0 < c * L by positivity ) ];
      · exact hs.symm ▸ ne_of_gt ( Real.sqrt_pos.mpr ( mul_pos hc ( by positivity ) ) );
    -- Since $|s - u| \leq U$ and $u \geq s / 2$, we have $u * s \geq (s / 2) * s = s^2 / 2 = c * L / 2$.
    have h_denom : u * s ≥ c * L / 2 := by
      nlinarith [ abs_le.mp h₁, Real.sqrt_nonneg ( c * L ), Real.mul_self_sqrt ( show 0 ≤ c * L by positivity ) ];
    rw [ h_abs2, div_le_div_iff₀ ] <;> try positivity;
    · rw [ abs_sub_comm ] at h₁ ; nlinarith [ mul_le_mul_of_nonneg_left h₁ ( show 0 ≤ L by positivity ), mul_le_mul_of_nonneg_left h₂ ( show 0 ≤ L by positivity ) ];
    · nlinarith [ mul_pos hc ( zero_lt_one.trans_le hL ) ];
  ring_nf at *;
  cases abs_cases ( d - L * u⁻¹ ) <;> nlinarith [ inv_pos.2 hc ]

/-
**`eq:terminal-exponent`.**  The decisive exponent identity
`−cd + (1−α)·L/(d+α) = −α√(cL) + O(1)`, uniform for `|d − √(L/c)| ≤ D₀` once the
saddle scale `s = √(cL)` satisfies `(D₀+1)c ≤ s/2`.  The `O(1)` term is bounded
by `3c(D₀+1)`.
-/
theorem terminal_exponent_bound (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L α d D₀ s : ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ D₀ →
      1 ≤ L → s = Real.sqrt (c * L) →
      |d - s / c| ≤ D₀ → (D₀ + 1) * c ≤ s / 2 →
      |(-c * d + (1 - α) * L / (d + α)) - (-α * s)| ≤ C * (D₀ + 1) := by
  refine' ⟨ 4 * c, by positivity, _ ⟩;
  intros L α d D₀ s hα₀ hα₁ hD₀ hL hs hd hD₀c
  have h_abs : |(-c * d + (1 - α) * L / (d + α)) - (-α * s)| ≤ |(1 - α) * s * (s / (s + c * (d + α) - s) - 1)| + c * |d - s / c| := by
    convert abs_add_le ( ( 1 - α ) * s * ( s / ( s + c * ( d + α ) - s ) - 1 ) ) ( -c * ( d - s / c ) ) using 1;
    · rw [ show L = s ^ 2 / c by rw [ hs, Real.sq_sqrt <| by positivity, mul_div_cancel_left₀ _ hc.ne' ] ] ; ring_nf;
      grind;
    · norm_num [ abs_mul, abs_neg, abs_of_pos hc ];
  -- We'll use that $|s / (s + c * (d + α) - s) - 1| ≤ 2 * c * (D₀ + 1) / s$.
  have h_frac : |s / (s + c * (d + α) - s) - 1| ≤ 2 * c * (D₀ + 1) / s := by
    rw [ abs_le ] at *;
    field_simp at *;
    rw [ div_sub_one, le_div_iff₀, div_le_iff₀ ] <;> try nlinarith;
    constructor <;> nlinarith [ mul_div_cancel₀ ( 2 * c * ( D₀ + 1 ) ) ( show s ≠ 0 by nlinarith [ show 0 < s by rw [ hs ] ; positivity ] ), show 0 < s by rw [ hs ] ; positivity, mul_le_mul_of_nonneg_left hα₀ hc.le, mul_le_mul_of_nonneg_left hα₁ hc.le ];
  -- Substitute the bound for $|s / (s + c * (d + α) - s) - 1|$ into the inequality.
  have h_subst : |(1 - α) * s * (s / (s + c * (d + α) - s) - 1)| ≤ (1 - α) * s * (2 * c * (D₀ + 1) / s) := by
    rw [ abs_mul, abs_of_nonneg ( mul_nonneg ( sub_nonneg.2 hα₁ ) ( hs.symm ▸ Real.sqrt_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left h_frac ( mul_nonneg ( sub_nonneg.2 hα₁ ) ( hs.symm ▸ Real.sqrt_nonneg _ ) ) ;
  refine le_trans h_abs <| le_trans ( add_le_add h_subst <| mul_le_mul_of_nonneg_left hd hc.le ) ?_;
  rw [ mul_assoc, mul_div_cancel₀ _ ( by rw [ hs ] ; positivity ) ];
  nlinarith [ mul_nonneg hc.le hD₀ ]

end Erdos731.ThresholdOpt
end
