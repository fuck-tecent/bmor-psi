import Mathlib

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.SaddleAsymptotic ===
section
/-!
# The saddle-point asymptotic `g(u) = log 2 − 2z + o(1)` (`lem:prime-mean`)

In the proof of the prime-layer first moment (`lem:prime-mean`, arXiv:2606.29062),
the exponent of the saddle bound `2^{-D} e^u / u` is

  `g(u) = u − cL/u − log u`,

evaluated at the shifted saddle `u = s + a`, where `s = √(cL)` is the saddle point
and `a = ½ log(2s) − z`.  Since `cL = s²`, the value `g` depends on `L` only
through `s`, and the paper's computation shows `g(u) = log 2 − 2z + o(1)`.

This file formalizes exactly that asymptotic, as a limit of the `s`-parametrized
exponent (with `cL = s²` substituted) as the saddle `s → ∞`:

  `g(s) = u − s²/u − log u  ⟶  log 2 − 2z`,  `u = s + (½ log(2s) − z)`.
-/

namespace Erdos731

open Filter Topology Real

/-- The shifted saddle `u = s + a` with `a = ½ log(2s) − z`. -/
noncomputable def saddleU (z s : ℝ) : ℝ := s + ((1 / 2) * Real.log (2 * s) - z)

/-
**The saddle asymptotic** `g(u) = log 2 − 2z + o(1)` (`lem:prime-mean`).
With the saddle relation `cL = s²` substituted, the exponent
`g(s) = u − s²/u − log u` (where `u = saddleU z s`) tends to `log 2 − 2z` as the
saddle scale `s → ∞`.  This is the quantitative content of the paper's
`g(u) = log 2 − 2z + o(1)`.
-/
theorem saddle_g_limit (z : ℝ) :
    Filter.Tendsto
      (fun s : ℝ => saddleU z s - s ^ 2 / saddleU z s - Real.log (saddleU z s))
      Filter.atTop (nhds (Real.log 2 - 2 * z)) := by
  -- We'll use the fact that $a(s) = \frac{1}{2} \log (2s) - z$ and $u(s) = s + a(s)$ to simplify the expression.
  suffices h_simp : Filter.Tendsto (fun s => Real.log (2 * s / (s + (1 / 2) * Real.log (2 * s) - z)) - 2 * z - ((1 / 2) * Real.log (2 * s) - z) ^ 2 / (s + (1 / 2) * Real.log (2 * s) - z)) Filter.atTop (nhds (Real.log 2 - 2 * z)) by
    refine h_simp.congr' ?_;
    filter_upwards [ Filter.eventually_gt_atTop <| 2 * |z| + 2 ] with s hs;
    have hs_pos : 0 < s := by linarith [abs_nonneg z]
    have hden : s + (1 / 2 * Real.log (2 * s) - z) ≠ 0 := by
      cases abs_cases z <;> nlinarith [Real.log_nonneg (show 2 * s ≥ 1 by linarith)]
    simp only [saddleU]
    have hassoc : s + 1 / 2 * Real.log (2 * s) - z = s + (1 / 2 * Real.log (2 * s) - z) := by ring
    rw [hassoc, Real.log_div (by positivity) hden]
    apply mul_right_cancel₀ hden
    simp only [sub_mul, div_mul_cancel₀ _ hden]
    ring
  -- As $s \to \infty$, $\frac{1}{2} \log (2s) - z \sim \frac{1}{2} \log (2s)$ and $\frac{\log (2s)}{s} \to 0$.
  have h_log : Filter.Tendsto (fun s => (1 / 2) * Real.log (2 * s) / s) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun s => (1 / 2 * Real.log (2 * s) - z) ^ 2 / s) Filter.atTop (nhds 0) := by
    constructor;
    · -- We can use the fact that $\frac{\log(2s)}{s}$ tends to $0$ as $s$ tends to infinity.
      have h_log : Filter.Tendsto (fun s => Real.log (2 * s) / s) Filter.atTop (nhds 0) := by
        -- We can use the fact that $\frac{\log s}{s}$ tends to $0$ as $s$ tends to infinity.
        have h_log_div_s : Filter.Tendsto (fun s => Real.log s / s) Filter.atTop (nhds 0) := by
          simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero;
        rw [ Filter.tendsto_congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Real.log_mul two_ne_zero hx.ne' ] ) ];
        have h_add : Filter.Tendsto (fun x : ℝ => Real.log 2 * x⁻¹ + Real.log x / x) Filter.atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds (x := Real.log 2)).mul tendsto_inv_atTop_zero).add h_log_div_s
        simpa [div_eq_mul_inv, add_mul] using h_add
      simpa [ mul_div_assoc ] using h_log.const_mul _;
    · -- We'll use the fact that $ (\log(2s))^2 / s \to 0$ as $s \to \infty$.
      have h_log_sq : Filter.Tendsto (fun s => (Real.log (2 * s))^2 / s) Filter.atTop (nhds 0) := by
        -- We can use the fact that $ (\log x)^2 / x \to 0$ as $x \to \infty$.
        have h_log_sq_div_x : Filter.Tendsto (fun x : ℝ => (Real.log x)^2 / x) Filter.atTop (nhds 0) := by
          exact ( Real.isLittleO_pow_log_id_atTop ( n := 2 ) ).tendsto_div_nhds_zero;
        have := h_log_sq_div_x.comp ( Filter.tendsto_id.const_mul_atTop zero_lt_two );
        convert this.const_mul 2 using 2 <;> norm_num ; ring;
      -- We can factor out $s^{-1}$ and use the fact that $ (\log(2s))^2 / s \to 0$.
      have h_factor : Filter.Tendsto (fun s => (1 / 4) * (Real.log (2 * s))^2 / s - z * Real.log (2 * s) / s + z^2 / s) Filter.atTop (nhds 0) := by
        -- We'll use the fact that $\frac{\log(2s)}{s} \to 0$ as $s \to \infty$.
        have h_log : Filter.Tendsto (fun s => Real.log (2 * s) / s) Filter.atTop (nhds 0) := by
          refine' squeeze_zero_norm' _ h_log_sq;
          filter_upwards [ Filter.eventually_gt_atTop 1, Filter.eventually_gt_atTop ( Real.exp 1 ) ] with x hx₁ hx₂ using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.log_nonneg ( by linarith ) ) ( by linarith ) ) ] ; exact div_le_div_of_nonneg_right ( by nlinarith [ Real.log_exp 1, Real.log_le_log ( by positivity ) ( show 2 * x ≥ Real.exp 1 by linarith ) ] ) ( by linarith ) ;
        simpa [ mul_div_assoc ] using Filter.Tendsto.add ( Filter.Tendsto.sub ( h_log_sq.const_mul _ ) ( h_log.const_mul _ ) ) ( tendsto_const_nhds.div_atTop Filter.tendsto_id );
      exact h_factor.congr fun x => by ring;
  -- Using the fact that $\frac{a(s)}{s} \to 0$ and $\frac{a(s)^2}{s} \to 0$, we can simplify the expression.
  have h_simplify : Filter.Tendsto (fun s => Real.log (2 / (1 + (1 / 2) * Real.log (2 * s) / s - z / s)) - 2 * z - ((1 / 2) * Real.log (2 * s) - z) ^ 2 / s / (1 + (1 / 2) * Real.log (2 * s) / s - z / s)) Filter.atTop (nhds (Real.log 2 - 2 * z)) := by
    have hden : Filter.Tendsto (fun s => 1 + (1 / 2) * Real.log (2 * s) / s - z / s) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add h_log.1).sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hnum := Filter.Tendsto.log ((tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero) (by norm_num : (2 : ℝ) / 1 ≠ 0)
    have hsub := (hnum.sub (tendsto_const_nhds (x := 2 * z))).sub (h_log.2.div hden one_ne_zero)
    simpa using hsub
  refine h_simplify.congr' ?_;
  filter_upwards [ Filter.eventually_gt_atTop 0 ] with s hs;
  field_simp [hs]

/-
**The exact saddle-exponent identity.**
With `u = saddleU z s = s + a`, `a = ½ log(2s) − z`, and the saddle relation
`cL = s²` substituted, the difference between the saddle exponent
`g = u − s²/u − log u` and its limiting value `log 2 − 2z` is *exactly*

  `g − (log 2 − 2z) = −a²/(s+a) − log(1 + a/s)`.

This is a pure algebraic/logarithmic identity (no Taylor remainder), the basis of
the quantitative error term in `lem:saddle-comparison`.
-/
lemma saddle_g_exact (z s : ℝ) (hs : 0 < s) (hu : 0 < saddleU z s) :
    saddleU z s - s ^ 2 / saddleU z s - Real.log (saddleU z s) - (Real.log 2 - 2 * z)
      = -((1 / 2) * Real.log (2 * s) - z) ^ 2 / saddleU z s
        - Real.log (1 + ((1 / 2) * Real.log (2 * s) - z) / s) := by
  unfold saddleU at *;
  field_simp;
  rw [ Real.log_div, Real.log_div ] <;> ring_nf <;> try positivity;
  · grind;
  · ring_nf at * ; linarith;
  · ring_nf at * ; linarith

/-
**Quantitative saddle asymptotic** (`lem:saddle-comparison`, the displayed
`O((log L+z)²/s)` error).  There is an absolute constant `C` such that for all
`s ≥ 100` and all `z` with `1 ≤ z ≤ √s`, the saddle exponent (with `cL = s²`)
is within `C·(log s + z)²/s` of `log 2 − 2z`:

  `|saddleU z s − s²/saddleU z s − log(saddleU z s) − (log 2 − 2z)| ≤ C·(log s + z)²/s`.

This is the uniform (in `z`) strengthening of `saddle_g_limit`; the `o(1)` of the
paper is recovered whenever `z = o(√s)`.
-/
theorem saddle_g_quantitative :
    ∃ C : ℝ, 0 < C ∧ ∀ s z : ℝ, 100 ≤ s → 1 ≤ z → z ≤ Real.sqrt s →
      |saddleU z s - s ^ 2 / saddleU z s - Real.log (saddleU z s) - (Real.log 2 - 2 * z)|
        ≤ C * (Real.log s + z) ^ 2 / s := by
  refine' ⟨ 6 * 8, by norm_num, _ ⟩;
  intros s z hs hz hz_sqrt
  have h_a_bound : abs ((1 / 2) * Real.log (2 * s) - z) ≤ Real.log s + z + 1 := by
    rw [ abs_le ] ; constructor <;> linarith [ show 0 ≤ 1 / 2 * Real.log ( 2 * s ) by exact mul_nonneg ( by norm_num ) ( Real.log_nonneg ( by linarith ) ), show Real.log ( 2 * s ) ≤ 2 * Real.log s + 1 by rw [ Real.log_mul ( by linarith ) ( by linarith ) ] ; linarith [ Real.log_le_sub_one_of_pos zero_lt_two, Real.log_nonneg ( by linarith : ( 1 : ℝ ) ≤ s ) ] ] ;
  have h_u_bound : s / 2 ≤ saddleU z s := by
    unfold saddleU;
    nlinarith [ Real.mul_self_sqrt ( show 0 ≤ s by linarith ), Real.log_nonneg ( show 2 * s ≥ 1 by linarith ) ]
  have h_log_bound : abs (Real.log (1 + ((1 / 2) * Real.log (2 * s) - z) / s)) ≤ 2 * abs ((1 / 2) * Real.log (2 * s) - z) / s := by
    have h_log_bound : ∀ x : ℝ, abs x ≤ 1 / 2 → abs (Real.log (1 + x)) ≤ 2 * abs x := by
      intro x hx; rw [ abs_le ] ; constructor <;> cases abs_cases x <;> nlinarith [ Real.log_le_sub_one_of_pos ( by linarith : 0 < 1 + x ), Real.log_inv ( 1 + x ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by linarith : 0 < 1 + x ) ), mul_inv_cancel₀ ( by linarith : ( 1 + x ) ≠ 0 ) ] ;
    convert h_log_bound _ _ using 1;
    · rw [ abs_div, abs_of_nonneg ( by positivity : 0 ≤ s ), mul_div_assoc ];
    · rw [ abs_div, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ s ) ];
      rw [ div_le_iff₀ ( by positivity ) ];
      rw [ Real.log_mul ( by positivity ) ( by positivity ) ];
      rw [ abs_le ] at *;
      constructor <;> nlinarith [ Real.log_le_sub_one_of_pos zero_lt_two, Real.log_le_sub_one_of_pos ( by positivity : 0 < s ), Real.log_pos one_lt_two, Real.log_le_log ( by positivity ) ( by linarith : s ≥ 2 ), Real.mul_self_sqrt ( by positivity : 0 ≤ s ) ];
  have h_combined_bound : abs ((saddleU z s - s ^ 2 / saddleU z s - Real.log (saddleU z s)) - (Real.log 2 - 2 * z)) ≤ 2 * ((Real.log s + z + 1) ^ 2) / s + 2 * (Real.log s + z + 1) / s := by
    have h_combined_bound : abs ((saddleU z s - s ^ 2 / saddleU z s - Real.log (saddleU z s)) - (Real.log 2 - 2 * z)) ≤ 2 * abs ((1 / 2) * Real.log (2 * s) - z) ^ 2 / s + 2 * abs ((1 / 2) * Real.log (2 * s) - z) / s := by
      have h_combined_bound : abs (saddleU z s - s ^ 2 / saddleU z s - Real.log (saddleU z s) - (Real.log 2 - 2 * z)) ≤ abs ((1 / 2) * Real.log (2 * s) - z) ^ 2 / saddleU z s + abs (Real.log (1 + ((1 / 2) * Real.log (2 * s) - z) / s)) := by
        rw [ saddle_g_exact z s ( by linarith ) ( by linarith ) ];
        convert abs_sub _ _ using 2 ; norm_num [ abs_div, abs_neg, abs_of_nonneg ( show 0 ≤ saddleU z s by linarith ) ];
        infer_instance;
      refine le_trans h_combined_bound <| add_le_add ?_ h_log_bound;
      rw [ div_le_div_iff₀ ] <;> nlinarith [ abs_nonneg ( 1 / 2 * Real.log ( 2 * s ) - z ) ];
    exact h_combined_bound.trans ( add_le_add ( by gcongr ) ( by gcongr ) );
  refine le_trans h_combined_bound ?_;
  rw [ ← add_div, div_le_div_iff_of_pos_right ] <;> nlinarith only [ hs, hz, Real.log_nonneg ( show 1 ≤ s by linarith ), Real.log_le_sub_one_of_pos ( show 0 < s by linarith ) ]

end Erdos731
end

-- === Erdos731.StripEnergyAssembly ===
section
/-!
# Convergence of the packet-energy series (`eq:nonterminal-total`)

In the completion of the variance estimate of the moving-base strip variance
theorem (arXiv:2606.29062, `sec:strip`, 'Packet energy and completion'), the
nonterminal packet contributions are summed by Minkowski's inequality as

  `‖all nonterminal modes‖_{2,X} ≪ √M_d · ∑_{r≥1} 2^{-r/2} (T_r T_{r+1} + T_r)`,

and the displayed series **converges** (`eq:nonterminal-total`), because
`T_j ≪ 1 + log(j+2)` (`eq:Tj`) grows only logarithmically while the weight
`2^{-r/2}` decays geometrically.

This file proves that abstract convergence fact: for any geometric weight
`q ∈ [0,1)` and any nonnegative sequence `T` with the slow growth bound
`T r ≤ B (1 + log(r+2))`, the series `∑_r q^r (T_r T_{r+1} + T_r)` is summable.
Polynomial-times-geometric summability (via `log(r+2) ≤ r+2`) gives the result.
-/

namespace Erdos731.EnergyAssembly

open scoped BigOperators

/-
**Convergence of the nonterminal packet-energy series**
(`eq:nonterminal-total`).  For `0 ≤ q < 1` and a nonnegative sequence `T` with
logarithmic growth `T r ≤ B (1 + log (r+2))`, the weighted series
`∑_r q^r (T_r · T_{r+1} + T_r)` is summable.
-/
theorem nonterminal_series_summable (B q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (T : ℕ → ℝ) (hT0 : ∀ r, 0 ≤ T r)
    (hT : ∀ r, T r ≤ B * (1 + Real.log ((r : ℝ) + 2))) :
    Summable (fun r : ℕ => q ^ r * (T r * T (r + 1) + T r)) := by
  -- By the properties of $T$, we know that $T_r \leq B * (r + 3)$ for all $r$.
  have hT_bound : ∀ r, T r ≤ B * (r + 3) := by
    exact fun r => le_trans ( hT r ) ( mul_le_mul_of_nonneg_left ( by linarith [ Real.log_le_sub_one_of_pos ( by positivity : 0 < ( r : ℝ ) + 2 ) ] ) ( show 0 ≤ B by specialize hT 0; norm_num at hT; nlinarith [ hT0 0, Real.log_nonneg one_le_two ] ) );
  -- We'll use the fact that if the series $\sum_{r=0}^{\infty} q^r r^k$ converges, then so does $\sum_{r=0}^{\infty} q^r (r+3)^2$.
  have h_poly : Summable (fun r : ℕ => q ^ r * (r + 3) ^ 2) := by
    refine' summable_of_ratio_norm_eventually_le _ _;
    exact ( 1 + q ) / 2;
    · linarith;
    · -- We'll use the fact that |q| < 1 to find such an N.
      have h_eventually : ∃ N, ∀ n ≥ N, q * (n + 4) ^ 2 ≤ (1 + q) / 2 * (n + 3) ^ 2 := by
        exact ⟨ 2 * ( 1 + q ) / ( 1 - q ), fun n hn => by nlinarith [ mul_div_cancel₀ ( 2 * ( 1 + q ) ) ( by linarith : ( 1 - q ) ≠ 0 ), sq_nonneg ( n - 2 * ( 1 + q ) / ( 1 - q ) ) ] ⟩;
      norm_num +zetaDelta at *;
      obtain ⟨ N, hN ⟩ := h_eventually; exact ⟨ ⌈N⌉₊, fun n hn => by rw [ abs_of_nonneg hq0 ] ; have := hN n ( Nat.le_of_ceil_le hn ) ; ring_nf at this ⊢; nlinarith [ pow_nonneg hq0 n ] ⟩ ;
  -- Using the bound $T_r \leq B * (r + 3)$, we can show that $T_r * T_{r+1} + T_r \leq B^2 * (r + 3) * (r + 4) + B * (r + 3)$.
  have h_bound : ∀ r, T r * T (r + 1) + T r ≤ B^2 * (r + 3) * (r + 4) + B * (r + 3) := by
    intro r; convert add_le_add ( mul_le_mul ( hT_bound r ) ( hT_bound ( r + 1 ) ) ( hT0 _ ) ( by nlinarith [ hT0 r, hT0 ( r + 1 ), hT_bound r, hT_bound ( r + 1 ) ] ) ) ( hT_bound r ) using 1 ; push_cast ; ring;
  refine' Summable.of_nonneg_of_le ( fun r => mul_nonneg ( pow_nonneg hq0 _ ) ( add_nonneg ( mul_nonneg ( hT0 _ ) ( hT0 _ ) ) ( hT0 _ ) ) ) ( fun r => mul_le_mul_of_nonneg_left ( h_bound r ) ( pow_nonneg hq0 _ ) ) _;
  -- We can factor out $B^2$ and $B$ from the series.
  suffices h_factor : Summable (fun r : ℕ => q ^ r * (r + 3) ^ 2) ∧ Summable (fun r : ℕ => q ^ r * (r + 3)) by
    convert Summable.add ( h_factor.1.mul_left ( B ^ 2 ) ) ( h_factor.2.mul_left ( B ^ 2 * 1 ) ) |> Summable.add <| h_factor.2.mul_left ( B ) using 2 ; ring;
  exact ⟨ h_poly, Summable.of_nonneg_of_le ( fun r => by positivity ) ( fun r => by exact mul_le_mul_of_nonneg_left ( by nlinarith ) ( by positivity ) ) h_poly ⟩

end Erdos731.EnergyAssembly
end

-- === Erdos731.StripFourierDecay ===
section
/-!
# Fourier decay of smooth periodic minorants (`eq:fourier-decay`, `eq:parseval-phi`)

The moving-base strip variance theorem (arXiv:2606.29062, `sec:smoothing`) uses
the smooth periodic minorants `φ_j` through two Fourier-analytic facts about their
Fourier coefficients `b_{j,m} = ∫₀¹ φ_j(t) e^{-2π i m t} dt`:

* **Fourier decay `eq:fourier-decay`** — repeated integration by parts in a
  smooth factor gives rapid decay in `m`.  The core mechanism is the *integration
  by parts identity for a periodic function*: if `f` is `1`-periodic and `C¹`
  then, for `n ≠ 0`,
  `fourierCoeffOn f n = (1/(2π i n)) · fourierCoeffOn f' n`,
  so `k`-fold differentiability yields
  `‖fourierCoeffOn f n‖ ≤ (∫₀¹ ‖f⁽ᵏ⁾‖) / (2π|n|)^k`.
* **Parseval `eq:parseval-phi`** — `∑_m |b_{j,m}|² = ∫₀¹ φ_j²  ≤ ∫₀¹ φ_j = a_j`,
  using `0 ≤ φ_j ≤ 1`.

This file proves both, in reusable form: the periodic integration-by-parts step
(`fourierCoeffOn_periodic_step`), its iterate giving the polynomial decay bound
(`fourierCoeffOn_iterate_bound`), and the pointwise integral inequality
`∫ φ² ≤ ∫ φ` for `0 ≤ φ ≤ 1` (`integral_sq_le_of_mem_Icc`) which, combined with
Mathlib's Parseval identity `tsum_sq_fourierCoeff`, is `eq:parseval-phi`.
-/

namespace Erdos731

open scoped BigOperators Real
open MeasureTheory intervalIntegral

/-
The norm of the (interval) Fourier coefficient on `[0,1]` is bounded by the
`L¹` mass of the function, because the Fourier characters have modulus one.
-/
theorem fourierCoeffOn_norm_le (f : ℝ → ℂ) (n : ℤ) :
    ‖fourierCoeffOn (by norm_num : (0:ℝ) < 1) f n‖ ≤ ∫ x in (0:ℝ)..1, ‖f x‖ := by
  rw [ fourierCoeffOn_eq_integral ];
  norm_num [ intervalIntegral.norm_integral_le_integral_norm ];
  convert intervalIntegral.norm_integral_le_integral_norm _ using 2 ; norm_num [ Complex.norm_exp ];
  norm_num

/-
**Periodic integration-by-parts step.**  For a `1`-periodic `C¹` function `f`
on `[0,1]` and `n ≠ 0`, the Fourier coefficient of `f` is `1/(2π i n)` times the
Fourier coefficient of its derivative `f'` (the boundary terms cancel by
periodicity).
-/
theorem fourierCoeffOn_periodic_step {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hper : f 0 = f 1)
    (hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 1) :
    fourierCoeffOn (by norm_num : (0:ℝ) < 1) f n
      = (1 / (2 * π * Complex.I * n)) * fourierCoeffOn (by norm_num : (0:ℝ) < 1) f' n := by
  have := fourierCoeffOn_of_hasDerivAt ( by norm_num : ( 0 : ℝ ) < 1 ) hn ( fun x hx => hderiv x <| by simpa using hx ) ?_;
  · simp_all +decide;
  · assumption

/-
**Iterated periodic integration by parts.**  Given a chain of derivatives
`g 0 = f, g 1 = f', …, g k = f⁽ᵏ⁾`, each of the first `k` being `1`-periodic and
`C¹` with derivative the next, the Fourier coefficient of `f` is
`(1/(2π i n))^k` times that of `f⁽ᵏ⁾`.
-/
theorem fourierCoeffOn_iterate_eq (k : ℕ) (g : ℕ → ℝ → ℂ) {n : ℤ} (hn : n ≠ 0)
    (hper : ∀ i, i < k → g i 0 = g i 1)
    (hderiv : ∀ i, i < k → ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (g i) (g (i+1) x) x)
    (hint : ∀ i, i ≤ k → IntervalIntegrable (g i) volume 0 1) :
    fourierCoeffOn (by norm_num : (0:ℝ) < 1) (g 0) n
      = (1 / (2 * π * Complex.I * n)) ^ k
        * fourierCoeffOn (by norm_num : (0:ℝ) < 1) (g k) n := by
  induction' k with k ih;
  · lia;
  · rw [ pow_succ', mul_assoc, ih ( fun i hi => hper i ( Nat.lt_succ_of_lt hi ) ) ( fun i hi => hderiv i ( Nat.lt_succ_of_lt hi ) ) ( fun i hi => ‹∀ i ≤ k + 1, IntervalIntegrable ( g i ) volume 0 1› i ( Nat.le_succ_of_le hi ) ) ];
    rw [ fourierCoeffOn_periodic_step hn ( hper k ( Nat.lt_succ_self k ) ) ( hderiv k ( Nat.lt_succ_self k ) ) ( by simpa using ‹∀ i ≤ k + 1, IntervalIntegrable ( g i ) volume 0 1› ( k + 1 ) ( by linarith ) ) ] ; ring

/-
**The polynomial Fourier-decay bound `eq:fourier-decay` (core form).**  A
`1`-periodic function with `k` continuous periodic derivatives has Fourier
coefficients decaying like `|n|^{-k}`:
`‖fourierCoeffOn f n‖ ≤ (∫₀¹ ‖f⁽ᵏ⁾‖) / (2π|n|)^k`.
-/
theorem fourierCoeffOn_iterate_bound (k : ℕ) (g : ℕ → ℝ → ℂ) {n : ℤ} (hn : n ≠ 0)
    (hper : ∀ i, i < k → g i 0 = g i 1)
    (hderiv : ∀ i, i < k → ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (g i) (g (i+1) x) x)
    (hint : ∀ i, i ≤ k → IntervalIntegrable (g i) volume 0 1) :
    ‖fourierCoeffOn (by norm_num : (0:ℝ) < 1) (g 0) n‖
      ≤ (∫ x in (0:ℝ)..1, ‖g k x‖) / (2 * π * |(n:ℝ)|) ^ k := by
  have := fourierCoeffOn_iterate_eq k g hn hper hderiv ‹_›;
  have hnorm : ‖(1 : ℂ) / (2 * π * Complex.I * n)‖ = (2 * π * |(n : ℝ)|)⁻¹ := by
    rw [norm_div, norm_one, one_div]
    congr 1
    simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [this, norm_mul, norm_pow, hnorm, div_eq_mul_inv, inv_pow, mul_comm]
  gcongr
  exact fourierCoeffOn_norm_le (g k) n

/-
**Pointwise mass inequality behind `eq:parseval-phi`.**  If `0 ≤ φ ≤ 1`
pointwise and `φ` is integrable on `[0,1]`, then `∫₀¹ φ² ≤ ∫₀¹ φ`. Combined with
Parseval (`tsum_sq_fourierCoeff`) this gives `∑_m |b_m|² ≤ a = ∫₀¹ φ`.
-/
theorem integral_sq_le_of_mem_Icc (φ : ℝ → ℝ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hint : IntervalIntegrable φ volume 0 1) :
    (∫ x in (0:ℝ)..1, (φ x) ^ 2) ≤ ∫ x in (0:ℝ)..1, φ x := by
  apply_rules [ intervalIntegral.integral_mono_on ];
  · norm_num;
  · rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ] at *;
    refine' MeasureTheory.Integrable.mono' _ _ _;
    exacts [ fun x => 1, by norm_num, by simpa only [ sq, Pi.mul_def ] using ( ‹IntegrableOn φ ( Set.Ioc 0 1 ) volume›.aestronglyMeasurable.mul ‹IntegrableOn φ ( Set.Ioc 0 1 ) volume›.aestronglyMeasurable ), Filter.Eventually.of_forall fun x => by simpa [ abs_of_nonneg ( h0 x ) ] using pow_le_pow_left₀ ( h0 x ) ( h1 x ) 2 ];
  · exact fun x hx => pow_le_of_le_one ( h0 x ) ( h1 x ) ( by norm_num )

/-
**Parseval mass bound `eq:parseval-phi`.**  For a continuous `1`-periodic
`φ` on the circle with `0 ≤ φ ≤ 1`, the Fourier coefficients
`b_m = fourierCoeff φ m` satisfy `∑_m |b_m|² = ∫ φ² ≤ ∫ φ = a` (the mean of `φ`),
by Parseval (`tsum_sq_fourierCoeff`) together with `φ² ≤ φ`.
-/
theorem parseval_sq_le (φ : AddCircle (1:ℝ) → ℝ)
    (hcont : Continuous φ) (h0 : ∀ t, 0 ≤ φ t) (h1 : ∀ t, φ t ≤ 1) :
    ∑' m : ℤ, ‖fourierCoeff (fun t : AddCircle (1:ℝ) => ((φ t : ℝ) : ℂ)) m‖ ^ 2
      ≤ ∫ t : AddCircle (1:ℝ), φ t ∂AddCircle.haarAddCircle := by
  -- Let `F : AddCircle (1:ℝ) → ℂ := fun t => ((φ t : ℝ) : ℂ)`. Since `AddCircle 1` is a compact space and `AddCircle.haarAddCircle` is a (probability, hence finite) measure, `F` is continuous with compact support (the whole compact space), so `MeasureTheory.MemLp F 2 AddCircle.haarAddCircle` holds by `Continuous.memLp_of_hasCompactSupport` (with `HasCompactSupport` from `hasCompactSupport_of_compactSpace` / the space being compact via `IsCompact.of_...`; `F.continuous` from `hcont` and `Complex.continuous_ofReal`).
  set F : AddCircle (1 : ℝ) → ℂ := fun t => ((φ t : ℝ) : ℂ)
  have hF : MeasureTheory.MemLp F 2 (AddCircle.haarAddCircle) := by
    refine' MeasureTheory.MemLp.mono' _ _ _;
    refine' fun t => 1;
    · exact MeasureTheory.memLp_const _;
    · exact Continuous.aestronglyMeasurable ( by continuity );
    · filter_upwards [ ] with t using by rw [ Complex.norm_of_nonneg ( h0 t ) ] ; exact h1 t;
  -- By Parseval's identity, we have $\sum_{m=-\infty}^{\infty} |b_m|^2 = \int_{S^1} |F(t)|^2 \, dt$.
  have h_parseval : ∑' m : ℤ, ‖fourierCoeff F m‖ ^ 2 = ∫ t : AddCircle 1, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    convert tsum_sq_fourierCoeff ( hF.toLp F ) using 1;
    · congr! 3;
      congr! 1;
      exact MeasureTheory.integral_congr_ae ( by filter_upwards [ MeasureTheory.MemLp.coeFn_toLp hF ] with t ht; aesop );
    · rw [ MeasureTheory.integral_congr_ae ];
      filter_upwards [ hF.coeFn_toLp ] with t ht using by aesop;
  refine' h_parseval ▸ MeasureTheory.integral_mono_of_nonneg _ _ _;
  · exact Filter.Eventually.of_forall fun t => sq_nonneg _;
  · exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ);
  · filter_upwards [ ] with t using by simpa [ F, abs_of_nonneg ( h0 t ) ] using pow_le_of_le_one ( h0 t ) ( h1 t ) two_ne_zero;

/-
**The base bump `ψ` of `sec:smoothing`.**  There exists a nonnegative
`C^∞` function on `ℝ` supported inside `(-1,1)` with total integral `1`.  This is
the smooth kernel `ψ ∈ C_c^∞((-1,1))`, `ψ ≥ 0`, `∫ ψ = 1` fixed at the start of the
smooth-minorant construction.
-/
theorem exists_smooth_bump :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      tsupport ψ ⊆ Set.Ioo (-1:ℝ) 1 ∧ ∫ x, ψ x = 1 := by
  by_contra! h_contra;
  -- Let's choose any $\psi$ that satisfies the conditions.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ContDiffBump (0 : ℝ), ψ.rIn = 1/4 ∧ ψ.rOut = 1/2 := by
    refine' ⟨ ⟨ 1 / 4, 1 / 2, _, _ ⟩, rfl, rfl ⟩ <;> norm_num;
  refine' h_contra ( fun x => ( ψ.normed volume ) x ) _ _ _ _;
  · apply_rules [ ContDiff.div_const, ContDiffBump.contDiff ];
  · exact fun x => ψ.nonneg_normed x;
  · rw [ tsupport ];
    rw [ ContDiffBump.support_normed_eq ];
    rw [ closure_ball ] <;> norm_num [ hψ ];
    exact fun x hx => ⟨ by linarith [ abs_le.mp ( mem_closedBall_zero_iff.mp hx ) ], by linarith [ abs_le.mp ( mem_closedBall_zero_iff.mp hx ) ] ⟩;
  · apply_rules [ ContDiffBump.integral_normed ]

end Erdos731
end

-- === Erdos731.StripFourierTail ===
section
/-!
# The Fourier-tail decay sum (`eq:single-tail`)

The Fourier truncation step of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`) bounds the truncation error
`e_j = ‖φ_j − φ_{j,K}‖_∞ ≤ ∑_{|m|>K} |b_{j,m}|`.  Feeding the polynomial Fourier
decay `|b_{j,m}| ≪ ε_j^{-R} m^{-R-1}` (from `fourierCoeffOn_iterate_bound`), the
key numerical input is the tail bound

  `∑_{m>K} m^{-(R+1)} ≪ K^{-R}`.

This file proves that tail bound (uniformly over the truncation length `N`) by the
elementary telescoping/Bernoulli comparison
`R·m^{-(R+1)} ≤ (m−1)^{-R} − m^{-R}`, which sums to `≤ (1/R)K^{-R} ≤ K^{-R}`.
-/

namespace Erdos731.FourierTail

open scoped BigOperators

/-
**Per-term telescoping bound.**  For a real `m ≥ 2` and `R ≥ 1`,
`R · m^{-(R+1)} ≤ (m−1)^{-R} − m^{-R}`, i.e. `1/m^{R+1} ≤ (1/R)((m−1)^{-R} − m^{-R})`.
This is the discrete integral comparison `m^{-(R+1)} ≤ ∫_{m−1}^m t^{-(R+1)}dt`.
-/
theorem inv_pow_le_telescope (R : ℕ) (hR : 1 ≤ R) (m : ℝ) (hm : 2 ≤ m) :
    (R : ℝ) * (1 / m ^ (R + 1)) ≤ 1 / (m - 1) ^ R - 1 / m ^ R := by
  field_simp;
  have h_bernoulli : (1 + 1 / (m - 1)) ^ R ≥ 1 + R / (m - 1) := by
    exact le_trans ( by ring_nf; norm_num ) ( one_add_mul_le_pow ( by linarith [ show ( 0 : ℝ ) ≤ 1 / ( m - 1 ) by exact div_nonneg zero_le_one ( by linarith ) ] ) _ );
  -- Simplify the right-hand side of the inequality.
  have h_simplify : (m ^ R / (m - 1) ^ R) ≥ 1 + R / m := by
    refine le_trans ?_ ( h_bernoulli.trans ?_ );
    · gcongr <;> linarith;
    · rw [ ← div_pow ] ; rw [ one_add_div ] <;> ring_nf <;> norm_num ; linarith;
  rw [ pow_succ' ];
  nlinarith [ show 0 < m * m ^ R by positivity, show 0 < m ^ R by positivity, div_mul_cancel₀ ( R : ℝ ) ( by linarith : m ≠ 0 ) ]

/-
**Fourier-tail decay sum (`eq:single-tail`).**  For `R ≥ 1`, `K ≥ 1`, and any
truncation length `N`, `∑_{K < m < N} m^{-(R+1)} ≤ K^{-R}`.
-/
theorem sum_inv_pow_tail_le (R : ℕ) (hR : 1 ≤ R) (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ Finset.Ico (K + 1) N, (1 : ℝ) / (m : ℝ) ^ (R + 1) ≤ (1 : ℝ) / (K : ℝ) ^ R := by
  -- By the properties of the telescoping series, we have that $\sum_{m=K+1}^{N-1} \left(\frac{1}{(m-1)^R} - \frac{1}{m^R}\right) \leq \frac{1}{K^R}$.
  have h_telescope : ∀ N : ℕ, K + 1 ≤ N → ∑ m ∈ Finset.Ico (K + 1) N, (1 / (m - 1 : ℝ) ^ R - 1 / (m : ℝ) ^ R) ≤ 1 / (K : ℝ) ^ R := by
    intros N hN
    have h_sum_eq : ∑ m ∈ Finset.Ico (K + 1) N, (1 / (m - 1 : ℝ) ^ R - 1 / (m : ℝ) ^ R) = 1 / (K : ℝ) ^ R - 1 / (N - 1 : ℝ) ^ R := by
      induction hN <;> norm_num [ Finset.sum_Ico_succ_top ] at *;
      rw [ Finset.sum_Ico_succ_top ( by linarith ), Finset.sum_Ico_succ_top ( by linarith ) ] ; linarith;
    exact h_sum_eq ▸ sub_le_self _ ( one_div_nonneg.mpr ( pow_nonneg ( sub_nonneg.mpr ( Nat.one_le_cast.mpr ( by linarith ) ) ) _ ) );
  by_cases hN : K + 1 ≤ N;
  · refine le_trans ?_ ( h_telescope N hN );
    gcongr with i hi;
    have := inv_pow_le_telescope R hR i ( by norm_cast; linarith [ Finset.mem_Ico.mp hi ] );
    exact le_trans ( le_mul_of_one_le_left ( by positivity ) ( by norm_cast ) ) this;
  · rw [ Finset.Ico_eq_empty ] <;> norm_num ; linarith

end Erdos731.FourierTail
end
