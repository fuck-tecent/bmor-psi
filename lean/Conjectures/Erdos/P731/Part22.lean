import Mathlib
import Conjectures.Erdos.P731.Part00
import Conjectures.Erdos.P731.Part01
import Conjectures.Erdos.P731.Part19
import Conjectures.Erdos.P731.Part21

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.PrimeMeanLowerEdge ===
section
/-!
# The prime-layer lower-edge bound `eq:prime-lower-edge`

Combining the saddle-point summation `prime_mean_saddle_upper`
(`S(u) ≪ 2^{-⌊L/u⌋} e^u/u`) with the asymptotic `saddle_g_limit`
(`g(u) = u − s²/u − log u → log 2 − 2z`), we obtain the second assertion of
`lem:prime-mean` (arXiv:2606.29062): at the shifted saddle `u = s + a` with
`a = ½ log(2s) − z` and the saddle relation `cL = s²` (so `L = s²/log 2`, since
`c = log 2`), the geometric-weight prime sum satisfies

  `S(u) ≪ e^{−2z}`  (uniformly, eventually as the saddle scale `s → ∞`).

The bridge is the discretization `2^{-⌊L/u⌋} · e^u/u ≤ 2 · e^{u − s²/u − log u}`
(from `⌊L/u⌋ > L/u − 1` and `log 2 · L = s²`), whose right side tends to
`2 · e^{log 2 − 2z} = 4 e^{−2z}`.
-/

namespace Erdos731

open Filter Topology Real

/-
The shifted saddle tends to infinity as the saddle scale grows.
-/
theorem saddleU_tendsto_atTop (z : ℝ) :
    Filter.Tendsto (saddleU z) Filter.atTop Filter.atTop := by
  refine' Filter.tendsto_atTop_atTop.mpr fun b => _;
  unfold saddleU;
  exact ⟨ Max.max b 1 + |z| + 1, fun x hx => by cases abs_cases z <;> linarith [ le_max_left b 1, le_max_right b 1, Real.log_nonneg ( show 2 * x ≥ 1 by linarith [ le_max_left b 1, le_max_right b 1 ] ) ] ⟩

/-
The ratio `L/u = (s²/log 2)/saddleU z s` tends to infinity: `L` grows like
`s²` while `u` grows like `s`.  This supplies, eventually, both `u ≤ L` and
`⌊L/u⌋ ≥ 4`, the hypotheses of `prime_mean_saddle_upper`.
-/
theorem saddle_L_div_u_tendsto_atTop (z : ℝ) :
    Filter.Tendsto (fun s : ℝ => (s ^ 2 / Real.log 2) / saddleU z s)
      Filter.atTop Filter.atTop := by
  -- We'll use the fact that $u = saddleU z s$ grows like $s$.
  have h_u_growth : Filter.Tendsto (fun s => saddleU z s / s) Filter.atTop (nhds 1) := by
    have hlog : Tendsto (fun s : ℝ => Real.log (2 * s) / (2 * s)) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hz : Tendsto (fun s : ℝ => z / s) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog.sub hz)
    rw [sub_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
    unfold saddleU
    field_simp [ht]
  -- Using the fact that $u = saddleU z s$ grows like $s$, we can rewrite the limit expression.
  have h_rewrite : Filter.Tendsto (fun s => (s / Real.log 2) * (s / saddleU z s)) Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.atTop_mul_pos;
    exacts [ zero_lt_one, Filter.tendsto_id.atTop_div_const ( by positivity ), by simpa using h_u_growth.inv₀ ];
  exact h_rewrite.congr fun x => by ring;

/-
**Prime-layer lower-edge bound** (`eq:prime-lower-edge`).  There is an
absolute constant `C > 0` such that, eventually as the saddle scale `s → ∞`, the
geometric-weight prime sum at the shifted saddle `u = saddleU z s` with
`L = s²/log 2` satisfies `S(u) ≤ C · e^{−2z}`.
-/
theorem prime_mean_lower_edge :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ∀ᶠ s : ℝ in Filter.atTop,
      (∑ p ∈ (Finset.range (⌊Real.exp (saddleU z s)⌋₊ + 1)).filter Nat.Prime,
          (2 : ℝ) ^ (-(⌊(s ^ 2 / Real.log 2) / Real.log (p : ℝ)⌋₊ : ℝ)))
        ≤ C * Real.exp (-2 * z) := by
  -- Set up the constants and bounds using `prime_mean_saddle_upper`.
  obtain ⟨C₀, hC₀⟩ := (Erdos731.prime_mean_saddle_upper)
  refine ⟨6 * C₀, mul_pos (by norm_num) hC₀.1, fun z => ?_⟩
  set C := 6 * C₀ with hCdef
  -- We need to show that eventually, the conditions for `prime_mean_saddle_upper` are satisfied.
  have h_conditions : ∀ᶠ s in Filter.atTop, 4 ≤ ⌊(s ^ 2 / Real.log 2) / (saddleU z s)⌋₊ ∧ 1 ≤ saddleU z s ∧ saddleU z s ≤ s ^ 2 / Real.log 2 := by
    have h_conditions : ∀ᶠ s in Filter.atTop, 4 ≤ (s ^ 2 / Real.log 2) / (saddleU z s) ∧ 1 ≤ saddleU z s ∧ saddleU z s ≤ s ^ 2 / Real.log 2 := by
      have h_conditions : Filter.Tendsto (fun s : ℝ => (s ^ 2 / Real.log 2) / (saddleU z s)) Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun s : ℝ => saddleU z s) Filter.atTop Filter.atTop := by
        exact ⟨ Erdos731.saddle_L_div_u_tendsto_atTop z, Erdos731.saddleU_tendsto_atTop z ⟩;
      filter_upwards [ h_conditions.1.eventually_ge_atTop 4, h_conditions.2.eventually_ge_atTop 1, h_conditions.1.eventually_ge_atTop 1 ] with s hs₁ hs₂ hs₃ using ⟨ hs₁, hs₂, by rw [ le_div_iff₀ ( show 0 < saddleU z s from by linarith ) ] at *; nlinarith ⟩;
    filter_upwards [ h_conditions ] with s hs using ⟨ Nat.le_floor hs.1, hs.2.1, hs.2.2 ⟩;
  -- We need to show that eventually, the bound from `prime_mean_saddle_upper` holds.
  have h_bound : ∀ᶠ s in Filter.atTop, (2 : ℝ) ^ (-(⌊(s ^ 2 / Real.log 2) / (saddleU z s)⌋₊ : ℝ)) * Real.exp (saddleU z s) / (saddleU z s) ≤ 2 * Real.exp (saddleU z s - s ^ 2 / (saddleU z s) - Real.log (saddleU z s)) := by
    filter_upwards [ h_conditions, Filter.eventually_gt_atTop 0 ] with s hs hs';
    rw [ Real.rpow_def_of_pos ( by positivity ) ];
    rw [ ← Real.exp_add, div_le_iff₀ ( by linarith ) ];
    rw [ ← Real.log_le_log_iff ( by positivity ) ( by exact mul_pos ( mul_pos two_pos ( Real.exp_pos _ ) ) ( by linarith ) ), Real.log_mul ( by positivity ) ( by linarith ), Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp, Real.log_exp ] ; ring_nf ; norm_num;
    have := Nat.lt_floor_add_one ( s ^ 2 * ( Real.log 2 ) ⁻¹ * ( saddleU z s ) ⁻¹ ) ; rw [ div_eq_mul_inv ] at *; ring_nf at *; nlinarith [ inv_pos.mpr ( Real.log_pos one_lt_two ), mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos one_lt_two ) ) ] ;
  -- We need to show that eventually, the bound from `saddle_g_limit` holds.
  have h_saddle_g_limit : ∀ᶠ s in Filter.atTop, Real.exp (saddleU z s - s ^ 2 / (saddleU z s) - Real.log (saddleU z s)) ≤ 3 * Real.exp (-2 * z) := by
    have h_saddle_g_limit : Filter.Tendsto (fun s => Real.exp (saddleU z s - s ^ 2 / (saddleU z s) - Real.log (saddleU z s))) Filter.atTop (nhds (Real.exp (Real.log 2 - 2 * z))) := by
      exact Real.continuous_exp.continuousAt.tendsto.comp ( saddle_g_limit z );
    have := h_saddle_g_limit.eventually ( ge_mem_nhds <| show Real.exp ( Real.log 2 - 2 * z ) < 3 * Real.exp ( -2 * z ) from ?_ ) ; aesop;
    rw [ Real.exp_sub, Real.exp_log ] <;> norm_num;
    rw [ div_lt_iff₀ ( Real.exp_pos _ ) ] ; nlinarith [ Real.exp_pos ( 2 * z ), Real.exp_pos ( - ( 2 * z ) ), Real.exp_neg ( 2 * z ), mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ( 2 * z ) ) ) ];
  filter_upwards [ h_conditions, h_bound, h_saddle_g_limit ] with s hs₁ hs₂ hs₃;
  convert le_trans ( hC₀.2 ( s ^ 2 / Real.log 2 ) ( saddleU z s ) hs₁.2.1 hs₁.2.2 hs₁.1 ) _ using 1;
  convert mul_le_mul_of_nonneg_left ( hs₂.trans ( mul_le_mul_of_nonneg_left hs₃ zero_le_two ) ) hC₀.1.le using 1 ; ring

end Erdos731
end

-- === Erdos731.FirstMomentConcrete ===
section
/-!
# Matching the abstract saddle to the concrete block scale (`lem:prime-mean`, front (D) glue)

The prime-layer lower-edge bound `prime_mean_lower_edge` is stated abstractly, as a
limit over the saddle scale `s → ∞` for a geometric-weight prime sum with weight
`2^{-⌊(s²/log 2)/log p⌋}` and threshold `e^{saddleU z s}`.  The proof of `thm:main`
consumes it at the *concrete* dyadic block scale, where `s = sval X`,
`𝓕_X = calF X`, and `L = Ldef X = log(2X)`.

This file records the two algebraic identities that connect the two
parametrizations,

* `calF_exp_eq` : `𝓕_X · e^{-z} = e^{saddleU z (sval X)}`  (so the summation
  thresholds agree), and
* `sval_sq_div_log_two` : `(sval X)² / log 2 = Ldef X`  (so the geometric weights
  agree, since `d_p = ⌊L/log p⌋`),

together with the divergence `sval X → ∞` (`sval_tendsto_atTop`).  Combining these
with `prime_mean_lower_edge` gives the **concrete** prime-layer geometric-weight
sum bound `concrete_prime_geom_sum_bound`:

  `∑_{p ≤ 𝓕_X e^{-z}} 2^{-⌊L/log p⌋} ≤ C e^{-2z}`   (eventually as `X → ∞`).
-/

namespace Erdos731

open Filter Topology Real

/-
`𝓕_X · e^{-z} = e^{saddleU z (sval X)}`: the abstract saddle threshold agrees
with the concrete lower-edge threshold `𝓕_X e^{-z}`.  Pure algebra:
`saddleU z (sval X) = u₀(X) - z`.
-/
lemma calF_exp_eq (X : ℝ) (z : ℝ) :
    calF X * Real.exp (-z) = Real.exp (saddleU z (sval X)) := by
  unfold calF saddleU sval;
  rw [ ← Real.exp_add ] ; unfold u0 ;
  unfold sval; ring_nf;

/-
`(sval X)² / log 2 = Ldef X` for `X ≥ 1`: the abstract weight exponent
`⌊(s²/log 2)/log p⌋` agrees with the concrete digit depth `d_p = ⌊L/log p⌋`.
-/
lemma sval_sq_div_log_two (X : ℕ) (hX : 1 ≤ X) :
    (sval X) ^ 2 / Real.log 2 = Ldef X := by
  unfold sval
  generalize_proofs at *;
  rw [ Real.sq_sqrt ] <;> norm_num [ cval, Ldef ];
  exact mul_nonneg ( Real.log_nonneg ( by norm_num ) ) ( Real.log_nonneg ( by norm_cast; linarith ) )

/-
The saddle scale diverges: `sval X → ∞` as `X → ∞`.
-/
lemma sval_tendsto_atTop :
    Filter.Tendsto (fun X : ℕ => sval (X : ℝ)) Filter.atTop Filter.atTop := by
  refine' Filter.tendsto_atTop_atTop.mpr fun x => _;
  refine' ⟨ Nat.ceil ( Real.exp ( x ^ 2 / Real.log 2 ) ), fun n hn => _ ⟩ ; refine' Real.le_sqrt_of_sq_le _ ; norm_num [ cval, Ldef ];
  rw [ ← div_le_iff₀' ( Real.log_pos one_lt_two ) ];
  rw [ Real.le_log_iff_exp_le ] <;> nlinarith [ Nat.ceil_le.mp hn, Real.exp_pos ( x ^ 2 / Real.log 2 ), Real.log_pos one_lt_two, mul_div_cancel₀ ( x ^ 2 ) ( ne_of_gt ( Real.log_pos one_lt_two ) ) ]

/-
**Concrete prime-layer geometric-weight sum bound** (front (D) glue for
`eq:prime-lower-edge`).  There is an absolute constant `C > 0` such that,
eventually as `X → ∞`, the geometric-weight prime sum at the concrete lower-edge
threshold `𝓕_X e^{-z}` and concrete depth `d_p = ⌊L/log p⌋` satisfies

  `∑_{p ≤ 𝓕_X e^{-z}} 2^{-d_p} ≤ C e^{-2z}`.
-/
theorem concrete_prime_geom_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.range (⌊calF (X : ℝ) * Real.exp (-z)⌋₊ + 1)).filter Nat.Prime,
          (2 : ℝ) ^ (-(⌊Ldef (X : ℝ) / Real.log (p : ℝ)⌋₊ : ℝ))
        ≤ C * Real.exp (-2 * z) := by
  obtain ⟨ C, hC₀, hC ⟩ := prime_mean_lower_edge;
  refine' ⟨ C, hC₀, fun z => _ ⟩;
  filter_upwards [ (hC z).filter_mono sval_tendsto_atTop, Filter.eventually_ge_atTop 1 ] with X hX₁ hX₂;
  convert hX₁ using 3;
  rw [ ← sval_sq_div_log_two X hX₂ ] ; norm_num [ div_div, mul_div_assoc ];
  rw [ ← calF_exp_eq ]

end Erdos731
end

-- === Erdos731.FirstMomentPrimeLayer ===
section
/-!
# The prime-layer first moment: large primes (`lem:prime-mean`, front (D))

The prime-layer union bound reduces the first-moment (Markov) input of
`MesoscopicMoments` to the sum `∑_{p ≤ 𝓕_X e^{-z}} ℙ_X(p ∤ B)`.  Following
`lem:prime-mean`, this file handles the **large primes** `p > L³`
(`L = Ldef X`), where the sharp per-prime bound simplifies to the geometric
weight `6 · 2^{-d_p}` and the sum is controlled by the (already proved) concrete
saddle bound `concrete_prime_geom_sum_bound`.

* `large_prime_conditions` — for `L ≥ 2` and a prime `p > L³`, the prime is odd
  and its digit depth satisfies `d_p ≤ p · log 2`, the hypotheses of
  `PP_missing_prime_at_depth`.
* `large_prime_layer_bound` — the aggregate large-prime bound
  `∑_{p > L³, p ≤ 𝓕_X e^{-z}} ℙ_X(p ∤ B) ≤ C e^{-2z}` (eventually as `X → ∞`).
-/

namespace Erdos731

open Filter Topology Real

/-- Eventually `Ldef X = log(2X) ≥ 2`. -/
lemma eventually_two_le_Ldef :
    ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ≤ Ldef (X : ℝ) := by
  have : Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ)) Filter.atTop Filter.atTop := by
    unfold Ldef
    exact Real.tendsto_log_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  exact this.eventually_ge_atTop 2

/-
**Large-prime hypotheses.**  If `L = Ldef X ≥ 2` and `p` is a prime with
`L³ < p`, then `p` is odd and its digit depth `d_p = ⌊L / log p⌋` satisfies
`d_p ≤ p · log 2`.  These are exactly the hypotheses of
`PP_missing_prime_at_depth`.
-/
lemma large_prime_conditions (X : ℕ) (hL : 2 ≤ Ldef (X : ℝ)) {p : ℕ}
    (hp : p.Prime) (hlarge : (Ldef (X : ℝ)) ^ 3 < (p : ℝ)) :
    Odd p ∧ (⌊Ldef (X : ℝ) / Real.log (p : ℝ)⌋₊ : ℝ) ≤ (p : ℝ) * Real.log 2 := by
  refine' ⟨ hp.odd_of_ne_two _, le_trans ( Nat.floor_le <| div_nonneg ( by positivity ) <| Real.log_nonneg <| Nat.one_le_cast.2 hp.pos ) _ ⟩;
  · rintro rfl; norm_num at * ; nlinarith [ sq_nonneg ( Ldef X ) ] ;
  · rw [ div_le_iff₀ ( Real.log_pos <| Nat.one_lt_cast.mpr hp.one_lt ) ];
    -- Since $p > L^3$, we have $\log p > 3 \log L$.
    have h_log_p : Real.log p > 3 * Real.log (Ldef X) := by
      simpa using Real.log_lt_log ( by positivity ) hlarge;
    -- Since $L \geq 2$, we have $\log L \geq \log 2$.
    have h_log_L : Real.log (Ldef X) ≥ Real.log 2 := by
      exact Real.log_le_log ( by norm_num ) hL;
    -- Since $L \geq 2$, we have $\log 2 > 0.6931$.
    have h_log_two : Real.log 2 > 0.6931 := by
      exact Real.log_two_gt_d9.trans_le' <| by norm_num;
    nlinarith [ show ( p : ℝ ) ≥ 1 by exact Nat.one_le_cast.mpr hp.pos, mul_le_mul_of_nonneg_left h_log_L <| Nat.cast_nonneg p, mul_le_mul_of_nonneg_left h_log_two.le <| Nat.cast_nonneg p, mul_le_mul_of_nonneg_left h_log_p.le <| Nat.cast_nonneg p, pow_two_nonneg ( Ldef X - 2 : ℝ ) ]

/-
**Large-prime layer bound.**  There is `C > 0` such that, eventually as
`X → ∞`, the contribution of the large primes `p > L³` to the prime-layer first
moment is `≤ C e^{-2z}`:

  `∑_{p prime, L³ < p ≤ 𝓕_X e^{-z}} ℙ_X(p ∤ B) ≤ C e^{-2z}`.
-/
theorem large_prime_layer_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.range (⌊calF (X : ℝ) * Real.exp (-z)⌋₊ + 1)).filter
              (fun p => Nat.Prime p ∧ (Ldef (X : ℝ)) ^ 3 < (p : ℝ)),
          PP X {n | ¬ (p ∣ B n)} ≤ C * Real.exp (-2 * z) := by
  obtain ⟨ C, hC, hgeom ⟩ := concrete_prime_geom_sum_bound;
  refine' ⟨ 6 * C, mul_pos ( by norm_num ) hC, fun z => (hgeom z).and ( eventually_two_le_Ldef.and ( Filter.eventually_ge_atTop 1 ) ) |> fun h => h.mono fun X hX => _ ⟩;
  refine' le_trans ( Finset.sum_le_sum fun p hp => _ ) _;
  use fun p => 6 * ( 2 : ℝ ) ^ ( - ( ⌊Ldef X / Real.log p⌋₊ : ℝ ) );
  · convert PP_missing_prime_at_depth X hX.2.2 ( Finset.mem_filter.mp hp |>.2.1 ) ( large_prime_conditions X hX.2.1 ( Finset.mem_filter.mp hp |>.2.1 ) ( Finset.mem_filter.mp hp |>.2.2 ) |>.1 ) ( large_prime_conditions X hX.2.1 ( Finset.mem_filter.mp hp |>.2.1 ) ( Finset.mem_filter.mp hp |>.2.2 ) |>.2 ) using 1 <;> rfl;
  · rw [ mul_assoc ];
    rw [ ← Finset.mul_sum _ _ _ ];
    exact mul_le_mul_of_nonneg_left ( le_trans ( Finset.sum_le_sum_of_subset_of_nonneg ( fun p hp => by aesop ) fun _ _ _ => by positivity ) hX.1 ) ( by positivity )

end Erdos731
end

-- === Erdos731.FirstMomentSmallPrime ===
section
/-!
# The prime-layer first moment: small primes (`lem:prime-mean`, front (D))

Following `lem:prime-mean`, the **small primes** `3 ≤ p ≤ L³` (`L = Ldef X`)
each satisfy `ρ_p ≤ 2/3`, so their per-prime density is `≤ 3 (2/3)^{d_p}` with
digit depth `d_p ≥ L/(3 log L)`.  There are at most `L³ + 1` of them, and the
prime `2` never contributes, so their total contribution is

  `≤ 3 (L³+1) (2/3)^{⌊L/(3 log L)⌋} = exp(-Ω(L/log L)) → 0`.

This file proves that decay (`small_decay_real`, `small_geom_tendsto_zero`) and
the resulting small-prime layer bound `small_prime_layer_bound`, then assembles
the full prime-layer first-moment bound `prime_layer_PP_sum_bound`.
-/

namespace Erdos731

open Filter Topology Real

/-
**Core analytic decay** (`exp(-Ω(L/log L))`).  The polynomial-times-geometric
quantity `(L³+1)(2/3)^{L/(3 log L)}` tends to `0` as `L → ∞`.
-/
lemma small_decay_real :
    Filter.Tendsto (fun L : ℝ => (L ^ 3 + 1) * (2 / 3 : ℝ) ^ (L / (3 * Real.log L)))
      Filter.atTop (nhds 0) := by
  -- Let's simplify the expression inside the limit.
  suffices h_simp : Filter.Tendsto (fun L : ℝ => Real.exp (3 * Real.log L + Real.log 2 - (L / (3 * Real.log L)) * Real.log (3 / 2))) Filter.atTop (nhds 0) by
    refine' squeeze_zero_norm' _ h_simp ; norm_num [ Real.rpow_def_of_pos ] ; ring_nf ; (
    refine' ⟨ 2, fun x hx => _ ⟩ ; rw [ abs_of_nonneg ( by positivity ) ] ; rw [ show ( 2 / 3 : ℝ ) = ( 3 / 2 ) ⁻¹ by norm_num, Real.log_inv ] ; ring_nf ; norm_num [ Real.exp_add, Real.exp_neg, Real.exp_log ] ; ring_nf ; norm_num [ Real.exp_add, Real.exp_neg, Real.exp_log ] ;
    rw [ show x ^ 3 = ( Real.exp ( Real.log x * 3 ) ) by rw [ Real.exp_mul, Real.exp_log ] <;> norm_cast ; linarith ] ; ring_nf ; norm_num [ Real.exp_add, Real.exp_neg, Real.exp_log ] ; ring_nf ; norm_num [ Real.exp_add, Real.exp_neg, Real.exp_log ] ;
    nlinarith [ Real.add_one_le_exp ( Real.log x * 3 ), Real.add_one_le_exp ( x * Real.log ( 3 / 2 ) * ( Real.log x ) ⁻¹ * ( 1 / 3 ) ), inv_pos.mpr ( Real.exp_pos ( x * Real.log ( 3 / 2 ) * ( Real.log x ) ⁻¹ * ( 1 / 3 ) ) ), mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ( x * Real.log ( 3 / 2 ) * ( Real.log x ) ⁻¹ * ( 1 / 3 ) ) ) ), Real.log_pos ( show x > 1 by linarith ) ]);
  -- We'll use the fact that $L / \log L$ grows faster than $3 \log L$.
  have h_log_growth : Filter.Tendsto (fun L : ℝ => L / (3 * Real.log L) * Real.log (3 / 2) - 3 * Real.log L) Filter.atTop Filter.atTop := by
    -- We can factor out $L / \log L$ from the expression.
    suffices h_factor : Filter.Tendsto (fun L : ℝ => (L / Real.log L) * (Real.log (3 / 2) / 3 - 3 * Real.log L / (L / Real.log L))) Filter.atTop Filter.atTop by
      refine h_factor.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with L hL using by rw [ mul_sub, mul_div_cancel₀ _ ( ne_of_gt <| div_pos ( by linarith ) <| Real.log_pos hL ) ] ; ring );
    -- We'll use the fact that $L / \log L$ grows faster than $3 \log L$ to show that the expression tends to infinity.
    have h_log_growth : Filter.Tendsto (fun L : ℝ => L / Real.log L) Filter.atTop Filter.atTop := by
      -- We can use the change of variables $u = \log L$ to transform the limit expression.
      suffices h_log : Filter.Tendsto (fun u : ℝ => Real.exp u / u) Filter.atTop Filter.atTop by
        have := h_log.comp Real.tendsto_log_atTop;
        exact this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.exp_log hx ] );
      simpa using Real.tendsto_exp_div_pow_atTop 1;
    -- We'll use the fact that $3 \log L / (L / \log L)$ tends to $0$ as $L$ tends to infinity.
    have h_log_div : Filter.Tendsto (fun L : ℝ => 3 * Real.log L / (L / Real.log L)) Filter.atTop (nhds 0) := by
      -- We can simplify the expression $3 * \log L / (L / \log L)$ to $3 * (\log L)^2 / L$.
      suffices h_simplified : Filter.Tendsto (fun L : ℝ => 3 * (Real.log L)^2 / L) Filter.atTop (nhds 0) by
        refine h_simplified.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with L hL using by rw [ div_div_eq_mul_div ] ; ring );
      -- Let $y = \log L$, therefore the expression becomes $\frac{3y^2}{e^y}$.
      suffices h_log : Filter.Tendsto (fun y : ℝ => 3 * y^2 / Real.exp y) Filter.atTop (nhds 0) by
        have := h_log.comp Real.tendsto_log_atTop;
        exact this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using by rw [ Function.comp_apply, Real.exp_log hx ] );
      simpa only [Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 3;
    apply Filter.Tendsto.atTop_mul_pos;
    exacts [ show 0 < Real.log ( 3 / 2 ) / 3 by positivity, h_log_growth, by simpa using tendsto_const_nhds.sub h_log_div ];
  norm_num [ div_mul_eq_div_div ] at *;
  exact Filter.tendsto_atTop_atBot.mpr fun x => by rcases Filter.eventually_atTop.mp ( h_log_growth.eventually_gt_atTop ( -x + Real.log 2 ) ) with ⟨ y, hy ⟩ ; exact ⟨ y, fun z hz => by linarith [ hy z hz ] ⟩ ;

/-- `Ldef X = log(2X) → ∞`. -/
lemma Ldef_tendsto_atTop :
    Filter.Tendsto (fun X : ℕ => Ldef (X : ℝ)) Filter.atTop Filter.atTop := by
  unfold Ldef
  exact Real.tendsto_log_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)

/-
The prime `2` never contributes on a block with `X ≥ 1` (since `2 ∣ B n`
for all `n ≥ 1`).
-/
lemma PP_missing_two_eq_zero (X : ℕ) (hX : 1 ≤ X) :
    PP X {n | ¬ (2 ∣ B n)} = 0 := by
  unfold PP;
  rw [ Set.ncard_def, Set.encard_eq_zero.mpr ] <;> norm_num;
  ext n; simp [B];
  exact fun h1 h2 => absurd h1 ( by rw [ Nat.mod_eq_zero_of_dvd ( Nat.two_dvd_centralBinom_of_one_le ( by linarith ) ) ] ; norm_num )

/-
**Per-prime small bound.**  For an odd prime `p ≥ 3` and `X ≥ 1`, the block
probability `ℙ_X(p ∤ B)` is at most `3 (2/3)^{d_p}` with digit depth
`d_p = ⌊L / log p⌋` (since `ρ_p = (p+1)/(2p) ≤ 2/3`).
-/
lemma PP_small_prime_le (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    PP X {n | ¬ (p ∣ B n)}
      ≤ 3 * (2 / 3 : ℝ) ^ (⌊Ldef (X : ℝ) / Real.log (p : ℝ)⌋₊) := by
  refine le_trans ( PP_missing_prime_le_sharp X hX hp ⌊Ldef X / Real.log p⌋₊ ?_ ) ?_;
  · convert pow_depth_le_block hp.two_le hX using 1 <;> rfl;
  · field_simp;
    rw [ mul_comm ] ; norm_num [ ← mul_pow ];
    exact pow_le_pow_left₀ ( by positivity ) ( by rw [ div_mul_eq_mul_div, le_div_iff₀ ] <;> norm_cast ; linarith [ Nat.div_mul_le_self ( p + 1 ) 2 ] ) _

/-
**Depth lower bound for small primes.**  If `1 < L = Ldef X` and `2 ≤ p` with
`(p:ℝ) ≤ L³`, then `⌊L/(3 log L)⌋ ≤ ⌊L / log p⌋`.
-/
lemma small_prime_depth_ge (X : ℕ) {p : ℕ} (hL : 1 < Ldef (X : ℝ)) (hp : 2 ≤ p)
    (hsmall : (p : ℝ) ≤ (Ldef (X : ℝ)) ^ 3) :
    ⌊Ldef (X : ℝ) / (3 * Real.log (Ldef (X : ℝ)))⌋₊ ≤ ⌊Ldef (X : ℝ) / Real.log (p : ℝ)⌋₊ := by
  gcongr;
  · exact Real.log_pos <| Nat.one_lt_cast.mpr hp;
  · erw [ ← Real.log_pow ] ; gcongr

/-
**The small-prime aggregate tends to `0`.**  The upper bound
`(⌊L³⌋+1) · 3 · (2/3)^{⌊L/(3 log L)⌋}` for the small-prime layer tends to `0`.
-/
lemma small_geom_tendsto_zero :
    Filter.Tendsto
      (fun X : ℕ => ((⌊(Ldef (X : ℝ)) ^ 3⌋₊ + 1 : ℕ) : ℝ) * 3 *
          (2 / 3 : ℝ) ^ (⌊Ldef (X : ℝ) / (3 * Real.log (Ldef (X : ℝ)))⌋₊))
      Filter.atTop (nhds 0) := by
  -- Apply the squeeze theorem with the upper bound from h.
  have h_squeeze : ∀ᶠ X : ℕ in Filter.atTop, (⌊(Ldef X) ^ 3⌋₊ + 1 : ℝ) * 3 * (2 / 3 : ℝ) ^ ⌊Ldef X / (3 * Real.log (Ldef X))⌋₊ ≤ (9 / 2) * ((Ldef X) ^ 3 + 1) * (2 / 3 : ℝ) ^ (Ldef X / (3 * Real.log (Ldef X))) := by
    filter_upwards [ Filter.eventually_gt_atTop 1 ] with X hX;
    refine' le_trans ( mul_le_mul_of_nonneg_left ( show ( 2 / 3 : ℝ ) ^ ⌊Ldef X / ( 3 * Real.log ( Ldef X ) ) ⌋₊ ≤ ( 2 / 3 : ℝ ) ^ ( Ldef X / ( 3 * Real.log ( Ldef X ) ) - 1 ) from _ ) ( by positivity ) ) _;
    · exact_mod_cast Real.rpow_le_rpow_of_exponent_ge ( by norm_num ) ( by norm_num ) ( show ( ⌊Ldef X / ( 3 * Real.log ( Ldef X ) ) ⌋₊ : ℝ ) ≥ Ldef X / ( 3 * Real.log ( Ldef X ) ) - 1 from le_of_lt ( Nat.sub_one_lt_floor _ ) );
    · rw [ Real.rpow_sub ] <;> norm_num ; ring_nf ; norm_num;
      exact mul_le_mul_of_nonneg_right ( Nat.floor_le ( by exact pow_nonneg ( show 0 ≤ Ldef X by exact Real.log_nonneg ( by linarith [ show ( X : ℝ ) ≥ 2 by norm_cast ] ) ) _ ) ) ( by positivity );
  refine' squeeze_zero_norm' _ _;
  use fun X => 9 / 2 * ( Ldef X ^ 3 + 1 ) * ( 2 / 3 ) ^ ( Ldef X / ( 3 * Real.log ( Ldef X ) ) );
  · filter_upwards [ h_squeeze ] with X hX using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact_mod_cast hX;
  · convert Filter.Tendsto.const_mul ( 9 / 2 : ℝ ) ( small_decay_real.comp Ldef_tendsto_atTop ) using 2 ; norm_num ; ring;
    grind

/-
**Small-prime layer bound.**  Eventually as `X → ∞`, the contribution of the
small primes `p ≤ L³` to the prime-layer first moment is `≤ e^{-2z}`.
-/
theorem small_prime_layer_bound (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.range (⌊calF (X : ℝ) * Real.exp (-z)⌋₊ + 1)).filter
              (fun p => Nat.Prime p ∧ (p : ℝ) ≤ (Ldef (X : ℝ)) ^ 3),
          PP X {n | ¬ (p ∣ B n)} ≤ Real.exp (-2 * z) := by
  -- By `small_geom_tendsto_zero`, for any fixed `z`, there exists an `X₀` such that for all `X ≥ X₀`, the sum is bounded by `Real.exp (-2 * z)`.
  have h_tendsto : ∀ᶠ X : ℕ in Filter.atTop, ((⌊(Ldef (X : ℝ)) ^ 3⌋₊ + 1 : ℕ) : ℝ) * 3 * (2 / 3 : ℝ) ^ (⌊Ldef (X : ℝ) / (3 * Real.log (Ldef (X : ℝ)))⌋₊) ≤ Real.exp (-2 * z) := by
    convert Tendsto.eventually ( small_geom_tendsto_zero ) ( ge_mem_nhds <| show ( 0 : ℝ ) < Real.exp ( -2 * z ) by positivity ) using 1;
  filter_upwards [ h_tendsto, Filter.eventually_ge_atTop 1, Ldef_tendsto_atTop.eventually_gt_atTop 1 ] with X hX₁ hX₂ hX₃;
  refine le_trans ?_ hX₁;
  refine' le_trans ( Finset.sum_le_sum fun p hp => _ ) _;
  use fun p => 3 * ( 2 / 3 : ℝ ) ^ ⌊Ldef X / ( 3 * Real.log ( Ldef X ) ) ⌋₊;
  · by_cases hp3 : 3 ≤ p;
    · refine le_trans ( PP_small_prime_le X hX₂ ( Finset.mem_filter.mp hp |>.2.1 ) hp3 ) ?_;
      exact mul_le_mul_of_nonneg_left ( pow_le_pow_of_le_one ( by norm_num ) ( by norm_num ) ( small_prime_depth_ge X hX₃ ( by linarith ) ( Finset.mem_filter.mp hp |>.2.2 ) ) ) zero_le_three;
    · interval_cases p <;> norm_num at *;
      rw [ show { n : ℕ | B n % 2 = 1 } = { n : ℕ | ¬ ( 2 ∣ B n ) } by ext; simp +decide [ Nat.dvd_iff_mod_eq_zero ] ] ; rw [ PP_missing_two_eq_zero X hX₂ ] ; positivity;
  · norm_num [ mul_assoc ];
    exact_mod_cast le_trans ( Finset.card_le_card <| show _ ⊆ Finset.Icc 1 ⌊Ldef X ^ 3⌋₊ from fun p hp => Finset.mem_Icc.mpr ⟨ Nat.Prime.pos <| by aesop, Nat.le_floor <| by aesop ⟩ ) <| by simp +arith +decide;

/-
**Full prime-layer first-moment bound** (`lem:prime-mean`, front (D),
prime part).  There is `C > 0` such that, eventually as `X → ∞`,

  `∑_{p ≤ 𝓕_X e^{-z}} ℙ_X(p ∤ B) ≤ C e^{-2z}`.

This combines the large-prime saddle bound `large_prime_layer_bound` with the
small-prime decay `small_prime_layer_bound`.
-/
theorem prime_layer_PP_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ∀ᶠ X : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.range (⌊calF (X : ℝ) * Real.exp (-z)⌋₊ + 1)).filter Nat.Prime,
          PP X {n | ¬ (p ∣ B n)} ≤ C * Real.exp (-2 * z) := by
  obtain ⟨ C₁, hC₁, hC₁' ⟩ := large_prime_layer_bound;
  refine' ⟨ C₁ + 1, by positivity, fun z => _ ⟩;
  filter_upwards [ hC₁' z, small_prime_layer_bound z ] with X hX₁ hX₂;
  convert add_le_add hX₂ hX₁ using 1;
  · rw [ ← Finset.sum_union ];
    · rcongr p ; by_cases hp : ( p : ℝ ) ≤ Ldef X ^ 3 <;> aesop;
    · exact Finset.disjoint_filter.mpr fun _ _ _ _ => by linarith;
  · grind

end Erdos731
end
