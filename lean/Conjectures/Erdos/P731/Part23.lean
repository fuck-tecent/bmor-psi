import Mathlib
import Conjectures.Erdos.P731.Part17
import Conjectures.Erdos.P731.Part21
import Conjectures.Erdos.P731.Part22

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.FirstMomentConjunct ===
section
/-!
# Conjunct (1) of `MesoscopicMoments` reduced to `prop:higher-powers` (front (D))

The first conjunct of `MesoscopicMoments` (the first-moment / Markov input) is,
via `firstMoment_input_of_sum_bound`, equivalent to the arithmetic estimate

  `∑_{q ≤ 𝓕_X e^{-z}, q a prime power} ℙ_X(q ∤ B) ≤ c₂ e^{-2z}`.

The prime powers split into the **primes** (`k = 1`) and the **higher prime
powers** (`k ≥ 2`).  The prime part is now fully controlled unconditionally by
`prime_layer_PP_sum_bound` (front (D), `lem:prime-mean`, proved in
`FirstMomentSmallPrime.lean`).  This file records:

* `primePowers_filter_prime` — the primes among the prime powers `≤ M` are exactly
  the primes `≤ M`;
* `firstMoment_conjunct1_of_higherPowers` — **conjunct (1) of
  `MesoscopicMoments` holds** as soon as the higher-prime-power layers
  (`prop:higher-powers`, `k ≥ 2`) sum to `O(e^{-2z})`.

This isolates `prop:higher-powers` as the *single remaining* analytic obligation
for the first-moment conjunct, everything else being proved.
-/

namespace Erdos731

open scoped BigOperators
open Filter Topology

/-
The primes among the prime powers `≤ M` are exactly the primes `≤ M`.
-/
lemma primePowers_filter_prime (M : ℕ) :
    (primePowersUpTo M).filter Nat.Prime = (Finset.range (M + 1)).filter Nat.Prime := by
  ext; simp [primePowersUpTo];
  exact fun h => ⟨ fun h' => h'.1.2, fun h' => ⟨ ⟨ h.two_le, h' ⟩, h.isPrimePow ⟩ ⟩

/-
**Conjunct (1) of `MesoscopicMoments` from `prop:higher-powers`.**  If the
higher-prime-power layers (`k ≥ 2`) contribute `O(e^{-2z})` to the first moment,
uniformly in `z ≥ 1`, then the first-moment / Markov input of
`MesoscopicMoments` holds (with an absolute constant `c₂`).  The prime layer is
supplied unconditionally by `prime_layer_PP_sum_bound`.
-/
theorem firstMoment_conjunct1_of_higherPowers
    (hhp : ∃ D : ℝ, 0 < D ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in Filter.atTop,
        ∑ q ∈ (primePowersUpTo ⌊calF (X : ℝ) * Real.exp (-z)⌋₊).filter (fun q => ¬ q.Prime),
            PP X {n | ¬ (q ∣ B n)} ≤ D * Real.exp (-2 * z)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧
          eventAle (calF (X : ℝ) * Real.exp (-z)) ⊆ {n | 1 ≤ g n} ∧
          avg X g ≤ c₂ * Real.exp (-2 * z) := by
  obtain ⟨ D, hD₀, hD ⟩ := hhp;
  obtain ⟨ C, hC₀, hC ⟩ := prime_layer_PP_sum_bound;
  refine' ⟨ C + D, add_pos hC₀ hD₀, fun z hz => _ ⟩;
  obtain ⟨ X₀, hX₀ ⟩ := Filter.eventually_atTop.mp ( hC z |> Filter.Eventually.and <| hD z hz );
  refine' ⟨ X₀, fun X hX₁ hX₂ => firstMoment_input_of_sum_bound X z ( C + D ) _ ⟩;
  convert add_le_add ( hX₀ X hX₁ |>.1 ) ( hX₀ X hX₁ |>.2 ) using 1;
  · rw [ ← Finset.sum_filter_add_sum_filter_not ( primePowersUpTo ⌊calF X * Real.exp ( -z ) ⌋₊ ) Nat.Prime ];
    rw [ primePowers_filter_prime ];
  · ring

end Erdos731
end

-- === Erdos731.FirstMomentHigherPowers ===
section
/-!
# `prop:higher-powers`: the higher-prime-power layers sum to `O(e^{-2z})` (front (D))

This file discharges the last remaining analytic obligation isolated by
`firstMoment_conjunct1_of_higherPowers`: the higher-prime-power layers
(`q = p^k`, `k ≥ 2`) contribute `O(e^{-2z})` to the first moment.

The mechanism (paper's `prop:higher-powers`, the `E_k` exponent optimization):

* Each such `q = p^k ≤ M := 𝓕_X e^{-z}` has, by the pigeonhole carry-word bound
  `PP_missing_primepow_pigeonhole`, `ℙ_X(q ∤ B) ≤ 3 k (2/3)^w` with window length
  `w = ⌊log_p(2X) / k⌋`, and `w ≥ log_M(2X)` and `k ≤ log_2 M` **uniformly** over
  all such `q`.  Hence every term is `≤ 3 (log_2 M) (2/3)^{log_M(2X)}`.
* There are at most `(√M+1)(log_2 M + 1)` such prime powers.
* Therefore the whole layer is `≤ (√M+1)(log_2 M + 1) · 3 (log_2 M) (2/3)^{log_M(2X)}`,
  which tends to `0` as `X → ∞` (for fixed `z`) — far faster than `e^{-2z}`.

Since the bound tends to `0` and `e^{-2z} > 0`, eventually the layer is `≤ e^{-2z}`,
giving `prop:higher-powers` with `D = 1`.  Combined with
`firstMoment_conjunct1_of_higherPowers`, this makes **conjunct (1) of
`MesoscopicMoments` unconditional** (`firstMoment_conjunct1`).
-/

namespace Erdos731

open scoped BigOperators
open Filter Topology Real

/-
**Count of higher prime powers.**  The number of prime powers `q ≤ M` that
are not prime (i.e. `q = p^k` with `k ≥ 2`) is at most `(√M + 1)(log₂ M + 1)`.
-/
lemma primePowersFilter_card_le (M : ℕ) :
    ((primePowersUpTo M).filter (fun q => ¬ q.Prime)).card
      ≤ (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by
  refine' le_trans ( Finset.card_le_card _ ) _;
  exact Finset.image ( fun x : ℕ × ℕ => x.1 ^ x.2 ) ( Finset.Icc 2 ( Nat.sqrt M ) ×ˢ Finset.Icc 2 ( Nat.log 2 M ) );
  · intro q hq;
    simp +zetaDelta at *;
    -- By definition of `primePowersUpTo`, we know that `q` is a prime power.
    obtain ⟨p, k, hp, hk, hq_eq⟩ : ∃ p k, Nat.Prime p ∧ 2 ≤ k ∧ q = p ^ k := by
      unfold primePowersUpTo at hq; simp_all +decide [ isPrimePow_nat_iff ] ;
      rcases hq.1.2 with ⟨ p, hp, x, hx, rfl ⟩ ; exact ⟨ p, hp, x, Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ hx.ne', by aesop_cat ⟩, rfl ⟩ ;
    refine' ⟨ p, k, ⟨ ⟨ hp.two_le, _ ⟩, hk, _ ⟩, hq_eq.symm ⟩;
    · rw [ Nat.le_sqrt ] ; nlinarith [ Nat.pow_le_pow_right hp.one_lt.le hk, Finset.mem_Icc.mp ( Finset.mem_filter.mp hq.1 |>.1 ) ];
    · exact Nat.le_log_of_pow_le ( by decide ) ( by linarith [ show q ≤ M from Finset.mem_Icc.mp ( Finset.mem_filter.mp hq.1 |>.1 ) |>.2, Nat.pow_le_pow_left hp.two_le k ] );
  · refine' le_trans ( Finset.card_image_le ) _;
    norm_num;
    exact Nat.mul_le_mul (by omega) (by omega)

/-
**Uniform per-term bound.**  For a higher prime power `q = p^k` (`k ≥ 2`,
prime `p`) with `q ≤ M ≤ 2X` and `2 ≤ M`, the block probability `ℙ_X(q ∤ B)` is
at most `3 (log₂ M) (2/3)^{log_M(2X)}`, uniformly in `q`.
-/
lemma PP_higher_term_le_uniform (X M : ℕ) (hX : 1 ≤ X) (_hM2 : 2 ≤ M) (_hMX : M ≤ 2 * X)
    {q : ℕ} (hq : q ∈ (primePowersUpTo M).filter (fun q => ¬ q.Prime)) :
    PP X {n | ¬ (q ∣ B n)}
      ≤ 3 * (Nat.log 2 M : ℝ) * (2 / 3 : ℝ) ^ (Nat.log M (2 * X)) := by
  obtain ⟨p, k, hp, hk, rfl⟩ : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ q = p ^ k := by
    obtain ⟨p, k, hp, hk, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hpN : p.Prime := Nat.prime_iff.mpr hp
    have hk1 : k ≠ 1 := fun h1 => (Finset.mem_filter.mp hq).2 (by simpa only [h1, pow_one] using hpN)
    exact ⟨p, k, hpN, by omega, rfl⟩
  refine' le_trans ( PP_missing_primepow_pigeonhole X hX hp ( by linarith ) _ ) _;
  exact Nat.log p ( 2 * X ) / k;
  · exact Nat.pow_le_of_le_log ( by linarith ) ( by linarith [ Nat.div_mul_le_self ( Nat.log p ( 2 * X ) ) k ] );
  · refine' le_trans _ ( mul_le_mul_of_nonneg_left ( pow_le_pow_of_le_one ( by positivity ) ( by norm_num ) <| show Nat.log M ( 2 * X ) ≤ Nat.log p ( 2 * X ) / k from _ ) <| by positivity );
    · refine' le_trans _ ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_left ( Nat.cast_le.mpr <| show k ≤ Nat.log 2 M from _ ) zero_le_three ) <| by positivity );
      · field_simp;
        rw [ div_pow, div_le_div_iff₀ ] <;> norm_cast <;> norm_num;
        · rw [ ← mul_pow, ← mul_pow ];
          exact Nat.pow_le_pow_left ( by nlinarith [ Nat.div_mul_le_self ( p + 1 ) 2, hp.two_le ] ) _;
        · exact pow_pos hp.pos _;
      · refine' Nat.le_log_of_pow_le ( by norm_num ) _;
        exact le_trans ( Nat.pow_le_pow_left hp.two_le _ ) ( Finset.mem_Icc.mp ( Finset.mem_filter.mp ( Finset.mem_filter.mp hq |>.1 ) |>.1 ) |>.2 );
    · refine' Nat.le_div_iff_mul_le ( by linarith ) |>.2 _;
      refine' Nat.le_log_of_pow_le hp.one_lt _;
      refine' le_trans _ ( Nat.pow_log_le_self M ( by linarith ) );
      rw [ pow_mul' ];
      exact Nat.pow_le_pow_left ( Finset.mem_filter.mp hq |>.1 |> fun x => Finset.mem_filter.mp x |>.1 |> fun x => Finset.mem_Icc.mp x |>.2 ) _

/-- **The higher-prime-power layer sum bound.**  For `1 ≤ X`, `2 ≤ M ≤ 2X`,
the sum over higher prime powers `q ≤ M` of `ℙ_X(q ∤ B)` is at most
`(√M+1)(log₂M+1) · 3 (log₂M) (2/3)^{log_M(2X)}`. -/
lemma higher_powers_sum_le (X M : ℕ) (hX : 1 ≤ X) (hM2 : 2 ≤ M) (hMX : M ≤ 2 * X) :
    ∑ q ∈ (primePowersUpTo M).filter (fun q => ¬ q.Prime),
        PP X {n | ¬ (q ∣ B n)}
      ≤ ((((Nat.sqrt M + 1) * (Nat.log 2 M + 1) : ℕ) : ℝ))
          * (3 * (Nat.log 2 M : ℝ) * (2 / 3 : ℝ) ^ (Nat.log M (2 * X))) := by
  refine le_trans (Finset.sum_le_sum (fun q hq => PP_higher_term_le_uniform X M hX hM2 hMX hq)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hnn : (0 : ℝ) ≤ 3 * (Nat.log 2 M : ℝ) * (2 / 3 : ℝ) ^ (Nat.log M (2 * X)) := by positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast primePowersFilter_card_le M) hnn

/-- `log s / s → 0`. -/
lemma log_div_self_tendsto_zero :
    Filter.Tendsto (fun s : ℝ => Real.log s / s) Filter.atTop (nhds 0) := by
  simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- The decisive numeric inequality behind the higher-power decay: with slack
`ε = 1/16`, `(1+ε)² log 2 < 2 log(3/2)` (equivalently `log_2(3/2) > (1+ε)²/2`),
which makes the exponent `(1+ε)/2 − log(3/2)/((1+ε) log 2)` strictly negative. -/
lemma key_numeric_16 : (1 + (1:ℝ)/16)^2 * Real.log 2 < 2 * Real.log (3/2) := by
  have h98 : (1:ℝ)/9 ≤ Real.log (9/8) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8/9 by norm_num)
    rw [show (8:ℝ)/9 = (9/8)⁻¹ by norm_num, Real.log_inv] at this
    nlinarith
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : 2 * Real.log (3/2) = Real.log (9/8) + Real.log 2 := by
    have h2 : (2:ℝ) * Real.log (3/2) = Real.log (3/2) + Real.log (3/2) := by ring
    rw [h2, ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hsplit]; nlinarith

/-
**Core single-variable decay.**  With `t = s + ½ log(2s) − z`, the reduced
majorant tends to `0` as `s → ∞`.  This is the analytic heart of
`prop:higher-powers`: `exp(t/2)` (from `√M`) is beaten by
`(2/3)^{(s²/log2)/t}` (from `(2/3)^{log_M 2X}`) because
`log_2(3/2) > 1/2`.
-/
lemma core_F_tendsto (z : ℝ) :
    Filter.Tendsto
      (fun s : ℝ =>
        (2 * Real.exp ((s + (1/2) * Real.log (2 * s) - z) / 2))
          * ((s + (1/2) * Real.log (2 * s) - z) / Real.log 2 + 1)
          * (3 * ((s + (1/2) * Real.log (2 * s) - z) / Real.log 2))
          * (2 / 3 : ℝ) ^ (s ^ 2 / Real.log 2 / (s + (1/2) * Real.log (2 * s) - z) - 1))
      Filter.atTop (nhds 0) := by
  -- Let's simplify the expression inside the limit.
  suffices h_simp : Filter.Tendsto (fun s : ℝ => (s ^ 2) * Real.exp ((s + (1 / 2) * Real.log (2 * s) - z) / 2 - (s ^ 2 / Real.log 2 / (s + (1 / 2) * Real.log (2 * s) - z)) * Real.log (3 / 2))) Filter.atTop (nhds 0) by
    have h_factor : Filter.Tendsto (fun s : ℝ => (s + (1 / 2) * Real.log (2 * s) - z) / Real.log 2 * ((s + (1 / 2) * Real.log (2 * s) - z) / Real.log 2 + 1) / s^2) Filter.atTop (nhds (1 / Real.log 2 ^ 2)) := by
      have hlog : Tendsto (fun s : ℝ => Real.log (2 * s) / s) atTop (nhds 0) := by
        have hscaled := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        have hscaled' := hscaled.const_mul (2 : ℝ)
        rw [mul_zero] at hscaled'
        refine hscaled'.congr' ?_
        filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
        change 2 * (Real.log (2 * s) / (2 * s)) = Real.log (2 * s) / s
        field_simp [hs]
      have hz : Tendsto (fun s : ℝ => z / s) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hu : Tendsto (fun s : ℝ => (1 + (1 / 2) * (Real.log (2 * s) / s) - z / s) /
          Real.log 2) atTop (nhds (1 / Real.log 2)) := by
        simpa only [mul_zero, add_zero, sub_zero] using
          (((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.const_mul (1 / 2))).sub hz).div_const
            (Real.log 2)
      have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hscaled := hu.mul (hu.add hinv)
      rw [add_zero, ← pow_two, div_pow, one_pow] at hscaled
      refine hscaled.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
      field_simp [hs, (Real.log_pos one_lt_two).ne'] <;> ring
    have := h_factor.mul h_simp;
    convert this.const_mul ( 2 * 3 * ( 3 / 2 ) ) |> Filter.Tendsto.congr' _ using 2 <;> norm_num;
    filter_upwards [ Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( |z| + 1 ) ] with s hs hs' ; norm_num [ Real.rpow_def_of_pos, hs, hs' ] ; ring_nf;
    rw [ show ( 2 / 3 : ℝ ) = ( 3 / 2 ) ⁻¹ by norm_num, Real.log_inv ] ; norm_num [ Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_log, hs, hs' ] ; ring_nf;
    grind;
  -- Let's simplify the expression inside the exponential further.
  suffices h_exp_simplified : Filter.Tendsto (fun s : ℝ => s^2 * Real.exp (- (16 * Real.log (3/2) / (17 * Real.log 2) - 17/32) * s)) Filter.atTop (nhds 0) by
    refine' squeeze_zero_norm' _ h_exp_simplified;
    -- We'll use the fact that for large $s$, $ (s + \frac{1}{2} \log(2s) - z) / 2 \leq \frac{17}{32} s$.
    have h_bound : ∀ᶠ s in Filter.atTop, (s + 1 / 2 * Real.log (2 * s) - z) / 2 ≤ 17 / 32 * s := by
      have h_bound : Filter.Tendsto (fun s : ℝ => (Real.log (2 * s)) / s) Filter.atTop (nhds 0) := by
        -- We can use the fact that $\frac{\log(2s)}{s} = \frac{\log 2 + \log s}{s}$ and apply the properties of logarithms.
        suffices h_log : Filter.Tendsto (fun s : ℝ => (Real.log 2 + Real.log s) / s) Filter.atTop (nhds 0) by
          refine h_log.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with s hs using by rw [ Real.log_mul ( by positivity ) ( by positivity ) ] );
        -- We can use the fact that $\frac{\log s}{s}$ tends to $0$ as $s$ tends to infinity.
        have h_log_s : Filter.Tendsto (fun s : ℝ => Real.log s / s) Filter.atTop (nhds 0) := by
          convert log_div_self_tendsto_zero using 1;
        simpa [ add_div ] using Filter.Tendsto.add ( tendsto_const_nhds.div_atTop Filter.tendsto_id ) h_log_s;
      filter_upwards [ h_bound.eventually ( gt_mem_nhds <| show 0 < 1 / 16 by norm_num ), Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( 32 * |z| ) ] with s hs₁ hs₂ hs₃ using by cases abs_cases z <;> nlinarith [ mul_div_cancel₀ ( Real.log ( 2 * s ) ) hs₂.ne' ] ;
    -- We'll use the fact that for large $s$, $ (s^2 / \log 2 / (s + \frac{1}{2} \log(2s) - z)) \geq \frac{16s}{17 \log 2}$.
    have h_bound2 : ∀ᶠ s in Filter.atTop, s^2 / Real.log 2 / (s + 1 / 2 * Real.log (2 * s) - z) ≥ 16 * s / (17 * Real.log 2) := by
      filter_upwards [ h_bound, Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( 2 * |z| + 2 ) ] with s hs₁ hs₂ hs₃;
      rw [ ge_iff_le, div_div, div_le_div_iff₀ ] <;> try positivity;
      · nlinarith [ abs_le.mp ( show |z| ≤ |z| by norm_num ), Real.log_pos one_lt_two, mul_le_mul_of_nonneg_left hs₁ ( Real.log_nonneg one_le_two ) ];
      · exact mul_pos ( Real.log_pos ( by norm_num ) ) ( by cases abs_cases z <;> linarith [ Real.log_nonneg ( show 2 * s ≥ 1 by linarith ) ] );
    filter_upwards [ h_bound, h_bound2, Filter.eventually_gt_atTop 0 ] with s hs₁ hs₂ hs₃ ; rw [ Real.norm_of_nonneg ( by positivity ) ] ; gcongr ; ring_nf at * ; nlinarith [ Real.log_pos ( show 3 / 2 > 1 by norm_num ), Real.log_pos ( show 2 > 1 by norm_num ) ] ;
  have h_exp_simplified : 16 * Real.log (3 / 2) / (17 * Real.log 2) - 17 / 32 > 0 := by
    rw [ gt_iff_lt, sub_pos, div_lt_div_iff₀ ] <;> norm_num [ Real.log_pos ];
    norm_num [ mul_comm, ← Real.log_rpow, Real.log_lt_log ];
  -- Let $c = 16 * \log(3/2) / (17 * \log(2)) - 17/32$.
  set c : ℝ := 16 * Real.log (3 / 2) / (17 * Real.log 2) - 17 / 32;
  -- Let $y = cs$, therefore the limit becomes $\lim_{y \to \infty} \left(\frac{y}{c}\right)^2 e^{-y}$.
  suffices h_y : Filter.Tendsto (fun y : ℝ => (y / c) ^ 2 * Real.exp (-y)) Filter.atTop (nhds 0) by
    convert h_y.comp ( Filter.tendsto_id.const_mul_atTop h_exp_simplified ) using 2 ; norm_num ; ring_nf;
    norm_num [ h_exp_simplified.ne' ];
  have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2;
  convert this.div_const ( c ^ 2 ) using 2 <;> ring_nf

/-
**The analytic decay.**  For fixed `z`, writing `M = ⌊𝓕_X e^{-z}⌋`, the
majorant `(√M+1)(log₂M+1) · 3 (log₂M) (2/3)^{log_M(2X)}` tends to `0` as
`X → ∞`.
-/
lemma higher_powers_majorant_tendsto_zero (z : ℝ) :
    Filter.Tendsto
      (fun X : ℕ =>
        let M := ⌊calF (X : ℝ) * Real.exp (-z)⌋₊
        ((((Nat.sqrt M + 1) * (Nat.log 2 M + 1) : ℕ) : ℝ))
          * (3 * (Nat.log 2 M : ℝ) * (2 / 3 : ℝ) ^ (Nat.log M (2 * X))))
      Filter.atTop (nhds 0) := by
  -- By definition of `calF`, we know that `calF X * exp(-z) = exp(u0 X - z)`.
  have h_calF_exp : ∀ X : ℕ, calF X * Real.exp (-z) = Real.exp (sval X + (1/2) * Real.log (2 * sval X) - z) := by
    unfold calF; norm_num [ ← Real.exp_add ] ;
    exact fun X => by unfold u0; ring;
  -- Let $t = u0 X - z$.
  set t := fun X : ℕ => sval X + (1/2) * Real.log (2 * sval X) - z;
  -- We'll use the fact that $M = \lfloor e^t \rfloor$ to bound the terms involving $M$.
  have hM_bounds : ∀ᶠ X in Filter.atTop, Nat.sqrt (Nat.floor (Real.exp (t X))) + 1 ≤ 2 * Real.exp (t X / 2) ∧ Nat.log 2 (Nat.floor (Real.exp (t X))) + 1 ≤ t X / Real.log 2 + 1 ∧ 3 * Nat.log 2 (Nat.floor (Real.exp (t X))) ≤ 3 * (t X / Real.log 2) := by
    have hM_bounds : ∀ᶠ X in Filter.atTop, 1 ≤ t X := by
      have h_tendsto : Filter.Tendsto t Filter.atTop Filter.atTop := by
        -- Since $sval X \to \infty$ as $X \to \infty$, we have $sval X + (1/2) * \log(2 * sval X) \to \infty$.
        have hsval_inf : Filter.Tendsto (fun X : ℕ => sval X) Filter.atTop Filter.atTop := by
          convert Erdos731.sval_tendsto_atTop using 1;
        exact Filter.tendsto_atTop_add_const_right _ _ ( Filter.Tendsto.atTop_add_atTop hsval_inf <| Filter.Tendsto.const_mul_atTop ( by norm_num ) <| Real.tendsto_log_atTop.comp <| Filter.Tendsto.const_mul_atTop zero_lt_two hsval_inf );
      exact h_tendsto.eventually_ge_atTop 1;
    filter_upwards [ hM_bounds ] with X hX;
    refine' ⟨ _, _, _ ⟩;
    · have h_sqrt_bound : (Nat.sqrt (Nat.floor (Real.exp (t X))) : ℝ) ≤ Real.sqrt (Real.exp (t X)) := by
        exact Real.le_sqrt_of_sq_le ( by exact le_trans ( mod_cast Nat.sqrt_le' _ ) ( Nat.floor_le ( by positivity ) ) );
      rw [ Real.sqrt_eq_rpow, ← Real.exp_mul ] at * ; ring_nf at * ; norm_num at *;
      linarith [ Real.add_one_le_exp ( t X * ( 1 / 2 ) ) ];
    · gcongr;
      rw [ le_div_iff₀ ( Real.log_pos one_lt_two ) ];
      rw [ ← Real.log_rpow zero_lt_two ];
      exact le_trans ( Real.log_le_log ( by positivity ) ( show ( 2 : ℝ ) ^ ( Nat.log 2 ⌊Real.exp ( t X ) ⌋₊ : ℝ ) ≤ ⌊Real.exp ( t X ) ⌋₊ by exact_mod_cast Nat.pow_log_le_self 2 <| Nat.ne_of_gt <| Nat.floor_pos.mpr <| Real.one_le_exp <| by linarith ) ) <| le_trans ( Real.log_le_log ( Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| Real.one_le_exp <| by linarith ) <| Nat.floor_le <| Real.exp_nonneg _ ) <| by norm_num;
    · gcongr;
      rw [ le_div_iff₀ ( Real.log_pos one_lt_two ) ];
      rw [ ← Real.log_rpow zero_lt_two ];
      exact le_trans ( Real.log_le_log ( by positivity ) ( show ( 2 : ℝ ) ^ ( Nat.log 2 ⌊Real.exp ( t X ) ⌋₊ : ℝ ) ≤ ⌊Real.exp ( t X ) ⌋₊ by exact_mod_cast Nat.pow_log_le_self 2 <| Nat.ne_of_gt <| Nat.floor_pos.mpr <| Real.one_le_exp <| by linarith ) ) <| le_trans ( Real.log_le_log ( Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| Real.one_le_exp <| by linarith ) <| Nat.floor_le <| Real.exp_nonneg _ ) <| by norm_num;
  -- We'll use the fact that $2X \geq 2$ to bound the term involving $2X$.
  have h2X_bounds : ∀ᶠ X in Filter.atTop, (2 / 3 : ℝ) ^ (Nat.log (Nat.floor (Real.exp (t X))) (2 * X)) ≤ (2 / 3 : ℝ) ^ ((Ldef X) / (t X) - 1) := by
    have h2X_bounds : ∀ᶠ X in Filter.atTop, Nat.log (Nat.floor (Real.exp (t X))) (2 * X) ≥ (Ldef X) / (t X) - 1 := by
      have h_log_bound : ∀ᶠ X in Filter.atTop, 2 * X < (Nat.floor (Real.exp (t X))) ^ (Nat.log (Nat.floor (Real.exp (t X))) (2 * X) + 1) := by
        have h_log_bound : ∀ᶠ X in Filter.atTop, 1 < Nat.floor (Real.exp (t X)) := by
          have h_log_bound : Filter.Tendsto (fun X : ℕ => Real.exp (t X)) Filter.atTop Filter.atTop := by
            have h_log_bound : Filter.Tendsto (fun X : ℕ => sval X) Filter.atTop Filter.atTop := by
              exact Erdos731.sval_tendsto_atTop.comp tendsto_natCast_atTop_atTop;
            exact Real.tendsto_exp_atTop.comp <| Filter.tendsto_atTop_add_const_right _ _ <| Filter.Tendsto.atTop_add_atTop h_log_bound <| Filter.Tendsto.const_mul_atTop ( by norm_num ) <| Real.tendsto_log_atTop.comp <| Filter.Tendsto.const_mul_atTop zero_lt_two h_log_bound;
          exact h_log_bound.eventually_gt_atTop 2 |> fun h => h.mono fun X hX => Nat.le_floor <| by norm_num; linarith;
        filter_upwards [ h_log_bound ] with X hX using Nat.lt_pow_succ_log_self hX _;
      filter_upwards [ h_log_bound, hM_bounds, Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ⌈Real.exp z⌉₊ ] with X hX₁ hX₂ hX₃ hX₄;
      have h_log_bound : Real.log (2 * X) < (Nat.log (Nat.floor (Real.exp (t X))) (2 * X) + 1) * Real.log (Nat.floor (Real.exp (t X))) := by
        rw [ ← Real.log_rpow, Real.log_lt_log_iff ] <;> norm_cast <;> try positivity;
        · grind;
        · grind +locals;
      have hm : 1 < ⌊Real.exp (t X)⌋₊ := by
        by_contra! hm
        have hpow := Nat.pow_le_pow_left hm
          (Nat.log ⌊Real.exp (t X)⌋₊ (2 * X) + 1)
        rw [one_pow] at hpow
        omega
      have hmR : (1 : ℝ) < (⌊Real.exp (t X)⌋₊ : ℕ) := by exact_mod_cast hm
      have hfloor := Nat.floor_le (Real.exp_nonneg (t X))
      have ht : 0 < t X := Real.one_lt_exp_iff.mp (hmR.trans_le hfloor)
      have hlog_le : Real.log (⌊Real.exp (t X)⌋₊ : ℕ) ≤ t X := by
        simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans hmR) hfloor
      rw [ge_iff_le, sub_le_iff_le_add, div_le_iff₀ ht]
      exact h_log_bound.le.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    filter_upwards [ h2X_bounds ] with X hX using by exact_mod_cast Real.rpow_le_rpow_of_exponent_ge ( by norm_num ) ( by norm_num ) hX;
  -- By combining the bounds, we can show that the original expression is bounded above by a term that tends to zero.
  have h_combined_bounds : ∀ᶠ X in Filter.atTop, (Nat.sqrt (Nat.floor (Real.exp (t X))) + 1) * (Nat.log 2 (Nat.floor (Real.exp (t X))) + 1) * (3 * Nat.log 2 (Nat.floor (Real.exp (t X)))) * (2 / 3 : ℝ) ^ (Nat.log (Nat.floor (Real.exp (t X))) (2 * X)) ≤ (2 * Real.exp (t X / 2)) * (t X / Real.log 2 + 1) * (3 * (t X / Real.log 2)) * (2 / 3 : ℝ) ^ ((Ldef X) / (t X) - 1) := by
    filter_upwards [ hM_bounds, h2X_bounds ] with X hX₁ hX₂;
    gcongr;
    · exact mul_nonneg ( mul_nonneg ( mul_nonneg zero_le_two ( Real.exp_nonneg _ ) ) ( by linarith ) ) ( by linarith );
    · exact mul_nonneg ( mul_nonneg zero_le_two ( Real.exp_nonneg _ ) ) ( by linarith );
    · exact hX₁.1;
    · linarith;
    · linarith;
  -- By definition of $Ldef$, we know that $Ldef X = sval X ^ 2 / Real.log 2$.
  have hLdef : ∀ X : ℕ, X ≥ 1 → Ldef X = sval X ^ 2 / Real.log 2 := by
    exact fun X hX => sval_sq_div_log_two X hX ▸ rfl;
  -- By combining the results, we conclude that the original expression tends to zero.
  have h_final : Filter.Tendsto (fun X : ℕ => 2 * Real.exp (t X / 2) * (t X / Real.log 2 + 1) * (3 * (t X / Real.log 2)) * (2 / 3 : ℝ) ^ ((sval X ^ 2 / Real.log 2) / t X - 1)) Filter.atTop (nhds 0) := by
    have := core_F_tendsto z;
    convert this.comp ( show Filter.Tendsto ( fun X : ℕ => sval X ) Filter.atTop Filter.atTop from sval_tendsto_atTop ) using 2 <;> rfl;
  refine' squeeze_zero_norm' _ h_final;
  filter_upwards [ h_combined_bounds, Filter.eventually_ge_atTop 1 ] with X hX₁ hX₂ ; simp_all +decide [ mul_assoc ];
  rw [ abs_of_nonneg ( by positivity ), abs_of_nonneg ( by positivity ) ] ; aesop

/-
Eventually `⌊𝓕_X e^{-z}⌋ ≤ 2X` and `2 ≤ ⌊𝓕_X e^{-z}⌋`.
-/
lemma eventually_M_bounds (z : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 ≤ ⌊calF (X : ℝ) * Real.exp (-z)⌋₊ ∧ ⌊calF (X : ℝ) * Real.exp (-z)⌋₊ ≤ 2 * X := by
  refine' Filter.eventually_and.mpr ⟨ _, _ ⟩;
  · -- Since `calF X * exp(-z) → ∞` as `X → ∞`, `⌊calF X * exp(-z)⌋₊ → ∞` so eventually `≥ 2`.
    have h_floor_ge_two : Filter.Tendsto (fun X : ℕ => calF (X : ℝ) * Real.exp (-z)) Filter.atTop Filter.atTop := by
      -- Since `calF X` tends to infinity as `X` tends to infinity, multiplying by a positive constant `exp(-z)` preserves the limit.
      have h_calF_inf : Filter.Tendsto (fun X : ℕ => calF X) Filter.atTop Filter.atTop := by
        refine (Real.tendsto_exp_atTop.comp
          ((saddleU_tendsto_atTop 0).comp sval_tendsto_atTop)).congr fun X => ?_
        simpa only [Function.comp_apply, neg_zero, Real.exp_zero, mul_one] using
          (calF_exp_eq X 0).symm
      exact h_calF_inf.atTop_mul_const ( Real.exp_pos _ );
    exact h_floor_ge_two.eventually_ge_atTop 2 |> fun h => h.mono fun x hx => Nat.le_floor <| mod_cast hx;
  · -- To show that `calF X * exp(-z) ≤ 2*X` eventually, use `calF X = exp(u0 X)` and `2*X = exp(Ldef X)`, so it suffices to show eventually `u0 X - z ≤ Ldef X`.
    suffices h_suff : ∀ᶠ X : ℕ in Filter.atTop, (Erdos731.u0 X - z) ≤ Erdos731.Ldef X by
      filter_upwards [ h_suff, Filter.eventually_ge_atTop 1 ] with X hX₁ hX₂;
      refine Nat.floor_le_of_le ?_;
      convert Real.exp_le_exp.mpr hX₁ using 1;
      · unfold calF; rw [ ← Real.exp_add ] ; ring_nf;
      · unfold Ldef; norm_num [ Real.exp_log ( by positivity : 0 < ( 2 * X : ℝ ) ) ] ;
    -- Since `sval X → ∞`, we can set `t = sval X` and consider the limit as `t → ∞`.
    suffices h_tendsto : Filter.Tendsto (fun t : ℝ => t^2 / Erdos731.cval - t - (1/2) * Real.log (2 * t) + z) Filter.atTop Filter.atTop by
      have h_tendsto : Filter.Tendsto (fun X : ℕ => (Erdos731.sval X)^2 / Erdos731.cval - Erdos731.sval X - (1/2) * Real.log (2 * Erdos731.sval X) + z) Filter.atTop Filter.atTop := by
        exact h_tendsto.comp ( Erdos731.sval_tendsto_atTop );
      filter_upwards [ h_tendsto.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1 ] with X hX₁ hX₂;
      rw [ show Ldef X = ( sval X ) ^ 2 / cval by exact sval_sq_div_log_two X hX₂ ▸ rfl ] ; unfold u0 ; norm_num ; linarith;
    -- We'll use the fact that $t^2 / cval$ grows faster than $t$ and $\log(2t)$.
    have h_dominate : Filter.Tendsto (fun t : ℝ => t^2 / Erdos731.cval - t - (1/2) * Real.log (2 * t)) Filter.atTop Filter.atTop := by
      -- We can factor out $t^2$ from the expression $t^2 / cval - t - (1/2) * log(2t)$.
      suffices h_factor : Filter.Tendsto (fun t : ℝ => t^2 * (1 / Erdos731.cval - 1 / t - (1/2) * Real.log (2 * t) / t^2)) Filter.atTop Filter.atTop by
        refine h_factor.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with t ht using by simp [ ht.ne', sq, mul_sub, mul_assoc, mul_comm, div_eq_mul_inv ] );
      -- We'll use the fact that $1 / cval - 1 / t - (1 / 2) * \log (2 * t) / t^2$ tends to $1 / cval$ as $t$ tends to infinity.
      have h_lim : Filter.Tendsto (fun t : ℝ => 1 / Erdos731.cval - 1 / t - (1 / 2) * Real.log (2 * t) / t^2) Filter.atTop (nhds (1 / Erdos731.cval)) := by
        -- We'll use the fact that $\frac{\log(2t)}{t^2}$ tends to $0$ as $t$ tends to infinity.
        have h_log : Filter.Tendsto (fun t : ℝ => Real.log (2 * t) / t^2) Filter.atTop (nhds 0) := by
          refine' squeeze_zero_norm' _ _;
          exacts [ fun x => 2 / x, Filter.eventually_atTop.mpr ⟨ 2, fun x hx => by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.log_nonneg ( by linarith ) ) ( sq_nonneg _ ) ) ] ; rw [ div_le_div_iff₀ ] <;> nlinarith [ Real.log_le_sub_one_of_pos ( by linarith : 0 < 2 * x ) ] ⟩, tendsto_const_nhds.div_atTop Filter.tendsto_id ];
        simpa [ mul_div_assoc ] using Filter.Tendsto.sub ( tendsto_const_nhds.sub ( tendsto_inv_atTop_zero ) ) ( h_log.const_mul _ );
      apply Filter.Tendsto.atTop_mul_pos;
      exacts [ show 0 < 1 / Erdos731.cval by exact one_div_pos.mpr ( Real.log_pos one_lt_two ), by norm_num, h_lim ];
    exact Filter.tendsto_atTop_add_const_right _ _ h_dominate

/-- **`prop:higher-powers`.**  The higher-prime-power layers contribute
`O(e^{-2z})` to the first moment (with absolute constant `D = 1`). -/
theorem higher_powers_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in Filter.atTop,
        ∑ q ∈ (primePowersUpTo ⌊calF (X : ℝ) * Real.exp (-z)⌋₊).filter (fun q => ¬ q.Prime),
            PP X {n | ¬ (q ∣ B n)} ≤ D * Real.exp (-2 * z) := by
  refine ⟨1, one_pos, fun z hz => ?_⟩
  have hpos : (0 : ℝ) < 1 * Real.exp (-2 * z) := by positivity
  filter_upwards [(higher_powers_majorant_tendsto_zero z).eventually (ge_mem_nhds hpos),
      eventually_M_bounds z, Filter.eventually_ge_atTop 1] with X hlim hMb hX1
  refine le_trans (higher_powers_sum_le X _ hX1 hMb.1 hMb.2) ?_
  simpa using hlim

/-- **Conjunct (1) of `MesoscopicMoments` is unconditional.**  Combining
`firstMoment_conjunct1_of_higherPowers` (front (D) reduction) with the now-proved
`higher_powers_bound`. -/
theorem firstMoment_conjunct1 :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧
          eventAle (calF (X : ℝ) * Real.exp (-z)) ⊆ {n | 1 ≤ g n} ∧
          avg X g ≤ c₂ * Real.exp (-2 * z) :=
  firstMoment_conjunct1_of_higherPowers higher_powers_bound

end Erdos731
end

-- === Erdos731.MesoscopicStrip ===
section
/-!
# The remaining hypothesis after front (D): only the strip variance

With front (D) complete (`firstMoment_conjunct1`, the first-moment / Markov input
of `MesoscopicMoments`, now proved **unconditionally**), the hypothesis
`MesoscopicMoments` needed for `thm:main` reduces to just its strip-variance
conjuncts (2) and (3) — the Paley–Zygmund and Chebyshev inputs of
`thm:strip-variance`.

This file records that reduction:

* `StripVarianceMoments` — conjuncts (2), (3) of `MesoscopicMoments` alone.
* `mesoscopicMoments_of_stripVariance : StripVarianceMoments → MesoscopicMoments`
  — supplying the first-moment conjunct (1) from `firstMoment_conjunct1`.
* `mesoscopic_of_stripVariance : StripVarianceMoments → MesoscopicTailBounds`.

Thus the *entire* remaining analytic obligation of the paper is now precisely the
moving-base strip-variance theorem (front (A)), which in turn rests on the sharp
additive large sieve (front (C)).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- The strip-variance moment inputs alone (conjuncts (2), (3) of
`MesoscopicMoments`): the Paley–Zygmund minorant `S` and the Chebyshev minorant
`T` of `thm:strip-variance`. -/
def StripVarianceMoments : Prop :=
  ∃ c₁ c₃ : ℝ, 0 < c₁ ∧ 0 < c₃ ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧
          {n | 0 < S n} ⊆ eventAle (calF X * Real.exp (-z)) ∧
          0 < avg X (fun n => (S n) ^ 2) ∧
          c₁ * Real.exp (-2 * z) ≤ (avg X S) ^ 2 / avg X (fun n => (S n) ^ 2)) ∧
      (∃ (T : ℕ → ℝ) (M : ℝ), M ≠ 0 ∧
          eventAgt (calF X * Real.exp z) ⊆ {n | T n = 0} ∧
          avg X (fun n => (T n - M) ^ 2) / M ^ 2 ≤ c₃ * Real.exp (-2 * z))

/-- **The first-moment conjunct is no longer a hypothesis.**  `MesoscopicMoments`
follows from just the strip-variance conjuncts, since its first-moment conjunct
(1) is now the proved `firstMoment_conjunct1`. -/
theorem mesoscopicMoments_of_stripVariance (h : StripVarianceMoments) :
    MesoscopicMoments := by
  obtain ⟨c₁, c₃, hc₁, hc₃, hstrip⟩ := h
  obtain ⟨c₂, hc₂, hfm⟩ := firstMoment_conjunct1
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hfm z hz
  obtain ⟨X₂, hX₂⟩ := hstrip z hz
  refine ⟨max X₁ X₂, fun X hX hX1 => ?_⟩
  exact ⟨hX₁ X (le_trans (le_max_left _ _) hX) hX1,
    (hX₂ X (le_trans (le_max_right _ _) hX) hX1).1,
    (hX₂ X (le_trans (le_max_right _ _) hX) hX1).2⟩

/-- **The mesoscopic tail bounds from the strip variance alone.**  Combining the
now-unconditional first-moment layer with the strip-variance conjuncts yields
`MesoscopicTailBounds`. -/
theorem mesoscopic_of_stripVariance (h : StripVarianceMoments) :
    MesoscopicTailBounds :=
  mesoscopic_of_moments (mesoscopicMoments_of_stripVariance h)

end Erdos731
end
