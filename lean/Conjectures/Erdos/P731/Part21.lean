import Mathlib
import Conjectures.Erdos.P731.Part06
import Conjectures.Erdos.P731.Part13
import Conjectures.Erdos.P731.Part19
import Conjectures.Erdos.P731.Part20

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.FirstMomentPigeonhole ===
section
/-!
# Pigeonhole per-prime-power bound (front (D), toward `prop:higher-powers`)

The binomial carry-word bound `PP_missing_primepow_le_sharp` is sharp but its
aggregation over prime powers requires controlling truncated binomial sums.  For
the aggregation it is cleaner to use a *pigeonhole* form of the carry-word bound
with a purely geometric right-hand side.

If `p^k ∤ B n` then `n` has fewer than `k` 'large' base-`p` digits.  Split the
first `k·w` digit positions (`w = ⌊d_p / k⌋`) into `k` consecutive windows of
length `w`.  By pigeonhole some window contains no large digit, i.e. all `w`
digits of `(n / p^{i w}) mod p^w` are small.  Counting residues with a fixed
small window, and taking the union over the `k` windows, gives

  `ℙ_X(p^k ∤ B) ≤ k · 3 · ((p+1)/2)^w / p^w ≤ 3 k (2/3)^w`.

The exponent `w = ⌊d_p/k⌋` satisfies a *uniform* lower bound `w ≥ L / log M − 2`
over all prime powers `p^k ≤ M` with `k ≥ 2`, which is what makes the aggregate
sum small.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- Predicate: all `w` base-`p` digits of the window `(n / p^a) mod p^w` are
small (`2 d < p`). -/
def windowSmall (p a w n : ℕ) : Prop :=
  ∀ d ∈ Nat.digits p ((n / p ^ a) % p ^ w), 2 * d < p

/-
**Window residue count.**  The number of residues `r < p^(a+w)` whose window
`(r / p^a) mod p^w` has all small digits is `p^a · ((p+1)/2)^w`.
-/
lemma card_window_small {p : ℕ} (hp : 2 ≤ p) (a w : ℕ) :
    ((Finset.range (p ^ (a + w))).filter
        (fun r => ∀ d ∈ Nat.digits p ((r / p ^ a) % p ^ w), 2 * d < p)).card
      = p ^ a * ((p + 1) / 2) ^ w := by
  -- The set of numbers in the interval [0, p^(a+w)) where the digits of (r/p^a) mod p^w are all less than p/2 can be partitioned into p^a groups, each corresponding to a lower-status digit.
  have h_partition : Finset.filter (fun r => ∀ d ∈ Nat.digits p ((r / p ^ a) % p ^ w), 2 * d < p) (Finset.range (p ^ (a + w))) = Finset.biUnion (Finset.range (p ^ a)) (fun lo => Finset.image (fun m => lo + p ^ a * m) (Finset.filter (fun m => ∀ d ∈ Nat.digits p m, 2 * d < p) (Finset.range (p ^ w)))) := by
    ext r
    simp;
    constructor <;> intro h;
    · refine' ⟨ r % p ^ a, Nat.mod_lt _ ( pow_pos ( zero_lt_two.trans_le hp ) _ ), r / p ^ a, ⟨ Nat.div_lt_of_lt_mul <| by rw [ pow_add ] at h; linarith, _ ⟩, _ ⟩;
      · by_cases h₂ : r / p ^ a < p ^ w;
        · simpa [ Nat.mod_eq_of_lt h₂ ] using h.2;
        · exact False.elim <| h₂ <| Nat.div_lt_of_lt_mul <| by rw [ pow_add ] at h; linarith;
      · rw [ Nat.mod_add_div ];
    · obtain ⟨ lo, hlo, m, ⟨ hm, hm' ⟩, rfl ⟩ := h;
      rw [ Nat.add_mul_div_left _ _ ( by positivity ) ];
      rw [ Nat.div_eq_of_lt hlo ] ; simp_all +decide [ pow_add ];
      exact ⟨ by nlinarith, by rwa [ Nat.mod_eq_of_lt hm ] ⟩;
  rw [ h_partition, Finset.card_biUnion ];
  · rw [ Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ fun x y hxy => by nlinarith [ pow_pos ( zero_lt_two.trans_le hp ) a ] ] ; norm_num [ Erdos731.restricted_digit_card p hp ];
  · intros lo hlo lo' hlo' hlo'; simp_all +decide [ Finset.disjoint_left ] ;
    intro a x hx hx' hx'' y hy hy' hy''; contrapose! hlo'; nlinarith [ show x = y by nlinarith ] ;

/-
**Window density bound.**  For a block `[X,2X)` with `X ≥ 1` and offsets with
`p^(a+w) ≤ 2X`, the block probability that the window `(n/p^a) mod p^w` is all
small is at most `3 · ((p+1)/2)^w / p^w`.
-/
lemma PP_window_small_le (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    (a w : ℕ) (haw : p ^ (a + w) ≤ 2 * X) :
    PP X {n | windowSmall p a w n}
      ≤ 3 * ((((p + 1) / 2) ^ w : ℕ) : ℝ) / ((p ^ w : ℕ) : ℝ) := by
  -- Let T be the set of numbers in [X, 2X) whose window is all small.
  set T := Finset.filter (fun n => ∀ d ∈ Nat.digits p ((n / p ^ a) % p ^ w), 2 * d < p) (Finset.Ico X (2 * X));
  -- Cardinality bound: `T.card ≤ (p^a * ((p+1)/2)^w) * (X / p^(a+w) + 1)`.
  have h_card : T.card ≤ (p ^ a * ((p + 1) / 2) ^ w) * (X / p ^ (a + w) + 1) := by
    -- T is contained in the union of admissible residues modulo p^(a+w).
    have hT_subset : T ⊆ Finset.biUnion (Finset.filter (fun r => ∀ d ∈ Nat.digits p ((r / p ^ a) % p ^ w), 2 * d < p) (Finset.range (p ^ (a + w)))) (fun r => Finset.filter (fun n => n % p ^ (a + w) = r) (Finset.Ico X (2 * X))) := by
      intro n hn; simp_all +decide ;
      refine' ⟨ ⟨ Nat.mod_lt _ ( pow_pos hp.pos _ ), _ ⟩, Finset.mem_Ico.mp ( Finset.mem_filter.mp hn |>.1 ) ⟩;
      convert Finset.mem_filter.mp hn |>.2 using 2;
      rw [ ← Nat.mod_add_div n ( p ^ ( a + w ) ) ] ; simp +decide [ Nat.pow_add] ;
      norm_num [ Nat.add_mul_div_left, Nat.mul_assoc, Nat.mul_div_assoc, hp.pos ];
    refine le_trans ( Finset.card_le_card hT_subset ) ?_;
    refine' le_trans ( Finset.card_biUnion_le ) _;
    refine' le_trans ( Finset.sum_le_sum fun x hx => show Finset.card _ ≤ X / p ^ ( a + w ) + 1 from _ ) _;
    · convert count_residue_in_block X ( p ^ ( a + w ) ) x ( Nat.one_le_pow _ _ hp.pos ) using 1;
    · have := card_window_small ( show 2 ≤ p from hp.two_le ) a w; simp_all +decide [ Finset.sum_const] ;
  -- Then `PP X {n | windowSmall p a w n} = (T.card : ℝ) / X`.
  have h_pp : PP X {n | windowSmall p a w n} = (T.card : ℝ) / X := by
    unfold PP;
    rw [ ← Set.ncard_coe_finset ] ; congr ; aesop;
  rw [ h_pp, div_le_div_iff₀ ] <;> norm_cast;
  · refine le_trans ( Nat.mul_le_mul_right _ h_card ) ?_;
    rw [ pow_add ] at *;
    nlinarith [ Nat.div_mul_le_self X ( p ^ a * p ^ w ), show 0 < ( ( p + 1 ) / 2 ) ^ w by exact pow_pos ( Nat.div_pos ( by linarith only [ hp.two_le ] ) zero_lt_two ) _, show p ^ a * p ^ w > 0 by exact mul_pos ( pow_pos hp.pos _ ) ( pow_pos hp.pos _ ) ];
  · exact pow_pos hp.pos _

/-
**Pigeonhole containment.**  If `p^k ∤ B n` (with `1 ≤ k`) then some one of
the `k` windows `(n / p^{i w}) mod p^w`, `i < k`, has all small digits.
-/
lemma missing_primepow_window {p : ℕ} (hp : p.Prime) {k w : ℕ} (_hk : 1 ≤ k)
    {n : ℕ} (h : ¬ p ^ k ∣ B n) :
    ∃ i < k, windowSmall p (i * w) w n := by
  by_contra h_contra; push_neg at h_contra; (
  -- By assumption, there exists a large digit in each window.
  have h_large_digit : ∀ i < k, ∃ j < w, isLargeDigit p ((Nat.digits p n).getD (i * w + j) 0) := by
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j < w, isLargeDigit p ((Nat.digits p ((n / p ^ (i * w)) % p ^ w)).getD j 0) := by
      contrapose! h_contra;
      use i, hi; unfold windowSmall; simp_all +decide [ isLargeDigit ] ;
      intro d hd; specialize h_contra ( List.idxOf d ( Nat.digits p ( n / p ^ ( i * w ) % p ^ w ) ) ) ( List.idxOf_lt_length_iff.mpr hd |> LT.lt.trans_le <| by
        exact (Nat.digits_length_le_iff hp.one_lt _).2
          (Nat.mod_lt _ (pow_pos hp.pos _))) ; simp_all +decide ;
    have h_digit_eq : ∀ t < w, ((Nat.digits p ((n / p ^ (i * w)) % p ^ w)).getD t 0) = ((Nat.digits p n).getD (i * w + t) 0) := by
      intros t ht; rw [ Nat.getD_digits, Nat.getD_digits ] ;
      · have h_digit_eq : ((n / p ^ (i * w)) % p ^ w) / p ^ t = (n / p ^ (i * w)) / p ^ t % p ^ (w - t) := by
          have h_digit_eq : ∀ x : ℕ, x % p ^ w / p ^ t = x / p ^ t % p ^ (w - t) := by
            intro x; rw [ ← Nat.mod_add_div x ( p ^ w ) ] ; simp +decide ;
            rw [ show p ^ w = p ^ t * p ^ ( w - t ) by rw [ ← pow_add, Nat.add_sub_of_le ht.le ] ] ;
            norm_num [ Nat.add_mul_div_left, Nat.mul_assoc, hp.pos ];
            rw [ Nat.mod_eq_of_lt ( Nat.div_lt_of_lt_mul <| by nlinarith [ Nat.mod_lt x ( show p ^ t * p ^ ( w - t ) > 0 by exact mul_pos ( pow_pos hp.pos _ ) ( pow_pos hp.pos _ ) ), pow_pos hp.pos t, pow_pos hp.pos ( w - t ) ] ) ];
          apply h_digit_eq;
        rw [ h_digit_eq, Nat.mod_mod_of_dvd _ ( dvd_pow_self _ ( Nat.sub_ne_zero_of_lt ht ) ) ] ; ring_nf;
        rw [ Nat.div_div_eq_div_mul ];
      · exact hp.two_le;
      · exact hp.two_le;
    exact ⟨ j, hj.1, h_digit_eq j hj.1 ▸ hj.2 ⟩;
  -- By assumption, there are at least `k` large digits in the digit list of `n`.
  have h_count_large : (Finset.filter (fun j => isLargeDigit p ((Nat.digits p n).getD j 0)) (Finset.range (k * w))).card ≥ k := by
    choose! f hf using h_large_digit; have := hf; simp_all +decide ;
    refine' le_trans _ ( Finset.card_mono <| show Finset.image ( fun i => i * w + f i ) ( Finset.range k ) ⊆ Finset.filter ( fun j => isLargeDigit p ( ( p.digits n )[j]?.getD 0 ) = true ) ( Finset.range ( k * w ) ) from _ );
    · rw [ Finset.card_image_of_injOn ] <;> norm_num [ Function.Injective ];
      exact fun i hi j hj hij => by nlinarith [ this i hi, this j hj ] ;
    · exact Finset.image_subset_iff.mpr fun i hi => Finset.mem_filter.mpr ⟨ Finset.mem_range.mpr ( by nlinarith [ Finset.mem_range.mp hi, this i ( Finset.mem_range.mp hi ) ] ), hf i ( Finset.mem_range.mp hi ) ⟩;
  -- By assumption, there are at least `k` large digits in the digit list of `n`, contradicting `large_digit_count_le_padicVal`.
  have h_contradiction : (Nat.digits p n).countP (isLargeDigit p) ≥ k := by
    refine le_trans h_count_large ?_;
    have h_count_large : (Finset.filter (fun j => isLargeDigit p ((Nat.digits p n).getD j 0)) (Finset.range (Nat.digits p n).length)).card = (Nat.digits p n).countP (isLargeDigit p) := by
      induction ( Nat.digits p n ) <;> simp_all +decide;
      rw [ Finset.card_filter ];
      rw [ Finset.sum_range_succ' ] ; aesop;
    refine' h_count_large ▸ Finset.card_mono _;
    intro j hj; simp_all +decide ;
    contrapose! hj; simp_all +decide ;
    unfold isLargeDigit; aesop;
  have h_contradiction : multiplicity p (B n) ≥ k := by
    exact le_trans h_contradiction ( large_digit_count_le_padicVal hp n );
  have h_contradiction : p ^ k ∣ B n := by
    haveI := Fact.mk hp
    exact (multiplicity_dvd_iff k (B n)).mpr (Or.inr h_contradiction)

  contradiction);

/-
**Pigeonhole per-prime-power bound.**  For a prime `p`, block `[X,2X)` with
`X ≥ 1`, `1 ≤ k`, and window length `w` with `p^(k*w) ≤ 2X`,

  `ℙ_X(p^k ∤ B) ≤ k · (3 · ((p+1)/2)^w / p^w)`.
-/
theorem PP_missing_primepow_pigeonhole (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    {k w : ℕ} (hk : 1 ≤ k) (hkw : p ^ (k * w) ≤ 2 * X) :
    PP X {n | ¬ (p ^ k ∣ B n)}
      ≤ (k : ℝ) * (3 * ((((p + 1) / 2) ^ w : ℕ) : ℝ) / ((p ^ w : ℕ) : ℝ)) := by
  convert le_trans _ ( Finset.sum_le_sum fun i hi => PP_window_small_le X hX hp ( i * w ) w ?_ ) using 1;
  rw [ Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc ];
  · refine le_trans ( PP_mono X ?_ ) ( PP_biUnion_le X ( Finset.range k ) _ );
    intro n hn; obtain ⟨ i, hi, hi' ⟩ := missing_primepow_window hp hk hn; exact Set.mem_iUnion₂.mpr ⟨ i, Finset.mem_range.mpr hi, hi' ⟩ ;
  · exact le_trans ( pow_le_pow_right₀ hp.one_lt.le ( by nlinarith [ Finset.mem_range.mp hi ] ) ) hkw

end Erdos731
end

-- === Erdos731.FirstMomentPrimeMean ===
section
/-!
# The prime-layer first-moment upper bound (`lem:prime-mean`, `eq:prime-mean-upper`)

This file assembles the saddle-point summation of `lem:prime-mean`
(arXiv:2606.29062).  Writing `S(u) = ∑_{p ≤ e^u} 2^{-⌊L/log p⌋}` (the geometric
weight arising from the sharp per-prime carry bound), the paper shows

  `S(u) ≪ 2^{-⌊L/u⌋} · e^u / u`.

The proof partitions the primes by *digit depth* `j = ⌊L/log p⌋ ∈ [D, J]` with
`D = ⌊L/u⌋`, `J = ⌊L/log 2⌋`:

* `saddle_sum_reindex` reindexes `S(u)` as `∑_{j=D}^{J} 2^{-j} · N_j`, where
  `N_j` is the number of primes of depth `j`;
* the depth-`D` term is bounded via the uniform Chebyshev bound
  `primeCounting_le_uniform` (`N_D ≤ π(e^u) ≤ C e^u/u`);
* the tail `j ≥ D+1` is bounded by `prime_depth_count_le` and then dominated
  geometrically by `saddle_tail_geom` and `saddle_first_term_bound`.
-/

namespace Erdos731

open Nat Finset Real

/-
The geometric weight sum over primes, partitioned by digit depth
`j = ⌊L/log p⌋ ∈ [⌊L/u⌋, ⌊L/log 2⌋]`.  Since the summand `2^{-⌊L/log p⌋}` depends
on `p` only through its depth, the sum over primes `p ≤ e^u` equals the
depth-indexed sum `∑_j 2^{-j} · N_j`.
-/
theorem saddle_sum_reindex (L u : ℝ) (hL : 0 < L) :
    ∑ p ∈ (Finset.range (⌊Real.exp u⌋₊ + 1)).filter Nat.Prime,
        (2 : ℝ) ^ (-(⌊L / Real.log (p : ℝ)⌋₊ : ℝ))
      = ∑ j ∈ Finset.Icc (⌊L / u⌋₊) (⌊L / Real.log 2⌋₊),
          (2 : ℝ) ^ (-(j : ℝ)) *
            (((Finset.range (⌊Real.exp u⌋₊ + 1)).filter
              (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = j)).card : ℝ) := by
  rw [ show ( Finset.filter Nat.Prime ( Finset.range ( ⌊Real.exp u⌋₊ + 1 ) ) ) = Finset.biUnion ( Finset.Icc ⌊L / u⌋₊ ⌊L / Real.log 2⌋₊ ) ( fun j => Finset.filter ( fun p : ℕ => Nat.Prime p ∧ ⌊L / Real.log p⌋₊ = j ) ( Finset.range ( ⌊Real.exp u⌋₊ + 1 ) ) ) from ?_ ];
  · rw [ Finset.sum_biUnion ];
    · refine' Finset.sum_congr rfl fun j hj => _;
      rw [ Finset.sum_congr rfl fun x hx => by rw [ Finset.mem_filter.mp hx |>.2.2 ] ] ; norm_num [ mul_comm ];
    · exact fun i hi j hj hij => Finset.disjoint_left.mpr fun x hx₁ hx₂ => hij <| by aesop;
  · ext; simp [Finset.mem_biUnion, Finset.mem_filter];
    intro ha₁ ha₂; constructor <;> gcongr;
    · exact Real.log_pos <| Nat.one_lt_cast.mpr ha₂.one_lt;
    · exact Real.log_le_iff_le_exp ( Nat.cast_pos.mpr ha₂.pos ) |>.2 ( Nat.floor_le ( Real.exp_nonneg u ) |> le_trans ( Nat.cast_le.mpr ha₁ ) );
    · exact_mod_cast ha₂.two_le

/-
**Prime-layer first-moment upper bound** (`eq:prime-mean-upper`).  There is an
absolute constant `C > 0` such that, for all `1 ≤ u ≤ L` with digit depth
`D = ⌊L/u⌋ ≥ 4`, the geometric-weight prime sum satisfies

  `∑_{p ≤ e^u} 2^{-⌊L/log p⌋} ≤ C · 2^{-D} · e^u / u`.
-/
theorem prime_mean_saddle_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ L u : ℝ, 1 ≤ u → u ≤ L → 4 ≤ ⌊L / u⌋₊ →
      ∑ p ∈ (Finset.range (⌊Real.exp u⌋₊ + 1)).filter Nat.Prime,
          (2 : ℝ) ^ (-(⌊L / Real.log (p : ℝ)⌋₊ : ℝ))
        ≤ C * ((2 : ℝ) ^ (-(⌊L / u⌋₊ : ℝ)) * Real.exp u / u) := by
  -- Apply the Prime Number Theorem to obtain a constant C.
  obtain ⟨C, hCpos, hC⟩ := primeCounting_le_uniform;
  refine' ⟨ ( 7 / 2 ) * C, by positivity, fun L u hu1 huL hD4 => _ ⟩;
  -- Apply the saddle_sum_reindex theorem to rewrite the sum.
  have h_sum_reindex : ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊Real.exp u⌋₊ + 1)), (2 : ℝ) ^ (-(⌊L / Real.log (p : ℝ)⌋₊ : ℝ)) = ∑ j ∈ Finset.Icc (⌊L / u⌋₊) (⌊L / Real.log 2⌋₊), (2 : ℝ) ^ (-(j : ℝ)) * ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = j) (Finset.range (⌊Real.exp u⌋₊ + 1))).card : ℝ) := by
    convert saddle_sum_reindex L u ( by linarith ) using 1;
  -- Bound the bottom term.
  have h_bottom : (2 : ℝ) ^ (-(⌊L / u⌋₊ : ℝ)) * ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = ⌊L / u⌋₊) (Finset.range (⌊Real.exp u⌋₊ + 1))).card : ℝ) ≤ C * (2 : ℝ) ^ (-(⌊L / u⌋₊ : ℝ)) * Real.exp u / u := by
    have h_card_le : ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = ⌊L / u⌋₊) (Finset.range (⌊Real.exp u⌋₊ + 1))).card : ℝ) ≤ C * (Real.exp u / Real.log (Real.exp u)) := by
      refine' le_trans _ ( hC ( Real.exp u ) _ );
      · rw [ Nat.primeCounting ];
        rw [ Nat.primeCounting', Nat.count_eq_card_filter_range ];
        exact_mod_cast Finset.card_mono <| fun x hx => by aesop;
      · linarith [ Real.add_one_le_exp u ];
    convert mul_le_mul_of_nonneg_left h_card_le ( Real.rpow_nonneg zero_le_two ( -⌊L / u⌋₊ : ℝ ) ) using 1 ; norm_num ; ring;
  -- Bound the tail term.
  have h_tail : ∑ j ∈ Finset.Icc (⌊L / u⌋₊ + 1) (⌊L / Real.log 2⌋₊), (2 : ℝ) ^ (-(j : ℝ)) * ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = j) (Finset.range (⌊Real.exp u⌋₊ + 1))).card : ℝ) ≤ (5 / 2) * C * (2 : ℝ) ^ (-(⌊L / u⌋₊ : ℝ)) * Real.exp u / u := by
    have h_tail : ∑ j ∈ Finset.Icc (⌊L / u⌋₊ + 1) (⌊L / Real.log 2⌋₊), (2 : ℝ) ^ (-(j : ℝ)) * ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = j) (Finset.range (⌊Real.exp u⌋₊ + 1))).card : ℝ) ≤ C * ∑ j ∈ Finset.Icc (⌊L / u⌋₊ + 1) (⌊L / Real.log 2⌋₊), (2 : ℝ) ^ (-(j : ℝ)) * ((j : ℝ) / L) * Real.exp (L / (j : ℝ)) := by
      have h_tail : ∀ j ∈ Finset.Icc (⌊L / u⌋₊ + 1) (⌊L / Real.log 2⌋₊), ((Finset.filter (fun p => Nat.Prime p ∧ ⌊L / Real.log (p : ℝ)⌋₊ = j) (Finset.range (⌊Real.exp u⌋₊ + 1))).card : ℝ) ≤ C * ((j : ℝ) / L) * Real.exp (L / (j : ℝ)) := by
        intros j hj;
        convert prime_depth_count_le L ( by linarith ) C hC j ( ⌊Real.exp u⌋₊ + 1 ) ( by linarith [ Finset.mem_Icc.mp hj ] ) _ using 1;
        rw [ le_div_iff₀ ] <;> norm_num at *;
        · rw [ Nat.le_floor_iff ( div_nonneg ( by linarith ) ( Real.log_nonneg one_le_two ) ) ] at hj ; rw [ le_div_iff₀ ( Real.log_pos one_lt_two ) ] at hj ; nlinarith [ Real.log_pos one_lt_two, Real.log_le_sub_one_of_pos zero_lt_two ] ;
        · grind;
      rw [ Finset.mul_sum _ _ _ ];
      exact Finset.sum_le_sum fun x hx => by nlinarith only [ h_tail x hx, show ( 0 : ℝ ) ≤ 2 ^ ( -x : ℝ ) by positivity ] ;
    refine le_trans h_tail ?_;
    refine le_trans ( mul_le_mul_of_nonneg_left ( saddle_tail_geom L ( by linarith ) ⌊L / u⌋₊ ⌊L / Real.log 2⌋₊ ( by linarith ) ) hCpos.le ) ?_;
    have := saddle_first_term_bound L u hu1 huL; norm_num [ Real.rpow_add, Real.rpow_neg ] at *; ring_nf at *; nlinarith;
  convert add_le_add h_bottom h_tail using 1;
  · erw [ h_sum_reindex, Finset.sum_Ico_eq_sub _ ];
    · erw [ Finset.sum_Ico_eq_sub _ _ ] <;> norm_num [ Finset.sum_range_succ ];
      · ring;
      · gcongr;
        · linarith [hu1, huL]
        · exact le_trans ( Real.log_two_lt_d9.le ) ( by norm_num; linarith );
    · exact Nat.le_succ_of_le ( Nat.floor_mono <| div_le_div_of_nonneg_left ( by linarith ) ( by positivity ) <| by linarith [ Real.log_le_sub_one_of_pos zero_lt_two ] );
  · ring

end Erdos731
end

-- === Erdos731.StripTerminalQConclusion ===
section
/-!
# Vanishing of the full terminal scalar with leading energy

This is the limit form of `eq:terminal-small` with the actual leading factor
`q_d ≤ 2^{-(d-1)}` retained.
-/

namespace Erdos731.TerminalQConclusion

open Filter Topology

/-
The complete terminal scalar tends to zero.
-/
theorem q_terminal_tendsto (α C : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (q L E : ℕ → ℝ)
    (hq0 : ∀ n, 0 ≤ q n)
    (hq : ∀ n, q n ≤ (2 : ℝ) ^ (-((n : ℝ))))
    (hE : ∀ n, |L n - Real.log 2 * ((n : ℝ) + 1) ^ 2| ≤ E n)
    (hEC : ∀ n, E n ≤ C * ((n : ℝ) + 1 + α)) :
    Tendsto (fun n : ℕ =>
      q n * ((Real.exp (L n / ((n : ℝ) + 1 + α))) ^ ((n : ℝ) + 2) /
        (Real.exp (L n) * ((n : ℝ) + 1)))) atTop (nhds 0) := by
  convert Erdos731.TerminalConclusion.dominated_terminal_tendsto ( α * Real.log 2 ) ( C + Real.log 2 - α * Real.log 2 ) ( by positivity ) _ _ _ using 1;
  · exact fun n => mul_nonneg ( hq0 n ) ( div_nonneg ( Real.rpow_nonneg ( Real.exp_nonneg _ ) _ ) ( mul_nonneg ( Real.exp_nonneg _ ) ( by positivity ) ) );
  · intro n
    have := Erdos731.TerminalQBound.q_terminal_le (q n) (L n) (n + 1) α (E n) C (by
    simpa using hq n) (by
    linarith) (by
    linarith) (by
    linarith) (by
    exact hE n) (by
    exact hEC n);
    convert this using 1 <;> ring_nf;
    rw [show C + Real.log 2 - Real.log 2 * α - Real.log 2 * α * n =
      (C - Real.log 2 * α - Real.log 2 * α * n) + Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring

/-
The square root of the complete terminal scalar also tends to zero, exactly
as required in `eq:terminal-L2`.
-/
theorem sqrt_q_terminal_tendsto (α C : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (q L E : ℕ → ℝ)
    (hq0 : ∀ n, 0 ≤ q n)
    (hq : ∀ n, q n ≤ (2 : ℝ) ^ (-((n : ℝ))))
    (hE : ∀ n, |L n - Real.log 2 * ((n : ℝ) + 1) ^ 2| ≤ E n)
    (hEC : ∀ n, E n ≤ C * ((n : ℝ) + 1 + α)) :
    Tendsto (fun n : ℕ => Real.sqrt
      (q n * ((Real.exp (L n / ((n : ℝ) + 1 + α))) ^ ((n : ℝ) + 2) /
        (Real.exp (L n) * ((n : ℝ) + 1))))) atTop (nhds 0) := by
  convert Filter.Tendsto.sqrt ( q_terminal_tendsto α C hα0 hα1 q L E hq0 _ hE hEC ) using 2;
  · norm_num;
  · assumption

end Erdos731.TerminalQConclusion
end

-- === Erdos731.StripPacketCompletion ===
section
/-!
# Completion of the aggregate packet estimate

This module isolates the final Hilbert-space bookkeeping after the Fourier
modes have been divided into nonterminal, terminal, and truncation-error pieces.
It preserves cancellation inside each packet family and turns three
`O(√M)` bounds into the `O(M)` variance budget consumed by
`StripAggregateData`.
-/

namespace Erdos731

/-
Three packet families, each bounded in block `L²` by a constant times
`√M`, give the corresponding bound for their sum.
-/
theorem aggregate_l2_of_three_packets
    (X : ℕ) (M C₁ C₂ C₃ : ℝ) (f F₁ F₂ F₃ : ℕ → ℝ)
    (hf : ∀ n, f n = F₁ n + F₂ n + F₃ n)
    (h₁ : l2X X F₁ ≤ C₁ * Real.sqrt M)
    (h₂ : l2X X F₂ ≤ C₂ * Real.sqrt M)
    (h₃ : l2X X F₃ ≤ C₃ * Real.sqrt M) :
    l2X X f ≤ (C₁ + C₂ + C₃) * Real.sqrt M := by
  convert le_trans ( l2X_add_le X ( fun n => F₁ n + F₂ n ) F₃ ) _ using 1;
  · exact congr_arg _ ( funext hf );
  · linarith [ l2X_add_le X F₁ F₂ ]

/-
Squaring the completed packet norm gives the variance-scale budget.
-/
theorem aggregate_packet_square_le
    (X : ℕ) (M C₁ C₂ C₃ : ℝ) (f F₁ F₂ F₃ : ℕ → ℝ)
    (hM : 0 ≤ M)
    (hf : ∀ n, f n = F₁ n + F₂ n + F₃ n)
    (h₁ : l2X X F₁ ≤ C₁ * Real.sqrt M)
    (h₂ : l2X X F₂ ≤ C₂ * Real.sqrt M)
    (h₃ : l2X X F₃ ≤ C₃ * Real.sqrt M) :
    (l2X X f) ^ 2 ≤ (C₁ + C₂ + C₃) ^ 2 * M := by
  convert pow_le_pow_left₀ ( l2X_nonneg X f ) ( aggregate_l2_of_three_packets X M C₁ C₂ C₃ f F₁ F₂ F₃ hf h₁ h₂ h₃ ) 2 using 1 ; ring_nf ; norm_num [ hM ]

/-
Ready-to-use existential budget: the sum of nonterminal, terminal and
truncation constants supplies a nonnegative `B` satisfying both conclusions
required by an aggregate strip witness.
-/
theorem exists_packet_budget
    (X : ℕ) (M C₁ C₂ C₃ : ℝ) (f F₁ F₂ F₃ : ℕ → ℝ)
    (hM : 0 ≤ M)
    (hf : ∀ n, f n = F₁ n + F₂ n + F₃ n)
    (h₁ : l2X X F₁ ≤ C₁ * Real.sqrt M)
    (h₂ : l2X X F₂ ≤ C₂ * Real.sqrt M)
    (h₃ : l2X X F₃ ≤ C₃ * Real.sqrt M) :
    ∃ B : ℝ, l2X X f ≤ B ∧ B ^ 2 ≤ (C₁ + C₂ + C₃) ^ 2 * M := by
  refine' ⟨ ( C₁ + C₂ + C₃ ) * Real.sqrt M, _, _ ⟩;
  · convert aggregate_l2_of_three_packets X M C₁ C₂ C₃ f F₁ F₂ F₃ hf h₁ h₂ h₃ using 1;
  · rw [ mul_pow, Real.sq_sqrt hM ]

/-
Full truncation-and-packet bridge.  A packet estimate for the truncated
Fourier sum, together with `O(√M)` truncation and center errors, yields the
aggregate concrete strip estimate with an explicit constant.
-/
theorem concrete_centered_l2_of_packet
    (X : ℕ) (hX : 1 ≤ X) (M Cpacket Ctrunc Ccenter : ℝ)
    {ι : Type*} (P : Finset ι) (w W : ι → ℕ → ℝ) (mu a : ι → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i ∈ P, ∀ n ∈ Finset.Ico X (2 * X),
      |w i n - W i n| ≤ δ)
    (hpacket : l2X X (fun n =>
      (∑ i ∈ P, W i n) - ∑ i ∈ P, a i) ≤ Cpacket * Real.sqrt M)
    (htrunc : (P.card : ℝ) * δ ≤ Ctrunc * Real.sqrt M)
    (hcenter : |(∑ i ∈ P, a i) - ∑ i ∈ P, mu i|
      ≤ Ccenter * Real.sqrt M) :
    l2X X (fun n => (∑ i ∈ P, w i n) - ∑ i ∈ P, mu i) ≤
      (Cpacket + Ctrunc + Ccenter) * Real.sqrt M := by
  refine' le_trans _ ( _ : Cpacket * Real.sqrt M + P.card * δ + |∑ i ∈ P, a i - ∑ i ∈ P, mu i| ≤ ( Cpacket + Ctrunc + Ccenter ) * Real.sqrt M );
  · convert aggregate_centered_truncation_l2 X hX P w W mu a δ _ hδ hclose _;
    exact hpacket;
  · linarith

/-
Squared variance-scale form of `concrete_centered_l2_of_packet`.
-/
theorem concrete_centered_square_le_of_packet
    (X : ℕ) (hX : 1 ≤ X) (M Cpacket Ctrunc Ccenter : ℝ)
    {ι : Type*} (P : Finset ι) (w W : ι → ℕ → ℝ) (mu a : ι → ℝ)
    (δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hclose : ∀ i ∈ P, ∀ n ∈ Finset.Ico X (2 * X),
      |w i n - W i n| ≤ δ)
    (hpacket : l2X X (fun n =>
      (∑ i ∈ P, W i n) - ∑ i ∈ P, a i) ≤ Cpacket * Real.sqrt M)
    (htrunc : (P.card : ℝ) * δ ≤ Ctrunc * Real.sqrt M)
    (hcenter : |(∑ i ∈ P, a i) - ∑ i ∈ P, mu i|
      ≤ Ccenter * Real.sqrt M) :
    (l2X X (fun n => (∑ i ∈ P, w i n) - ∑ i ∈ P, mu i)) ^ 2 ≤
      (Cpacket + Ctrunc + Ccenter) ^ 2 * M := by
  have := @concrete_centered_l2_of_packet X hX M Cpacket Ctrunc Ccenter ι P w W mu a δ hδ hclose hpacket htrunc hcenter;
  convert pow_le_pow_left₀ ( l2X_nonneg _ _ ) this 2 using 1 ; rw [ mul_pow, Real.sq_sqrt hM ]

end Erdos731
end
