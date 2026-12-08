import Mathlib
import Conjectures.Erdos.P731.Part16
import Conjectures.Erdos.P731.Part17

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripBlockPacketL2 ===
section
/-!
# Block `L²` bound for a window packet (`eq:block-L2`)

Combining the dyadic-block multiplicity large sieve `largeSieve_block_mult` with
the block `L²` seminorm `l2X`, this file records the `L²(ℙ_X)` bound for a single
window packet used in the packet-energy assembly of the strip variance theorem
(arXiv:2606.29062, `sec:strip`, `eq:block-L2`):

  `‖∑_i c_i e(n θ_i)‖_{2,X} ≤ √(𝓡(1+2π)) · √(∑_i |c_i|²)`,

whenever the frequencies lie in a common window of width `< 1/2` and every
`X⁻¹`-arc contains at most `𝓡` of them.
-/

namespace Erdos731

open scoped BigOperators
open Erdos731.LargeSieve

/-
**`eq:block-L2`.**  The block `L²` seminorm of a window packet exponential sum
is controlled by its coefficient energy via the multiplicity large sieve.
-/
theorem packet_l2X_le (X : ℕ) (hX : 1 ≤ X) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (cc : ι → ℂ) (R : ℕ) (hR : 1 ≤ R)
    (c w : ℝ) (hw : w < 1 / 2) (hmem : ∀ i, c ≤ θ i ∧ θ i < c + w)
    (harc : ∀ a : ℝ,
      (Finset.univ.filter (fun i => a ≤ θ i ∧ θ i < a + (1 / (X : ℝ)))).card ≤ R) :
    l2X X (fun n => ‖∑ i, cc i * e ((n : ℝ) * θ i)‖)
      ≤ Real.sqrt ((R : ℝ) * (1 + 2 * Real.pi)) * Real.sqrt (∑ i, ‖cc i‖ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (R : ℝ) * (1 + 2 * Real.pi))]
  unfold l2X
  apply Real.sqrt_le_sqrt
  simpa only [avg, one_div, div_eq_inv_mul, mul_one] using
    largeSieve_block_mult X hX θ cc R hR c w hw hmem harc


/-
Centered-arc variant of `packet_l2X_le`.  Incidence estimates are often
naturally stated using `|θ-target| ≤ (2X)⁻¹`; this implication converts them to
the half-open windows required by the coloring argument.
-/
theorem packet_l2X_le_of_centered_arc (X : ℕ) (hX : 1 ≤ X)
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) (cc : ι → ℂ)
    (R : ℕ) (hR : 1 ≤ R) (c w : ℝ) (hw : w < 1 / 2)
    (hmem : ∀ i, c ≤ θ i ∧ θ i < c + w)
    (harc : ∀ target : ℝ,
      (Finset.univ.filter (fun i =>
        |θ i - target| ≤ 1 / (2 * (X : ℝ)))).card ≤ R) :
    l2X X (fun n => ‖∑ i, cc i * e ((n : ℝ) * θ i)‖)
      ≤ Real.sqrt ((R : ℝ) * (1 + 2 * Real.pi)) *
        Real.sqrt (∑ i, ‖cc i‖ ^ 2) := by
  refine' packet_l2X_le X hX θ cc R hR c w hw hmem _;
  intro a
  specialize harc (a + 1 / (2 * X));
  refine' le_trans ( Finset.card_le_card _ ) harc;
  intro i hi
  simp [abs_le] at *;
  constructor <;> norm_num at * <;> linarith

end Erdos731
end

-- === Erdos731.StripPrimeFinset ===
section
/-!
# The concrete finite strip of primes

This file turns the prime-counting asymptotic for the moving interval
`(P₋,P₊]` into statements about the actual `Finset` used by the strip counter.
It is the finite-set bridge between `lem:strip-prime-count` and the concrete
counter `Sd`.
-/

namespace Erdos731

open Filter Topology

/-- Primes in the natural interval `(lo,hi]`. -/
def primesIoc (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ioc lo hi).filter Nat.Prime

lemma mem_primesIoc {lo hi p : ℕ} :
    p ∈ primesIoc lo hi ↔ lo < p ∧ p ≤ hi ∧ p.Prime := by
      unfold primesIoc; aesop;

lemma primesIoc_card (lo hi : ℕ) (hlohi : lo ≤ hi) :
    (primesIoc lo hi).card = Nat.primeCounting hi - Nat.primeCounting lo := by
      have h_prime_counting_eq : Nat.primeCounting hi = Finset.card (Finset.filter Nat.Prime (Finset.range (hi + 1))) ∧ Nat.primeCounting lo = Finset.card (Finset.filter Nat.Prime (Finset.range (lo + 1))) := by
        constructor <;> rw [ Nat.primeCounting ]; all_goals rw [ Nat.primeCounting', Nat.count_eq_card_filter_range ];
      rw [ h_prime_counting_eq.1, h_prime_counting_eq.2, Nat.sub_eq_of_eq_add ];
      rw [ ← Finset.card_union_of_disjoint ];
      · congr with x ; simp +decide [ primesIoc ];
        grind;
      · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by linarith [ Finset.mem_Ioc.mp ( Finset.mem_filter.mp hx₁ |>.1 ), Finset.mem_range.mp ( Finset.mem_filter.mp hx₂ |>.1 ) ] ;

/-- The concrete strip-prime finset at the exact saddle parametrization
`L = (log 2)d²`. -/
noncomputable def stripPrimeFinset (α β d : ℝ) : Finset ℕ :=
  primesIoc
    ⌊StripParameters.Pminus (Real.log 2 * d ^ 2) d β⌋₊
    ⌊StripParameters.Pplus (Real.log 2 * d ^ 2) d α⌋₊

lemma mem_stripPrimeFinset {α β d : ℝ} {p : ℕ} :
    p ∈ stripPrimeFinset α β d ↔
      ⌊StripParameters.Pminus (Real.log 2 * d ^ 2) d β⌋₊ < p ∧
      p ≤ ⌊StripParameters.Pplus (Real.log 2 * d ^ 2) d α⌋₊ ∧ p.Prime := by
  exact mem_primesIoc

/-
Every member of the concrete strip is prime.
-/
lemma stripPrimeFinset_prime {α β d : ℝ} {p : ℕ}
    (hp : p ∈ stripPrimeFinset α β d) : p.Prime := by
      exact mem_stripPrimeFinset.mp hp |>.2.2

/-
The natural-floor definition still gives the strict real lower endpoint.
-/
lemma stripPrimeFinset_gt_Pminus {α β d : ℝ} {p : ℕ}
    (hp : p ∈ stripPrimeFinset α β d) :
    StripParameters.Pminus (Real.log 2 * d ^ 2) d β < p := by
      refine' lt_of_lt_of_le ( Nat.lt_of_floor_lt <| _ ) ( Nat.cast_le.mpr <| Finset.mem_Ioc.mp ( Finset.mem_filter.mp hp |>.1 ) |>.1 );
      exact Nat.lt_succ_self _

/-
Members of the concrete strip lie below the real upper endpoint.
-/
lemma stripPrimeFinset_le_Pplus {α β d : ℝ} {p : ℕ}
    (hp : p ∈ stripPrimeFinset α β d) :
    (p : ℝ) ≤ StripParameters.Pplus (Real.log 2 * d ^ 2) d α := by
      obtain ⟨hp₁, hp₂⟩ := mem_stripPrimeFinset.mp hp;
      convert Nat.floor_le _ |> le_trans ( Nat.cast_le.mpr hp₂.1 ) using 1;
      exact Real.exp_nonneg _

/-
Hence each strip prime has logarithm between the endpoint exponents.
-/
lemma stripPrimeFinset_log_bounds {α β d : ℝ} {p : ℕ}
    (hp : p ∈ stripPrimeFinset α β d) :
    Real.log 2 * d ^ 2 / (d + β) < Real.log p ∧
      Real.log p ≤ Real.log 2 * d ^ 2 / (d + α) := by
        constructor <;> have := stripPrimeFinset_gt_Pminus hp <;> have := stripPrimeFinset_le_Pplus hp <;> simp_all +decide [ StripParameters.Pplus, StripParameters.Pminus ];
        · simpa using Real.log_lt_log ( by positivity ) ‹Real.exp ( Real.log 2 * d ^ 2 / ( d + β ) ) < p›;
        · simpa using Real.log_le_log ( Nat.cast_pos.mpr <| Nat.Prime.pos <| stripPrimeFinset_prime hp ) this

lemma strip_floor_endpoints_eventually_ordered (α β : ℝ) (hαβ : α < β) :
    ∀ᶠ d : ℝ in atTop,
      ⌊StripParameters.Pminus (Real.log 2 * d ^ 2) d β⌋₊ ≤
        ⌊StripParameters.Pplus (Real.log 2 * d ^ 2) d α⌋₊ := by
          refine' Filter.eventually_atTop.mpr ⟨ Max.max ( |α| + 1 ) ( |β| + 1 ), fun d hd ↦ _ ⟩ ; simp_all +decide [ StripParameters.Pplus, StripParameters.Pminus ];
          exact Nat.floor_mono <| Real.exp_le_exp.mpr <| by rw [ div_le_div_iff₀ ] <;> nlinarith [ abs_le.mp ( show |α| ≤ d - 1 by linarith ), abs_le.mp ( show |β| ≤ d - 1 by linarith ), Real.log_nonneg one_le_two, mul_nonneg ( Real.log_nonneg one_le_two ) ( sq_nonneg d ) ] ;

/-
`lem:strip-prime-count`, now for the actual finite strip of primes.
-/
theorem stripPrimeFinset_card_tendsto (α β : ℝ) (hαβ : α < β) :
    Tendsto
      (fun d : ℝ =>
        let Pp := StripParameters.Pplus (Real.log 2 * d ^ 2) d α
        ((stripPrimeFinset α β d).card : ℝ) * Real.log Pp / Pp)
      atTop (𝓝 (1 - (2 : ℝ) ^ (-(β - α)))) := by
        refine' Filter.Tendsto.congr' _ ( strip_primeCounting_tendsto α β hαβ );
        filter_upwards [ strip_floor_endpoints_eventually_ordered α β hαβ ] with d hd;
        rw [ show stripPrimeFinset α β d = primesIoc ⌊StripParameters.Pminus ( Real.log 2 * d ^ 2 ) d β⌋₊ ⌊StripParameters.Pplus ( Real.log 2 * d ^ 2 ) d α⌋₊ from rfl, primesIoc_card ];
        · rw [ Nat.cast_sub ];
          exact Nat.monotone_primeCounting hd;
        · exact hd

/-
The limiting strip density is strictly positive.
-/
lemma strip_prime_density_pos (α β : ℝ) (hαβ : α < β) :
    0 < 1 - (2 : ℝ) ^ (-(β - α)) := by
      exact sub_pos_of_lt ( by rw [ Real.rpow_lt_one_iff ] <;> norm_num ; linarith )

/-
Eventually the concrete strip is nonempty.
-/
theorem stripPrimeFinset_eventually_nonempty (α β : ℝ) (hαβ : α < β) :
    ∀ᶠ d : ℝ in atTop, (stripPrimeFinset α β d).Nonempty := by
      have := stripPrimeFinset_card_tendsto α β hαβ;
      filter_upwards [ this.eventually ( lt_mem_nhds <| show 0 < 1 - 2 ^ ( - ( β - α ) ) by exact sub_pos_of_lt <| by rw [ Real.rpow_lt_one_iff_of_pos ] <;> norm_num ; linarith ), Filter.eventually_gt_atTop 0 ] with d hd hd';
      contrapose! hd; aesop

/-
A quantitative eventual lower bound for the number of strip primes.
-/
theorem stripPrimeFinset_eventually_card_lower (α β : ℝ) (hαβ : α < β) :
    ∀ᶠ d : ℝ in atTop,
      (1 / 2) * (1 - (2 : ℝ) ^ (-(β - α))) *
          StripParameters.Pplus (Real.log 2 * d ^ 2) d α /
            Real.log (StripParameters.Pplus (Real.log 2 * d ^ 2) d α)
        ≤ ((stripPrimeFinset α β d).card : ℝ) := by
          have h_card_lower_bound : ∀ᶠ d in atTop, (stripPrimeFinset α β d).card * Real.log (StripParameters.Pplus (Real.log 2 * d ^ 2) d α) / StripParameters.Pplus (Real.log 2 * d ^ 2) d α ≥ (1 - 2 ^ (-(β - α))) / 2 := by
            have := stripPrimeFinset_card_tendsto α β hαβ;
            exact this.eventually ( le_mem_nhds <| half_lt_self <| sub_pos.mpr <| by rw [ Real.rpow_lt_one_iff_of_pos ] <;> norm_num ; linarith );
          filter_upwards [ h_card_lower_bound, Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( -α ) ] with d hd₁ hd₂ hd₃;
          rw [ ge_iff_le, le_div_iff₀ ] at hd₁;
          · rw [ div_le_iff₀ ( Real.log_pos <| by exact lt_of_le_of_lt ( by norm_num ) ( Real.exp_lt_exp.mpr <| show ( Real.log 2 * d ^ 2 ) / ( d + α ) > 0 from div_pos ( mul_pos ( Real.log_pos one_lt_two ) ( sq_pos_of_pos hd₂ ) ) ( by linarith ) ) ) ] ; linarith;
          · exact Real.exp_pos _

/-
A quantitative eventual upper bound for the number of strip primes.
-/
theorem stripPrimeFinset_eventually_card_upper (α β : ℝ) (hαβ : α < β) :
    ∀ᶠ d : ℝ in atTop,
      ((stripPrimeFinset α β d).card : ℝ) ≤
        (3 / 2) * (1 - (2 : ℝ) ^ (-(β - α))) *
          StripParameters.Pplus (Real.log 2 * d ^ 2) d α /
            Real.log (StripParameters.Pplus (Real.log 2 * d ^ 2) d α) := by
              have h_upper_bound : ∀ᶠ d in atTop, ((stripPrimeFinset α β d).card : ℝ) * Real.log (StripParameters.Pplus (Real.log 2 * d ^ 2) d α) /StripParameters.Pplus (Real.log 2 * d ^ 2) d α ≤ (3 / 2) * (1 - 2 ^ (-(β - α))) := by
                convert Tendsto.eventually ( stripPrimeFinset_card_tendsto α β hαβ ) ( ge_mem_nhds ( show 1 - 2 ^ ( - ( β - α ) ) < 3 / 2 * ( 1 - 2 ^ ( - ( β - α ) ) ) from lt_mul_of_one_lt_left ( by linarith [ show ( 2 : ℝ ) ^ ( - ( β - α ) ) < 1 by exact lt_of_lt_of_le ( Real.rpow_lt_rpow_of_exponent_lt one_lt_two ( neg_lt_zero.mpr ( sub_pos.mpr hαβ ) ) ) ( by norm_num ) ] ) ( by norm_num ) ) ) using 1;
              filter_upwards [ h_upper_bound, Filter.eventually_gt_atTop ( |α| + 1 ) ] with d hd hd';
              rw [ le_div_iff₀ ( Real.log_pos <| ?_ ) ];
              · rwa [ div_le_iff₀ ( by exact Real.exp_pos _ ) ] at hd;
              · exact lt_of_le_of_lt ( by norm_num ) ( Real.exp_lt_exp.mpr ( div_pos ( mul_pos ( Real.log_pos one_lt_two ) ( sq_pos_of_pos ( by linarith [ abs_nonneg α ] ) ) ) ( by linarith [ abs_lt.mp ( show |α| < d by linarith ) ] ) ) )

end Erdos731
end

-- === Erdos731.FirstMomentCarryWord ===
section
/-!
# The general carry-word bound `lem:carry-word` for `k ≥ 2` (front (D))

`FirstMomentSharp.lean` proves the sharp per-prime density bound
(`PP_missing_prime_le_sharp`, the `k = 1` carry-word count): the block
probability that a prime `p` fails to divide `B n` is at most `3 ρ_p^m`.

This file generalizes that count to prime *powers* `p^k` (`k ≥ 2`), the content
of the paper's Proposition `prop:higher-powers`.  By Kummer's theorem the
`p`-adic valuation of `B n` equals the number of carries when doubling `n` in
base `p`, and every base-`p` digit `a` of `n` with `p ≤ 2a` (a 'large digit')
forces a carry.  Hence `p^k ∤ B n` (i.e. fewer than `k` carries) implies `n` has
fewer than `k` large base-`p` digits.  Counting residues mod `p^m` with fewer
than `k` large digits, and intersecting a block `[X,2X)` of length `X`, gives the
general carry-word bound

  `ℙ_X(p^k ∤ B) ≤ 3 · (∑_{j<k} C(m,j)) · ((p+1)/2)^m / p^m`   (`p^m ≤ 2X`).

* `large_digit_count_le_padicVal` — every large digit forces a carry:
  `count large digits ≤ v_p(B n)` (Legendre / Kummer).
* `countP_large_digits_mod_le` — the large-digit count of `n mod p^m` is at most
  that of `n` (digit leading).
* `card_countP_lt_le` — the carry-word count: the number of residues `r < p^m`
  with fewer than `k` large digits is `≤ (∑_{j<k} C(m,j)) · ((p+1)/2)^m`.
* `PP_missing_primepow_le_sharp` — the assembled per-prime-power bound.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- The 'large digit' test: a base-`p` digit `d` with `p ≤ 2 d`, i.e. `d ≥ ⌈p/2⌉`.
Such a digit forces a carry when doubling in base `p`. -/
def isLargeDigit (p d : ℕ) : Bool := decide (p ≤ 2 * d)

/-
**Every large digit forces a carry (Legendre/Kummer).**  The number of
base-`p` digits `a` of `n` with `p ≤ 2 a` is at most the `p`-adic valuation of
`B n = (2n choose n)`, which counts the carries when doubling `n` in base `p`.
-/
lemma large_digit_count_le_padicVal {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.digits p n).countP (isLargeDigit p) ≤ multiplicity p (B n) := by
  by_cases hn : n = 0 <;> simp_all +decide [ Erdos731.B_eq_choose ];
  haveI := Fact.mk hp; rw [ multiplicity_choose ] ;
  any_goals exact Nat.lt_succ_self _;
  · -- Each large digit in the base-p representation of n corresponds to a carry when doubling n.
    have h_large_digit_carry : ∀ j < (Nat.digits p n).length, isLargeDigit p ((Nat.digits p n).getD j 0) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
      intro j hj h_large_digit
      have h_digit : (Nat.digits p n).getD j 0 = n / p ^ j % p := by
        have h_digit : ∀ (n : ℕ) (j : ℕ), (Nat.digits p n).getD j 0 = n / p ^ j % p := by
          intro n j; induction' j with j ih generalizing n <;> simp +decide [ Nat.pow_succ', ← Nat.div_div_eq_div_mul ] ;
          · rcases p with ( _ | _ | p ) <;> rcases n with ( _ | _ | n ) <;> simp_all +decide [ Nat.mod_eq_of_lt ];
          · rcases p with ( _ | _ | p ) <;> rcases n with ( _ | _ | n ) <;> simp_all +decide [ Nat.div_div_eq_div_mul ];
        apply h_digit;
      have h_mod : n % p ^ (j + 1) = (n / p ^ j % p) * p ^ j + n % p ^ j := by
        conv_lhs => rw [ ← Nat.mod_add_div n ( p ^ j ) ];
        rw [ show p ^ ( j + 1 ) = p ^ j * p by ring, Nat.add_mod, Nat.mul_mod_mul_left ] ; norm_num [ Nat.mod_eq_of_lt hp.one_lt ] ; ring_nf;
        rw [ Nat.mod_eq_of_lt ];
        nlinarith [ Nat.mod_lt ( n / p ^ j ) hp.pos, Nat.mod_lt n ( pow_pos hp.pos j ), pow_pos hp.pos j ];
      simp_all +decide [ isLargeDigit ];
      rw [ pow_succ' ] ; nlinarith [ Nat.zero_le ( n % p ^ j ), Nat.mod_lt ( n / p ^ j ) hp.pos, pow_pos hp.pos j ];
    -- By definition of `isLargeDigit`, the set of indices `j` where `isLargeDigit p ((Nat.digits p n).getD j 0)` holds is a subset of the set of indices `i` where `p ^ i ≤ 2 * (n % p ^ i)`.
    have h_subset : Finset.image (fun j => j + 1) (Finset.filter (fun j => isLargeDigit p ((Nat.digits p n).getD j 0)) (Finset.range (Nat.digits p n).length)) ⊆ Finset.filter (fun i => p ^ i ≤ 2 * (n % p ^ i)) (Finset.Ico 1 (Nat.log p (n + n) + 1)) := by
      simp_all +decide [ Finset.subset_iff ];
      rintro x j hj₁ hj₂ rfl; refine' ⟨ ⟨ Nat.succ_pos _, _ ⟩, h_large_digit_carry j hj₁ hj₂ ⟩ ; refine' Nat.le_log_of_pow_le hp.one_lt _ ;
      contrapose! h_large_digit_carry;
      exact ⟨ j, hj₁, hj₂, by rw [ Nat.mod_eq_of_lt ] <;> linarith ⟩;
    convert Finset.card_le_card h_subset using 1;
    · rw [ Finset.card_image_of_injective _ fun x y hxy => by simpa using hxy ];
      induction ( Nat.digits p n ) <;> simp_all +decide [ List.countP_cons ];
      rw [ Finset.card_filter, Finset.card_filter ];
      rw [ Finset.sum_range_succ' ] ; aesop;
    · norm_num [ two_mul, Nat.add_mod ];
  · grind

/-
**The large-digit count is monotone under reduction mod `p^m`.**  The digits
of `n mod p^m` are a leading of those of `n` (up to trailing zeros, which are not
large), so the large-digit count can only decrease.
-/
lemma countP_large_digits_mod_le {p : ℕ} (hp : 2 ≤ p) (m n : ℕ) :
    (Nat.digits p (n % p ^ m)).countP (isLargeDigit p)
      ≤ (Nat.digits p n).countP (isLargeDigit p) := by
  induction' m with m ih generalizing n;
  · norm_num [ Nat.mod_one ];
  · rcases p with ( _ | _ | p ) <;> simp_all +decide [ Nat.pow_succ'];
    by_cases hn : n % (p + 1 + 1) = 0;
    · cases n <;> simp_all +decide;
      convert ih ( ( ‹_› + 1 ) / ( p + 1 + 1 ) ) using 1;
      · rw [← Nat.dvd_iff_mod_eq_zero] at hn
        obtain ⟨k, hk⟩ := hn
        simp_all +decide [Nat.mul_mod_mul_left]
        cases h : k % (p + 1 + 1) ^ m <;> simp_all +decide
        unfold isLargeDigit
        aesop
      · simp [isLargeDigit]
    · rw [ Nat.digits_def' ] <;> norm_num;
      · rw [ show n % ( ( p + 1 + 1 ) * ( p + 1 + 1 ) ^ m ) / ( p + 1 + 1 ) = n / ( p + 1 + 1 ) % ( p + 1 + 1 ) ^ m from ?_ ];
        · cases n <;> simp_all +decide [ List.countP_cons ];
        · rw [ ← Nat.mod_add_div n ( ( p + 1 + 1 ) * ( p + 1 + 1 ) ^ m ) ];
          norm_num [ Nat.add_mul_div_left, Nat.mul_assoc, Nat.mul_div_assoc ];
          norm_num [ Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt ];
          rw [ Nat.mod_eq_of_lt ( Nat.div_lt_of_lt_mul <| by nlinarith [ Nat.mod_lt n ( by positivity : 0 < ( p + 1 + 1 ) * ( p + 1 + 1 ) ^ m ), pow_pos ( by positivity : 0 < p + 1 + 1 ) m ] ) ];
      · exact Nat.pos_of_ne_zero fun h => hn <| Nat.mod_eq_zero_of_dvd <| dvd_trans ( dvd_mul_right _ _ ) <| Nat.dvd_of_mod_eq_zero h

/-
**The carry-word count (`lem:carry-word`, general `k`).**  The number of
residues `r < p^m` whose base-`p` expansion has fewer than `k` large digits is at
most `(∑_{j<k} C(m,j)) · ((p+1)/2)^m`.  (Exactly
`∑_{j<k} C(m,j)·((p-1-... )/2)^j·((p+1)/2)^{m-j}`, bounded by replacing the number
of large digit values with the larger `(p+1)/2`.)
-/
lemma card_countP_lt_le {p : ℕ} (hp : 2 ≤ p) (m k : ℕ) :
    ((Finset.range (p ^ m)).filter
        (fun r => (Nat.digits p r).countP (isLargeDigit p) < k)).card
      ≤ (∑ j ∈ Finset.range k, Nat.choose m j) * ((p + 1) / 2) ^ m := by
  induction' m with m ih generalizing k <;> simp_all +decide [ Nat.pow_succ' ];
  · rcases k with ( _ | _ | k ) <;> simp +decide [ Finset.filter_singleton, Finset.sum_range_succ' ];
  · -- Split the sum into two parts: one for large digits and one for small digits.
    have h_split : (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k) (Finset.range (p * p ^ m))).card ≤ (∑ d ∈ Finset.range p, (if isLargeDigit p d then 1 else 0) * (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k - 1) (Finset.range (p ^ m))).card) + (∑ d ∈ Finset.range p, (if ¬isLargeDigit p d then 1 else 0) * (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k) (Finset.range (p ^ m))).card) := by
      have h_split : Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k) (Finset.range (p * p ^ m)) ⊆ Finset.biUnion (Finset.range p) (fun d => Finset.image (fun r => d + p * r) (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k - (if isLargeDigit p d then 1 else 0)) (Finset.range (p ^ m)))) := by
        intro r hr; simp_all +decide [ Finset.mem_biUnion, Finset.mem_image ] ;
        refine' ⟨ r % p, Nat.mod_lt _ ( by positivity ), r / p, ⟨ Nat.div_lt_of_lt_mul <| by linarith, _ ⟩, Nat.mod_add_div _ _ ⟩;
        cases r <;> simp_all +decide [ Nat.div_eq_of_lt ];
        · unfold isLargeDigit; aesop;
        · split_ifs <;> simp_all +decide;
          exact lt_tsub_iff_right.mpr hr.2;
      refine le_trans ( Finset.card_le_card h_split ) ?_;
      refine' le_trans ( Finset.card_biUnion_le ) _;
      rw [ ← Finset.sum_add_distrib ] ; refine' Finset.sum_le_sum fun x hx => _ ; split_ifs <;> simp_all +decide ;
      · exact Finset.card_image_le;
      · exact Finset.card_image_le;
    -- Apply the induction hypothesis to each part of the split sum.
    have h_ind : (∑ d ∈ Finset.range p, (if isLargeDigit p d then 1 else 0) * (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k - 1) (Finset.range (p ^ m))).card) ≤ ((p + 1) / 2) * (∑ j ∈ Finset.range (k - 1), Nat.choose m j) * ((p + 1) / 2) ^ m := by
      have h_ind : (∑ d ∈ Finset.range p, (if isLargeDigit p d then 1 else 0)) ≤ (p + 1) / 2 := by
        simp +decide [ isLargeDigit ];
        rw [ show Finset.filter ( fun x => p ≤ 2 * x ) ( Finset.range p ) = Finset.Icc ( ( p + 1 ) / 2 ) ( p - 1 ) from ?_, Nat.card_Icc ];
        · omega;
        · grind;
      simp_all +decide [ Finset.sum_ite ];
      simpa only [ mul_assoc ] using Nat.mul_le_mul h_ind ( ih _ );
    have h_ind2 : (∑ d ∈ Finset.range p, (if ¬isLargeDigit p d then 1 else 0) * (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k) (Finset.range (p ^ m))).card) ≤ ((p + 1) / 2) * (∑ j ∈ Finset.range k, Nat.choose m j) * ((p + 1) / 2) ^ m := by
      have h_ind2 : (∑ d ∈ Finset.range p, (if ¬isLargeDigit p d then 1 else 0)) ≤ (p + 1) / 2 := by
        simp +decide [ isLargeDigit ];
        rw [ show Finset.filter ( fun x => 2 * x < p ) ( Finset.range p ) = Finset.range ( ( p + 1 ) / 2 ) from Finset.ext fun x => by norm_num; omega ] ; norm_num;
      simp_all +decide [ Finset.sum_ite ];
      simpa only [ mul_assoc ] using Nat.mul_le_mul h_ind2 ( ih k );
    rcases k with ( _ | k ) <;> simp_all +decide [ Nat.choose_succ_succ, Finset.sum_range_succ' ];
    convert le_trans h_split ( add_le_add h_ind h_ind2 ) using 1 ; norm_num [ Finset.sum_add_distrib, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _ ] ; ring

/-
**The general carry-word per-prime-power bound (`prop:higher-powers`).**  For
a prime `p`, a block `[X,2X)` with `X ≥ 1`, an exponent `k`, and any `m` with
`p^m ≤ 2X`, the block probability that `p^k ∤ B n` is at most
`3 · (∑_{j<k} C(m,j)) · ((p+1)/2)^m / p^m`.
-/
theorem PP_missing_primepow_le_sharp (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    (k m : ℕ) (hm : p ^ m ≤ 2 * X) :
    PP X {n | ¬ (p ^ k ∣ B n)}
      ≤ 3 * (((∑ j ∈ Finset.range k, Nat.choose m j) : ℕ) : ℝ)
          * ((((p + 1) / 2) ^ m : ℕ) : ℝ) / ((p ^ m : ℕ) : ℝ) := by
  unfold PP;
  rw [ div_le_div_iff₀ ] <;> norm_cast;
  · -- Let $T := (Finset.Ico X (2*X)).filter (fun n => ¬ (p^k ∣ B n))$.
    set T := (Finset.Ico X (2 * X)).filter (fun n => ¬ (p ^ k ∣ B n));
    -- By definition of $T$, we know that $T \subseteq \bigcup_{r \in \text{admissible}} \{n \in [X, 2X) \mid n \equiv r \pmod{p^m}\}$.
    have hT_subset : T ⊆ Finset.biUnion (Finset.filter (fun r => (Nat.digits p r).countP (isLargeDigit p) < k) (Finset.range (p ^ m))) (fun r => Finset.filter (fun n => n % p ^ m = r) (Finset.Ico X (2 * X))) := by
      intro n hn; simp_all +decide ;
      refine' ⟨ ⟨ Nat.mod_lt _ ( pow_pos hp.pos _ ), _ ⟩, Finset.mem_Ico.mp ( Finset.mem_filter.mp hn |>.1 ) ⟩;
      refine' lt_of_le_of_lt ( countP_large_digits_mod_le hp.two_le m n ) _;
      refine' lt_of_le_of_lt ( large_digit_count_le_padicVal hp n ) _;
      haveI := Fact.mk hp; rw [ ← Nat.factorization_def ] ;
      · exact lt_of_not_ge fun h => Finset.mem_filter.mp hn |>.2 <| Nat.dvd_trans ( pow_dvd_pow _ h ) <| Nat.ordProj_dvd _ _;
      · exact hp;
    -- Therefore, $|T| \leq \sum_{r \in \text{admissible}} | \{n \in [X, 2X) \mid n \equiv r \pmod{p^m}\} |$.
    have hT_card : T.card ≤ (∑ j ∈ Finset.range k, Nat.choose m j) * ((p + 1) / 2) ^ m * (X / p ^ m + 1) := by
      refine le_trans ( Finset.card_le_card hT_subset ) ?_;
      refine' le_trans ( Finset.card_biUnion_le ) _;
      refine' le_trans ( Finset.sum_le_sum fun x hx => show Finset.card _ ≤ X / p ^ m + 1 from _ ) _;
      · convert count_residue_in_block X ( p ^ m ) x ( Nat.one_le_pow _ _ hp.pos ) using 1;
      · simp +zetaDelta at *;
        convert card_countP_lt_le hp.two_le m k using 1;
    rw [ show { n : ℕ | ¬p ^ k ∣ B n } ∩ Set.Ico X ( 2 * X ) = T by ext; aesop ] ; rw [ Set.ncard_coe_finset ] ; nlinarith [ Nat.div_mul_le_self X ( p ^ m ), pow_pos hp.pos m, show 0 ≤ ( ∑ j ∈ Finset.range k, m.choose j ) * ( ( p + 1 ) / 2 ) ^ m by exact Nat.zero_le _ ] ;
  · exact pow_pos hp.pos _

end Erdos731
end

-- === Erdos731.FirstMomentGeom ===
section
/-!
# Glue for front (D): from the sharp `3 ρ_p^m` bound to the geometric `2^{-m}` weight

The sharp per-prime bound `PP_missing_prime_le_sharp` gives, for an odd prime `p`
and any `m` with `p^m ≤ 2X`,

  `ℙ_X(p ∤ B) ≤ 3 · ((p+1)/2)^m / p^m = 3 ρ_p^m`,   where `ρ_p = (p+1)/(2p)`.

The saddle-point summation (`prime_mean_lower_edge`) is stated for the *geometric*
weight `2^{-m}`.  The bridge between the two is the paper's observation
(`lem:prime-mean`) that

  `ρ_p^m = 2^{-m} (1 + 1/p)^m ≤ 2 · 2^{-m}`   whenever `m ≤ p · log 2`,

since `(1 + 1/p)^m ≤ e^{m/p} ≤ e^{log 2} = 2`.  This file proves that reduction
(`rho_pow_le_two_geom`) and combines it with the sharp bound to get the clean
geometric per-prime estimate `PP_missing_prime_geom`:

  `ℙ_X(p ∤ B) ≤ 6 · 2^{-m}`.

This is exactly the per-prime input the saddle summation consumes.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**The `ρ → 2^{-m}` reduction (`lem:prime-mean`).**  For an odd prime `p` and
any exponent `m` with `m ≤ p · log 2`, the sharp weight `3 ρ_p^m` is dominated by
the geometric weight `6 · 2^{-m}`.  The key step is `(1 + 1/p)^m ≤ e^{m/p} ≤ 2`.
-/
lemma rho_pow_le_two_geom {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (m : ℕ)
    (hm : (m : ℝ) ≤ (p : ℝ) * Real.log 2) :
    (3 : ℝ) * ((((p + 1) / 2) ^ m : ℕ) : ℝ) / ((p ^ m : ℕ) : ℝ)
      ≤ 6 * (2 : ℝ) ^ (-(m : ℝ)) := by
  -- We'll use that $ ((p + 1) / 2)^m / p^m = 2^{-m} * (1 + 1/p)^m$.
  suffices h_simp : (3 * (2 : ℝ) ^ (-(m : ℝ)) * (1 + 1 / (p : ℝ)) ^ m) ≤ 6 * (2 : ℝ) ^ (-(m : ℝ)) by
    convert h_simp using 1 ; norm_num [ Nat.cast_div ( show 2 ∣ p + 1 from even_iff_two_dvd.mp ( by simpa [ parity_simps ] using hp ) ) ] ; ring_nf;
    rw [ ← mul_pow, ← mul_pow ] ; ring_nf ; norm_num [ show p ≠ 0 by linarith ];
  -- We'll use that $ (1 + 1/p)^m \leq e^{m/p}$.
  have h_exp : (1 + 1 / (p : ℝ)) ^ m ≤ Real.exp (m / p) := by
    rw [ ← Real.rpow_natCast, Real.rpow_def_of_pos ( by positivity ) ] ; ring_nf ; norm_num;
    exact mul_le_mul_of_nonneg_right ( le_trans ( Real.log_le_sub_one_of_pos ( by positivity ) ) ( by norm_num ) ) ( Nat.cast_nonneg _ );
  -- We'll use that $e^{m/p} \leq 2$.
  have h_exp_le_two : Real.exp (m / p) ≤ 2 := by
    exact le_trans ( Real.exp_le_exp.mpr ( show ( m : ℝ ) / p ≤ Real.log 2 by rw [ div_le_iff₀ ( by positivity ) ] ; linarith ) ) ( by norm_num [ Real.exp_log ] );
  nlinarith [ Real.rpow_pos_of_pos zero_lt_two ( -m : ℝ ) ]

/-- **The clean geometric per-prime bound (front (D) glue).**  For an odd prime
`p`, block `[X, 2X)` with `X ≥ 1`, and an exponent `m` with `p^m ≤ 2X` and
`m ≤ p · log 2`,

  `ℙ_X(p ∤ B) ≤ 6 · 2^{-m}`.

This packages `PP_missing_prime_le_sharp` with `rho_pow_le_two_geom`. -/
theorem PP_missing_prime_geom (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (m : ℕ) (hm : p ^ m ≤ 2 * X)
    (hm2 : (m : ℝ) ≤ (p : ℝ) * Real.log 2) :
    PP X {n | ¬ (p ∣ B n)} ≤ 6 * (2 : ℝ) ^ (-(m : ℝ)) := by
  refine le_trans (PP_missing_prime_le_sharp X hX hp m hm) ?_
  have hp3 : 3 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
    have := hp.two_le
    omega
  exact rho_pow_le_two_geom hodd hp3 m hm2

/-
The digit-depth power stays inside the block: for `p ≥ 2` and `X ≥ 1`,
`p ^ ⌊log(2X)/log p⌋ ≤ 2X`.  This is what lets us take the exponent `m = d_p`
in `PP_missing_prime_le_sharp`.
-/
lemma pow_depth_le_block {p : ℕ} (hp : 2 ≤ p) {X : ℕ} (hX : 1 ≤ X) :
    p ^ ⌊Real.log (2 * X) / Real.log p⌋₊ ≤ 2 * X := by
  -- By definition of floor function, we know that $k \leq \frac{\log(2X)}{\log p} < k+1$.
  have h_floor : (Nat.floor ((Real.log (2 * X)) / (Real.log p)) : ℝ) ≤ (Real.log (2 * X)) / (Real.log p) ∧ (Real.log (2 * X)) / (Real.log p) < (Nat.floor ((Real.log (2 * X)) / (Real.log p)) + 1 : ℝ) := by
    exact ⟨ Nat.floor_le <| div_nonneg ( Real.log_nonneg <| by norm_cast; linarith ) ( Real.log_nonneg <| by norm_cast; linarith ), Nat.lt_floor_add_one _ ⟩;
  rw [ le_div_iff₀ ( Real.log_pos <| by norm_cast ), ← Real.log_pow ] at *;
  exact_mod_cast Real.log_le_log_iff ( by positivity ) ( by positivity ) |>.1 h_floor.1

/-- **Depth-indexed geometric per-prime bound.**  For an odd prime `p` whose
digit depth `d_p = ⌊log(2X)/log p⌋` satisfies `d_p ≤ p·log 2` (the large-prime
regime `p > L³` of `lem:prime-mean`), the block probability of `p ∤ B` is
dominated by the geometric weight `6 · 2^{-d_p}`. -/
theorem PP_missing_prime_at_depth (X : ℕ) (hX : 1 ≤ X) {p : ℕ} (hp : p.Prime)
    (hodd : Odd p)
    (hd : (⌊Real.log (2 * X) / Real.log p⌋₊ : ℝ) ≤ (p : ℝ) * Real.log 2) :
    PP X {n | ¬ (p ∣ B n)}
      ≤ 6 * (2 : ℝ) ^ (-(⌊Real.log (2 * X) / Real.log p⌋₊ : ℝ)) :=
  PP_missing_prime_geom X hX hp hodd _
    (pow_depth_le_block hp.two_le hX) hd

end Erdos731
end
