import Mathlib
import Conjectures.Erdos.P731.Part02
import Conjectures.Erdos.P731.Part28

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripMeanExplicit ===
section
/-!
# `eq:strip-mean-explicit` in `A_d`-comparison form

Packaging the two-sided product bounds `periodMean_wp_upper` / `periodMean_wp_lower`
against the base scale `A_d = ∏_{j=1}^d a_j`, this file states the per-prime
complete-period mean as `A_d (1 + O(Σ_j C_j / p))`, where `C_j = phiLip ε_j` is
the Lipschitz constant of the `j`-th smooth factor.  Concretely:

* `periodMean_wp_le_Ad`  — `𝔼w_p ≤ A_d · exp(3 · (Σ_j C_j)/p)`;
* `periodMean_wp_ge_Ad`  — `A_d · (1 − 3 · (Σ_j C_j)/p) ≤ 𝔼w_p`
  (when `p` is large enough that `C_j ≤ p·a_j` on each level).

This is the moving-base strip variance theorem's per-prime mean
(arXiv:2606.29062, `sec:strip`, `eq:strip-mean-explicit`), reduced to the single
residual quantity `Σ_j C_j / p → 0` (the uniform smoothness/spacing budget).
-/

namespace Erdos731

open scoped BigOperators

/-
Each single-factor mass `a_j ≥ 1/3` for `0 ≤ eta ≤ 1/100`.
-/
lemma aj_ge_third {eta : ℝ} (h1 : eta ≤ 1 / 100) (j : ℕ) :
    (1 : ℝ) / 3 ≤ StripMinorant.aj eta j := by
  unfold StripMinorant.aj;
  unfold StripMinorant.epsj ;
  rw [ mul_div, sub_div', le_div_iff₀ ] <;> nlinarith [ sq ( j : ℝ ) ]

/-
**`eq:strip-mean-explicit`, upper form.**  The complete-period mean is at most
`A_d · exp(3 · (Σ_{j=1}^d C_j)/p)` with `C_j = phiLip ε_j`.
-/
theorem periodMean_wp_le_Ad (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d : ℕ) (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d) :
    periodMean (p ^ d) (wp eta p d)
      ≤ StripMinorant.Ad eta d
          * Real.exp (3 * ((∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j)) / (p : ℝ))) := by
  refine le_trans ( periodMean_wp_upper eta heta0 heta1 p hp d hpd ) ?_;
  -- For each `j`, `StripMinorant.aj eta j + phiLip (StripMinorant.epsj eta j) / (p:ℝ) ≤ StripMinorant.aj eta j * (1 + 3 * phiLip (StripMinorant.epsj eta j) / (p:ℝ))`.
  have h_le : ∀ j ∈ Finset.Icc 1 d, StripMinorant.aj eta j + phiLip (StripMinorant.epsj eta j) / (p : ℝ) ≤ StripMinorant.aj eta j * (1 + 3 * phiLip (StripMinorant.epsj eta j) / (p : ℝ)) := by
    intros j hj
    have h_bound : StripMinorant.aj eta j ≥ 1 / 3 := by
      exact aj_ge_third heta1 j;
    ring_nf at *;
    nlinarith [ show 0 ≤ phiLip ( StripMinorant.epsj eta j ) * ( p : ℝ ) ⁻¹ by exact mul_nonneg ( phiLip_nonneg _ ) ( by positivity ) ];
  refine le_trans ( Finset.prod_le_prod₀ ?_ h_le ) ?_;
  · exact fun j hj => add_nonneg ( le_trans ( by norm_num ) ( aj_ge_third heta1 j ) ) ( div_nonneg ( phiLip_nonneg _ ) ( Nat.cast_nonneg _ ) );
  · rw [ Finset.prod_mul_distrib ];
    gcongr;
    · exact Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one <| div_nonneg ( mul_nonneg zero_le_three <| phiLip_nonneg _ ) <| Nat.cast_nonneg _;
    · exact Finset.prod_nonneg fun _ _ => by exact le_trans ( by norm_num ) ( aj_ge_third heta1 _ ) ;
    · rfl;
    · convert Finset.prod_le_prod₀ ?_ fun i hi => Real.add_one_le_exp ( 3 * phiLip ( StripMinorant.epsj eta i ) / p ) using 1 <;> norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, Finset.sum_mul ];
      exacts [ Finset.prod_congr rfl fun _ _ => by ring, by rw [ Real.exp_sum ], fun _ _ => add_nonneg ( mul_nonneg ( inv_nonneg.2 ( Nat.cast_nonneg _ ) ) ( mul_nonneg zero_le_three ( phiLip_nonneg _ ) ) ) zero_le_one ]

/-
**`eq:strip-mean-explicit`, lower form.**  When `p` is large enough that
`C_j ≤ p·a_j` on each level, the complete-period mean is at least
`A_d · (1 − 3 · (Σ_{j=1}^d C_j)/p)`.
-/
theorem periodMean_wp_ge_Ad (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d : ℕ) (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hlarge : ∀ j ∈ Finset.Icc 1 d,
      phiLip (StripMinorant.epsj eta j) ≤ (p : ℝ) * StripMinorant.aj eta j) :
    StripMinorant.Ad eta d
        * (1 - 3 * ((∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j)) / (p : ℝ)))
      ≤ periodMean (p ^ d) (wp eta p d) := by
  have h_prod_le : (∏ j ∈ Finset.Icc 1 d, max 0 (StripMinorant.aj eta j - phiLip (StripMinorant.epsj eta j) / (p : ℝ))) ≥ StripMinorant.Ad eta d * (1 - 3 * ((∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j)) / (p : ℝ))) := by
    have h_prod_le : (∏ j ∈ Finset.Icc 1 d, (1 - phiLip (StripMinorant.epsj eta j) / (p * StripMinorant.aj eta j))) ≥ 1 - 3 * ((∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j)) / (p : ℝ)) := by
      have h_prod_le : (∏ j ∈ Finset.Icc 1 d, (1 - phiLip (StripMinorant.epsj eta j) / (p * StripMinorant.aj eta j))) ≥ 1 - (∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j) / (p * StripMinorant.aj eta j)) := by
        have h_prod_le : ∀ {s : Finset ℕ} {x : ℕ → ℝ}, (∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1) → (∏ j ∈ s, (1 - x j)) ≥ 1 - (∑ j ∈ s, x j) := by
          intros s x hx; induction s using Finset.induction <;> simp_all +decide [ Finset.sum_insert, Finset.prod_insert ] ;
          nlinarith [ show ∏ j ∈ ‹Finset ℕ›, ( 1 - x j ) ≤ 1 from Finset.prod_le_one₀ ( fun _ _ => sub_nonneg.2 <| hx.2 _ ‹_› |>.2 ) fun _ _ => sub_le_self _ <| hx.2 _ ‹_› |>.1 ];
        apply h_prod_le;
        exact fun j hj => ⟨ div_nonneg ( phiLip_nonneg _ ) ( mul_nonneg ( Nat.cast_nonneg _ ) ( by exact le_trans ( by norm_num ) ( aj_ge_third heta1 j ) ) ), div_le_one_of_le₀ ( hlarge j hj ) ( mul_nonneg ( Nat.cast_nonneg _ ) ( by exact le_trans ( by norm_num ) ( aj_ge_third heta1 j ) ) ) ⟩;
      refine le_trans ?_ h_prod_le;
      norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _ ];
      rw [ sub_add_eq_add_sub, le_sub_iff_add_le ];
      gcongr;
      · exact phiLip_nonneg _;
      · rw [ inv_eq_one_div, div_le_iff₀ ] <;> linarith [ aj_ge_third heta1 ‹_› ];
    refine' le_trans ( mul_le_mul_of_nonneg_left h_prod_le <| Finset.prod_nonneg fun j hj => _ ) _;
    · exact Erdos731.StripMinorant.aj_nonneg ( by linarith ) ( by linarith ) _;
    · rw [ Finset.prod_congr rfl fun x hx => max_eq_right <| sub_nonneg.mpr <| div_le_iff₀' ( by positivity ) |>.2 <| hlarge x hx, Finset.prod_congr rfl fun x hx => show StripMinorant.aj eta x - phiLip ( StripMinorant.epsj eta x ) / ↑p = StripMinorant.aj eta x * ( 1 - phiLip ( StripMinorant.epsj eta x ) / ( ↑p * StripMinorant.aj eta x ) ) from ?_, Finset.prod_mul_distrib, Finset.prod_congr rfl fun x hx => rfl ];
      · rfl;
      · rw [ mul_sub, mul_one, mul_div, mul_comm, mul_div_mul_right _ _ ( ne_of_gt <| by exact lt_of_lt_of_le ( by norm_num ) <| aj_ge_third heta1 x ) ];
  exact h_prod_le.trans ( periodMean_wp_lower eta heta0 heta1 p hp d hpd )

/-
The explicit value of the per-level Lipschitz constant `C_j = phiLip ε_j`
for `0 < eta ≤ 1/100`.
-/
lemma phiLip_epsj_eq (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100) (j : ℕ) :
    phiLip (StripMinorant.epsj eta j)
      = StripMinorant.bump0Lip * 5000 * ((j : ℝ) + 1) ^ 4 / eta ^ 2 := by
  rw [ phiLip_eq, StripMinorant.epsj ];
  · grind +qlia;
  · exact div_pos heta0 ( by positivity );
  · exact le_trans ( div_le_div_of_nonneg_left ( by positivity ) ( by positivity ) ( show 100 * ( ( j : ℝ ) + 1 ) ^ 2 ≥ 100 by exact le_mul_of_one_le_right ( by positivity ) ( one_le_pow₀ ( by linarith ) ) ) ) ( by linarith )

/-
**Explicit smoothness budget.**  The total Lipschitz constant over the first
`d` levels is polynomially bounded: `Σ_{j=1}^d C_j ≤ 5000·bump0Lip·(d+1)^5 / eta²`.
Together with `periodMean_wp_le_Ad`/`periodMean_wp_ge_Ad`, this pins the per-prime
mean error to `O(d^5 /(eta² p))`.
-/
lemma sum_phiLip_le (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100) (d : ℕ) :
    (∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j))
      ≤ StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2 := by
  -- By `phiLip_epsj_eq eta heta0 heta1 j`, each summand equals `StripMinorant.bump0Lip * 5000 * ((j:ℝ)+1)^4 / eta^2`.
  have h_sum : ∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j) = ∑ j ∈ Finset.Icc 1 d, (StripMinorant.bump0Lip * 5000 * ((j:ℝ) + 1) ^ 4) / eta ^ 2 := by
    exact Finset.sum_congr rfl fun j hj => phiLip_epsj_eq eta heta0 heta1 j ▸ by ring;
  refine' h_sum ▸ le_trans ( Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right ( mul_le_mul_of_nonneg_left ( pow_le_pow_left₀ ( by positivity ) ( show ( i : ℝ ) + 1 ≤ d + 1 by norm_cast; linarith [ Finset.mem_Icc.mp hi ] ) 4 ) ( by exact mul_nonneg (StripMinorant.bump0Lip_nonneg) ( by positivity ) ) ) ( by positivity ) ) _;
  norm_num [ div_eq_mul_inv ];
  nlinarith [ show 0 ≤ StripMinorant.bump0Lip * 5000 * ( eta ^ 2 ) ⁻¹ * ( d + 1 ) ^ 4 by exact mul_nonneg ( mul_nonneg ( mul_nonneg ( le_trans ( by norm_num ) ( StripMinorant.bump0Lip_nonneg ) ) ( by norm_num ) ) ( inv_nonneg.mpr ( sq_nonneg _ ) ) ) ( by positivity ) ]

/-- **`eq:strip-mean-explicit`, fully explicit upper bound.**  Substituting the
explicit smoothness budget into `periodMean_wp_le_Ad`, the per-prime
complete-period mean satisfies
`𝔼w_p ≤ A_d · exp(15000·bump0Lip·(d+1)^5 / (eta² p))`, i.e.
`𝔼w_p = A_d(1 + O(d^5/(eta² p)))`. -/
theorem periodMean_wp_explicit_upper (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d : ℕ) (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d) :
    periodMean (p ^ d) (wp eta p d)
      ≤ StripMinorant.Ad eta d
          * Real.exp (3 * ((StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2) / (p : ℝ))) := by
  refine le_trans (periodMean_wp_le_Ad eta heta0 heta1 p hp d hpd) ?_
  have hAd : 0 ≤ StripMinorant.Ad eta d := (StripMinorant.Ad_pos heta0 heta1 d).le
  gcongr
  exact sum_phiLip_le eta heta0 heta1 d

/-
**Block average vs complete-period mean for the strip minorant**
(`lem:incomplete-period` applied to `w_p`).  The dyadic block average
`𝔼_X w_p = avg X (w_p)` differs from the complete-period mean by at most a
`4·(p^d/X)` relative factor.
-/
theorem avg_wp_sub_periodMean_le (eta : ℝ) (p d X : ℕ) (hp : 0 < p) (hX : 0 < X) :
    |avg X (wp eta p d) - periodMean (p ^ d) (wp eta p d)|
      ≤ 4 * ((p ^ d : ℕ) / X : ℝ) * periodMean (p ^ d) (wp eta p d) := by
  simpa only [avg, periodMean, two_mul, one_div, div_eq_inv_mul, mul_one] using
    incomplete_period_avg (p ^ d) X (pow_pos hp d) hX X (wp eta p d)
      (wp_nonneg eta p d) (wp_periodic eta p d · hp)

/-
**`eq:strip-mean-explicit` for the block average, upper bound.**  When
`p^d/X ≤ 1/8` and `p` is large (`1/p ≤ ε_d`), the block average of the strip
minorant satisfies `𝔼_X w_p ≤ (3/2)·A_d·exp(15000·bump0Lip·(d+1)^5/(eta² p))`.
-/
theorem avg_wp_le_explicit (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d X : ℕ) (hX : 0 < X)
    (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hqX : ((p ^ d : ℕ) / X : ℝ) ≤ 1 / 8) :
    avg X (wp eta p d)
      ≤ (3 / 2) * StripMinorant.Ad eta d
          * Real.exp (3 * ((StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2) / (p : ℝ))) := by
  have h_periodMean : periodMean (p ^ d) (wp eta p d) ≤ StripMinorant.Ad eta d * Real.exp (3 * (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2 / (p : ℝ))) := by
    convert periodMean_wp_explicit_upper eta heta0 heta1 p hp d hpd using 1;
  have h_abs : |avg X (wp eta p d) - periodMean (p ^ d) (wp eta p d)| ≤ 4 * ((p ^ d : ℕ) / X : ℝ) * periodMean (p ^ d) (wp eta p d) := by
    convert avg_wp_sub_periodMean_le eta p d X hp hX using 1;
  rw [ abs_le ] at h_abs ; nlinarith [ show 0 ≤ periodMean ( p ^ d ) ( wp eta p d ) from by exact_mod_cast Erdos731.periodMean_nonneg ( fun n => Erdos731.wp_nonneg eta p d n ), show ( p ^ d : ℝ ) / X ≤ 1 / 8 from mod_cast hqX ]

/-
**`eq:strip-mean-explicit` for the block average, lower bound.**  When
`p^d/X ≤ 1/8` and `p` is large enough (`1/p ≤ ε_d` and `C_j ≤ p·a_j` on each
level), the block average of the strip minorant satisfies
`𝔼_X w_p ≥ (1/2)·A_d·(1 − 3·(Σ_j C_j)/p)`.
-/
theorem avg_wp_ge_explicit (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d X : ℕ) (hX : 0 < X)
    (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hqX : ((p ^ d : ℕ) / X : ℝ) ≤ 1 / 8)
    (hlarge : ∀ j ∈ Finset.Icc 1 d,
      phiLip (StripMinorant.epsj eta j) ≤ (p : ℝ) * StripMinorant.aj eta j) :
    (1 / 2) * StripMinorant.Ad eta d
        * (1 - 3 * ((∑ j ∈ Finset.Icc 1 d, phiLip (StripMinorant.epsj eta j)) / (p : ℝ)))
      ≤ avg X (wp eta p d) := by
  have h1 : avg X (wp eta p d) ≥ (1 / 2) * periodMean (p ^ d) (wp eta p d) := by
    have h1 : avg X (wp eta p d) ≥ periodMean (p ^ d) (wp eta p d) - 4 * ((p ^ d : ℕ) / X : ℝ) * periodMean (p ^ d) (wp eta p d) := by
      linarith [ abs_le.mp ( avg_wp_sub_periodMean_le eta p d X hp hX ) ];
    nlinarith [ show 0 ≤ periodMean ( p ^ d ) ( wp eta p d ) from periodMean_nonneg ( fun n => wp_nonneg eta p d n ) ];
  refine le_trans ?_ h1;
  convert mul_le_mul_of_nonneg_left ( periodMean_wp_ge_Ad eta heta0 heta1 p hp d hpd hlarge ) ( by positivity : ( 0 : ℝ ) ≤ 1 / 2 ) using 1 ; ring

end Erdos731
end

-- === Erdos731.StripConcretePacketGeometry ===
section
/-!
# Geometry of the concrete Fourier packets

This file connects the abstract real-variable packet geometry to the actual
finite Fourier box used by the strip counter.  In particular, it proves the
canonical-lift estimate for `boxFreq`, identifies the first two terms of every
nonterminal concrete mode, and gives the packet-center error estimate in the
exact indexing convention of `FourierIndex`.
-/

namespace Erdos731

open Classical
open scoped BigOperators

/-- The concrete moving-base frequency written with one-based coordinates. -/
def concreteDigitFn {d K : ℕ} (m : FourierIndex d K) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ d then
    (fourierDigit m ⟨j - 1, by omega⟩ : ℝ)
  else 0

/-
Reindex the finite `Fin d` sum defining `boxFreq` by coordinates `1,...,d`.
-/
theorem boxFreq_eq_Icc (p d K : ℕ) (m : FourierIndex d K) :
    boxFreq p d K m =
      ∑ j ∈ Finset.Icc 1 d, concreteDigitFn m j / (p : ℝ) ^ j := by
  erw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ Finset.sum_range, boxFreq, concreteDigitFn ] ;
  grind

/-
Every concrete digit, including the zero extension, has magnitude at most `K`.
-/
theorem abs_concreteDigitFn_le {d K : ℕ} (m : FourierIndex d K) (j : ℕ) :
    |concreteDigitFn m j| ≤ (K : ℝ) := by
  unfold concreteDigitFn;
  split_ifs <;> norm_num [ abs_le ];
  exact_mod_cast abs_le.mp ( Erdos731.abs_fourierDigit_le m _ )

/-
Concrete form of the canonical-lift bound from `lem:canonical-lifts`.
-/
theorem boxFreq_abs_le (p d K : ℕ) (hp : 1 < p) (m : FourierIndex d K) :
    |boxFreq p d K m| ≤ (K : ℝ) / ((p : ℝ) - 1) := by
  rw [ boxFreq_eq_Icc ];
  convert Erdos731.PacketGeometry.theta_abs_le p K ( by norm_cast ) ( by positivity ) d ( fun j => concreteDigitFn m j ) ( fun j => abs_concreteDigitFn_le m j ) using 1

/-
Coordinates below the first nonzero concrete digit vanish in one-based form.
-/
theorem concreteDigitFn_zero_before_first {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j < (firstNonzero m hm).1 + 1) :
    concreteDigitFn m j = 0 := by
  -- By definition of `concreteDigitFn`, if `1 ≤ j` and `j ≤ d`, then `concreteDigitFn m j = (fourierDigit m ⟨j - 1, by omega⟩ : ℝ)`.
  unfold concreteDigitFn; simp [hj1];
  exact fun h => Erdos731.fourierDigit_eq_zero_before_first m hm _ ( by exact Nat.lt_of_lt_of_le ( Nat.pred_lt ( ne_bot_of_gt hj1 ) ) ( Nat.le_of_lt_succ hj ) )

/-
The one-based leading digit is nonzero.
-/
theorem concreteDigitFn_first_ne {d K : ℕ} (m : FourierIndex d K)
    (hm : m ≠ zeroFourierIndex d K) :
    concreteDigitFn m ((firstNonzero m hm).1 + 1) ≠ 0 := by
  unfold concreteDigitFn; simp +decide [ fourierDigit_firstNonzero_ne m hm ] ;

/-
The concrete packet-center estimate, using the leading coordinate and its
immediate successor exactly as in the paper's packets `B_{r,M,N}` and
`B_{r,M,0}`.
-/
theorem boxFreq_packet_center {p d K : ℕ} (hp : 2 ≤ p)
    (m : FourierIndex d K) (hm : m ≠ zeroFourierIndex d K)
    (hnext : (firstNonzero m hm).1 + 1 < d) :
    let r := (firstNonzero m hm).1 + 1
    |boxFreq p d K m -
        (concreteDigitFn m r / (p : ℝ) ^ r +
          concreteDigitFn m (r + 1) / (p : ℝ) ^ (r + 1))| ≤
      2 * (K : ℝ) / (p : ℝ) ^ (r + 2) := by
  rw [ boxFreq_eq_Icc ];
  apply_rules [ PacketGeometry.theta_packet_center ];
  · norm_cast;
  · grind +revert;
  · linarith;
  · exact fun j => abs_concreteDigitFn_le m j
  · exact fun j hj₁ hj₂ => concreteDigitFn_zero_before_first m hm j hj₁ hj₂

/-
A terminal concrete mode has exactly its leading monomial as frequency.
-/
theorem boxFreq_terminal_eq {p d K : ℕ}
    (m : FourierIndex d K) (hm : m ≠ zeroFourierIndex d K)
    (ht : IsTerminalMode m hm) :
    boxFreq p d K m =
      concreteDigitFn m ((firstNonzero m hm).1 + 1) /
        (p : ℝ) ^ ((firstNonzero m hm).1 + 1) := by
  rw [ boxFreq_eq_Icc, Finset.sum_eq_single ( ( firstNonzero m hm : ℕ ) + 1 ) ] <;> norm_num;
  intro b hb₁ hb₂ hb₃; unfold concreteDigitFn; split_ifs <;> simp_all +decide;
  contrapose! hb₃;
  have := terminal_support_singleton m hm ht; simp_all +decide [ Finset.ext_iff ] ;
  specialize this ⟨ b - 1, by omega ⟩ ; simp_all +decide [ nonzeroCoords ] ;
  grind

/-
A terminal mode whose leading coordinate is the last coordinate has the
paper's terminal frequency `a / p^d`.
-/
theorem boxFreq_last_terminal_eq {p d K : ℕ}
    (m : FourierIndex d K) (hm : m ≠ zeroFourierIndex d K)
    (ht : IsTerminalMode m hm) (hlast : (firstNonzero m hm).1 + 1 = d) :
    boxFreq p d K m =
      concreteDigitFn m d / (p : ℝ) ^ d := by
  convert boxFreq_terminal_eq m hm ht using 1;
  rw [ hlast ]

end Erdos731
end
