import Mathlib
import Conjectures.Erdos.P731.Part02
import Conjectures.Erdos.P731.Part03

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripNonterminalIncidence ===
section
/-!
# Nonterminal packet incidence (`lem:packet-incidence`)

This file combines the packet-center approximation, the derivative lower bound,
and the integer incidence-counting lemma into the concrete fixed-leading-digit
count used in the nonterminal packet argument of arXiv:2606.29062.
-/

namespace Erdos731

open scoped BigOperators

/-
For fixed exact leading digits `a,b`, integers in the strip whose two-term
packet profiles lie in one window have the quantitative incidence bound obtained
from the packet derivative.
-/
theorem nonterminal_incidence_single (a b : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (Pm Pp w : ℝ) (ha : 1 ≤ |a|) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (hw : 0 ≤ w)
    (hb : ((r : ℝ) + 1) * |b| ≤ (1 / 2) * r * |a| * Pm)
    (target : ℝ) (S : Finset ℤ)
    (hSrange : ∀ p ∈ S, (p : ℝ) ∈ Set.Icc Pm Pp)
    (hSclose : ∀ p ∈ S,
      |(a / (p : ℝ) ^ r + b / (p : ℝ) ^ (r + 1)) - target| ≤ w) :
    (S.card : ℝ) ≤
      2 * w / ((r : ℝ) * |a| * Pm / (2 * Pp ^ (r + 2))) + 1 := by
  apply Erdos731.IncidenceCore.incidence_count_le;
  any_goals assumption;
  any_goals intro t ht; exact Erdos731.IncidenceCore.packet_hasDerivAt a b r t ( by linarith [ ht.1 ] );
  · exact div_pos ( mul_pos ( mul_pos ( Nat.cast_pos.mpr hr ) ( by positivity ) ) hPm ) ( mul_pos zero_lt_two ( pow_pos ( by linarith ) _ ) );
  · intro t ht; have := Erdos731.PacketGeometry.packet_deriv_lower a b Pm Pp t r hr ha hPm ht.1 ht.2 hb; simp_all +decide;
    exact this.trans ( by rw [ ← abs_neg ] ; ring_nf; norm_num );
  · assumption

/-
Fixed-leading-digit incidence with a perturbed Fourier frequency.  If each
actual frequency is within `tail` of its two-term packet center and all actual
frequencies lie within `arc` of a target, the center lies in the enlarged window
`arc + tail`.
-/
theorem nonterminal_incidence_single_of_perturbed
    (a b : ℝ) (r : ℕ) (hr : 1 ≤ r)
    (Pm Pp arc tail : ℝ) (ha : 1 ≤ |a|) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (hb : ((r : ℝ) + 1) * |b| ≤ (1 / 2) * r * |a| * Pm)
    (target : ℝ) (S : Finset ℤ) (theta : ℤ → ℝ)
    (hSrange : ∀ p ∈ S, (p : ℝ) ∈ Set.Icc Pm Pp)
    (htheta : ∀ p ∈ S, |theta p - target| ≤ arc)
    (hcenter : ∀ p ∈ S,
      |theta p - (a / (p : ℝ) ^ r + b / (p : ℝ) ^ (r + 1))| ≤ tail) :
    (S.card : ℝ) ≤
      2 * (arc + tail) /
        ((r : ℝ) * |a| * Pm / (2 * Pp ^ (r + 2))) + 1 := by
  convert nonterminal_incidence_single a b r hr Pm Pp ( arc + tail ) ha hPm hPmp ( add_nonneg harc htail ) hb _ _ _ using 1;
  rotate_left;
  exact target;
  exact S;
  · assumption;
  · exact ⟨ fun h _ => h, fun h => h fun p hp => by rw [ abs_sub_le_iff ] ; constructor <;> linarith [ abs_le.mp ( htheta p hp ), abs_le.mp ( hcenter p hp ) ] ⟩

/-
Summing the fixed-leading-digit estimate over a finite collection of exact
pairs gives the `O(MN)` multiplicity mechanism in `lem:packet-incidence`.
The statement keeps the quantitative common window bound explicit.
-/
theorem nonterminal_incidence_sum
    (A : Finset (ℤ × ℤ)) (Sp : (ℤ × ℤ) → Finset ℤ)
    (r : ℕ) (hr : 1 ≤ r) (Pm Pp arc tail : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (target : ℝ) (theta : (ℤ × ℤ) → ℤ → ℝ)
    (hlead : ∀ ab ∈ A,
      1 ≤ |(ab.1 : ℝ)| ∧
      ((r : ℝ) + 1) * |(ab.2 : ℝ)| ≤
        (1 / 2) * r * |(ab.1 : ℝ)| * Pm)
    (hrange : ∀ ab ∈ A, ∀ p ∈ Sp ab, (p : ℝ) ∈ Set.Icc Pm Pp)
    (htheta : ∀ ab ∈ A, ∀ p ∈ Sp ab, |theta ab p - target| ≤ arc)
    (hcenter : ∀ ab ∈ A, ∀ p ∈ Sp ab,
      |theta ab p - ((ab.1 : ℝ) / (p : ℝ) ^ r
        + (ab.2 : ℝ) / (p : ℝ) ^ (r + 1))| ≤ tail) :
    (∑ ab ∈ A, ((Sp ab).card : ℝ)) ≤
      (A.card : ℝ) *
        (2 * (arc + tail) /
          ((r : ℝ) * Pm / (2 * Pp ^ (r + 2))) + 1) := by
  refine' le_trans ( Finset.sum_le_sum _ ) _;
  use fun ab => 2 * ( arc + tail ) / ( r * |↑ab.1| * Pm / ( 2 * Pp ^ ( r + 2 ) ) ) + 1;
  · intro ab hab;
    convert nonterminal_incidence_single_of_perturbed ( ab.1 : ℝ ) ( ab.2 : ℝ ) r hr Pm Pp arc tail ( hlead ab hab |>.1 ) hPm hPmp harc htail ( hlead ab hab |>.2 ) target ( Sp ab ) ( theta ab ) ( hrange ab hab ) ( htheta ab hab ) ( hcenter ab hab ) using 1;
  · refine' le_trans ( Finset.sum_le_sum fun x hx => show ( 2 * ( arc + tail ) / ( r * |↑x.1| * Pm / ( 2 * Pp ^ ( r + 2 ) ) ) + 1 ) ≤ 2 * ( arc + tail ) / ( r * Pm / ( 2 * Pp ^ ( r + 2 ) ) ) + 1 from _ ) _;
    · gcongr;
      · exact div_pos ( mul_pos ( Nat.cast_pos.mpr hr ) hPm ) ( mul_pos zero_lt_two ( pow_pos ( by linarith ) _ ) );
      · exact mul_nonneg zero_le_two ( pow_nonneg ( by linarith ) _ );
      · exact le_mul_of_one_le_right ( by positivity ) ( hlead x hx |>.1 );
    · norm_num;
      linarith

/-
The quantitative fixed-digit estimate implies the paper's “at most one integer” conclusion once the enlarged window is shorter than half the derivative scale.
-/
theorem nonterminal_incidence_unique
    (a b : ℝ) (r : ℕ) (hr : 1 ≤ r) (Pm Pp arc tail : ℝ)
    (ha : 1 ≤ |a|) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (hb : ((r : ℝ) + 1) * |b| ≤ (1 / 2) * r * |a| * Pm)
    (hsmall : 2 * (arc + tail) < (r : ℝ) * |a| * Pm / (2 * Pp ^ (r + 2)))
    (target : ℝ) (S : Finset ℤ) (theta : ℤ → ℝ)
    (hSrange : ∀ p ∈ S, (p : ℝ) ∈ Set.Icc Pm Pp)
    (htheta : ∀ p ∈ S, |theta p - target| ≤ arc)
    (hcenter : ∀ p ∈ S, |theta p - (a / (p : ℝ) ^ r + b / (p : ℝ) ^ (r + 1))| ≤ tail) :
    S.card ≤ 1 := by
  convert nonterminal_incidence_single_of_perturbed a b r hr Pm Pp arc tail ha hPm hPmp harc htail hb target S theta hSrange htheta hcenter using 1;
  constructor <;> intro h <;> contrapose! h;
  · exact_mod_cast ( by linarith [ show ( 0 : ℝ ) ≤ 2 * ( arc + tail ) / ( r * |a| * Pm / ( 2 * Pp ^ ( r + 2 ) ) ) by exact div_nonneg ( by positivity ) ( div_nonneg ( by positivity ) ( by exact mul_nonneg zero_le_two ( pow_nonneg ( by linarith ) _ ) ) ) ] : ( 1 : ℝ ) < S.card );
  · rw [ div_add_one, div_lt_iff₀ ];
    · nlinarith [ show ( S.card : ℝ ) ≥ 2 by norm_cast, show 0 < ( r : ℝ ) * |a| * Pm / ( 2 * Pp ^ ( r + 2 ) ) by exact div_pos ( mul_pos ( mul_pos ( Nat.cast_pos.mpr hr ) ( by positivity ) ) hPm ) ( mul_pos zero_lt_two ( pow_pos ( by linarith ) _ ) ) ];
    · exact div_pos ( mul_pos ( mul_pos ( Nat.cast_pos.mpr hr ) ( by positivity ) ) hPm ) ( mul_pos zero_lt_two ( pow_pos ( by linarith ) _ ) );
    · grind

/-
Partitioning by exact leading pairs turns fixed-pair uniqueness into the `O(MN)` packet count.
-/
theorem nonterminal_incidence_sum_unique
    (A : Finset (ℤ × ℤ)) (Sp : (ℤ × ℤ) → Finset ℤ)
    (r : ℕ) (hr : 1 ≤ r) (Pm Pp arc tail : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (target : ℝ) (theta : (ℤ × ℤ) → ℤ → ℝ)
    (hlead : ∀ ab ∈ A, 1 ≤ |(ab.1 : ℝ)| ∧
      ((r : ℝ) + 1) * |(ab.2 : ℝ)| ≤ (1 / 2) * r * |(ab.1 : ℝ)| * Pm ∧
      2 * (arc + tail) < (r : ℝ) * |(ab.1 : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (hrange : ∀ ab ∈ A, ∀ p ∈ Sp ab, (p : ℝ) ∈ Set.Icc Pm Pp)
    (htheta : ∀ ab ∈ A, ∀ p ∈ Sp ab, |theta ab p - target| ≤ arc)
    (hcenter : ∀ ab ∈ A, ∀ p ∈ Sp ab,
      |theta ab p - ((ab.1 : ℝ) / (p : ℝ) ^ r + (ab.2 : ℝ) / (p : ℝ) ^ (r + 1))| ≤ tail) :
    ∑ ab ∈ A, (Sp ab).card ≤ A.card := by
  refine' le_trans ( Finset.sum_le_sum _ ) _;
  use fun ab => 1;
  · intro ab hab; specialize hlead ab hab; specialize hrange ab hab; specialize htheta ab hab; specialize hcenter ab hab;
    have := nonterminal_incidence_unique ( ab.1 : ℝ ) ( ab.2 : ℝ ) r hr Pm Pp arc tail hlead.1 hPm hPmp harc htail hlead.2.1 hlead.2.2 target ( Sp ab ) ( theta ab ) hrange htheta hcenter; aesop;
  · norm_num

/-
In an indexed packet, if equal leading pairs force equal primes and the pair together with the prime determines the index, the leading-pair map is injective on a short arc.
-/
theorem nonterminal_indexed_packet_card
    {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (lead : ι → ℤ × ℤ) (prime : ι → ℤ) (theta : ι → ℝ)
    (r : ℕ) (hr : 1 ≤ r) (Pm Pp arc tail target : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (hlead : ∀ i ∈ I, 1 ≤ |((lead i).1 : ℝ)| ∧
      ((r : ℝ) + 1) * |((lead i).2 : ℝ)| ≤ (1 / 2) * r * |((lead i).1 : ℝ)| * Pm ∧
      2 * (arc + tail) < (r : ℝ) * |((lead i).1 : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (htheta : ∀ i ∈ I, |theta i - target| ≤ arc)
    (hcenter : ∀ i ∈ I, |theta i - (((lead i).1 : ℝ) / (prime i : ℝ) ^ r
      + ((lead i).2 : ℝ) / (prime i : ℝ) ^ (r + 1))| ≤ tail)
    (hpairPrime : ∀ i ∈ I, ∀ j ∈ I, lead i = lead j → prime i = prime j → i = j) :
    I.card ≤ (I.image lead).card := by
  contrapose! hpairPrime;
  obtain ⟨i, hi, j, hj, hij, h_eq⟩ : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ lead i = lead j := by
    by_contra h_contra;
    exact hpairPrime.ne ( Finset.card_image_of_injOn fun i hi j hj hij => Classical.not_not.1 fun hi' => h_contra ⟨ i, hi, j, hj, hi', hij ⟩ );
  have h_prime_eq : prime i = prime j := by
    have := nonterminal_incidence_unique ( lead i |>.1 ) ( lead i |>.2 ) r hr Pm Pp arc tail; simp_all +decide ;
    specialize this target { prime i, prime j } ( fun p => if p = prime i then theta i else theta j ) ; simp_all +decide;
    grind;
  exact ⟨ i, hi, j, hj, h_eq, h_prime_eq, hij ⟩

end Erdos731
end

-- === Erdos731.StripTerminalLedger ===
section
/-!
# Terminal packet ledger (`eq:terminal-L2` to `eq:terminal-small`)

These lemmas connect the paper's elementary identities
`P₊ = exp(L/(d+α))`, `q_d ≤ 2^{-(d-1)}`, and `c = log 2` to the terminal
exponent isolated in `StripTerminalExponent.lean`.
-/

namespace Erdos731.TerminalLedger

/-
Exact evaluation of the terminal endpoint power.
-/
theorem exp_endpoint_pow (L d α : ℝ) :
    (Real.exp (L / (d + α))) ^ (d + 1)
      = Real.exp ((d + 1) * L / (d + α)) := by
  rw [ ← Real.exp_mul, mul_div_assoc, mul_comm ]

/-
Dividing the endpoint power by `exp L` leaves precisely the terminal
boundary exponent `(1-α)L/(d+α)`.
-/
theorem endpoint_pow_div (L d α : ℝ) (hda : d + α ≠ 0) :
    (Real.exp (L / (d + α))) ^ (d + 1) / Real.exp L
      = Real.exp ((1 - α) * L / (d + α)) := by
  rw [ ← Real.exp_mul, ← Real.exp_sub ] ; ring_nf;
  grind

/-
The geometric mode factor `2^{-d}` is `exp (-(log 2)d)`.
-/
theorem two_pow_neg_eq_exp (d : ℝ) :
    (2 : ℝ) ^ (-d) = Real.exp (-Real.log 2 * d) := by
  convert Real.rpow_def_of_pos ( by norm_num : ( 0 : ℝ ) < 2 ) ( -d ) using 1 ; ring_nf

/-
Exact product identity producing the exponent in `eq:terminal-exponent`.
-/
theorem terminal_product_identity (L d α : ℝ) (hda : d + α ≠ 0) :
    (2 : ℝ) ^ (-d) *
        ((Real.exp (L / (d + α))) ^ (d + 1) / Real.exp L)
      = Real.exp (-Real.log 2 * d + (1 - α) * L / (d + α)) := by
  norm_num [ Real.rpow_def_of_pos, Real.exp_pos ];
  rw [ ← Real.exp_sub ] ; ring_nf;
  rw [ ← Real.exp_add ] ; congr 1 ; nlinarith [ mul_inv_cancel_left₀ hda L ]

/-
Quantitative terminal decay under an additive saddle error.
-/
theorem terminal_product_le (L d α E C : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 0 ≤ d) (hda : 0 < d + α)
    (hE : |L - Real.log 2 * d ^ 2| ≤ E)
    (hEC : E ≤ C * (d + α)) :
    (2 : ℝ) ^ (-d) *
        ((Real.exp (L / (d + α))) ^ (d + 1) / Real.exp L)
      ≤ Real.exp (C - α * Real.log 2 * d) := by
  convert Erdos731.TerminalExponent.exp_perturbed_saddle_le L ( Real.log 2 ) α d E C ( by positivity ) hα0 hα1 hd hda hE hEC using 1;
  exact Erdos731.TerminalLedger.terminal_product_identity L d α hda.ne'

/-
Including the harmless denominator from the terminal large-sieve bound.
-/
theorem terminal_product_div_le (L d α E C : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : 1 ≤ d)
    (hE : |L - Real.log 2 * d ^ 2| ≤ E)
    (hEC : E ≤ C * (d + α)) :
    (2 : ℝ) ^ (-d) *
        ((Real.exp (L / (d + α))) ^ (d + 1) / (Real.exp L * d))
      ≤ Real.exp (C - α * Real.log 2 * d) / d := by
  convert div_le_div_of_nonneg_right ( terminal_product_le L d α E C hα0 hα1 ( by linarith ) ( by linarith ) hE hEC ) ( by linarith : 0 ≤ d ) using 1 ; ring

end Erdos731.TerminalLedger
end
