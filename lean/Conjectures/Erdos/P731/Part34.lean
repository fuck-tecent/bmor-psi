import Mathlib
import Conjectures.Erdos.P731.Part09
import Conjectures.Erdos.P731.Part10
import Conjectures.Erdos.P731.Part12
import Conjectures.Erdos.P731.Part14
import Conjectures.Erdos.P731.Part28
import Conjectures.Erdos.P731.Part32
import Conjectures.Erdos.P731.Part33

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteFrequencySpacing ===
section
/-!
# Same-prime spacing for the concrete Fourier box

This specializes the arithmetic spacing theorem to the finite index type and
frequency `boxFreq` occurring in the concrete truncated strip polynomial.  It
provides the exact `p⁻ᵈ` spacing input required before applying the additive
large sieve within each fixed prime.
-/

namespace Erdos731

open scoped BigOperators
open LargeSieve

/-- Integer-valued, one-based extension of a concrete Fourier digit vector. -/
def concreteDigitInt {d K : ℕ} (m : FourierIndex d K) (j : ℕ) : ℤ :=
  if h : 1 ≤ j ∧ j ≤ d then fourierDigit m ⟨j - 1, by omega⟩ else 0

/-
Every integer concrete digit lies in `[-K,K]`.
-/
theorem abs_concreteDigitInt_le {d K : ℕ} (m : FourierIndex d K) (j : ℕ) :
    |concreteDigitInt m j| ≤ (K : ℤ) := by
  unfold concreteDigitInt;
  split_ifs <;> norm_num [ abs_fourierDigit_le ]

/-
The real and integer one-based digit extensions agree after casting.
-/
theorem concreteDigitFn_eq_cast {d K : ℕ} (m : FourierIndex d K) (j : ℕ) :
    concreteDigitFn m j = (concreteDigitInt m j : ℝ) := by
  unfold concreteDigitFn concreteDigitInt;
  split_ifs <;> norm_num

/-
Distinct concrete indices differ at some one-based coordinate.
-/
theorem exists_concreteDigitInt_ne {d K : ℕ} {m m' : FourierIndex d K}
    (hne : m ≠ m') :
    ∃ j, 1 ≤ j ∧ j ≤ d ∧ concreteDigitInt m j ≠ concreteDigitInt m' j := by
  obtain ⟨ i, hi ⟩ := Function.ne_iff.mp hne;
  refine' ⟨ i.val + 1, _, _, _ ⟩ <;> simp_all +decide [ concreteDigitInt ];
  exact fun h => hi <| Fin.ext <| by unfold fourierDigit at h; aesop;

/-
Difference of concrete frequencies as the one-based difference sum used by
`theta_freq_spacing`.
-/
theorem boxFreq_sub_eq_Icc (p d K : ℕ) (m m' : FourierIndex d K) :
    boxFreq p d K m - boxFreq p d K m' =
      ∑ j ∈ Finset.Icc 1 d,
        ((concreteDigitInt m j - concreteDigitInt m' j : ℤ) : ℝ) /
          (p : ℝ) ^ j := by
  convert congr_arg₂ ( · - · ) ( boxFreq_eq_Icc p d K m ) ( boxFreq_eq_Icc p d K m' ) using 1;
  rw [ ← Finset.sum_sub_distrib ] ; congr ; ext ; rw [ concreteDigitFn_eq_cast m, concreteDigitFn_eq_cast m' ] ; push_cast ; ring;

/-
Distinct frequencies for the same concrete prime are circularly separated
by at least `p⁻ᵈ`.
-/
theorem boxFreq_spacing (p d K : ℕ) (hp : 0 < p) (hK : 2 * K < p)
    {m m' : FourierIndex d K} (hne : m ≠ m') :
    ((p : ℝ) ^ d)⁻¹ ≤ nid (boxFreq p d K m - boxFreq p d K m') := by
  convert theta_freq_spacing ( p : ℤ ) ( by positivity ) ( K : ℤ ) ( by norm_cast ) d ( fun j => concreteDigitInt m j ) ( fun j => concreteDigitInt m' j ) ( fun j => abs_concreteDigitInt_le m j ) ( fun j => abs_concreteDigitInt_le m' j ) ( exists_concreteDigitInt_ne hne ) using 1;
  convert congr_arg nid ( boxFreq_sub_eq_Icc p d K m m' ) using 1

/-
On a strip block where `p^d ≤ 2X`, same-prime concrete frequencies are
`(2X)⁻¹`-spaced.
-/
theorem boxFreq_spacing_ge_inv_twoX (p d K X : ℕ) (hp : 0 < p)
    (hK : 2 * K < p) (hpd : p ^ d ≤ 2 * X)
    {m m' : FourierIndex d K} (hne : m ≠ m') :
    ((2 * X : ℕ) : ℝ)⁻¹ ≤ nid (boxFreq p d K m - boxFreq p d K m') := by
  refine' le_trans _ ( boxFreq_spacing p d K hp hK hne );
  gcongr ; norm_cast

end Erdos731
end

-- === Erdos731.StripConcreteNonterminalIncidence ===
section
/-!
# Incidence for the concrete nonterminal Fourier packets

This file connects the abstract indexed packet-incidence theorem to the actual
moving-base frequencies `boxFreq p d K m`.  A finite packet may contain modes
from many primes, but all modes have the same leading coordinate `r`.  Once its
leading two Fourier digits and its prime determine the mode, a short frequency
arc contains no more indices than there are leading digit pairs.
-/

namespace Erdos731

open Classical

/-- Concrete cross-prime incidence bound for a packet of Fourier modes with a
fixed leading coordinate.  The packet-center error is discharged here from
`boxFreq_packet_center`; the remaining hypotheses are precisely the elementary
parameter inequalities used in the paper's packet ledger.
-/
theorem concrete_nonterminal_indexed_packet_card
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (lead : ι → ℤ × ℤ) (r : ℕ) (hr : 1 ≤ r)
    (Pm Pp arc tail target : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (hprime : ∀ i ∈ I, 2 ≤ prime i)
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hmode : ∀ i ∈ I, ∃ hm : mode i ≠ zeroFourierIndex d K,
      (firstNonzero (mode i) hm).1 + 1 = r ∧ r < d ∧
      ((lead i).1 : ℝ) = concreteDigitFn (mode i) r ∧
      ((lead i).2 : ℝ) = concreteDigitFn (mode i) (r + 1))
    (hlead : ∀ i ∈ I, 1 ≤ |((lead i).1 : ℝ)| ∧
      ((r : ℝ) + 1) * |((lead i).2 : ℝ)| ≤
        (1 / 2) * r * |((lead i).1 : ℝ)| * Pm ∧
      2 * (arc + tail) <
        (r : ℝ) * |((lead i).1 : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (htailBudget : ∀ i ∈ I,
      2 * (K : ℝ) / (prime i : ℝ) ^ (r + 2) ≤ tail)
    (harcMem : ∀ i ∈ I, |boxFreq (prime i) d K (mode i) - target| ≤ arc)
    (hpairPrime : ∀ i ∈ I, ∀ j ∈ I,
      lead i = lead j → prime i = prime j → i = j) :
    I.card ≤ (I.image lead).card := by
  contrapose! hmode; contrapose! hmode; simp_all +decide ;
  convert nonterminal_indexed_packet_card I lead ( fun i => prime i |> Int.ofNat ) ( fun i => boxFreq ( prime i ) d K ( mode i ) ) r hr Pm Pp arc tail target hPm hPmp harc htail _ _ _ _ _ using 1;
  · intro i hi; specialize hlead i hi; specialize hmode i hi; aesop;
  · aesop;
  · exact harcMem;
  · intro i hi; specialize hmode i hi; rcases hmode with ⟨ ⟨ hm, rfl ⟩, hr, h₁, h₂ ⟩ ; simp_all +decide ;
    refine' le_trans _ ( htailBudget i hi );
    convert boxFreq_packet_center ( hprime i hi ) ( mode i ) hm hr using 1;
  · exact fun i hi j hj hij h => hpairPrime i hi j hj hij ( by simpa using h )

/-
Every short arc in a concrete nonterminal packet contains at most the number
of leading digit pairs occurring in the whole packet.  This is the form directly
consumed by the arc-multiplicity large sieve.
-/
theorem concrete_nonterminal_arc_card
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (lead : ι → ℤ × ℤ) (r : ℕ) (hr : 1 ≤ r)
    (Pm Pp arc tail : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (hprime : ∀ i ∈ I, 2 ≤ prime i)
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hmode : ∀ i ∈ I, ∃ hm : mode i ≠ zeroFourierIndex d K,
      (firstNonzero (mode i) hm).1 + 1 = r ∧ r < d ∧
      ((lead i).1 : ℝ) = concreteDigitFn (mode i) r ∧
      ((lead i).2 : ℝ) = concreteDigitFn (mode i) (r + 1))
    (hlead : ∀ i ∈ I, 1 ≤ |((lead i).1 : ℝ)| ∧
      ((r : ℝ) + 1) * |((lead i).2 : ℝ)| ≤
        (1 / 2) * r * |((lead i).1 : ℝ)| * Pm ∧
      2 * (arc + tail) <
        (r : ℝ) * |((lead i).1 : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (htailBudget : ∀ i ∈ I,
      2 * (K : ℝ) / (prime i : ℝ) ^ (r + 2) ≤ tail)
    (hpairPrime : ∀ i ∈ I, ∀ j ∈ I,
      lead i = lead j → prime i = prime j → i = j)
    (target : ℝ) :
    (I.filter fun i =>
      |boxFreq (prime i) d K (mode i) - target| ≤ arc).card ≤
      (I.image lead).card := by
  have := @concrete_nonterminal_indexed_packet_card;
  specialize @this d K ι _ ( Finset.filter ( fun i => |boxFreq ( prime i ) d K ( mode i ) - target| ≤ arc ) I ) prime mode lead r hr Pm Pp arc tail target hPm hPmp harc htail ; simp +decide at this;
  refine' le_trans ( this ( fun i hi hi' => hprime i hi ) ( fun i hi hi' => hrange i hi ) ( fun i hi hi' => _ ) ( fun i hi hi' => _ ) ( fun i hi hi' => _ ) ( fun i hi hi' j hj hj' hij => _ ) ) ( Finset.card_le_card <| Finset.image_subset_image <| Finset.filter_subset _ _ );
  · exact ⟨ by obtain ⟨ hm, hm', hm'', hm''', hm'''' ⟩ := hmode i hi; exact ⟨ hm, hm' ⟩, by obtain ⟨ hm, hm', hm'', hm''', hm'''' ⟩ := hmode i hi; exact hm'', by obtain ⟨ hm, hm', hm'', hm''', hm'''' ⟩ := hmode i hi; exact hm''', by obtain ⟨ hm, hm', hm'', hm''', hm'''' ⟩ := hmode i hi; exact hm'''' ⟩;
  · simpa using hlead i hi;
  · exact htailBudget i hi;
  · exact fun h => hpairPrime i hi j hj hij h

/-- If the two leading digits range over finite sets `A` and `B`, the number of
leading pairs is at most `#A · #B`.  This is the finite combinatorial step turning
packet digit ranges into the paper's `O(MN)` multiplicity.
-/
theorem leading_pair_image_card_le
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (lead : ι → ℤ × ℤ)
    (A B : Finset ℤ)
    (hlead : ∀ i ∈ I, (lead i).1 ∈ A ∧ (lead i).2 ∈ B) :
    (I.image lead).card ≤ A.card * B.card := by
  exact le_trans ( Finset.card_le_card ( Finset.image_subset_iff.mpr fun i hi => Finset.mem_product.mpr ( hlead i hi ) ) ) ( Finset.card_product _ _ ▸ le_rfl )

/-- Combined concrete short-arc multiplicity bound with finite leading-digit
ranges.
-/
theorem concrete_nonterminal_arc_card_le_mul
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (lead : ι → ℤ × ℤ) (A B : Finset ℤ) (r : ℕ) (hr : 1 ≤ r)
    (Pm Pp arc tail : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (harc : 0 ≤ arc) (htail : 0 ≤ tail)
    (hprime : ∀ i ∈ I, 2 ≤ prime i)
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hmode : ∀ i ∈ I, ∃ hm : mode i ≠ zeroFourierIndex d K,
      (firstNonzero (mode i) hm).1 + 1 = r ∧ r < d ∧
      ((lead i).1 : ℝ) = concreteDigitFn (mode i) r ∧
      ((lead i).2 : ℝ) = concreteDigitFn (mode i) (r + 1))
    (hleadSize : ∀ i ∈ I, 1 ≤ |((lead i).1 : ℝ)| ∧
      ((r : ℝ) + 1) * |((lead i).2 : ℝ)| ≤
        (1 / 2) * r * |((lead i).1 : ℝ)| * Pm ∧
      2 * (arc + tail) <
        (r : ℝ) * |((lead i).1 : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (htailBudget : ∀ i ∈ I,
      2 * (K : ℝ) / (prime i : ℝ) ^ (r + 2) ≤ tail)
    (hpairPrime : ∀ i ∈ I, ∀ j ∈ I,
      lead i = lead j → prime i = prime j → i = j)
    (hleadMem : ∀ i ∈ I, (lead i).1 ∈ A ∧ (lead i).2 ∈ B)
    (target : ℝ) :
    (I.filter fun i =>
      |boxFreq (prime i) d K (mode i) - target| ≤ arc).card ≤
      A.card * B.card := by
  refine' le_trans _ ( leading_pair_image_card_le I lead A B hleadMem );
  convert concrete_nonterminal_arc_card I prime mode lead r hr Pm Pp arc tail hPm hPmp harc htail hprime hrange hmode hleadSize htailBudget hpairPrime target using 1

end Erdos731
end

-- === Erdos731.StripConcreteTerminalIncidence ===
section
/-!
# Incidence for concrete terminal Fourier modes

This file specializes terminal incidence to the actual final-coordinate modes of
the concrete Fourier box.  It supplies the cross-prime counting statement used
before applying the multiplicity large sieve to terminal packets.
-/

namespace Erdos731

open Classical

/-- A concrete terminal packet with a fixed final digit satisfies the paper's
single-digit incidence bound.  The exact identity `boxFreq = a / p^d` is derived
from membership in `paperTerminalModes`.
-/
theorem concrete_terminal_indexed_packet_card
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (a : ℤ) (ha : a ≠ 0) (hd : 1 ≤ d)
    (Pm Pp w target : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (hw : 0 ≤ w)
    (hterminal : ∀ i ∈ I, mode i ∈ paperTerminalModes d K)
    (hdigit : ∀ i ∈ I, concreteDigitFn (mode i) d = (a : ℝ))
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hclose : ∀ i ∈ I, |boxFreq (prime i) d K (mode i) - target| ≤ w)
    (hprimeInj : ∀ i ∈ I, ∀ j ∈ I, prime i = prime j → i = j) :
    (I.card : ℝ) ≤ 2 * w * Pp ^ (d + 1) / ((d : ℝ) * |(a : ℝ)|) + 1 := by
  have := terminal_incidence_single ( a : ℝ ) ( by simpa ) d hd Pm Pp w hPm hPmp hw target ( Finset.image ( fun i => ( prime i : ℤ ) ) I ) ?_ ?_ <;> simp_all +decide;
  · rwa [ Finset.card_image_of_injOn fun i hi j hj hij => hprimeInj i hi j hj <| by simpa using hij ] at this;
  · intro i hi
    specialize hclose i hi
    rw [paperTerminal_boxFreq_eq (hterminal i hi)] at hclose
    rw [hdigit i hi] at hclose
    exact hclose

/-- Arc form of concrete terminal incidence, directly suitable for a local
multiplicity estimate.
-/
theorem concrete_terminal_arc_card
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (a : ℤ) (ha : a ≠ 0) (hd : 1 ≤ d)
    (Pm Pp w target : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (hw : 0 ≤ w)
    (hterminal : ∀ i ∈ I, mode i ∈ paperTerminalModes d K)
    (hdigit : ∀ i ∈ I, concreteDigitFn (mode i) d = (a : ℝ))
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hprimeInj : ∀ i ∈ I, ∀ j ∈ I, prime i = prime j → i = j) :
    (((I.filter fun i =>
      |boxFreq (prime i) d K (mode i) - target| ≤ w).card : ℕ) : ℝ) ≤
      2 * w * Pp ^ (d + 1) / ((d : ℝ) * |(a : ℝ)|) + 1 := by
  convert Erdos731.concrete_terminal_indexed_packet_card ( Finset.filter ( fun i => |boxFreq ( prime i ) d K ( mode i ) - target| ≤ w ) I ) ( fun i => prime i ) ( fun i => mode i ) a ha hd Pm Pp w target hPm hPmp hw _ _ _ _ _ using 1;
  · exact fun i hi => hterminal i ( Finset.mem_filter.mp hi |>.1 );
  · exact fun i hi => hdigit i ( Finset.mem_filter.mp hi |>.1 );
  · exact fun i hi => hrange i ( Finset.mem_filter.mp hi |>.1 );
  · grind;
  · exact fun i hi j hj hij => hprimeInj i ( Finset.mem_filter.mp hi |>.1 ) j ( Finset.mem_filter.mp hj |>.1 ) hij

end Erdos731
end

-- === Erdos731.StripConcreteDataAssembly ===
section
/-!
# Assembly of the concrete non-variance strip data

The moving lower and upper prime strips now have all of the arithmetic, support,
and saddle-scale properties required by `StripVarianceData'`.  This module
collects those separately proved eventual estimates with common absolute scale
constants.  Thus the only field of `StripVarianceData'` not supplied here is the
centered aggregate `L²` packet estimate.
-/

namespace Erdos731

open Filter

/-- All concrete inputs to `StripVarianceData'` except the aggregate centered
`L²` estimate, simultaneously at the lower and upper edges and with common
absolute constants. -/
theorem exists_concrete_strip_base_data :
    ∃ c₀ c₁ z₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ z₀ ∧
      ∀ z : ℝ, z₀ ≤ z → ∀ᶠ X : ℕ in atTop,
        ((∀ p ∈ lowerStripPrimes X z, p.Prime) ∧
         (∀ p ∈ lowerStripPrimes X z,
            4 * X ≤ p ^ (lowerStripD X z + 1)) ∧
         (∀ p ∈ lowerStripPrimes X z,
            ((p ^ lowerStripD X z : ℕ) : ℝ) / X ≤ 1 / 8) ∧
         (∀ p ∈ lowerStripPrimes X z,
            (p : ℝ) ≤ calF X * Real.exp (-z)) ∧
         c₀ * Real.exp (-2 * z) ≤ lowerStripM X z ∧
         lowerStripM X z ≤ c₁ * Real.exp (-2 * z)) ∧
        ((∀ p ∈ upperStripPrimes X z, p.Prime) ∧
         (∀ p ∈ upperStripPrimes X z,
            4 * X ≤ p ^ (upperStripD X z + 1)) ∧
         (∀ p ∈ upperStripPrimes X z,
            (p : ℝ) ≤ calF X * Real.exp z) ∧
         c₀ * Real.exp (2 * z) ≤ upperStripM X z ∧
         upperStripM X z ≤ c₁ * Real.exp (2 * z)) := by
  obtain ⟨a₀, a₁, za, ha₀, ha₁, hza, ha⟩ := lowerStripM_scale
  obtain ⟨b₀, b₁, zb, hb₀, hb₁, hzb, hb⟩ := upperStripM_scale
  refine ⟨min a₀ b₀, max a₁ b₁, max za zb,
    lt_min ha₀ hb₀, lt_max_of_lt_left ha₁, le_max_of_le_left hza, ?_⟩
  intro z hz
  have hza' : za ≤ z := le_trans (le_max_left za zb) hz
  have hzb' : zb ≤ z := le_trans (le_max_right za zb) hz
  filter_upwards [ha z hza', hb z hzb', lowerStripPrimes_pow_bound z,
    upperStripPrimes_pow_bound z, lowerStripPrimes_period_ratio z,
    lowerStripU_eventually_pos z, upperStripU_eventually_pos z] with
      X hmassL hmassU hpowL hpowU hperiod hUL hUU
  refine ⟨⟨?_, hpowL, hperiod, ?_, ?_, ?_⟩,
    ⟨?_, hpowU, ?_, ?_, ?_⟩⟩
  · exact fun p hp => (lowerStripPrimes_ledger hp).1
  · exact fun p hp => lowerStripPrimes_le_edge hUL hp
  · exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left a₀ b₀) (Real.exp_nonneg _))
      hmassL.1
  · exact le_trans hmassL.2
      (mul_le_mul_of_nonneg_right (le_max_left a₁ b₁) (Real.exp_nonneg _))
  · exact fun p hp => (upperStripPrimes_ledger hp).1
  · exact fun p hp => upperStripPrimes_le_edge hUU hp
  · exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_right a₀ b₀) (Real.exp_nonneg _))
      hmassU.1
  · exact le_trans hmassU.2
      (mul_le_mul_of_nonneg_right (le_max_right a₁ b₁) (Real.exp_nonneg _))

/-- The sole remaining concrete input: a uniform centered `L²` estimate for
both moving strips.  All packet, truncation, and center-error work can target
this proposition directly. -/
def ConcreteStripL2Data : Prop :=
  ∃ c z₀ : ℝ, 0 < c ∧ 1 ≤ z₀ ∧
    ∀ z : ℝ, z₀ ≤ z → ∀ᶠ X : ℕ in atTop,
      (l2X X (fun n => Sd (1 / 100) (lowerStripPrimes X z)
        (lowerStripD X z) n - lowerStripM X z)) ^ 2 ≤
          c * lowerStripM X z ∧
      (l2X X (fun n => Sd (1 / 100) (upperStripPrimes X z)
        (upperStripD X z) n - upperStripM X z)) ^ 2 ≤
          c * upperStripM X z

/-- The packet `L²` proposition completes the repaired strip-variance input.
This theorem formally isolates the whole remaining paper-level obligation to
`ConcreteStripL2Data`; every arithmetic, support, and saddle-scale field is
provided by `exists_concrete_strip_base_data`. -/
theorem stripVarianceData'_of_concreteStripL2Data
    (hL2 : ConcreteStripL2Data) : StripVarianceData' := by
  obtain ⟨c, zL2, hc, hzL2, hL2⟩ := hL2
  obtain ⟨c₀, c₁, zbase, hc₀, hc₁, hzbase, hbase⟩ :=
    exists_concrete_strip_base_data
  refine ⟨c, c₀, c₁, max zL2 zbase, hc, hc₀, hc₁,
    le_max_of_le_left hzL2, ?_⟩
  intro z hz
  have hzL2' : zL2 ≤ z := le_trans (le_max_left zL2 zbase) hz
  have hzbase' : zbase ≤ z := le_trans (le_max_right zL2 zbase) hz
  obtain ⟨Xb, hXb⟩ := eventually_atTop.mp (hbase z hzbase')
  obtain ⟨Xl, hXl⟩ := eventually_atTop.mp (hL2 z hzL2')
  refine ⟨max Xb Xl, fun X hX _hX1 => ?_⟩
  obtain ⟨hbelow, habove⟩ := hXb X (le_trans (le_max_left Xb Xl) hX)
  obtain ⟨hLbelow, hLabove⟩ := hXl X (le_trans (le_max_right Xb Xl) hX)
  refine ⟨⟨1 / 100, lowerStripPrimes X z, lowerStripD X z,
    hbelow.1, hbelow.2.1, hbelow.2.2.1, hbelow.2.2.2.1, ?_, ?_, ?_⟩,
    ⟨1 / 100, upperStripPrimes X z, upperStripD X z,
      habove.1, habove.2.1, habove.2.2.1, ?_, ?_, ?_⟩⟩
  · simpa [lowerStripM] using hbelow.2.2.2.2.1
  · simpa [lowerStripM] using hbelow.2.2.2.2.2
  · simpa [lowerStripM] using hLbelow
  · simpa [upperStripM] using habove.2.2.2.1
  · simpa [upperStripM] using habove.2.2.2.2
  · simpa [upperStripM] using hLabove

/-- Once the concrete aggregate packet estimate is established, the complete
mesoscopic tail theorem follows with no further analytic hypotheses. -/
theorem mesoscopicTailBounds_of_concreteStripL2Data
    (hL2 : ConcreteStripL2Data) : MesoscopicTailBounds :=
  mesoscopicTailBounds_of_stripVarianceData'
    (stripVarianceData'_of_concreteStripL2Data hL2)

/-- Paper theorem `thm:no-equivalent`, now reduced exactly to the concrete
aggregate packet estimate. -/
theorem no_dyadically_regular_equivalent_of_concreteStripL2Data
    (hL2 : ConcreteStripL2Data) :
    ¬ ∃ f : ℕ → ℝ, dyadicRegular f ∧
      tendstoOneInDensity (fun n => (A n : ℝ) / f n) :=
  no_dyadically_regular_equivalent
    (mesoscopicTailBounds_of_concreteStripL2Data hL2)

/-- Paper corollary `cor:global`, likewise reduced to the same concrete packet
estimate. -/
theorem global_density_tight_of_concreteStripL2Data
    (hL2 : ConcreteStripL2Data) :
    Odens (fun n => Real.log (A n) - Real.sqrt (cval * Real.log n) -
      (1 / 4) * Real.log (Real.log n)) :=
  global_density_tight (mesoscopicTailBounds_of_concreteStripL2Data hL2)

/-- The concrete masses appearing in the preceding package are definitionally
exactly the complete-period sums required by `StripVarianceData'`. -/
theorem lowerStripM_eq_period_sum (X z : ℝ) :
    lowerStripM X z =
      ∑ p ∈ lowerStripPrimes X z,
        periodMean (p ^ lowerStripD X z)
          (fun n => wp (1 / 100) p (lowerStripD X z) n) := by
  rfl

/-- Upper-edge counterpart of `lowerStripM_eq_period_sum`. -/
theorem upperStripM_eq_period_sum (X z : ℝ) :
    upperStripM X z =
      ∑ p ∈ upperStripPrimes X z,
        periodMean (p ^ upperStripD X z)
          (fun n => wp (1 / 100) p (upperStripD X z) n) := by
  rfl

end Erdos731
end
