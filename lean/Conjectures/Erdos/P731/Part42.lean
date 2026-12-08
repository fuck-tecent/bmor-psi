import Mathlib
import Conjectures.Erdos.P731.Part21
import Conjectures.Erdos.P731.Part32
import Conjectures.Erdos.P731.Part34
import Conjectures.Erdos.P731.Part35
import Conjectures.Erdos.P731.Part41

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteEndgame ===
section
/-!
# The master packet assembly and endgame

This module carries out the final assembly reducing the sole remaining paper
obligation `ConcreteStripL2Data` to a single clean *packet `L²` bound* on the
finite Fourier truncation of the two moving strips.  The truncation-error and
center-error bookkeeping (the `δ`-chain) is discharged here, so that the only
input left is the aggregate large-sieve packet estimate for the truncated
Fourier product.
-/

namespace Erdos731

open Filter
open scoped BigOperators Real

/-- **The isolated remaining obligation: the aggregate packet `L²` bound.**
It states that the centered *finite Fourier truncation* of both moving strips has
block `L²` norm `O(√M)`.  This is exactly the large-sieve packet estimate for
the truncated product; every other ingredient of `ConcreteStripL2Data` is
supplied unconditionally below. -/
def ConcreteStripPacketBound : Prop :=
  ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
    l2X X (fun n =>
        (∑ p ∈ lowerStripPrimes X z,
          (WpProduct (1 / 100) p (lowerStripD X z) (lowerStripK X z) n).re) -
        ∑ _p ∈ lowerStripPrimes X z, StripMinorant.Ad (1 / 100) (lowerStripD X z)) ≤
      Cp * Real.sqrt (lowerStripM X z) ∧
    l2X X (fun n =>
        (∑ p ∈ upperStripPrimes X z,
          (WpProduct (1 / 100) p (upperStripD X z) (upperStripK X z) n).re) -
        ∑ _p ∈ upperStripPrimes X z, StripMinorant.Ad (1 / 100) (upperStripD X z)) ≤
      Cp * Real.sqrt (upperStripM X z)

/-- Lower-strip Fourier cutoff is eventually positive. -/
lemma lowerStripK_eventually_one (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ lowerStripK X z := by
  filter_upwards [(lowerStrip_endpoints_tendsto z).1.eventually_ge_atTop 1] with X hX
  unfold lowerStripK
  have : (1:ℝ) ≤ (lowerStripPp X z) ^ (1/10 : ℝ) := by
    simpa using Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/10)
  exact Nat.one_le_floor_iff _ |>.mpr this

/-- Upper-strip Fourier cutoff is eventually positive. -/
lemma upperStripK_eventually_one (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ upperStripK X z := by
  filter_upwards [(upperStrip_endpoints_tendsto z).1.eventually_ge_atTop 1] with X hX
  unfold upperStripK
  have : (1:ℝ) ≤ (upperStripPp X z) ^ (1/10 : ℝ) := by
    simpa using Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/10)
  exact Nat.one_le_floor_iff _ |>.mpr this

/-- **Center identity (lower strip).**  The complete-period mean of the truncated
Fourier product equals the model mass `A_d` (character orthogonality over a full
period; valid because `2K < p`). -/
lemma lowerStrip_center_identity (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ lowerStripPrimes X z,
      periodMean (p ^ lowerStripD X z)
        (fun n => (WpProduct (1 / 100) p (lowerStripD X z) (lowerStripK X z) n).re) =
        StripMinorant.Ad (1 / 100) (lowerStripD X z) := by
  filter_upwards [lowerStrip_parameter_ledger z] with X hledg p hp
  have hp1 : 1 < p := (hledg.1 p hp).one_lt
  have hcut := hledg.2.2.2.2.1
  have hmem := mem_lowerStripPrimes.mp hp
  have hle : 2 * lowerStripK X z ≤ ⌊lowerStripPm X z⌋₊ :=
    Nat.le_floor (by push_cast; linarith [hcut])
  exact periodMean_re_WpProduct_eq_Ad (1 / 100) (by norm_num) (by norm_num) p
    (lowerStripD X z) (lowerStripK X z) hp1 (by omega)

/-- **Center identity (upper strip).** -/
lemma upperStrip_center_identity (z : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ upperStripPrimes X z,
      periodMean (p ^ upperStripD X z)
        (fun n => (WpProduct (1 / 100) p (upperStripD X z) (upperStripK X z) n).re) =
        StripMinorant.Ad (1 / 100) (upperStripD X z) := by
  filter_upwards [upperStrip_parameter_ledger z] with X hledg p hp
  have hp1 : 1 < p := (hledg.1 p hp).one_lt
  have hcut := hledg.2.2.2.1
  have hmem := mem_upperStripPrimes.mp hp
  have hle : 2 * upperStripK X z ≤ ⌊upperStripPm X z⌋₊ :=
    Nat.le_floor (by push_cast; linarith [hcut])
  exact periodMean_re_WpProduct_eq_Ad (1 / 100) (by norm_num) (by norm_num) p
    (upperStripD X z) (upperStripK X z) hp1 (by omega)

/-- **Generic single-edge assembly.**  Combines the packet `L²` bound, the
truncation budget, and the center identity for one strip into the squared
centered `L²` estimate. -/
lemma edge_square_le
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (M Cp δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hMeq : M = ∑ p ∈ P, periodMean (p ^ d) (fun m => wp (1 / 100) p d m))
    (hcid : ∀ p ∈ P, periodMean (p ^ d)
        (fun n => (WpProduct (1 / 100) p d K n).re) = StripMinorant.Ad (1 / 100) d)
    (hpprime : ∀ p ∈ P, 0 < p)
    (hbudget : (P.card : ℝ) * δ ≤ Real.sqrt M)
    (hclosepoint : ∀ p n,
        |wp (1 / 100) p d n - (WpProduct (1 / 100) p d K n).re| ≤ δ)
    (hpk : l2X X (fun n => (∑ p ∈ P, (WpProduct (1 / 100) p d K n).re)
        - ∑ _p ∈ P, StripMinorant.Ad (1 / 100) d) ≤ Cp * Real.sqrt M) :
    (l2X X (fun n => Sd (1 / 100) P d n - M)) ^ 2 ≤ (Cp + 2) ^ 2 * M := by
  have hcenter :
      |(∑ p ∈ P, StripMinorant.Ad (1 / 100) d)
        - ∑ p ∈ P, periodMean (p ^ d) (fun m => wp (1 / 100) p d m)|
      ≤ 1 * Real.sqrt M := by
    rw [one_mul]
    refine le_trans ?_ hbudget
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun p hp => ?_))
      (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hpd : 0 < ((p ^ d : ℕ) : ℝ) := by
      have := hpprime p hp; positivity
    rw [← hcid p hp]
    simp only [periodMean]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have h1 : |1 / ((p ^ d : ℕ) : ℝ)| = 1 / ((p ^ d : ℕ) : ℝ) := by
      rw [abs_of_pos]; positivity
    rw [h1]
    have h2 : |∑ r ∈ Finset.range (p ^ d),
          ((WpProduct (1 / 100) p d K r).re - wp (1 / 100) p d r)|
        ≤ ((p ^ d : ℕ) : ℝ) * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (fun r hr => ?_))
        (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
      rw [abs_sub_comm]; exact hclosepoint p r
    calc 1 / ((p ^ d : ℕ) : ℝ)
            * |∑ r ∈ Finset.range (p ^ d),
                ((WpProduct (1 / 100) p d K r).re - wp (1 / 100) p d r)|
        ≤ 1 / ((p ^ d : ℕ) : ℝ) * (((p ^ d : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ := by field_simp
  have key := concrete_centered_square_le_of_packet X hX M Cp 1 1 P
    (fun p n => wp (1 / 100) p d n)
    (fun p n => (WpProduct (1 / 100) p d K n).re)
    (fun p => periodMean (p ^ d) (fun m => wp (1 / 100) p d m))
    (fun _ => StripMinorant.Ad (1 / 100) d)
    δ hM hδ (fun p _ n _ => hclosepoint p n) hpk
    (by rw [one_mul]; exact hbudget) hcenter
  have e1 : (fun n => (∑ p ∈ P, wp (1 / 100) p d n)
        - ∑ p ∈ P, periodMean (p ^ d) (fun m => wp (1 / 100) p d m))
      = (fun n => Sd (1 / 100) P d n - M) := by
    funext n; rw [hMeq]; rfl
  rw [e1] at key
  calc (l2X X (fun n => Sd (1 / 100) P d n - M)) ^ 2
      ≤ (Cp + 1 + 1) ^ 2 * M := key
    _ = (Cp + 2) ^ 2 * M := by ring

/-- **The master reduction.**  Given the packet `L²` bound for the truncated
Fourier product, the full concrete strip `L²` data follows: the truncation-error
and center-error terms are absorbed by the truncation budget, which is
`o(√M)` (`lowerStrip_cardDelta_tendsto`, `upperStrip_cardDelta_tendsto`), while
the mass stays `≥ c₀ e^{∓2z}` (`exists_concrete_strip_base_data`). -/
theorem concreteStripL2Data_of_packetBound
    (h : ConcreteStripPacketBound) : ConcreteStripL2Data := by
  obtain ⟨Cp, hCp0, hpk⟩ := h
  obtain ⟨c₀, c₁, zb, hc₀, hc₁, hzb, hbase⟩ := exists_concrete_strip_base_data
  refine ⟨(Cp + 2) ^ 2, max 1 zb, by positivity, le_max_left _ _, ?_⟩
  intro z hz
  have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz
  have hzb' : zb ≤ z := le_trans (le_max_right _ _) hz
  -- Lower truncation budget from the decay `card·δ → 0` and mass `≥ c₀ e^{-2z}`.
  have hbudL : ∀ᶠ X : ℕ in atTop,
      ((lowerStripPrimes X z).card : ℝ) * lowerStripDelta X z ≤
        Real.sqrt (lowerStripM X z) := by
    have hεpos : (0 : ℝ) < Real.sqrt c₀ * Real.exp (-z) :=
      mul_pos (Real.sqrt_pos.mpr hc₀) (Real.exp_pos _)
    filter_upwards [(lowerStrip_cardDelta_tendsto z).eventually_le_const hεpos,
      hbase z hzb'] with X hlt hb
    have hMlb : c₀ * Real.exp (-2 * z) ≤ lowerStripM X z := hb.1.2.2.2.2.1
    have he : Real.exp (-2 * z) = (Real.exp (-z)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hsqrt : Real.sqrt (c₀ * Real.exp (-2 * z)) = Real.sqrt c₀ * Real.exp (-z) := by
      rw [Real.sqrt_mul hc₀.le, he, Real.sqrt_sq (Real.exp_nonneg _)]
    have : Real.sqrt c₀ * Real.exp (-z) ≤ Real.sqrt (lowerStripM X z) := by
      rw [← hsqrt]; exact Real.sqrt_le_sqrt hMlb
    linarith [hlt, this]
  -- Upper truncation budget.
  have hbudU : ∀ᶠ X : ℕ in atTop,
      ((upperStripPrimes X z).card : ℝ) * upperStripDelta X z ≤
        Real.sqrt (upperStripM X z) := by
    have hεpos : (0 : ℝ) < Real.sqrt c₀ * Real.exp z :=
      mul_pos (Real.sqrt_pos.mpr hc₀) (Real.exp_pos _)
    filter_upwards [(upperStrip_cardDelta_tendsto z).eventually_le_const hεpos,
      hbase z hzb'] with X hlt hb
    have hMlb : c₀ * Real.exp (2 * z) ≤ upperStripM X z := hb.2.2.2.2.1
    have he : Real.exp (2 * z) = (Real.exp z) ^ 2 := by
      rw [show (2 : ℝ) * z = ((2 : ℕ) : ℝ) * z by norm_num, Real.exp_nat_mul]
    have hsqrt : Real.sqrt (c₀ * Real.exp (2 * z)) = Real.sqrt c₀ * Real.exp z := by
      rw [Real.sqrt_mul hc₀.le, he, Real.sqrt_sq (Real.exp_nonneg _)]
    have : Real.sqrt c₀ * Real.exp z ≤ Real.sqrt (upperStripM X z) := by
      rw [← hsqrt]; exact Real.sqrt_le_sqrt hMlb
    linarith [hlt, this]
  filter_upwards [hpk z hz1, lowerStrip_center_identity z, hbudL,
    lowerStripK_eventually_one z, upperStrip_center_identity z, hbudU,
    upperStripK_eventually_one z, lowerStripM_eventually_pos z, upperStripM_eventually_pos z,
    lowerStrip_parameter_ledger z, upperStrip_parameter_ledger z,
    Filter.eventually_ge_atTop 1]
    with X hpkX hcidL hbL hKL hcidU hbU hKU hMLpos hMUpos hledgL hledgU hX1
  refine ⟨?_, ?_⟩
  · exact edge_square_le X hX1 (lowerStripPrimes X z) (lowerStripD X z) (lowerStripK X z)
      (lowerStripM X z) Cp (lowerStripDelta X z) hMLpos.le (lowerStripDelta_nonneg X z)
      rfl hcidL (fun p hp => (hledgL.1 p hp).pos) hbL
      (fun p n => wp_sub_re_WpProduct_le (1 / 100) (by norm_num) (by norm_num) 50
        (by norm_num) (lowerStripK X z) hKL p (lowerStripD X z) n)
      hpkX.1
  · exact edge_square_le X hX1 (upperStripPrimes X z) (upperStripD X z) (upperStripK X z)
      (upperStripM X z) Cp (upperStripDelta X z) hMUpos.le (upperStripDelta_nonneg X z)
      rfl hcidU (fun p hp => (hledgU.1 p hp).pos) hbU
      (fun p n => wp_sub_re_WpProduct_le (1 / 100) (by norm_num) (by norm_num) 50
        (by norm_num) (upperStripK X z) hKU p (upperStripD X z) n)
      hpkX.2

/-- The mesoscopic tail theorem, reduced to the isolated packet `L²` bound. -/
theorem mesoscopicTailBounds_of_packetBound
    (h : ConcreteStripPacketBound) : MesoscopicTailBounds :=
  mesoscopicTailBounds_of_concreteStripL2Data (concreteStripL2Data_of_packetBound h)

/-- Paper theorem `thm:no-equivalent`, reduced to the isolated packet `L²` bound. -/
theorem no_dyadically_regular_equivalent_of_packetBound
    (h : ConcreteStripPacketBound) :
    ¬ ∃ f : ℕ → ℝ, dyadicRegular f ∧
      tendstoOneInDensity (fun n => (A n : ℝ) / f n) :=
  no_dyadically_regular_equivalent_of_concreteStripL2Data (concreteStripL2Data_of_packetBound h)

/-- Paper corollary `cor:global`, reduced to the isolated packet `L²` bound. -/
theorem global_density_tight_of_packetBound
    (h : ConcreteStripPacketBound) :
    Odens (fun n => Real.log (A n) - Real.sqrt (cval * Real.log n) -
      (1 / 4) * Real.log (Real.log n)) :=
  global_density_tight_of_concreteStripL2Data (concreteStripL2Data_of_packetBound h)

end Erdos731
end

-- === Erdos731.StripConcretePacketMaster ===
section
/-!
# Master assembly of the concrete packet `L²` bound

This module assembles the sole remaining paper-level obligation
`Erdos731.ConcreteStripPacketBound` from the per-block large-sieve estimates,
the dyadic packet-weight summation majorants, and the terminal ledger limits.

It proceeds through generic, reusable glue lemmas (real-part domination, block
`L²` monotonicity) down to the terminal / nonterminal family bounds.
-/

namespace Erdos731

open scoped BigOperators Real
open Classical

/-- Pointwise domination on the dyadic block transfers to the block `L²`
seminorm. -/
theorem l2X_mono_of_sq_le (X : ℕ) (f g : ℕ → ℝ)
    (h : ∀ n ∈ Finset.Ico X (2 * X), (f n) ^ 2 ≤ (g n) ^ 2) :
    l2X X f ≤ l2X X g := by
  unfold l2X avg
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

/-- The block `L²` seminorm of the real part is dominated by that of the
complex norm. -/
theorem l2X_re_le_norm (X : ℕ) (f : ℕ → ℂ) :
    l2X X (fun n => (f n).re) ≤ l2X X (fun n => ‖f n‖) := by
  apply l2X_mono_of_sq_le
  intro n _
  have hn : ‖f n‖ ^ 2 = Complex.normSq (f n) := (Complex.normSq_eq_norm_sq (f n)).symm
  nlinarith [Complex.normSq_apply (f n), sq_nonneg (f n).im, hn]

/-- **Per-mode reduction (structural).**  A family `L²` bound over a set `S` of
Fourier modes follows from a per-mode block `L²` bound (each mode summed over the
primes `P`) together with a bound on the sum of the per-mode majorants.  This is
the exact tool for the terminal family, where the modes are the single-digit
terminal indices. -/
theorem family_of_permode_bounds
    (X : ℕ) (P : Finset ℕ) (d K : ℕ) (S : Finset (FourierIndex d K)) (Ct M : ℝ)
    (b : FourierIndex d K → ℝ)
    (hb : ∀ m ∈ S,
      l2X X (fun n => ‖∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) ≤ b m)
    (hsum : ∑ m ∈ S, b m ≤ Ct * Real.sqrt M) :
    l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ S,
        boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) ≤ Ct * Real.sqrt M := by
  have hswap : (fun n : ℕ => ‖∑ p ∈ P, ∑ m ∈ S,
        boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖)
      = (fun n : ℕ => ‖∑ m ∈ S, ∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) := by
    funext n; rw [Finset.sum_comm]
  rw [hswap]
  refine le_trans ?_ hsum
  refine le_trans (l2X_mono_of_sq_le X _
    (fun n => ∑ m ∈ S, ‖∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) ?_) ?_
  · intro n _
    have h1 : ‖∑ m ∈ S, ∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖
        ≤ ∑ m ∈ S, ‖∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖ :=
      norm_sum_le _ _
    have h2 : (0:ℝ) ≤ ∑ m ∈ S, ‖∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    nlinarith [norm_nonneg (∑ m ∈ S, ∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)), h1, h2]
  · exact le_trans (l2X_sum_le X S _) (Finset.sum_le_sum hb)

/-- **Per-mode terminal block bound.**  For a single terminal mode `m` (one
nonzero digit `a = concreteDigitFn m d` at the final coordinate), the block `L²`
norm of its cross-prime exponential sum is controlled through the terminal
incidence multiplicity and the block large sieve.  The window `[-1/8, 1/8)` is
valid once `K / Pm^d < 1/8`. -/
theorem terminal_permode_l2X_le
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (hd : 1 ≤ d)
    (Pm Pp : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (hrange : ∀ p ∈ P, (p:ℝ) ∈ Set.Icc Pm Pp)
    (hwin : (K:ℝ) / Pm ^ d < 1/8)
    (m : FourierIndex d K) (hm : m ∈ paperTerminalModes d K) :
    l2X X (fun n => ‖∑ p ∈ P, boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖)
      ≤ Real.sqrt ((2 * (1 / (2 * (X:ℝ))) * Pp ^ (d + 1) / ((d:ℝ) * |(concreteDigitInt m d : ℝ)|) + 2)
          * (1 + 2 * Real.pi))
        * Real.sqrt ((P.card : ℝ) * ‖boxCoeff (1/100) d K m‖ ^ 2) := by
  obtain ⟨hm0, hlast⟩ := mem_paperTerminalModes_iff.mp hm
  have hPp : 0 < Pp := lt_of_lt_of_le hPm hPmp
  set a : ℤ := concreteDigitInt m d with ha_def
  have hdigit_eq : concreteDigitFn m d = (a : ℝ) := concreteDigitFn_eq_cast m d
  have hane : a ≠ 0 := by
    intro h
    have hh := concreteDigitFn_first_ne m hm0
    rw [hlast] at hh; rw [hdigit_eq, h] at hh; simp at hh
  set xreal : ℝ := 2 * (1 / (2 * (X:ℝ))) * Pp ^ (d + 1) / ((d:ℝ) * |(a : ℝ)|) with hx_def
  have hxnn : 0 ≤ xreal := by
    rw [hx_def]; apply div_nonneg
    · apply mul_nonneg (by positivity) (le_of_lt (pow_pos hPp _))
    · positivity
  set R : ℕ := ⌊xreal⌋₊ + 2 with hR_def
  have hR1 : 1 ≤ R := by omega
  have hRbound : xreal + 1 ≤ (R : ℝ) := by
    rw [hR_def]; push_cast; have := Nat.lt_floor_add_one xreal; linarith
  have hRle : (R : ℝ) ≤ xreal + 2 := by
    rw [hR_def]; push_cast; have := Nat.floor_le hxnn; linarith
  have key := concrete_terminal_packet_l2X_le (d := d) (K := K)
    P (fun p => p) (fun _ => (m : FourierIndex d K)) (fun _ => boxCoeff (1/100) d K m) a hane
    X hX hd Pm Pp hPm hPmp
    (fun i _ => hm) (fun i _ => hdigit_eq) hrange
    (fun i _ j _ h => h) R hR1 (by show xreal + 1 ≤ (R:ℝ); exact hRbound)
    (-(1/8 : ℝ)) (1/4) (by norm_num) ?_
  · refine le_trans key ?_
    have hsum_eq : (∑ _i ∈ P, ‖boxCoeff (1/100) d K m‖^2) = (P.card:ℝ)*‖boxCoeff (1/100) d K m‖^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right (by linarith [hRle]) (by positivity)
  · intro i hi
    have hbf : boxFreq i d K m = concreteDigitFn m d / (i:ℝ) ^ d := paperTerminal_boxFreq_eq hm
    have hrangei := hrange i hi
    rw [Set.mem_Icc] at hrangei
    have hip : 0 < (i:ℝ) := lt_of_lt_of_le hPm hrangei.1
    have h1 : |(a:ℝ)| ≤ (K:ℝ) := by
      have := abs_concreteDigitInt_le m d; rw [ha_def]; exact_mod_cast this
    have hd2 : Pm ^ d ≤ (i:ℝ) ^ d := by gcongr; exact hrangei.1
    have hnum : |(a:ℝ)| / (i:ℝ)^d ≤ (K:ℝ)/Pm^d := by
      calc |(a:ℝ)| / (i:ℝ)^d ≤ (K:ℝ) / (i:ℝ)^d := by gcongr
        _ ≤ (K:ℝ)/Pm^d := by gcongr
    have hbound : |boxFreq i d K m| < 1/8 := by
      rw [hbf, abs_div, hdigit_eq, abs_of_pos (show (0:ℝ) < (i:ℝ)^d by positivity)]
      linarith [hnum, hwin]
    rw [abs_lt] at hbound
    exact ⟨by linarith [hbound.1], by linarith [hbound.2]⟩

/-- **Terminal family bound, reduced to a summation inequality.**  Combining the
per-mode terminal block bound with the per-mode structural reduction, the whole
terminal family `L²` bound follows from the single analytic inequality `hsum`
(the terminal Minkowski summation, `eq:terminal-first-small` /
`prop:terminal-contribution`). -/
theorem terminal_family_reduced
    (X : ℕ) (hX : 1 ≤ X) (P : Finset ℕ) (d K : ℕ) (hd : 1 ≤ d)
    (Pm Pp : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (hrange : ∀ p ∈ P, (p:ℝ) ∈ Set.Icc Pm Pp)
    (hwin : (K:ℝ) / Pm ^ d < 1/8) (Ct M : ℝ)
    (hsum : ∑ m ∈ paperTerminalModes d K,
        Real.sqrt ((2 * (1 / (2 * (X:ℝ))) * Pp ^ (d + 1) /
              ((d:ℝ) * |(concreteDigitInt m d : ℝ)|) + 2) * (1 + 2 * Real.pi))
          * Real.sqrt ((P.card : ℝ) * ‖boxCoeff (1/100) d K m‖ ^ 2) ≤ Ct * Real.sqrt M) :
    l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ paperTerminalModes d K,
        boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) ≤ Ct * Real.sqrt M := by
  apply family_of_permode_bounds X P d K (paperTerminalModes d K) Ct M
    (fun m => Real.sqrt ((2 * (1 / (2 * (X:ℝ))) * Pp ^ (d + 1) /
              ((d:ℝ) * |(concreteDigitInt m d : ℝ)|) + 2) * (1 + 2 * Real.pi))
          * Real.sqrt ((P.card : ℝ) * ‖boxCoeff (1/100) d K m‖ ^ 2))
  · intro m hm
    exact terminal_permode_l2X_le X hX P d K hd Pm Pp hPm hPmp hrange hwin m hm
  · exact hsum

/-- **Top-level reduction.**  The centered packet `L²` bound follows from block
`L²` bounds on the two paper packet families (terminal and nonterminal), summed
over the strip primes and taken in complex-norm form. -/
theorem packet_from_families
    (X : ℕ) (P : Finset ℕ) (d K : ℕ) (M Ct Cn : ℝ)
    (hterm : l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ paperTerminalModes d K,
        boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) ≤ Ct * Real.sqrt M)
    (hnon : l2X X (fun n => ‖∑ p ∈ P, ∑ m ∈ paperNonterminalModes d K,
        boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m)‖) ≤ Cn * Real.sqrt M) :
    l2X X (fun n => (∑ p ∈ P, (WpProduct (1/100) p d K n).re) -
        ∑ _p ∈ P, StripMinorant.Ad (1/100) d) ≤ (Ct + Cn) * Real.sqrt M := by
  set A : ℕ → ℂ := fun n => ∑ p ∈ P, ∑ m ∈ paperTerminalModes d K,
      boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m) with hA
  set B : ℕ → ℂ := fun n => ∑ p ∈ P, ∑ m ∈ paperNonterminalModes d K,
      boxCoeff (1/100) d K m * expChar ((n:ℝ) * boxFreq p d K m) with hB
  have hgeq : ∀ n, (∑ p ∈ P, (WpProduct (1/100) p d K n).re) -
      ∑ _p ∈ P, StripMinorant.Ad (1/100) d = (A n + B n).re := by
    intro n
    rw [Complex.add_re, hA, hB]
    simp only [Complex.re_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have h2 := congrArg Complex.re
      (WpProduct_sub_Ad_paper_packet_split (1/100) (by norm_num) (by norm_num) p d K n)
    rw [Complex.sub_re, Complex.add_re] at h2
    rw [← Complex.re_sum, ← Complex.re_sum]
    simpa using h2
  rw [show (fun n => (∑ p ∈ P, (WpProduct (1/100) p d K n).re) -
      ∑ _p ∈ P, StripMinorant.Ad (1/100) d) = (fun n => (A n + B n).re) from funext hgeq]
  calc l2X X (fun n => (A n + B n).re)
      ≤ l2X X (fun n => ‖A n + B n‖) := l2X_re_le_norm X (fun n => A n + B n)
    _ ≤ l2X X (fun n => ‖A n‖ + ‖B n‖) := by
        apply l2X_mono_of_sq_le
        intro n _
        have h1 : ‖A n + B n‖ ≤ ‖A n‖ + ‖B n‖ := norm_add_le _ _
        nlinarith [norm_nonneg (A n + B n), norm_nonneg (A n), norm_nonneg (B n), h1]
    _ ≤ l2X X (fun n => ‖A n‖) + l2X X (fun n => ‖B n‖) := l2X_add_le X _ _
    _ ≤ Ct * Real.sqrt M + Cn * Real.sqrt M := add_le_add hterm hnon
    _ = (Ct + Cn) * Real.sqrt M := by ring

open Filter in
/-- **Full reduction of the remaining obligation.**  `ConcreteStripPacketBound`
follows from block `L²` bounds on the terminal and nonterminal packet families,
for both moving strips, uniformly in `z ≥ 1` and eventually in `X`, with absolute
constants `Ct, Cn`.  This isolates the entire deep analytic content of
`eq:W-variance` to the four family bounds. -/
theorem concreteStripPacketBound_of_families
    (Ct Cn : ℝ) (hCt : 0 ≤ Ct) (hCn : 0 ≤ Cn)
    (hlowerT : ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ lowerStripPrimes X z, ∑ m ∈ paperTerminalModes (lowerStripD X z) (lowerStripK X z),
          boxCoeff (1/100) (lowerStripD X z) (lowerStripK X z) m *
            expChar ((n:ℝ) * boxFreq p (lowerStripD X z) (lowerStripK X z) m)‖)
        ≤ Ct * Real.sqrt (lowerStripM X z))
    (hlowerN : ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ lowerStripPrimes X z, ∑ m ∈ paperNonterminalModes (lowerStripD X z) (lowerStripK X z),
          boxCoeff (1/100) (lowerStripD X z) (lowerStripK X z) m *
            expChar ((n:ℝ) * boxFreq p (lowerStripD X z) (lowerStripK X z) m)‖)
        ≤ Cn * Real.sqrt (lowerStripM X z))
    (hupperT : ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ upperStripPrimes X z, ∑ m ∈ paperTerminalModes (upperStripD X z) (upperStripK X z),
          boxCoeff (1/100) (upperStripD X z) (upperStripK X z) m *
            expChar ((n:ℝ) * boxFreq p (upperStripD X z) (upperStripK X z) m)‖)
        ≤ Ct * Real.sqrt (upperStripM X z))
    (hupperN : ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      l2X X (fun n => ‖∑ p ∈ upperStripPrimes X z, ∑ m ∈ paperNonterminalModes (upperStripD X z) (upperStripK X z),
          boxCoeff (1/100) (upperStripD X z) (upperStripK X z) m *
            expChar ((n:ℝ) * boxFreq p (upperStripD X z) (upperStripK X z) m)‖)
        ≤ Cn * Real.sqrt (upperStripM X z)) :
    ConcreteStripPacketBound := by
  refine ⟨Ct + Cn, by linarith, fun z hz => ?_⟩
  filter_upwards [hlowerT z hz, hlowerN z hz, hupperT z hz, hupperN z hz]
    with X hlT hlN huT huN
  exact ⟨packet_from_families X (lowerStripPrimes X z) (lowerStripD X z) (lowerStripK X z)
      (lowerStripM X z) Ct Cn hlT hlN,
    packet_from_families X (upperStripPrimes X z) (upperStripD X z) (upperStripK X z)
      (upperStripM X z) Ct Cn huT huN⟩

end Erdos731
end
