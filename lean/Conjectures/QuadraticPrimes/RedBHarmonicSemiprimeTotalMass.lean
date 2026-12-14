import Mathlib
import Conjectures.QuadraticPrimes.SieveFinalSign
import Conjectures.QuadraticPrimes.SieveSquareTail
import Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Refute359fb2bfba7687230b3e5a26
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunControls
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.Elementary
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.TypeII
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.Bilinear
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.Sieve

/-!
# Red B · Positive harmonic mass in the semiprime sample for `4 k^2 + 1`

Final assembly of `Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass`.
-/

namespace Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux

open Finset Filter
open scoped BigOperators Classical

noncomputable section

section FinalAssembly

open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

lemma rho_pos_of_dvd_Fq {p k : ℕ} (hp : p.Prime) (hdvd : p ∣ Fq k) : 2 < p ∧ 0 < rho p := by
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have hodd : Odd (Fq k) := ⟨2 * k ^ 2, by unfold Fq; ring⟩
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  refine ⟨hgt2, ?_⟩
  rw [rho_prime_formula hp, ite_eq_right hp2]
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨((2 * k : ℕ) : ZMod p), ?_⟩
    have h0 : ((Fq k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (Fq k) p).mpr hdvd
    have h1 : ((Fq k : ℕ) : ZMod p) = ((2 * k : ℕ) : ZMod p) * ((2 * k : ℕ) : ZMod p) + 1 := by
      unfold Fq; push_cast; ring
    rw [h1] at h0
    linear_combination -h0
  have hne3 : Nat.mod p 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hmod1 : Nat.mod p 4 = 1 := by
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have h1 : Nat.mod p 2 = 1 := Nat.odd_iff.mp hodd
    have hlt : Nat.mod p 4 < 4 := Nat.mod_lt p (by decide)
    have hdiv4 : 4 * (p / 4) + Nat.mod p 4 = p := Nat.div_add_mod p 4
    have hdiv2 : 2 * (p / 2) + Nat.mod p 2 = p := Nat.div_add_mod p 2
    omega
  change 0 < if Nat.mod p 4 = 1 then 2 else 0
  rw [ite_eq_left hmod1]; decide

/-- Pointwise indicator on a finite set of primes `B`. -/
def primeBinIndicator (B : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ n ∈ B then 1 else 0, by simp⟩

lemma primeBinIndicator_apply {B : Finset ℕ} {n : ℕ} (hn : n ≠ 0) :
    primeBinIndicator B n = if n ∈ B then 1 else 0 := by
  simp [primeBinIndicator, hn]

lemma primeBinIndicator_hasPrimeSupport {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    HasPrimeSupport B (primeBinIndicator B) := by
  intro n hn p hp
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  rw [primeBinIndicator_apply hn0] at hn
  have hmem : n ∈ B := by by_contra h; exact hn (ite_eq_right h)
  have hpr : n.Prime := hB n hmem
  have hp_eq : p = n := by
    have h1 := Nat.Prime.primeFactors hpr
    rw [h1, Finset.mem_singleton] at hp; exact hp
  exact hp_eq ▸ hmem

lemma primeBinIndicator_divisorSum {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    divisorSum (primeBinIndicator B) m = ∑ p ∈ B, if p ∣ m then (1 : ℝ) else 0 := by
  unfold divisorSum
  have hsub : B.filter (· ∣ m) ⊆ m.divisors := fun p hp =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, hm⟩
  calc ∑ d ∈ m.divisors, primeBinIndicator B d
      = ∑ d ∈ B.filter (· ∣ m), primeBinIndicator B d := by
        symm; apply Finset.sum_subset hsub
        intro d hd hnot
        have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm)).ne'
        rw [primeBinIndicator_apply hd0]
        exact ite_eq_right fun h => hnot (Finset.mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hd).1⟩)
    _ = ∑ p ∈ B.filter (· ∣ m), (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro p hp
        have hpB := (Finset.mem_filter.mp hp).1
        rw [primeBinIndicator_apply (hB p hpB).ne_zero, ite_eq_left hpB]
    _ = ∑ p ∈ B, if p ∣ m then (1 : ℝ) else 0 := Finset.sum_filter _ _

lemma primeBinIndicator_quadEvenMass {B : Finset ℕ} {U : ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ Odd p ∧ p ≤ U) :
    quadEvenMass U (primeBinIndicator B) = ∑ p ∈ B, quadEvenDensity p := by
  unfold quadEvenMass
  have hsub : B ⊆ oddModuli U := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hB p hp).1.pos, (hB p hp).2.2⟩, (hB p hp).2.1⟩
  calc ∑ d ∈ oddModuli U, primeBinIndicator B d * quadEvenDensity d
      = ∑ p ∈ B, primeBinIndicator B p * quadEvenDensity p := by
        symm; apply Finset.sum_subset hsub
        intro d hd hnot
        have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
        rw [primeBinIndicator_apply hd0, ite_eq_right hnot, zero_mul]
    _ = ∑ p ∈ B, quadEvenDensity p := by
        apply Finset.sum_congr rfl; intro p hp
        rw [primeBinIndicator_apply (hB p hp).1.ne_zero, ite_eq_left hp, one_mul]

/-- Weighted sieve identity linking `∑ k ∈ Ioc (x/2) x, w k * divisorSum c (Fq k)` to
    `quadEvenMass` and `evenError`. -/
lemma weighted_divisorSum_eq_main_add_error {x D : ℕ} (hx : 0 < x) (hxev : Even x)
    (c : ArithmeticFunction ℝ) (hsupp : ∀ d, ¬ (Odd d ∧ d ≤ D) → c d = 0) :
    ∑ k ∈ Finset.Ioc (x / 2) x,
        (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re * divisorSum c (Fq k) =
      (fixedIntegral * (x : ℝ) / 2) * quadEvenMass D c +
        ∑ d ∈ Finset.Ioc 0 D, c d * evenError (x : ℝ) d := by
  have hswap :
      ∑ k ∈ Finset.Ioc (x / 2) x,
        (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re * divisorSum c (Fq k) =
      ∑ d ∈ oddModuli D, c d * evenCount (x : ℝ) d := by
    have hinner : ∀ k ∈ Finset.Ioc (x / 2) x,
        (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re * divisorSum c (Fq k) =
        ∑ d ∈ oddModuli D, if d ∣ Fq k then c d * (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re else 0 := by
      intro k _
      unfold divisorSum
      rw [Finset.mul_sum]
      have h1 : ∑ d ∈ (Fq k).divisors, (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re * c d =
          ∑ d ∈ (Fq k).divisors ∩ oddModuli D, (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re * c d := by
        symm; apply Finset.sum_subset Finset.inter_subset_left
        intro d hd hnot
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Fq_pos k)
        have hnc : ¬ (Odd d ∧ d ≤ D) := fun h => hnot (Finset.mem_inter.mpr ⟨hd, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, h.2⟩, h.1⟩⟩)
        rw [hsupp d hnc, mul_zero]
      rw [h1, ← Finset.sum_filter]
      have hset : (oddModuli D).filter (· ∣ Fq k) = (Fq k).divisors ∩ oddModuli D := by
        ext d; simp only [Finset.mem_filter, Finset.mem_inter, Nat.mem_divisors, oddModuli, Finset.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, (Fq_pos k).ne'⟩, h1⟩, fun ⟨⟨h2, _⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [hset]
      apply Finset.sum_congr rfl; intro d _; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d hd
    have hodd : Odd d := (Finset.mem_filter.mp hd).2
    rw [evenCount_eq_sum_Fq hx hxev hodd, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> ring
  rw [hswap]
  have hsplit : ∑ d ∈ oddModuli D, c d * evenCount (x : ℝ) d =
      (fixedIntegral * (x : ℝ) / 2) * quadEvenMass D c +
        ∑ d ∈ oddModuli D, c d * evenError (x : ℝ) d := by
    unfold quadEvenMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d hd
    have hodd : Odd d := (Finset.mem_filter.mp hd).2
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
    rw [evenError_eq_sub_main hodd]
    simp only [quadEvenDensity, ite_eq_right hd0]
    ring
  rw [hsplit]; congr 1
  apply Finset.sum_subset (fun d hd => by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩)
  intro d hd hnot
  have hdI := Finset.mem_Ioc.mp hd
  have hnc : ¬ (Odd d ∧ d ≤ D) := fun h =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h.2⟩, h.1⟩)
  rw [hsupp d hnc, zero_mul]

set_option maxHeartbeats 800000 in
lemma block_semiprime_thresholds (K L_brun R_rosser : ℕ) (hR_eq : R_rosser = 6000 * (L_brun + 1))
    (CM Csq Ccost c₀ : ℝ) (hCM : 0 < CM) (hCsq : 0 < Csq) (hCcost : 0 ≤ Ccost) (hc₀ : 0 < c₀) :
    let b_rosser : ℝ := 1 / (R_rosser : ℝ)
    ∀ᶠ x : ℕ in atTop,
      2 * K + 1000 ≤ x ∧
      3 ≤ ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ ∧
      230 ≤ ⌊(x : ℝ) ^ richertAlpha⌋₊ ∧
      ((⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) ^ (8 * ((L_brun : ℝ) + 1))) ≤
        (⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊ : ℝ) ∧
      ((2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2) ≤
        ((⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) * (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ)) ∧
      (((2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) : ℝ) ^ b_rosser ≤ (⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ)) ∧
      (x : ℝ) ^ (2 * richertAlpha) ≤ (x : ℝ) ^ richertTheta ∧
      (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta ≤ (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) ∧
      Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log ((⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ)) ≤ 2 / richertBeta + 1 / 200 ∧
      CM / Real.log ((⌊(x : ℝ) ^ richertAlpha⌋₊ : ℝ)) ≤ 1 / 100000 ∧
      ((200 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) *
          (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
        Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ))) ≤
        c₀ * (x : ℝ) / Real.log (x : ℝ) := by
  intro b_rosser
  have hR_pos : 0 < R_rosser := by rw [hR_eq]; positivity
  have hb_pos : 0 < b_rosser := by dsimp [b_rosser]; positivity
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall_z0 : Tendsto (fun x : ℕ => ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp hcast)
  have h1 : ∀ᶠ x : ℕ in atTop, 2 * K + 1000 ≤ x := eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℕ in atTop, 3 ≤ ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ :=
    hSmall_z0.eventually_ge_atTop 3
  have h3 : ∀ᶠ x : ℕ in atTop, 230 ≤ ⌊(x : ℝ) ^ richertAlpha⌋₊ :=
    (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num [richertAlpha])).comp hcast)).eventually_ge_atTop 230
  have h4 : ∀ᶠ x : ℕ in atTop,
      ((⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) ^ (8 * ((L_brun : ℝ) + 1))) ≤
        (⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊ : ℝ) := by
    filter_upwards [eventually_ge_atTop (10 : ℕ),
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 - 1 / 250 by norm_num)).eventually_ge_atTop (2 : ℝ))]
      with x hx10 hgap
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have hfl : (⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) ≤ (x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1))) :=
      Nat.floor_le (by positivity)
    have hpow : ((⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) ^ (8 * ((L_brun : ℝ) + 1))) ≤ (x : ℝ) ^ (1 / 250 : ℝ) := by
      calc _ ≤ ((x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))) ^ (8 * ((L_brun : ℝ) + 1)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (by positivity)
        _ = (x : ℝ) ^ (1 / 250 : ℝ) := by
            rw [← Real.rpow_mul hx0.le]; congr 1
            have hne : ((L_brun : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]; norm_num
    have hsub : (x : ℝ) ^ (1 / 250 : ℝ) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : 2 * (x : ℝ) ^ (1 / 250 : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
        calc 2 * (x : ℝ) ^ (1 / 250 : ℝ) ≤ (x : ℝ) ^ (1 / 200 - 1 / 250 : ℝ) * (x : ℝ) ^ (1 / 250 : ℝ) :=
              mul_le_mul_of_nonneg_right hgap (by positivity)
          _ = (x : ℝ) ^ (1 / 200 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 250 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith only [h1, hge1]
    linarith only [hpow, hsub, Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 200 : ℝ))]
  have h5 : ∀ᶠ x : ℕ in atTop,
      ((2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2) ≤
        ((⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) * (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ)) := by
    filter_upwards [eventually_ge_atTop (100 : ℕ),
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 5 / 1000 by norm_num)).eventually_ge_atTop (8 * (2 : ℝ) ^ (R_rosser + 2)))]
      with x hx100 hgap
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have h2x200 : (200 : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show 200 ≤ 2 * x by omega)
    have hA : (2 * (x : ℝ)) ^ (97 / 100 : ℝ) / 2 ≤ (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := by
        calc (2 : ℝ) ≤ (4 : ℝ) ^ (97 / 100 : ℝ) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith only [h2x200]) (by norm_num)
      linarith only [Nat.lt_floor_add_one ((2 * (x : ℝ)) ^ (97 / 100 : ℝ)), h2]
    have hB : (2 * (x : ℝ)) ^ (24 / 100 : ℝ) / 2 ≤ (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := by
        calc (2 : ℝ) ≤ (32 : ℝ) ^ (24 / 100 : ℝ) := by
              rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith only [h2x200]) (by norm_num)
      linarith only [Nat.lt_floor_add_one ((2 * (x : ℝ)) ^ (24 / 100 : ℝ)), h2]
    calc (2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2
        = ((8 * (2 : ℝ) ^ (R_rosser + 2)) * (x : ℝ) ^ (1205 / 1000 : ℝ)) / 4 := by ring
      _ ≤ ((x : ℝ) ^ (5 / 1000 : ℝ) * (x : ℝ) ^ (1205 / 1000 : ℝ)) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgap (by positivity)) (by norm_num)
      _ = (x : ℝ) ^ (121 / 100 : ℝ) / 4 := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ (2 * (x : ℝ)) ^ (121 / 100 : ℝ) / 4 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hx0.le (by linarith only [hx0]) (by norm_num)) (by norm_num)
      _ = ((2 * (x : ℝ)) ^ (97 / 100 : ℝ) / 2) * ((2 * (x : ℝ)) ^ (24 / 100 : ℝ) / 2) := by
          rw [div_mul_div_comm, ← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := mul_le_mul hA hB (by positivity) (by positivity)
  have h6 : ∀ᶠ x : ℕ in atTop,
      ((2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) : ℝ) ^ b_rosser ≤ (⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) := by
    have hexp_pos : 0 < 1 / (2000 * ((L_brun : ℝ) + 1)) - 2 * b_rosser := by
      dsimp [b_rosser]; rw [hR_eq]
      have hpos : (0 : ℝ) < (L_brun : ℝ) + 1 := by positivity
      rw [sub_pos, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith only [hpos]
    filter_upwards [eventually_ge_atTop (10 : ℕ),
      hcast.eventually ((tendsto_rpow_atTop hexp_pos).eventually_ge_atTop (4 : ℝ))]
      with x hx10 hgap
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have hpow_le : (2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) ≤ 2 * x ^ 2 := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
    have h1 : ((2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) : ℝ) ^ b_rosser ≤ 2 * (x : ℝ) ^ (2 * b_rosser) := by
      calc ((2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) : ℝ) ^ b_rosser
          ≤ (2 * (x : ℝ) ^ 2) ^ b_rosser := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpow_le) hb_pos.le
        _ = (2 : ℝ) ^ b_rosser * ((x : ℝ) ^ 2) ^ b_rosser := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (x : ℝ) ^ (2 * b_rosser) := by
            rw [← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul hx0.le]; push_cast
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hb1 : b_rosser ≤ 1 := by
              dsimp [b_rosser]; rw [div_le_one (by positivity)]; exact_mod_cast hR_pos
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1).trans_eq (Real.rpow_one 2)
    have h2 : 2 * (x : ℝ) ^ (2 * b_rosser) + 1 ≤ (x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1))) := by
      have hstep : 4 * (x : ℝ) ^ (2 * b_rosser) ≤ (x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1))) := by
        calc 4 * (x : ℝ) ^ (2 * b_rosser)
            ≤ (x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)) - 2 * b_rosser) * (x : ℝ) ^ (2 * b_rosser) :=
              mul_le_mul_of_nonneg_right hgap (by positivity)
          _ = (x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1))) := by rw [← Real.rpow_add hx0]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (2 * b_rosser) := Real.one_le_rpow hx1 (by positivity)
      linarith only [hstep, hge1]
    linarith only [h1, h2, Nat.lt_floor_add_one ((x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1))))]
  have h7 : ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (2 * richertAlpha) ≤ (x : ℝ) ^ richertTheta := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx2
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num [richertAlpha, richertTheta])
  have h8 : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta ≤ (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) := by
    filter_upwards [eventually_ge_atTop (10 : ℕ),
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 97 / 100 - (1 / 200 + richertBeta) by norm_num [richertBeta])).eventually_ge_atTop (2 : ℝ))]
      with x hx10 hgap
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have h1 : 2 * ((x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta) ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := by
      rw [← Real.rpow_add hx0]
      calc 2 * (x : ℝ) ^ (1 / 200 + richertBeta)
          ≤ (x : ℝ) ^ (97 / 100 - (1 / 200 + richertBeta)) * (x : ℝ) ^ (1 / 200 + richertBeta) :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (x : ℝ) ^ (97 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; ring
        _ ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := Real.rpow_le_rpow hx0.le (by linarith only [hx0]) (by norm_num)
    have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by norm_num)) (Real.one_le_rpow hx1 (by norm_num [richertBeta]))
    linarith only [h1, hge1, Nat.lt_floor_add_one ((2 * (x : ℝ)) ^ (97 / 100 : ℝ))]
  have h9 : ∀ᶠ x : ℕ in atTop,
      Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log ((⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ)) ≤ 2 / richertBeta + 1 / 200 := by
    filter_upwards [eventually_ge_atTop (100 : ℕ),
      hcast.eventually ((Real.tendsto_log_atTop).eventually_ge_atTop (10000 : ℝ))]
      with x hx100 hlogx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hden : richertBeta * Real.log (x : ℝ) - 1 ≤ Real.log ((⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ)) := by
      have hfl : (x : ℝ) ^ richertBeta / 2 ≤ (⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ) := by
        have h2 : (2 : ℝ) ≤ (x : ℝ) ^ richertBeta := by
          have hx10 : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 10 ≤ x by omega)
          calc (2 : ℝ) ≤ (4 : ℝ) ^ richertBeta := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [richertBeta])
            _ ≤ (x : ℝ) ^ richertBeta := Real.rpow_le_rpow (by norm_num) (by linarith only [hx10]) (by norm_num [richertBeta])
        linarith only [Nat.lt_floor_add_one ((x : ℝ) ^ richertBeta), h2]
      have h1 := Real.log_le_log (by positivity) hfl
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx0] at h1
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [h1, hlog2]
    have hden_pos : 0 < richertBeta * Real.log (x : ℝ) - 1 := by norm_num [richertBeta]; linarith only [hlogx]
    have h1 : Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log ((⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ)) ≤
        (2 * Real.log (x : ℝ) + 4) / (richertBeta * Real.log (x : ℝ) - 1) := by
      have hnum4 : Real.log ((5 * x ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) + 4 := by
        push_cast; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
        linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)]
      exact div_le_div₀ (by linarith only [hlogx]) hnum4 hden_pos hden
    refine h1.trans ?_
    rw [div_le_iff₀ hden_pos]
    norm_num [richertBeta]; linarith only [hlogx]
  have h10 : ∀ᶠ x : ℕ in atTop, CM / Real.log ((⌊(x : ℝ) ^ richertAlpha⌋₊ : ℝ)) ≤ 1 / 100000 := by
    have ht : Tendsto (fun x : ℕ => Real.log ((⌊(x : ℝ) ^ richertAlpha⌋₊ : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (hcast.comp (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num [richertAlpha])).comp hcast)))
    filter_upwards [ht.eventually_ge_atTop (100000 * CM + 1)] with x hbig
    have hpos : 0 < Real.log ((⌊(x : ℝ) ^ richertAlpha⌋₊ : ℝ)) := by linarith only [hbig, hCM]
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith only [hbig]
  have h11 : ∀ᶠ x : ℕ in atTop,
      ((200 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) *
          (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
        Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ))) ≤
        c₀ * (x : ℝ) / Real.log (x : ℝ) := by
    let E_pow : ℕ := (R_rosser + 1) ^ 2 + 1
    let ε_log : ℝ := 1 / (80000 * (E_pow : ℝ))
    have hε_log : 0 < ε_log := by dsimp [ε_log, E_pow]; positivity
    have hlog_small : ∀ᶠ x : ℕ in atTop,
        (2 + 4 * Real.log (x : ℝ)) ≤ (x : ℝ) ^ ε_log := by
      filter_upwards [eventually_ge_atTop (10 : ℕ),
        hcast.eventually ((tendsto_rpow_atTop (show 0 < ε_log / 2 by positivity)).eventually_ge_atTop (2 + 8 / ε_log))]
        with x hx10 hbig
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      have h1 : Real.log ((x : ℝ) ^ (ε_log / 2)) ≤ (x : ℝ) ^ (ε_log / 2) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [])
      rw [Real.log_rpow hx0] at h1
      have h2 : 4 * Real.log (x : ℝ) ≤ (8 / ε_log) * (x : ℝ) ^ (ε_log / 2) := by
        have hstep := (le_div_iff₀' (show 0 < ε_log / 2 by positivity)).mpr
          (by linarith only [h1] : (ε_log / 2) * Real.log (x : ℝ) ≤ (x : ℝ) ^ (ε_log / 2))
        have heq : (x : ℝ) ^ (ε_log / 2) / (ε_log / 2) = (2 / ε_log) * (x : ℝ) ^ (ε_log / 2) := by
          field_simp [hε_log.ne']
        rw [heq] at hstep
        exact (mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
      have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (ε_log / 2) := Real.one_le_rpow hx1 (by positivity)
      calc 2 + 4 * Real.log (x : ℝ) ≤ (2 + 8 / ε_log) * (x : ℝ) ^ (ε_log / 2) := by linarith only [h2, hge1]
        _ ≤ (x : ℝ) ^ (ε_log / 2) * (x : ℝ) ^ (ε_log / 2) := mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = (x : ℝ) ^ ε_log := by rw [← Real.rpow_add hx0]; congr 1; ring
    filter_upwards [eventually_ge_atTop (100 : ℕ), hlog_small,
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40000 by norm_num)).eventually_ge_atTop (400 * (Ccost + 1) / c₀ + 1)),
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (8 * Csq / c₀ + 1)),
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < richertAlpha by norm_num [richertAlpha])).eventually_ge_atTop (6 : ℝ))]
      with x hx100 hls hbig1 hbig2 hz6
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this; exact this
    have hlogN : 1 + (Nat.log 2 (x ^ 2) + 1 : ℝ) ≤ 2 + 4 * Real.log (x : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (x ^ 2)) ≤ (x : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_log_le_self 2 (by positivity)
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1
      nlinarith only [h1, hlog2_ge, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (x ^ 2))]
    have hpow_log : (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * Real.log (x : ℝ) ≤
        (x : ℝ) ^ (1 / 80000 : ℝ) := by
      have h1 : 1 + (Nat.log 2 (x ^ 2) + 1 : ℝ) ≤ (x : ℝ) ^ ε_log := hlogN.trans hls
      have h2 : Real.log (x : ℝ) ≤ (x : ℝ) ^ ε_log := by linarith only [hls, hlogx_pos]
      calc (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * Real.log (x : ℝ)
          ≤ ((x : ℝ) ^ ε_log) ^ ((R_rosser + 1) ^ 2) * (x : ℝ) ^ ε_log :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 hlogx_pos.le (by positivity)
        _ = ((x : ℝ) ^ ε_log) ^ E_pow := (pow_succ ((x : ℝ) ^ ε_log) ((R_rosser + 1) ^ 2)).symm
        _ = (x : ℝ) ^ (1 / 80000 : ℝ) := by
            rw [← Real.rpow_natCast ((x : ℝ) ^ ε_log) E_pow, ← Real.rpow_mul hx0.le]
            congr 1; dsimp [ε_log]
            have hne : (E_pow : ℝ) ≠ 0 := by dsimp [E_pow]; positivity
            field_simp [hne]
    have ht1 : (200 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) *
        (x : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤ (c₀ * (x : ℝ) / Real.log (x : ℝ)) / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hlogx_pos]
      calc (200 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) *
              (x : ℝ) ^ (1 - 1 / 20000 : ℝ) * 2 * Real.log (x : ℝ)
          = (400 * (Ccost + 1)) * ((1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * Real.log (x : ℝ)) *
              (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by ring
        _ ≤ (400 * (Ccost + 1)) * (x : ℝ) ^ (1 / 80000 : ℝ) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by gcongr
        _ = (400 * (Ccost + 1)) * (x : ℝ) ^ (1 - 3 / 80000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ (400 * (Ccost + 1)) * (x : ℝ) ^ (1 - 1 / 40000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
        _ ≤ (c₀ * (x : ℝ) ^ (1 / 40000 : ℝ)) * (x : ℝ) ^ (1 - 1 / 40000 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hstep : 400 * (Ccost + 1) / c₀ ≤ (x : ℝ) ^ (1 / 40000 : ℝ) := by linarith only [hbig1]
            exact (div_le_iff₀ hc₀).mp hstep |>.trans_eq (mul_comm _ _)
        _ = c₀ * (x : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
    have ht2 : Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ)) ≤
        (c₀ * (x : ℝ) / Real.log (x : ℝ)) / 2 := by
      have hfl_ge : (x : ℝ) ^ richertAlpha / 2 ≤ ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) := by
        have hfl6 : 6 ≤ ⌊(x : ℝ) ^ richertAlpha⌋₊ := Nat.le_floor hz6
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith only [Nat.lt_floor_add_one ((x : ℝ) ^ richertAlpha), hz6]
      have hpart : (x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ (1 - richertAlpha) := by
        calc (x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ)
            ≤ (x : ℝ) / ((x : ℝ) ^ richertAlpha / 2) := div_le_div_of_nonneg_left hx0.le (by positivity) hfl_ge
          _ = 2 * ((x : ℝ) ^ (1 : ℝ) / (x : ℝ) ^ richertAlpha) := by rw [Real.rpow_one]; ring
          _ = 2 * (x : ℝ) ^ (1 - richertAlpha) := by rw [← Real.rpow_sub hx0]
      have hsum_le : (x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ) ≤
          3 * (x : ℝ) ^ (7 / 10 : ℝ) := by
        have h1 : (x : ℝ) ^ (1 - richertAlpha) ≤ (x : ℝ) ^ (7 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha])
        have h2 : (x : ℝ) ^ (2 / 3 : ℝ) ≤ (x : ℝ) ^ (7 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith only [hpart, h1, h2]
      have hlogx_le : Real.log (x : ℝ) ≤ (x : ℝ) ^ (1 / 20 : ℝ) := by
        have h1 : Real.log (x : ℝ) ≤ (x : ℝ) ^ ε_log := by linarith only [hls, hlogx_pos]
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
        dsimp [ε_log, E_pow]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith only [sq_nonneg ((R_rosser : ℝ) + 1)]
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hlogx_pos]
      calc Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ)) * 2 * Real.log (x : ℝ)
          ≤ Csq * (3 * (x : ℝ) ^ (7 / 10 : ℝ)) * 2 * (x : ℝ) ^ (1 / 20 : ℝ) := by gcongr
        _ = (6 * Csq) * (x : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show Csq * (3 * (x : ℝ) ^ (7 / 10 : ℝ)) * 2 * (x : ℝ) ^ (1 / 20 : ℝ) =
                (6 * Csq) * ((x : ℝ) ^ (7 / 10 : ℝ) * (x : ℝ) ^ (1 / 20 : ℝ)) by ring,
              ← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ (c₀ * (x : ℝ) ^ (1 / 4 : ℝ)) * (x : ℝ) ^ (3 / 4 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hstep : 8 * Csq / c₀ ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by linarith only [hbig2]
            have h8 := (div_le_iff₀ hc₀).mp hstep
            nlinarith only [h8, hCsq]
        _ = c₀ * (x : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
    linarith only [ht1, ht2]
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩

set_option maxHeartbeats 2400000 in
lemma block_semiprime_lower (K : ℕ) (hnp : ∀ k > K, ¬ (Fq k).Prime) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₁ : ℕ, 100 ≤ X₁ ∧ ∀ x : ℕ, X₁ ≤ x → Even x →
      c₀ * (x : ℝ) / Real.log (x : ℝ) ≤
        (((Finset.Ioc (x / 2) x).filter isSemiprimeSample).card : ℝ) := by
  have hApos := suzukiLowerSieveAmplitude_pos
  obtain ⟨cV, hcV, hV_lo⟩ := quadEvenProduct_ge_inv_log
  obtain ⟨CM, hCM, hMert⟩ := quadEvenDensity_mertens_interval
  obtain ⟨Csq, hCsq, hSqTail⟩ := Conjectures.QuadraticPrimes.SieveSquareTail
  -- Fix Brun presieve parameter `ε_brun = 1 / 100000`
  let ε_brun : ℝ := 1 / 100000
  have hε_brun : 0 < ε_brun := by norm_num [ε_brun]
  obtain ⟨L_brun, hBrun⟩ := quadBrun_presieve hε_brun
  obtain ⟨R_rosser, hR_eq⟩ : ∃ R : ℕ, R = 6000 * (L_brun + 1) := ⟨_, rfl⟩
  have hR_pos : 0 < R_rosser := by rw [hR_eq]; positivity
  let b_rosser : ℝ := 1 / (R_rosser : ℝ)
  have hb_pos : 0 < b_rosser := by dsimp [b_rosser]; positivity
  have hR_ceil : ⌈1 / b_rosser⌉₊ ≤ R_rosser := by
    dsimp [b_rosser]; rw [one_div_one_div, Nat.ceil_natCast]
  obtain ⟨Ccost, hCcost, hCost_dyadic⟩ := rosserWholeCost_dyadic R_rosser
  have hBil := even_bilinear_remainder_bound (1 + R_rosser + 1)
  -- Suzuki lower and upper error margins (scaled by `suzukiLowerSieveAmplitude`)
  let ε_lo : ℝ := suzukiLowerSieveAmplitude / 100000
  let ε_up : ℝ := suzukiLowerSieveAmplitude / 100000
  have hε_lo : 0 < ε_lo := by dsimp [ε_lo]; positivity
  have hε_up : 0 < ε_up := by dsimp [ε_up]; positivity
  have hRosLo := quadEvenSieve_lower_density (s := 120 / 31) (by norm_num) hε_lo
  have hRosUp := quadEvenSieve_upper_density hε_up
  have hRosUpExt := quadEvenSieve_upper_density_extended hε_up
  -- Assemble all `∀ᶠ x : ℕ in atTop` conditions
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have htD_lo : Tendsto (fun x : ℕ => ⌈(x : ℝ) ^ richertTheta⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num [richertTheta] : (0 : ℝ) < richertTheta)).comp hcast)
  have htD_min : Tendsto (fun x : ℕ => ⌈(x : ℝ) ^ (richertTheta - richertBeta)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num [richertTheta, richertBeta] : (0 : ℝ) < richertTheta - richertBeta)).comp hcast)
  have hRosLo_x := htD_lo.eventually hRosLo
  have hRosUp_x := htD_lo.eventually hRosUp
  have hRosUpExt_x := htD_min.eventually (eventually_forall_ge_atTop.mpr hRosUpExt)
  have hSmall_z0 : Tendsto (fun x : ℕ => ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp hcast)
  -- Pick final constant `c₀`
  let c₀ : ℝ := (1 / 1000) * cV * suzukiLowerSieveAmplitude
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hEv := block_semiprime_thresholds K L_brun R_rosser hR_eq CM Csq Ccost c₀ hCM hCsq hCcost hc₀
  -- Extract the threshold `X₁`
  have hAll : ∀ᶠ x : ℕ in atTop,
      (∀ (c : ℕ → ℝ) (cost : ℝ), 0 ≤ cost →
        RealBilinearExpansion (Finset.Ioc 0 (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ * ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊))
          c ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ (1 + R_rosser + 1) cost →
        |∑ d ∈ Finset.Ioc 0 (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ * ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊), c d * evenError (x : ℝ) d| ≤
          cost * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) ∧
      (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) →
        (∀ p ∈ P, p < ⌈((⌈(x : ℝ) ^ richertTheta⌉₊ : ℕ) : ℝ) ^ (1 / (120 / 31 : ℝ))⌉₊) →
        quadEvenProduct P * (suzukiContinuousLowerFactor (120 / 31) - ε_lo) ≤
          quadEvenMass ⌈(x : ℝ) ^ richertTheta⌉₊ (rosserArithmeticWeight P ⌈(x : ℝ) ^ richertTheta⌉₊ false)) ∧
      (∀ s : ℝ, 3 / 2 ≤ s → s ≤ 4 → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) →
        (∀ p ∈ P, p < ⌈((⌈(x : ℝ) ^ richertTheta⌉₊ : ℕ) : ℝ) ^ (1 / s)⌉₊) →
        quadEvenMass ⌈(x : ℝ) ^ richertTheta⌉₊ (rosserArithmeticWeight P ⌈(x : ℝ) ^ richertTheta⌉₊ true) ≤
          quadEvenProduct P * (suzukiContinuousUpperFactor s + ε_up)) ∧
      (∀ D ≥ ⌈(x : ℝ) ^ (richertTheta - richertBeta)⌉₊, ∀ s : ℝ, 101 / 100 ≤ s → s ≤ 3 → ∀ z₀ z : ℕ,
        z ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
        let z_eff := min z ⌈(D : ℝ) ^ (2 / 3 : ℝ)⌉₊
        quadPrimesIco z₀ z_eff ⊆ quadPrimesIco z₀ z ∧
        quadEvenMass D (rosserArithmeticWeight (quadPrimesIco z₀ z_eff) D true) ≤
          quadEvenProduct (quadPrimesIco z₀ z) * (suzukiLowerSieveAmplitude / s + ε_up)) ∧
      (∀ d : ℕ, 0 < d → (d : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) →
        |hybridClassError 1 0 fixedWindow (x : ℝ) d| ≤ (x : ℝ) ^ (-(1 : ℝ)) ∧
        |hybridClassError 2 1 fixedWindow (x : ℝ) d| ≤ (x : ℝ) ^ (-(1 : ℝ))) ∧
      (2 * K + 1000 ≤ x ∧
        3 ≤ ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ ∧
        230 ≤ ⌊(x : ℝ) ^ richertAlpha⌋₊ ∧
        ((⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ) ^ (8 * ((L_brun : ℝ) + 1))) ≤
          (⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊ : ℝ) ∧
        ((2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2) ≤
          ((⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) * (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ)) ∧
        (((2 ^ (Nat.log 2 (x ^ 2) + 1) : ℕ) : ℝ) ^ b_rosser ≤ (⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊ : ℝ)) ∧
        (x : ℝ) ^ (2 * richertAlpha) ≤ (x : ℝ) ^ richertTheta ∧
        (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta ≤ (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) ∧
        Real.log ((5 * x ^ 2 : ℕ) : ℝ) / Real.log ((⌊(x : ℝ) ^ richertBeta⌋₊ : ℝ)) ≤ 2 / richertBeta + 1 / 200 ∧
        CM / Real.log ((⌊(x : ℝ) ^ richertAlpha⌋₊ : ℝ)) ≤ 1 / 100000 ∧
        ((200 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) *
            (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
          Csq * ((x : ℝ) / ((⌊(x : ℝ) ^ richertAlpha⌋₊ - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ))) ≤
          c₀ * (x : ℝ) / Real.log (x : ℝ)) := by
    have hSm1 := hcast.eventually (hybridClassError_small_pt (q₀ := 1) (r₀ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hSm2 := hcast.eventually (hybridClassError_small_pt (q₀ := 2) (r₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    filter_upwards [hBil, hRosLo_x, hRosUp_x, hRosUpExt_x, hSm1, hSm2, hEv] with x a b c d s1 s2 e
    exact ⟨a, b, c, d, fun m hm hle => ⟨s1 m hm hle, s2 m hm hle⟩, e⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hAll
  refine ⟨c₀, hc₀, max X₁ 1000, by omega, fun x hx hxev => ?_⟩
  obtain ⟨hBil_x, hRLo_x, hRUp_x, hRUpExt_x, hSm_x,
    hK_le, hz0_3, hz_230, hBrun_bud, hLev_AB, hb_z0, hhead_x, huB_A, hlam_x, hMert_x, hErr_tot⟩ :=
    hX₁ x ((le_max_left X₁ 1000).trans hx)
  have hx1000 : 1000 ≤ x := (le_max_right X₁ 1000).trans hx
  have hxpos : 0 < x := by omega
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith only [hx1]
  set A := ⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊
  set B := ⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊
  set U := ⌊(x : ℝ) ^ (1 / 200 : ℝ)⌋₊
  set z₀ := ⌊(x : ℝ) ^ (1 / (2000 * ((L_brun : ℝ) + 1)))⌋₊
  set z := ⌊(x : ℝ) ^ richertAlpha⌋₊
  set y := ⌊(x : ℝ) ^ richertBeta⌋₊
  set D_lo := ⌈(x : ℝ) ^ richertTheta⌉₊
  set N_dyad := 2 ^ (Nat.log 2 (x ^ 2) + 1)
  have hCost_bd : (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) ≤
      Ccost * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
    simpa [N_dyad] using hCost_dyadic (Nat.log 2 (x ^ 2) + 1)
  have hCost_nn : 0 ≤ ∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val := by
    apply Finset.sum_nonneg; intro r _
    unfold rosserExpansionCost
    have hlog : 0 ≤ Real.log (rosserGridModulus N_dyad r.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus N_dyad r.val))
    positivity
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Real.one_le_rpow (by linarith only [hx1]) (by norm_num)
    exact Nat.le_floor this
  have hN_ge_x2 : x ^ 2 ≤ N_dyad := (Nat.lt_pow_succ_log_self (by decide) (x ^ 2)).le
  -- Obtain Brun presieve weights `sL, sU` on `P_small = quadPrimesBelow z₀`
  obtain ⟨sL, sU, hsL_ps, hsU_ps, hs_supp, hs_abs, hs_pt, hs_aL, hs_aU, hs_V, hs_LU⟩ :=
    hBrun z₀ U hz0_3 hBrun_bud
  set P_small := quadPrimesBelow z₀
  set Q_large := quadPrimesIco z₀ z
  have hz0_le_z : z₀ ≤ z := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
    have h1 : 1 / (2000 * ((L_brun : ℝ) + 1)) ≤ 1 / 2000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) L_brun])
    exact h1.trans (by norm_num [richertAlpha])))
  have hPQ_disj : Disjoint P_small Q_large := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
  have hPQ_union : P_small ∪ Q_large = quadPrimesBelow z := by
    ext p
    simp only [Finset.mem_union, P_small, Q_large, quadPrimesBelow, quadPrimesIco,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨h1.trans_le hz0_le_z, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : p < z₀
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hQ_hp : ∀ p ∈ Q_large, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => (Finset.mem_filter.mp h).2
  have hQ_odd : ∀ p ∈ Q_large, p.Prime ∧ Odd p := fun p h =>
    ⟨(hQ_hp p h).1, Nat.odd_iff.mpr ((hQ_hp p h).1.eq_two_or_odd.resolve_left (by have := (hQ_hp p h).2.1; omega))⟩
  have hV_split : quadEvenProduct (quadPrimesBelow z) = quadEvenProduct P_small * quadEvenProduct Q_large := by
    unfold quadEvenProduct; rw [← hPQ_union, Finset.prod_union hPQ_disj]
  have hVz_ge : cV / Real.log (x : ℝ) ≤ quadEvenProduct (quadPrimesBelow z) := by
    have hz_le_x : (z : ℝ) ≤ (x : ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha])).trans_eq (Real.rpow_one _))
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlog_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hz_le_x
    exact (div_le_div_of_nonneg_left hcV.le hlogz_pos hlog_le).trans (hV_lo z (by omega))
  have hVz_pos : 0 < quadEvenProduct (quadPrimesBelow z) :=
    lt_of_lt_of_le (div_pos hcV (Real.log_pos (by exact_mod_cast (show 1 < x by omega)))) hVz_ge
  -- Pointwise equivalence between `roughSet` and `sieveSetIndicator (P_small ∪ Q_large) (Fq k)`
  set roughSet := (Finset.Ioc (x / 2) x).filter (fun k => ∀ p : ℕ, p.Prime → p ∣ Fq k → z ≤ p)
  have hrough_ind : ∀ k ∈ Finset.Ioc (x / 2) x,
      sieveSetIndicator (P_small ∪ Q_large) (Fq k) = if k ∈ roughSet then 1 else 0 := by
    intro k hk
    rw [hPQ_union]; unfold sieveSetIndicator
    have hiff : (∀ p ∈ quadPrimesBelow z, ¬ p ∣ Fq k) ↔ k ∈ roughSet := by
      simp only [roughSet, quadPrimesBelow, Finset.mem_filter, Finset.mem_range, hk, true_and]
      constructor
      · intro h p hp hdvd; by_contra hlt; push Not at hlt
        exact h p ⟨hlt, hp, rho_pos_of_dvd_Fq hp hdvd⟩ hdvd
      · intro h p ⟨hlt, hp, _, _⟩ hdvd; exact absurd (h p hp hdvd) (by omega)
    by_cases h : k ∈ roughSet
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  let w (k : ℕ) : ℝ := (fixedWindow (((2 * k : ℕ) : ℝ) / (x : ℝ))).re
  have hw_unit : ∀ k, 0 ≤ w k ∧ w k ≤ 1 := fun k => fixedWindow_re_mem_unit _
  -- Step 1: Lower bound on `∑ k ∈ roughSet, w k`
  set lL := rosserArithmeticWeight Q_large D_lo false
  set lU := rosserArithmeticWeight Q_large D_lo true
  set c_lo := presievedLower sL sU lL lU
  have hDlo_ge2 : 2 ≤ D_lo := by
    have h1 : (2 : ℝ) ≤ (x : ℝ) ^ richertTheta :=
      (by exact_mod_cast (show 2 ≤ x by omega) : (2 : ℝ) ≤ (x : ℝ)).trans
        ((Real.rpow_one (x : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertTheta])))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hDlo_le_N : D_lo ≤ N_dyad := by
    have h1 : (x : ℝ) ^ richertTheta ≤ (x : ℝ) ^ (2 : ℕ) - 1 := by
      have hsq : (x : ℝ) ^ richertTheta ≤ (x : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertTheta])
      have h2 : (x : ℝ) ^ (3 / 2 : ℝ) + 1 ≤ (x : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]; push_cast
        have hx4 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
          have hx4_ge : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 4 ≤ x by omega)
          have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
              show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          exact h4.le.trans (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hx4_ge (by norm_num))
        have hm : 2 * (x : ℝ) ^ (3 / 2 : ℝ) ≤ (x : ℝ) ^ (2 : ℝ) := by
          calc 2 * (x : ℝ) ^ (3 / 2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hx4 (by positivity)
            _ = (x : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
        have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        linarith only [hm, hge1]
      linarith only [hsq, h2]
    have h2 : D_lo ≤ x ^ 2 := by
      have h2R : (D_lo : ℝ) ≤ ((x ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ richertTheta), h1]
      exact_mod_cast h2R
    exact h2.trans hN_ge_x2
  have hU_le_A : U ≤ A := by
    have h1 : (x : ℝ) ^ (1 / 200 : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by norm_num [richertBeta]))
    exact_mod_cast (Nat.floor_le (by positivity)).trans (h1.trans huB_A)
  have hUDlo_le_AB : U * (2 ^ (R_rosser + 2) * D_lo) ≤ A * B := by
    have hDlo_le : (D_lo : ℝ) ≤ 2 * (x : ℝ) ^ richertTheta := by
      have h1 : (1 : ℝ) ≤ (x : ℝ) ^ richertTheta := Real.one_le_rpow hx1 (by norm_num [richertTheta])
      linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ richertTheta), h1]
    have hU_le : (U : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
    have hR : ((U * (2 ^ (R_rosser + 2) * D_lo) : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by
      push_cast
      calc (U : ℝ) * ((2 : ℝ) ^ (R_rosser + 2) * (D_lo : ℝ))
          ≤ (x : ℝ) ^ (1 / 200 : ℝ) * ((2 : ℝ) ^ (R_rosser + 2) * (2 * (x : ℝ) ^ richertTheta)) := by gcongr
        _ = (2 : ℝ) ^ (R_rosser + 2) * ((x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertTheta) * 2 := by ring
        _ = (2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2 := by
            rw [← Real.rpow_add hx0]; congr 3; norm_num [richertTheta]
        _ ≤ (A : ℝ) * (B : ℝ) := hLev_AB
    exact_mod_cast hR
  have hUDlo_le_AB' : U * D_lo ≤ A * B :=
    (Nat.mul_le_mul_left U (Nat.le_mul_of_pos_left D_lo (by positivity))).trans hUDlo_le_AB
  have hQ_N : ∀ p ∈ Q_large, p.Prime ∧ (N_dyad : ℝ) ^ b_rosser ≤ (p : ℝ) ∧ p ≤ N_dyad := fun p hp => by
    have hpI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    refine ⟨(hQ_hp p hp).1, hb_z0.trans (by exact_mod_cast hpI.1), ?_⟩
    have hz_le_x : z ≤ x := by
      have : (z : ℝ) ≤ (x : ℝ) := (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha])).trans_eq (Real.rpow_one _))
      exact_mod_cast this
    exact (hpI.2.le.trans hz_le_x).trans ((Nat.le_self_pow (by decide) x).trans hN_ge_x2)
  have hQ_head : ∀ p ∈ Q_large, p ^ 2 ≤ D_lo := fun p hp => by
    have hp_lt : (p : ℝ) ≤ (x : ℝ) ^ richertAlpha :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le).trans (Nat.floor_le (by positivity))
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ richertTheta := by
      rw [Nat.cast_pow]
      calc (p : ℝ) ^ 2 ≤ ((x : ℝ) ^ richertAlpha) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_lt 2
        _ = (x : ℝ) ^ (2 * richertAlpha) := by rw [← Real.rpow_natCast ((x : ℝ) ^ richertAlpha) 2, ← Real.rpow_mul hx0.le, mul_comm]; push_cast; rfl
        _ ≤ (x : ℝ) ^ richertTheta := hhead_x
    exact_mod_cast hp2.trans (Nat.le_ceil _)
  have hLower_sum :
      (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000) -
        (3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤
      ∑ k ∈ roughSet, w k := by
    have hpt_lo : ∑ k ∈ Finset.Ioc (x / 2) x, w k * divisorSum c_lo (Fq k) ≤ ∑ k ∈ roughSet, w k := by
      calc ∑ k ∈ Finset.Ioc (x / 2) x, w k * divisorSum c_lo (Fq k)
          ≤ ∑ k ∈ Finset.Ioc (x / 2) x, w k * sieveSetIndicator (P_small ∪ Q_large) (Fq k) := by
            apply Finset.sum_le_sum; intro k _
            apply mul_le_mul_of_nonneg_left _ (hw_unit k).1
            exact (presievedRosser_pointwise hPQ_disj sL sU lL lU hsL_ps hsU_ps
              (fun n hn => (rosserArithmeticWeight_support Q_large D_lo false hQ_odd hn).2.2.2)
              (fun n hn => (rosserArithmeticWeight_support Q_large D_lo true hQ_odd hn).2.2.2)
              (Fq_pos k).ne' (hs_pt (Fq k) (Fq_pos k).ne')
              (rosser_divisor_sum_sandwich Q_large D_lo (Fq_pos k).ne'
                (fun p h => (hQ_hp p h).1)
                (fun p h => lt_of_lt_of_le (by have := (hQ_hp p h).2.1; nlinarith) (hQ_head p h))
                (by omega))).1
        _ = ∑ k ∈ Finset.Ioc (x / 2) x, if k ∈ roughSet then w k else 0 := by
            apply Finset.sum_congr rfl; intro k hk; rw [hrough_ind k hk]; split_ifs <;> ring
        _ = ∑ k ∈ roughSet, w k := by
            rw [← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ => rfl)
            ext k; simp only [Finset.mem_filter, roughSet]; tauto
    have hclo_supp : ∀ n, ¬ (Odd n ∧ n ≤ A * B) → c_lo n = 0 := fun n hn =>
      (presievedRosser_support sL sU lL lU hUDlo_le_AB' (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2)
        (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.1,
          (rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.2.1.le⟩)
        (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.1,
          (rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.2.1.le⟩) n hn).1
    have hEq_lo := weighted_divisorSum_eq_main_add_error (D := A * B) hxpos hxev c_lo hclo_supp
    -- Main term bound for `c_lo`
    have hmass_lo := (presievedRosser_quadEvenMass hPQ_disj sL sU lL lU hsL_ps hsU_ps
      (fun n hn => (rosserArithmeticWeight_support Q_large D_lo false hQ_odd hn).2.2.2)
      (fun n hn => (rosserArithmeticWeight_support Q_large D_lo true hQ_odd hn).2.2.2) hUDlo_le_AB'
      (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2)
      (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.1,
        (rosserArithmeticWeight_support Q_large D_lo false hQ_odd h).2.2.1.le⟩)
      (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.1,
        (rosserArithmeticWeight_support Q_large D_lo true hQ_odd h).2.2.1.le⟩)).1
    have hcut_lo : ∀ p ∈ Q_large, p < ⌈(D_lo : ℝ) ^ (1 / (120 / 31 : ℝ))⌉₊ := fun p hp => by
      have hpz : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      have hz_le : z ≤ ⌈(D_lo : ℝ) ^ (1 / (120 / 31 : ℝ))⌉₊ := by
        have h1 : (z : ℝ) ≤ (x : ℝ) ^ richertAlpha := Nat.floor_le (by positivity)
        have h2 : (x : ℝ) ^ richertAlpha = ((x : ℝ) ^ richertTheta) ^ (1 / (120 / 31 : ℝ)) := by
          rw [← Real.rpow_mul hx0.le]; congr 1; norm_num [richertAlpha, richertTheta]
        have h3 : ((x : ℝ) ^ richertTheta) ^ (1 / (120 / 31 : ℝ)) ≤ (D_lo : ℝ) ^ (1 / (120 / 31 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
        exact_mod_cast (h1.trans (h2.le.trans h3)).trans (Nat.le_ceil _)
      exact hpz.trans_le hz_le
    have hbL := hRLo_x Q_large hQ_hp hcut_lo
    have hcut_lo3 : ∀ p ∈ Q_large, p < ⌈(D_lo : ℝ) ^ (1 / (3 : ℝ))⌉₊ := fun p hp => by
      have hpz : p < z := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      have hz_le : z ≤ ⌈(D_lo : ℝ) ^ (1 / (3 : ℝ))⌉₊ := by
        have h1 : (z : ℝ) ≤ (x : ℝ) ^ richertAlpha := Nat.floor_le (by positivity)
        have h2 : (x : ℝ) ^ richertAlpha ≤ ((x : ℝ) ^ richertTheta) ^ (1 / (3 : ℝ)) := by
          rw [← Real.rpow_mul hx0.le]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertTheta])
        have h3 : ((x : ℝ) ^ richertTheta) ^ (1 / (3 : ℝ)) ≤ (D_lo : ℝ) ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
        exact_mod_cast (h1.trans (h2.trans h3)).trans (Nat.le_ceil _)
      exact hpz.trans_le hz_le
    have hbU := hRUp_x 3 (by norm_num) (by norm_num) Q_large hQ_hp hcut_lo3
    have hf_val : suzukiLowerSieveAmplitude * (272 / 1000) < suzukiContinuousLowerFactor (120 / 31) := by
      rw [suzuki_lower_first_interval (by norm_num) (by norm_num)]
      have h1 : (120 / 31 : ℝ) - 1 = 89 / 31 := by norm_num
      rw [h1, mul_div_assoc]
      have hgt : 272 / 1000 < Real.log (89 / 31) / (120 / 31) := by
        simpa [richertTheta, richertAlpha,
          (show (6 / 5 : ℝ) / (31 / 100) = 120 / 31 by norm_num),
          (show (120 / 31 : ℝ) - 1 = 89 / 31 by norm_num)] using richert_lower_f0_gt
      exact mul_lt_mul_of_pos_left hgt hApos
    have hF_val : suzukiContinuousUpperFactor 3 + ε_up ≤ suzukiLowerSieveAmplitude := by
      rw [suzuki_upper_first_interval (by norm_num) le_rfl]
      dsimp [ε_up]; linarith only [hApos]
    have hVP_nn : 0 ≤ quadEvenProduct P_small := Finset.prod_nonneg fun p h => by
      have hp := (Finset.mem_filter.mp h).2
      linarith only [quadEvenDensity_prime_le_two_fifths hp.1 hp.2.1]
    have hVQ_nn : 0 ≤ quadEvenProduct Q_large := Finset.prod_nonneg fun p h => by
      linarith only [quadEvenDensity_prime_le_two_fifths (hQ_hp p h).1 (hQ_hp p h).2.1]
    have hexp_eb : Real.exp ε_brun ≤ 1 + 1 / 5000 := by
      have h1 := Real.add_one_le_exp (-ε_brun)
      have h2 : 1 - ε_brun ≤ Real.exp (-ε_brun) := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ε_brun).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      dsimp [ε_brun] at h3 ⊢; linarith only [h3]
    have hdens_lo := (presievedRosser_density_bounds hVP_nn hVQ_nn
      (show 0 ≤ suzukiLowerSieveAmplitude * (271 / 1000) by positivity) hApos.le
      hs_aL hs_aU hs_V hs_LU
      (le_trans (mul_le_mul_of_nonneg_left (by dsimp [ε_lo]; linarith only [hf_val, hApos]) hVQ_nn) hbL)
      (hbU.trans (mul_le_mul_of_nonneg_left hF_val hVQ_nn))).1
    rw [← hmass_lo, ← hV_split] at hdens_lo
    have hmass_lo_bd : quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000) ≤
        quadEvenMass (A * B) c_lo := by
      refine (mul_le_mul_of_nonneg_left ?_ hVz_pos.le).trans (hdens_lo.trans_eq rfl) |> fun h => by
        rw [mul_assoc]; exact h
      have herr_eb : Real.exp ε_brun - 1 + ε_brun * Real.exp ε_brun ≤ 1 / 1000 := by
        dsimp [ε_brun]; linarith only [hexp_eb]
      nlinarith only [herr_eb, hApos]
    -- Bilinear remainder bound for `c_lo = sU * lL + (sL - sU) * lU`
    have hseed_bd1 : ∀ n, |sU n| ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
        rw [pow_one]; exact (hs_abs n).2.trans h1
    have hseed_bd2 : ∀ n, |((sL - sU) n : ℝ)| ≤ (2 : ℝ) * (n.divisors.card : ℝ) ^ (1 : ℕ) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
        rw [pow_one]
        change |sL n - sU n| ≤ 2 * (n.divisors.card : ℝ)
        have htri := abs_sub (sL n) (sU n)
        linarith only [htri, (hs_abs n).1, (hs_abs n).2, h1]
    have hexp1 := seeded_rosser_real_split (N := N_dyad) (D := D_lo) (R := R_rosser) (A := A) (B := B)
      (u := U) (J := 1) hb_pos hDlo_ge2 hDlo_le_N hR_ceil false Q_large hQ_N (fun _ => hQ_head)
      hUDlo_le_AB sU (Finset.Ioc 0 (A * B)) hU_le_A hB1
      (fun n hn => (hs_supp n (fun h => by omega)).2) hseed_bd1
    let halfDiff : ArithmeticFunction ℝ := ⟨fun n => (sL n - sU n) / 2, by simp⟩
    have hexp2_half := seeded_rosser_real_split (N := N_dyad) (D := D_lo) (R := R_rosser) (A := A) (B := B)
      (u := U) (J := 1) hb_pos hDlo_ge2 hDlo_le_N hR_ceil true Q_large hQ_N (fun h => by cases h)
      hUDlo_le_AB halfDiff (Finset.Ioc 0 (A * B)) hU_le_A hB1
      (fun n hn => by dsimp [halfDiff]; rw [(hs_supp n (fun h => by omega)).1, (hs_supp n (fun h => by omega)).2]; norm_num)
      (fun n => by
        by_cases hn : n = 0
        · subst hn; simp [halfDiff]
        · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
          change |(sL n - sU n) / 2| ≤ (n.divisors.card : ℝ) ^ (1 : ℕ)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_one]
          have htri := abs_sub (sL n) (sU n)
          linarith only [htri, (hs_abs n).1, (hs_abs n).2, h1])
    have hexp2 : RealBilinearExpansion (Finset.Ioc 0 (A * B)) (↑((sL - sU) * lU) : ℕ → ℝ) A B (1 + R_rosser + 1)
        (2 * ∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) := by
      have hsc := hexp2_half.scale 2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsc
      refine hsc.congr fun n _ => ?_
      change ((sL - sU) * lU) n = 2 * (halfDiff * lU) n
      simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      change (sL d.1 - sU d.1) * lU d.2 = 2 * ((sL d.1 - sU d.1) / 2 * lU d.2); ring
    have hexp_clo : RealBilinearExpansion (Finset.Ioc 0 (A * B)) (↑c_lo : ℕ → ℝ) A B (1 + R_rosser + 1)
        (3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) := by
      have hadd := hexp1.add hexp2
      have hcost3 : (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) +
          2 * (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) ≤
          3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
        have hnn : 0 ≤ (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by positivity
        nlinarith only [hCost_bd, hnn]
      refine (hadd.cost_mono hcost3).congr fun n _ => ?_
      change c_lo n = (sU * lL) n + ((sL - sU) * lU) n
      rfl
    have herr_lo := hBil_x (↑c_lo : ℕ → ℝ) _ (by positivity) hexp_clo
    have hmain_lo : (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000) ≤
        (fixedIntegral * (x : ℝ) / 2) * quadEvenMass (A * B) c_lo := by
      have hfi : 0 ≤ fixedIntegral * (x : ℝ) / 2 := by have := fixedIntegral_bounds.1; positivity
      calc _ = (fixedIntegral * (x : ℝ) / 2) * (quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000)) := by ring
        _ ≤ (fixedIntegral * (x : ℝ) / 2) * quadEvenMass (A * B) c_lo := mul_le_mul_of_nonneg_left hmass_lo_bd hfi
    have habs_lo := (neg_le_of_abs_le herr_lo)
    linarith only [hpt_lo, hEq_lo, hmain_lo, habs_lo]
  -- Step 2: Upper bound on the 38-bin Richert prime sum
  let binSet (j : Fin richertM) : Finset ℕ :=
    (Finset.Ioc ⌊(x : ℝ) ^ richertGrid j.val⌋₊ ⌊(x : ℝ) ^ richertGrid (j.val + 1)⌋₊).filter
      (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p)
  have hBin_bound : ∀ j : Fin richertM,
      ∑ p ∈ binSet j, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k ≤
        (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
          ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
            ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000) +
        ((Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
    intro j
    set t_lo := richertGrid j.val
    set t_hi := richertGrid (j.val + 1)
    set Bj := binSet j
    set Dj := ⌈(x : ℝ) ^ (richertTheta - t_hi)⌉₊
    set uj := (richertTheta - t_hi) / richertAlpha
    have hj_lt : j.val < 38 := j.isLt
    have ht_lo_ge : 31 / 100 ≤ t_lo := by
      dsimp [t_lo, richertGrid]; have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith only [this]
    have ht_hi_le : t_hi ≤ richertBeta := by
      dsimp [t_hi, richertGrid, richertBeta]
      have : ((j.val + 1 : ℕ) : ℝ) ≤ 38 := by exact_mod_cast (show j.val + 1 ≤ 38 by omega)
      linarith only [this]
    have ht_lt : t_lo < t_hi := by
      dsimp [t_lo, t_hi, richertGrid]; push_cast; linarith only []
    have huj_lo : 101 / 100 ≤ uj := by
      dsimp [uj, richertTheta, richertAlpha]; linarith only [ht_hi_le, show richertBeta = 22 / 25 by rfl]
    have huj_hi : uj ≤ 3 := by
      dsimp [uj, richertTheta, richertAlpha]; linarith only [ht_lo_ge, ht_lt]
    have hDj_ge_min : ⌈(x : ℝ) ^ (richertTheta - richertBeta)⌉₊ ≤ Dj :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ht_hi_le]))
    have hz_le_Dj : z ≤ ⌈(Dj : ℝ) ^ (1 / uj)⌉₊ := by
      have h1 : (z : ℝ) ≤ (x : ℝ) ^ richertAlpha := Nat.floor_le (by positivity)
      have h2 : (x : ℝ) ^ richertAlpha = ((x : ℝ) ^ (richertTheta - t_hi)) ^ (1 / uj) := by
        rw [← Real.rpow_mul hx0.le]; congr 1
        dsimp [uj, richertAlpha, richertTheta]
        have hpos5 : (6 : ℝ) - 5 * t_hi ≠ 0 := by linarith only [ht_hi_le, show richertBeta = 22 / 25 by rfl]
        have hpos : (6 / 5 : ℝ) - t_hi ≠ 0 := by linarith only [ht_hi_le, show richertBeta = 22 / 25 by rfl]
        field_simp [hpos, hpos5]
      have h3 : ((x : ℝ) ^ (richertTheta - t_hi)) ^ (1 / uj) ≤ (Dj : ℝ) ^ (1 / uj) :=
        Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
      exact_mod_cast (h1.trans (h2.le.trans h3)).trans (Nat.le_ceil _)
    obtain ⟨hQj_sub, hQj_mass⟩ := hRUpExt_x Dj hDj_ge_min uj huj_lo huj_hi z₀ z hz_le_Dj
    set z_eff := min z ⌈(Dj : ℝ) ^ (2 / 3 : ℝ)⌉₊
    set Q'j := quadPrimesIco z₀ z_eff
    set gj := rosserArithmeticWeight Q'j Dj true
    set seedj := primeBinIndicator Bj * sU
    set cj := seedj * gj
    have hBj_hp : ∀ p ∈ Bj, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => (Finset.mem_filter.mp h).2
    have hBj_odd : ∀ p ∈ Bj, p.Prime ∧ Odd p := fun p h =>
      ⟨(hBj_hp p h).1, Nat.odd_iff.mpr ((hBj_hp p h).1.eq_two_or_odd.resolve_left (by have := (hBj_hp p h).2.1; omega))⟩
    have hBj_ge_z : ∀ p ∈ Bj, z ≤ p := fun p h => by
      have hlo : ⌊(x : ℝ) ^ t_lo⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
      have h1 : z ≤ ⌊(x : ℝ) ^ t_lo⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 ht_lo_ge)
      omega
    have hBj_disj_PQ : Disjoint Bj (P_small ∪ Q'j) := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hpz := hBj_ge_z p h1
      have hlt : p < z := by
        rcases Finset.mem_union.mp h2 with hP | hQ
        · exact (Finset.mem_range.mp (Finset.mem_filter.mp hP).1).trans_le hz0_le_z
        · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (hQj_sub hQ)).1).2
      omega
    have hQ'j_odd : ∀ p ∈ Q'j, p.Prime ∧ Odd p := fun p h => hQ_odd p (hQj_sub h)
    have hPQ'j_disj : Disjoint P_small Q'j := Finset.disjoint_of_subset_right hQj_sub hPQ_disj
    -- Pointwise upper bound on `∑ p ∈ Bj, ∑ k ∈ roughSet.filter (p ∣ Fq ·), w k`
    have hpt_j : ∑ p ∈ Bj, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k ≤
        ∑ k ∈ Finset.Ioc (x / 2) x, w k * divisorSum cj (Fq k) := by
      have hswap_j : ∑ p ∈ Bj, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k =
          ∑ k ∈ Finset.Ioc (x / 2) x,
            w k * (divisorSum (primeBinIndicator Bj) (Fq k) * sieveSetIndicator (P_small ∪ Q_large) (Fq k)) := by
        have h1 : ∀ p ∈ Bj, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k =
            ∑ k ∈ Finset.Ioc (x / 2) x, if p ∣ Fq k then w k * sieveSetIndicator (P_small ∪ Q_large) (Fq k) else 0 := by
          intro p _
          have hsub : roughSet.filter (fun k => p ∣ Fq k) ⊆ Finset.Ioc (x / 2) x := fun k hk =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
          rw [← Finset.sum_filter]
          calc ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k
              = ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k * sieveSetIndicator (P_small ∪ Q_large) (Fq k) := by
                apply Finset.sum_congr rfl; intro k hk
                have hkR := (Finset.mem_filter.mp hk).1
                rw [hrough_ind k (Finset.mem_filter.mp hkR).1, ite_eq_left hkR, mul_one]
            _ = ∑ k ∈ (Finset.Ioc (x / 2) x).filter (fun k => p ∣ Fq k), w k * sieveSetIndicator (P_small ∪ Q_large) (Fq k) := by
                apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
                intro k hk hnot
                have hkI := (Finset.mem_filter.mp hk).1
                have hpk := (Finset.mem_filter.mp hk).2
                have hnR : k ∉ roughSet := fun hR => hnot (Finset.mem_filter.mpr ⟨hR, hpk⟩)
                rw [hrough_ind k hkI, ite_eq_right hnR, mul_zero]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [primeBinIndicator_divisorSum (fun p h => (hBj_hp p h).1) (Fq_pos k).ne',
          Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
      rw [hswap_j]
      apply Finset.sum_le_sum; intro k _
      apply mul_le_mul_of_nonneg_left _ (hw_unit k).1
      have hconv1 : divisorSum cj (Fq k) =
          divisorSum (primeBinIndicator Bj) (Fq k) * divisorSum (presievedUpper sU gj) (Fq k) := by
        have h_assoc : cj = primeBinIndicator Bj * presievedUpper sU gj := by
          dsimp [cj, seedj, presievedUpper]; exact mul_assoc _ _ _
        rw [h_assoc]
        apply divisorSum_convolution_of_coprime _ (Fq_pos k).ne'
        intro a b ha hb
        apply coprime_of_disjoint_prime_support hBj_disj_PQ
          (primeBinIndicator_hasPrimeSupport fun p h => (hBj_hp p h).1) _ ha hb
        intro n hn p hp
        -- `n` is in support of `sU * gj`, so its primeFactors are in `P_small ∪ Q'j`
        have hconv : (sU * gj) n = ∑ d ∈ n.divisorsAntidiagonal, sU d.1 * gj d.2 := ArithmeticFunction.mul_apply
        obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hconv ▸ hn)
        have hne1 : sU d.1 ≠ 0 := left_ne_zero_of_mul hne
        have hne2 : gj d.2 ≠ 0 := right_ne_zero_of_mul hne
        have hnd := Nat.mem_divisorsAntidiagonal.mp hd
        have hd10 : d.1 ≠ 0 := left_ne_zero_of_mul (hnd.1.symm ▸ hnd.2)
        have hd20 : d.2 ≠ 0 := right_ne_zero_of_mul (hnd.1.symm ▸ hnd.2)
        have hp_mul : p ∈ (d.1 * d.2).primeFactors := hnd.1.symm ▸ hp
        rw [Nat.primeFactors_mul hd10 hd20, Finset.mem_union] at hp_mul
        rcases hp_mul with h1 | h2
        · exact Finset.mem_union_left _ (hsU_ps d.1 hne1 h1)
        · exact Finset.mem_union_right _ ((rosserArithmeticWeight_support Q'j Dj true hQ'j_odd hne2).2.2.2 h2)
      rw [hconv1]
      have hbin_nn : 0 ≤ divisorSum (primeBinIndicator Bj) (Fq k) := by
        rw [primeBinIndicator_divisorSum (fun p h => (hBj_hp p h).1) (Fq_pos k).ne']
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      apply mul_le_mul_of_nonneg_left _ hbin_nn
      have hind_le : sieveSetIndicator (P_small ∪ Q_large) (Fq k) ≤ sieveSetIndicator (P_small ∪ Q'j) (Fq k) := by
        unfold sieveSetIndicator
        by_cases h1 : ∀ p ∈ P_small ∪ Q_large, ¬ p ∣ Fq k
        · have h2 : ∀ p ∈ P_small ∪ Q'j, ¬ p ∣ Fq k := fun p hp =>
            h1 p (Finset.union_subset_union_right hQj_sub hp)
          rw [ite_eq_left h1, ite_eq_left h2]
        · rw [ite_eq_right h1]; split_ifs <;> norm_num
      have hDj_ge2_pt : 1 < Dj := by
        have h1 : (2 : ℝ) ≤ (x : ℝ) ^ (richertTheta - t_hi) := by
          have hx100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 100 ≤ x by omega)
          calc (2 : ℝ) ≤ (16 : ℝ) ^ (32 / 100 : ℝ) := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ (x : ℝ) ^ (32 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith only [hx100]) (by norm_num)
            _ ≤ (x : ℝ) ^ (richertTheta - t_hi) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ht_hi_le, show richertTheta = 6 / 5 by rfl, show richertBeta = 22 / 25 by rfl])
        have h2 : 2 ≤ Dj := by exact_mod_cast h1.trans (Nat.le_ceil _)
        omega
      have hQ'j_lt_Dj : ∀ p ∈ Q'j, p < Dj := fun p hp => by
        have hlt : p < z_eff := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
        have hle1 : z_eff ≤ ⌈(Dj : ℝ) ^ (2 / 3 : ℝ)⌉₊ := min_le_right _ _
        have hle2 : ⌈(Dj : ℝ) ^ (2 / 3 : ℝ)⌉₊ ≤ Dj := Nat.ceil_le.mpr
          ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Dj by omega)) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
        exact hlt.trans_le (hle1.trans hle2)
      have hup_pt := (presievedRosser_pointwise hPQ'j_disj sL sU (rosserArithmeticWeight Q'j Dj false) gj
        hsL_ps hsU_ps
        (fun n hn => (rosserArithmeticWeight_support Q'j Dj false hQ'j_odd hn).2.2.2)
        (fun n hn => (rosserArithmeticWeight_support Q'j Dj true hQ'j_odd hn).2.2.2)
        (Fq_pos k).ne' (hs_pt (Fq k) (Fq_pos k).ne')
        (rosser_divisor_sum_sandwich Q'j Dj (Fq_pos k).ne'
          (fun p h => (hQ_hp p (hQj_sub h)).1) hQ'j_lt_Dj hDj_ge2_pt)).2
      exact hind_le.trans hup_pt
    -- Support & level bounds for `seedj` and `cj`
    set Pmax := ⌊(x : ℝ) ^ t_hi⌋₊
    set uj_seed := Pmax * U
    have huj_le_A : uj_seed ≤ A := by
      have h1 : (uj_seed : ℝ) ≤ (x : ℝ) ^ (1 / 200 : ℝ) * (x : ℝ) ^ richertBeta := by
        rw [Nat.cast_mul, mul_comm]
        exact mul_le_mul (Nat.floor_le (by positivity))
          ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 ht_hi_le))
          (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast h1.trans huB_A
    have hDj_ge2 : 2 ≤ Dj := by
      have h1 : (2 : ℝ) ≤ (x : ℝ) ^ (richertTheta - t_hi) := by
        have hx100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 100 ≤ x by omega)
        calc (2 : ℝ) ≤ (16 : ℝ) ^ (32 / 100 : ℝ) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (x : ℝ) ^ (32 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith only [hx100]) (by norm_num)
          _ ≤ (x : ℝ) ^ (richertTheta - t_hi) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ht_hi_le, show richertTheta = 6 / 5 by rfl, show richertBeta = 22 / 25 by rfl])
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hDj_le_N : Dj ≤ N_dyad :=
      (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ht_lo_ge, ht_lt]))).trans hDlo_le_N
    have hlev_j : uj_seed * (2 ^ (R_rosser + 2) * Dj) ≤ A * B := by
      have hDj_le : (Dj : ℝ) ≤ 2 * (x : ℝ) ^ (richertTheta - t_hi) := by
        have h1 : (1 : ℝ) ≤ (x : ℝ) ^ (richertTheta - t_hi) := Real.one_le_rpow hx1 (by linarith only [ht_hi_le, show richertTheta = 6 / 5 by rfl, show richertBeta = 22 / 25 by rfl])
        linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ (richertTheta - t_hi)), h1]
      have hR : ((uj_seed * (2 ^ (R_rosser + 2) * Dj) : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by
        dsimp only [uj_seed]; push_cast
        calc (Pmax : ℝ) * (U : ℝ) * ((2 : ℝ) ^ (R_rosser + 2) * (Dj : ℝ))
            ≤ (x : ℝ) ^ t_hi * (x : ℝ) ^ (1 / 200 : ℝ) * ((2 : ℝ) ^ (R_rosser + 2) * (2 * (x : ℝ) ^ (richertTheta - t_hi))) := by
              gcongr
              · exact Nat.floor_le (by positivity)
              · exact Nat.floor_le (by positivity)
          _ = (2 : ℝ) ^ (R_rosser + 2) * ((x : ℝ) ^ (1 / 200 : ℝ) * ((x : ℝ) ^ t_hi * (x : ℝ) ^ (richertTheta - t_hi))) * 2 := by ring
          _ = (2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (1205 / 1000 : ℝ) * 2 := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 3; norm_num [richertTheta]
          _ ≤ (A : ℝ) * (B : ℝ) := hLev_AB
      exact_mod_cast hR
    have hlev_j' : uj_seed * Dj ≤ A * B :=
      (Nat.mul_le_mul_left uj_seed (Nat.le_mul_of_pos_left Dj (by positivity))).trans hlev_j
    have hseedj_supp : ∀ n, ¬ (Odd n ∧ n ≤ uj_seed) → seedj n = 0 := by
      intro n hn
      change (primeBinIndicator Bj * sU) n = 0
      rw [ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero; intro d hd
      have hnd := Nat.mem_divisorsAntidiagonal.mp hd
      by_cases h1 : d.1 ∈ Bj
      · have hd1_odd : Odd d.1 := (hBj_odd d.1 h1).2
        have hd1_le : d.1 ≤ Pmax := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have hnot2 : ¬ (Odd d.2 ∧ d.2 ≤ U) := fun h2 =>
          hn ⟨hnd.1 ▸ hd1_odd.mul h2.1, hnd.1 ▸ Nat.mul_le_mul hd1_le h2.2⟩
        rw [(hs_supp d.2 hnot2).2, mul_zero]
      · rw [primeBinIndicator_apply (left_ne_zero_of_mul (hnd.1.symm ▸ hnd.2)), ite_eq_right h1, zero_mul]
    have hseedj_bd : ∀ n, |seedj n| ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := fun n => by
      rw [pow_one]
      change |(primeBinIndicator Bj * sU) n| ≤ (n.divisors.card : ℝ)
      rw [ArithmeticFunction.mul_apply]
      calc |∑ d ∈ n.divisorsAntidiagonal, primeBinIndicator Bj d.1 * sU d.2|
          ≤ ∑ d ∈ n.divisorsAntidiagonal, |primeBinIndicator Bj d.1 * sU d.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro d _
            rw [abs_mul]
            have h1 : |primeBinIndicator Bj d.1| ≤ 1 := by
              unfold primeBinIndicator; dsimp; split_ifs <;> norm_num
            exact (mul_le_mul h1 (hs_abs d.2).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = (n.divisorsAntidiagonal.card : ℝ) := by simp
        _ = (n.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_bij (fun d _ => d.1)
              (fun d hd => Nat.mem_divisors.mpr ⟨⟨d.2, (Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩, (Nat.mem_divisorsAntidiagonal.mp hd).2⟩)
              (fun d1 hd1 d2 hd2 heq => Prod.ext heq (Nat.eq_of_mul_eq_mul_left
                (Nat.pos_of_ne_zero (left_ne_zero_of_mul ((Nat.mem_divisorsAntidiagonal.mp hd1).1.symm ▸ (Nat.mem_divisorsAntidiagonal.mp hd1).2)))
                (heq ▸ (Nat.mem_divisorsAntidiagonal.mp hd1).1.trans (Nat.mem_divisorsAntidiagonal.mp hd2).1.symm)))
              (fun d hd => ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩, rfl⟩))
    have hcj_supp : ∀ n, ¬ (Odd n ∧ n ≤ A * B) → cj n = 0 := by
      intro n hn
      change (seedj * gj) n = 0
      rw [ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero; intro d hd
      have hnd := Nat.mem_divisorsAntidiagonal.mp hd
      by_cases h1 : Odd d.1 ∧ d.1 ≤ uj_seed
      · by_cases h2 : gj d.2 = 0
        · rw [h2, mul_zero]
        · have hs2 := rosserArithmeticWeight_support Q'j Dj true hQ'j_odd h2
          exfalso; exact hn ⟨hnd.1 ▸ h1.1.mul hs2.2.1, hnd.1 ▸ (Nat.mul_le_mul h1.2 hs2.2.2.1.le).trans hlev_j'⟩
      · rw [hseedj_supp d.1 h1, zero_mul]
    have hEq_j := weighted_divisorSum_eq_main_add_error (D := A * B) hxpos hxev cj hcj_supp
    -- Bilinear remainder bound for `cj`
    have hexp_j := seeded_rosser_real_split (N := N_dyad) (D := Dj) (R := R_rosser) (A := A) (B := B)
      (u := uj_seed) (J := 1) hb_pos hDj_ge2 hDj_le_N hR_ceil true Q'j
      (fun p hp => hQ_N p (hQj_sub hp)) (fun h => by cases h)
      hlev_j seedj (Finset.Ioc 0 (A * B)) huj_le_A hB1
      (fun n hn => hseedj_supp n (fun h => by omega)) hseedj_bd
    have hcost_j : (∑ r : Fin (R_rosser + 1), rosserExpansionCost N_dyad r.val) ≤
        (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
      have hnn : 0 ≤ (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by positivity
      linarith only [hCost_bd, hnn]
    have herr_j := hBil_x (↑cj : ℕ → ℝ) _ (by positivity) (hexp_j.cost_mono hcost_j)
    -- Main term bound for `cj`
    have hmass_j : quadEvenMass (A * B) cj =
        (∑ p ∈ Bj, quadEvenDensity p) * (quadEvenMass U sU * quadEvenMass Dj gj) := by
      have h_assoc : cj = primeBinIndicator Bj * presievedUpper sU gj := by
        dsimp [cj, seedj, presievedUpper]; exact mul_assoc _ _ _
      rw [h_assoc]
      have hUDj_le : U * Dj ≤ A * B := by
        have hP1 : 1 ≤ Pmax := Nat.le_floor (Real.one_le_rpow hx1 (by linarith only [ht_lo_ge, ht_lt]))
        exact (Nat.mul_le_mul_right Dj (Nat.le_mul_of_pos_left U hP1)).trans hlev_j'
      have hPmax_le : Pmax * (U * Dj) ≤ A * B := by
        rw [← mul_assoc]; exact hlev_j'
      have hps_g : HasPrimeSupport (P_small ∪ Q'j) (presievedUpper sU gj) := by
        intro n hn p hp
        have hconv : (sU * gj) n = ∑ d ∈ n.divisorsAntidiagonal, sU d.1 * gj d.2 := ArithmeticFunction.mul_apply
        obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hconv ▸ hn)
        have hnd := Nat.mem_divisorsAntidiagonal.mp hd
        have hd10 : d.1 ≠ 0 := left_ne_zero_of_mul (hnd.1.symm ▸ hnd.2)
        have hd20 : d.2 ≠ 0 := right_ne_zero_of_mul (hnd.1.symm ▸ hnd.2)
        have hp_mul : p ∈ (d.1 * d.2).primeFactors := hnd.1.symm ▸ hp
        rw [Nat.primeFactors_mul hd10 hd20, Finset.mem_union] at hp_mul
        rcases hp_mul with h1 | h2
        · exact Finset.mem_union_left _ (hsU_ps d.1 (left_ne_zero_of_mul hne) h1)
        · exact Finset.mem_union_right _ ((rosserArithmeticWeight_support Q'j Dj true hQ'j_odd (right_ne_zero_of_mul hne)).2.2.2 h2)
      have hconv_j := quadEvenMass_convolution hPmax_le
        (fun n hn => by
          by_cases hn0 : n = 0
          · subst hn0; simp
          · rw [primeBinIndicator_apply hn0]
            exact ite_eq_right fun h => hn ⟨(hBj_odd n h).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2⟩)
        (fun n hn => (presievedRosser_support sL sU (rosserArithmeticWeight Q'j Dj false) gj le_rfl
          (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2)
          (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q'j Dj false hQ'j_odd h).2.1,
            (rosserArithmeticWeight_support Q'j Dj false hQ'j_odd h).2.2.1.le⟩)
          (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q'j Dj true hQ'j_odd h).2.1,
            (rosserArithmeticWeight_support Q'j Dj true hQ'j_odd h).2.2.1.le⟩) n hn).2)
        (fun a b ha hb => coprime_of_disjoint_prime_support hBj_disj_PQ
          (primeBinIndicator_hasPrimeSupport fun p h => (hBj_hp p h).1) hps_g ha hb)
      have hpres_j := (presievedRosser_quadEvenMass hPQ'j_disj sL sU (rosserArithmeticWeight Q'j Dj false) gj
        hsL_ps hsU_ps
        (fun n hn => (rosserArithmeticWeight_support Q'j Dj false hQ'j_odd hn).2.2.2)
        (fun n hn => (rosserArithmeticWeight_support Q'j Dj true hQ'j_odd hn).2.2.2) le_rfl
        (fun m hm => (hs_supp m hm).1) (fun m hm => (hs_supp m hm).2)
        (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q'j Dj false hQ'j_odd h).2.1,
          (rosserArithmeticWeight_support Q'j Dj false hQ'j_odd h).2.2.1.le⟩)
        (fun m hm => by by_contra h; exact hm ⟨(rosserArithmeticWeight_support Q'j Dj true hQ'j_odd h).2.1,
          (rosserArithmeticWeight_support Q'j Dj true hQ'j_odd h).2.2.1.le⟩)).2
      rw [hconv_j, hpres_j, primeBinIndicator_quadEvenMass (fun p h =>
        ⟨(hBj_hp p h).1, (hBj_odd p h).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2⟩)]
    -- Mertens bound on `∑ p ∈ Bj, quadEvenDensity p`
    have hMert_j : ∑ p ∈ Bj, quadEvenDensity p ≤ (t_hi - t_lo) / t_lo + 1 / 100000 := by
      have ha2 : (2 : ℝ) ≤ (x : ℝ) ^ t_lo := by
        have h1 : (230 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_230
        have h2 : (z : ℝ) ≤ (x : ℝ) ^ t_lo := (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 ht_lo_ge)
        linarith only [h1, h2]
      have hab : (x : ℝ) ^ t_lo ≤ (x : ℝ) ^ t_hi := Real.rpow_le_rpow_of_exponent_le hx1 ht_lt.le
      have hMab := (le_abs_self _).trans (hMert ((x : ℝ) ^ t_lo) ((x : ℝ) ^ t_hi) ha2 hab)
      have hlog_rat : Real.log (Real.log ((x : ℝ) ^ t_hi) / Real.log ((x : ℝ) ^ t_lo)) ≤ (t_hi - t_lo) / t_lo := by
        rw [Real.log_rpow hx0, Real.log_rpow hx0]
        have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
        rw [mul_div_mul_right _ _ hlogx_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (show 0 < t_hi / t_lo from div_pos (by linarith only [ht_lo_ge, ht_lt]) (by linarith only [ht_lo_ge]))
        have h2 : t_hi / t_lo - 1 = (t_hi - t_lo) / t_lo := by field_simp [(show t_lo ≠ 0 by linarith only [ht_lo_ge])]
        linarith only [h1, h2]
      have hCM_j : CM / Real.log ((x : ℝ) ^ t_lo) ≤ 1 / 100000 := by
        have hz_le : (z : ℝ) ≤ (x : ℝ) ^ t_lo := (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 ht_lo_ge)
        have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
        exact (div_le_div_of_nonneg_left hCM.le hlogz_pos (Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hz_le)).trans hMert_x
      linarith only [hMab, hlog_rat, hCM_j]
    have hexp_eb : Real.exp ε_brun ≤ 1 + 1 / 50000 := by
      have h1 := Real.add_one_le_exp (-ε_brun)
      have h2 : 1 - ε_brun ≤ Real.exp (-ε_brun) := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ε_brun).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      dsimp [ε_brun] at h3 ⊢; linarith only [h3]
    have hmass_j_bd : quadEvenMass (A * B) cj ≤
        quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
          ((richertAlpha / (richertTheta - t_hi)) * ((t_hi - t_lo) / t_lo) + 1 / 20000) := by
      rw [hmass_j]
      have hVP_nn : 0 ≤ quadEvenProduct P_small := Finset.prod_nonneg fun p h => by
        have hp := (Finset.mem_filter.mp h).2; linarith only [quadEvenDensity_prime_le_two_fifths hp.1 hp.2.1]
      have hVQ_nn : 0 ≤ quadEvenProduct Q_large := Finset.prod_nonneg fun p h => by
        linarith only [quadEvenDensity_prime_le_two_fifths (hQ_hp p h).1 (hQ_hp p h).2.1]
      have hsu_nn : 0 ≤ quadEvenMass U sU := hVP_nn.trans hs_V
      have hprod_ug : quadEvenMass U sU * quadEvenMass Dj gj ≤
          quadEvenProduct (quadPrimesBelow z) * (Real.exp ε_brun * (suzukiLowerSieveAmplitude / uj + ε_up)) := by
        have h1 : quadEvenMass U sU * quadEvenMass Dj gj ≤
            (quadEvenProduct P_small * Real.exp ε_brun) *
              (quadEvenProduct Q_large * (suzukiLowerSieveAmplitude / uj + ε_up)) := by
          by_cases hgj_nn : 0 ≤ quadEvenMass Dj gj
          · exact mul_le_mul hs_aU hQj_mass hgj_nn (by positivity)
          · push Not at hgj_nn
            exact (mul_nonpos_of_nonneg_of_nonpos hsu_nn hgj_nn.le).trans (by positivity)
        exact h1.trans_eq (by rw [hV_split]; ring)
      have hMert_nn : 0 ≤ ∑ p ∈ Bj, quadEvenDensity p := Finset.sum_nonneg fun p _ => quadEvenDensity_nonneg p
      have hstep1 : (∑ p ∈ Bj, quadEvenDensity p) * (quadEvenMass U sU * quadEvenMass Dj gj) ≤
          ((t_hi - t_lo) / t_lo + 1 / 100000) *
            (quadEvenProduct (quadPrimesBelow z) * (Real.exp ε_brun * (suzukiLowerSieveAmplitude / uj + ε_up))) := by
        exact (mul_le_mul_of_nonneg_left hprod_ug hMert_nn).trans
          (mul_le_mul_of_nonneg_right hMert_j (by positivity))
      refine hstep1.trans ?_
      have hinv_uj : 1 / uj = richertAlpha / (richertTheta - t_hi) := by
        dsimp [uj]; rw [one_div_div]
      have hfactor : ((t_hi - t_lo) / t_lo + 1 / 100000) * (Real.exp ε_brun * (suzukiLowerSieveAmplitude / uj + ε_up)) ≤
          suzukiLowerSieveAmplitude * ((richertAlpha / (richertTheta - t_hi)) * ((t_hi - t_lo) / t_lo) + 1 / 20000) := by
        have h1 : suzukiLowerSieveAmplitude / uj + ε_up = suzukiLowerSieveAmplitude * (1 / uj + 1 / 100000) := by
          dsimp [ε_up]; ring
        rw [h1, hinv_uj]
        have hrat_le : (t_hi - t_lo) / t_lo ≤ 1 / 10 := by
          have hd : t_hi - t_lo = 3 / 200 := by dsimp [t_hi, t_lo, richertGrid]; push_cast; ring
          rw [hd, div_le_div_iff₀ (by linarith only [ht_lo_ge]) (by norm_num)]; linarith only [ht_lo_ge]
        have hu_inv_le : richertAlpha / (richertTheta - t_hi) ≤ 1 := by
          rw [div_le_one (by linarith only [ht_hi_le, show richertTheta = 6 / 5 by rfl, show richertBeta = 22 / 25 by rfl])]
          linarith only [ht_hi_le, show richertAlpha = 31 / 100 by rfl, show richertTheta = 6 / 5 by rfl, show richertBeta = 22 / 25 by rfl]
        have hu_inv_nn : 0 ≤ richertAlpha / (richertTheta - t_hi) := by
          have : 0 < richertTheta - t_hi := by linarith only [ht_hi_le, show richertTheta = 6 / 5 by rfl, show richertBeta = 22 / 25 by rfl]
          dsimp [richertAlpha]; positivity
        have hrat_nn : 0 ≤ (t_hi - t_lo) / t_lo := div_nonneg (by linarith only [ht_lt]) (by linarith only [ht_lo_ge])
        have hcore : ((t_hi - t_lo) / t_lo + 1 / 100000) * ((1 + 1 / 50000) * (richertAlpha / (richertTheta - t_hi) + 1 / 100000)) ≤
            (richertAlpha / (richertTheta - t_hi)) * ((t_hi - t_lo) / t_lo) + 1 / 20000 := by
          nlinarith only [hrat_le, hu_inv_le, hu_inv_nn, hrat_nn]
        have hstep : ((t_hi - t_lo) / t_lo + 1 / 100000) * (Real.exp ε_brun * (suzukiLowerSieveAmplitude * (richertAlpha / (richertTheta - t_hi) + 1 / 100000))) ≤
            suzukiLowerSieveAmplitude * (((t_hi - t_lo) / t_lo + 1 / 100000) * ((1 + 1 / 50000) * (richertAlpha / (richertTheta - t_hi) + 1 / 100000))) := by
          have hnn : 0 ≤ ((t_hi - t_lo) / t_lo + 1 / 100000) * (suzukiLowerSieveAmplitude * (richertAlpha / (richertTheta - t_hi) + 1 / 100000)) := by positivity
          have := mul_le_mul_of_nonneg_right hexp_eb hnn
          linarith only [this]
        exact hstep.trans (mul_le_mul_of_nonneg_left hcore hApos.le)
      calc _ = quadEvenProduct (quadPrimesBelow z) *
              (((t_hi - t_lo) / t_lo + 1 / 100000) * (Real.exp ε_brun * (suzukiLowerSieveAmplitude / uj + ε_up))) := by ring
        _ ≤ quadEvenProduct (quadPrimesBelow z) *
              (suzukiLowerSieveAmplitude * ((richertAlpha / (richertTheta - t_hi)) * ((t_hi - t_lo) / t_lo) + 1 / 20000)) :=
            mul_le_mul_of_nonneg_left hfactor hVz_pos.le
        _ = _ := by ring
    have hmain_j := mul_le_mul_of_nonneg_left hmass_j_bd (show 0 ≤ fixedIntegral * (x : ℝ) / 2 by have := fixedIntegral_bounds.1; positivity)
    have herr_j_le := (le_abs_self _).trans herr_j
    linarith only [hpt_j, hEq_j, hmain_j, herr_j_le]
  -- Combine all 38 bins + single prime `p = z`
  have hUpper_sum :
      (1 / richertLam) * ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) ≤
      (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (260 / 1000) +
        (150 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
    have hlam_pos : 0 < richertLam := by norm_num [richertLam, richertBeta]
    have hinv_lam : 1 / richertLam ≤ 2 := by norm_num [richertLam, richertBeta]
    -- Cover `(Finset.Ico z y).filter (p.Prime ∧ 2 < p ∧ 0 < rho p)` by `{z} ∪ ⋃ j, binSet j`
    have hdrop0 : ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) ≤
        (if z ∈ (Finset.Ico z y).filter Nat.Prime then ∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k else 0) +
        ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
          ∑ p ∈ binSet j, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k := by
      have hsplit_z : (Finset.Ico z y).filter Nat.Prime ⊆ {z} ∪ (Finset.Ioc z y).filter Nat.Prime := by
        intro p hp
        have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hP := (Finset.mem_filter.mp hp).2
        by_cases hpz : p = z
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hpz)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hI.2.le⟩, hP⟩)
      have hterm_nn : ∀ p ∈ (Finset.Ico z y).filter Nat.Prime,
          0 ≤ (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) := by
        intro p hp
        have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by
          have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
          exact_mod_cast (show 1 < y by omega))
        have hle1 : Real.log (p : ℝ) / Real.log (y : ℝ) ≤ 1 :=
          (div_le_one hlogy).mpr (Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) (by exact_mod_cast hI.2.le))
        exact mul_nonneg (by linarith only [hle1]) (Finset.sum_nonneg fun k _ => (hw_unit k).1)
      have hpart_Ioc : ∑ p ∈ (Finset.Ioc z y).filter Nat.Prime,
          (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) ≤
          ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
            ∑ p ∈ binSet j, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k := by
        have hfilt_rho : ∑ p ∈ (Finset.Ioc z y).filter Nat.Prime,
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) =
            ∑ p ∈ (Finset.Ioc z y).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p),
              (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) := by
          symm; apply Finset.sum_subset (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
          intro p hp hnot
          have hsum0 : ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2,
              rho_pos_of_dvd_Fq (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2⟩
          rw [hsum0, mul_zero]
        rw [hfilt_rho]
        have hcov : (Finset.Ioc z y).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p) ⊆ Finset.univ.biUnion binSet := by
          intro p hp
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hP := (Finset.mem_filter.mp hp).2
          have hex : ∃ j : Fin richertM, ⌊(x : ℝ) ^ richertGrid j.val⌋₊ < p ∧ p ≤ ⌊(x : ℝ) ^ richertGrid (j.val + 1)⌋₊ := by
            by_contra hall; push Not at hall
            have hind : ∀ k : ℕ, k ≤ 38 → ⌊(x : ℝ) ^ richertGrid k⌋₊ < p := by
              intro k hk
              induction k with
              | zero =>
                  have h0 : richertGrid 0 = richertAlpha := by norm_num [richertGrid, richertAlpha]
                  rw [h0]; exact hI.1
              | succ k ih => exact hall ⟨k, by dsimp [richertM]; omega⟩ (ih (by omega))
            have h38 : ⌊(x : ℝ) ^ richertGrid 38⌋₊ = y := by dsimp [y, richertGrid, richertBeta]; congr 2; norm_num
            have := hind 38 le_rfl; rw [h38] at this; omega
          obtain ⟨j, hj⟩ := hex
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hj, hP⟩⟩
        have hdisj_bins : (↑(Finset.univ : Finset (Fin richertM)) : Set (Fin richertM)).PairwiseDisjoint binSet := by
          intro i _ j _ hij
          refine Finset.disjoint_left.mpr fun p hi hj => ?_
          have hIi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
          have hIj := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have hmono : ⌊(x : ℝ) ^ richertGrid (i.val + 1)⌋₊ ≤ ⌊(x : ℝ) ^ richertGrid j.val⌋₊ :=
              Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
                dsimp [richertGrid]
                have hle : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
                linarith only [hle]))
            omega
          · have hmono : ⌊(x : ℝ) ^ richertGrid (j.val + 1)⌋₊ ≤ ⌊(x : ℝ) ^ richertGrid i.val⌋₊ :=
              Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
                dsimp [richertGrid]
                have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
                linarith only [hle]))
            omega
        have hbi_eq : ∑ p ∈ Finset.univ.biUnion binSet,
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) =
            ∑ j : Fin richertM, ∑ p ∈ binSet j,
              (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) :=
          Finset.sum_biUnion hdisj_bins
        have hpt_bin : ∀ j : Fin richertM, ∀ p ∈ binSet j,
            1 - Real.log (p : ℝ) / Real.log (y : ℝ) ≤ 1 - richertGrid j.val / richertBeta := by
          intro j p hp
          have hlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hp_ge : (x : ℝ) ^ richertGrid j.val ≤ (p : ℝ) := by
            have h1 : (⌊(x : ℝ) ^ richertGrid j.val⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show ⌊(x : ℝ) ^ richertGrid j.val⌋₊ + 1 ≤ p by omega)
            linarith only [Nat.lt_floor_add_one ((x : ℝ) ^ richertGrid j.val), h1]
          have hlogp : richertGrid j.val * Real.log (x : ℝ) ≤ Real.log (p : ℝ) := by
            rw [← Real.log_rpow hx0]; exact Real.log_le_log (by positivity) hp_ge
          have hlogy_le : Real.log (y : ℝ) ≤ richertBeta * Real.log (x : ℝ) := by
            rw [← Real.log_rpow hx0]
            have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
            exact Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) (Nat.floor_le (by positivity))
          have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by
            have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
            exact_mod_cast (show 1 < y by omega))
          have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
          have hrat : richertGrid j.val / richertBeta ≤ Real.log (p : ℝ) / Real.log (y : ℝ) := by
            have h1 : richertGrid j.val / richertBeta = (richertGrid j.val * Real.log (x : ℝ)) / (richertBeta * Real.log (x : ℝ)) := by
              field_simp [hlogx_pos.ne']
            rw [h1]
            exact div_le_div₀ (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le))
              hlogp hlogy_pos hlogy_le
          linarith only [hrat]
        have hsub_le : ∑ p ∈ (Finset.Ioc z y).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p),
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) ≤
            ∑ p ∈ Finset.univ.biUnion binSet,
              (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hcov
          intro p hp _
          obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          have hpy : p ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).2.trans (by
            have : ⌊(x : ℝ) ^ richertGrid (j.val + 1)⌋₊ ≤ ⌊(x : ℝ) ^ richertBeta⌋₊ :=
              Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by
                dsimp [richertGrid, richertBeta]
                have hjlt : j.val < 38 := j.isLt
                have : ((j.val + 1 : ℕ) : ℝ) ≤ 38 := by exact_mod_cast (show j.val + 1 ≤ 38 by omega)
                linarith only [this]))
            exact this)
          have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by
            have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
            exact_mod_cast (show 1 < y by omega))
          have hle1 : Real.log (p : ℝ) / Real.log (y : ℝ) ≤ 1 :=
            (div_le_one hlogy).mpr (Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hpj).2.1.pos) (by exact_mod_cast hpy))
          exact mul_nonneg (by linarith only [hle1]) (Finset.sum_nonneg fun k _ => (hw_unit k).1)
        refine hsub_le.trans ?_
        rw [hbi_eq]
        apply Finset.sum_le_sum; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro p hp
        exact mul_le_mul_of_nonneg_right (hpt_bin j p hp) (Finset.sum_nonneg fun k _ => (hw_unit k).1)
      -- Split `z` from `Ico z y` cleanly via `erase`
      have hpart_z : ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
          (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) ≤
          (if z ∈ (Finset.Ico z y).filter Nat.Prime then ∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k else 0) +
          ∑ p ∈ (Finset.Ioc z y).filter Nat.Prime,
            (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) := by
        have herase_sub : ((Finset.Ico z y).filter Nat.Prime).erase z ⊆ (Finset.Ioc z y).filter Nat.Prime := by
          intro p hp
          have hne := (Finset.mem_erase.mp hp).1
          have hF := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
          have hI := Finset.mem_Ico.mp hF.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hI.2.le⟩, hF.2⟩
        have hIoc_nn : ∀ p ∈ (Finset.Ioc z y).filter Nat.Prime,
            0 ≤ (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) := by
          intro p hp
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by
            have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
            exact_mod_cast (show 1 < y by omega))
          have hle1 : Real.log (p : ℝ) / Real.log (y : ℝ) ≤ 1 :=
            (div_le_one hlogy).mpr (Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) (by exact_mod_cast hI.2))
          exact mul_nonneg (by linarith only [hle1]) (Finset.sum_nonneg fun k _ => (hw_unit k).1)
        by_cases hzP : z ∈ (Finset.Ico z y).filter Nat.Prime
        · rw [ite_eq_left hzP, ← Finset.add_sum_erase _ _ hzP]
          have h1 : (1 - Real.log (z : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k) ≤
              ∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k := by
            have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
            have hlog_nn : 0 ≤ Real.log (z : ℝ) / Real.log (y : ℝ) :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega)))
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega)))
            have hsum_nn : 0 ≤ ∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k :=
              Finset.sum_nonneg fun k _ => (hw_unit k).1
            nlinarith only [hlog_nn, hsum_nn]
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg herase_sub (fun p hp _ => hIoc_nn p hp)
          linarith only [h1, h2]
        · rw [ite_eq_right hzP, zero_add]
          have hsub : (Finset.Ico z y).filter Nat.Prime ⊆ (Finset.Ioc z y).filter Nat.Prime := fun p hp =>
            herase_sub (Finset.mem_erase.mpr ⟨fun heq => hzP (heq ▸ hp), hp⟩)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hIoc_nn p hp)
      linarith only [hpart_z, hpart_Ioc]
    -- Bound the single `p = z` term by `3 * x ^ (1 - 1 / 20000)`
    have hz_single : (if z ∈ (Finset.Ico z y).filter Nat.Prime then ∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k else 0) ≤
        3 * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
      by_cases hzP : z ∈ (Finset.Ico z y).filter Nat.Prime
      · rw [ite_eq_left hzP]
        have hz_pr : z.Prime := (Finset.mem_filter.mp hzP).2
        have hz_odd : Odd z := hz_pr.odd_of_ne_two (by omega)
        have hcnt_le : ∑ k ∈ roughSet.filter (fun k => z ∣ Fq k), w k ≤ evenCount (x : ℝ) z := by
          rw [evenCount_eq_sum_Fq hxpos hxev hz_odd, ← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun k _ _ => (hw_unit k).1)
        have hz_sm : (z : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 3200 : ℝ) :=
          (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha]))
        have hsm := hSm_x z (by omega) hz_sm
        have herr_z : |evenError (x : ℝ) z| ≤ 2 := by
          unfold evenError
          have h1 : (x : ℝ) ^ (-(1 : ℝ)) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-(1 : ℝ)) ≤ 0)).trans_eq (Real.rpow_zero _)
          have htri := abs_sub (hybridClassError 1 0 fixedWindow (x : ℝ) z) (hybridClassError 2 1 fixedWindow (x : ℝ) z)
          linarith only [htri, hsm.1, hsm.2, h1]
        have hmain_z : (fixedIntegral * (x : ℝ) / 2) * (rho z : ℝ) / (z : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
          have hrho_z : (rho z : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two_aux hz_pr
          have hfi : fixedIntegral * (x : ℝ) / 2 ≤ (x : ℝ) / 2 := by nlinarith only [fixedIntegral_bounds.2, hx0]
          have h1 : (fixedIntegral * (x : ℝ) / 2) * (rho z : ℝ) / (z : ℝ) ≤ (x : ℝ) / (z : ℝ) := by
            have hnum : (fixedIntegral * (x : ℝ) / 2) * (rho z : ℝ) ≤ (x : ℝ) := by
              nlinarith only [hfi, hrho_z, hx0, fixedIntegral_bounds.1]
            exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg z)
          have hz_ge_half : (x : ℝ) ^ richertAlpha / 2 ≤ (z : ℝ) := by
            have h230 : (230 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_230
            linarith only [Nat.lt_floor_add_one ((x : ℝ) ^ richertAlpha), h230]
          have h2 : (x : ℝ) / (z : ℝ) ≤ 2 * (x : ℝ) ^ (1 - richertAlpha) := by
            calc (x : ℝ) / (z : ℝ) ≤ (x : ℝ) / ((x : ℝ) ^ richertAlpha / 2) :=
                  div_le_div_of_nonneg_left hx0.le (by positivity) hz_ge_half
              _ = 2 * ((x : ℝ) ^ (1 : ℝ) / (x : ℝ) ^ richertAlpha) := by rw [Real.rpow_one]; ring
              _ = 2 * (x : ℝ) ^ (1 - richertAlpha) := by rw [← Real.rpow_sub hx0]
          have h3 : 2 * (x : ℝ) ^ (1 - richertAlpha) ≤ (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
            have h2x : (2 : ℝ) ≤ (x : ℝ) ^ (richertAlpha - 1 / 20000 : ℝ) := by
              have hx100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 100 ≤ x by omega)
              calc (2 : ℝ) ≤ (16 : ℝ) ^ (richertAlpha - 1 / 20000 : ℝ) := by
                    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
                    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [richertAlpha])
                _ ≤ (x : ℝ) ^ (richertAlpha - 1 / 20000 : ℝ) :=
                    Real.rpow_le_rpow (by norm_num) (by linarith only [hx100]) (by norm_num [richertAlpha])
            calc 2 * (x : ℝ) ^ (1 - richertAlpha)
                ≤ (x : ℝ) ^ (richertAlpha - 1 / 20000 : ℝ) * (x : ℝ) ^ (1 - richertAlpha) :=
                  mul_le_mul_of_nonneg_right h2x (by positivity)
              _ = (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; ring
          exact h1.trans (h2.trans h3)
        have hEq_z := evenError_eq_sub_main (x := (x : ℝ)) hz_odd
        have habs_z := (le_abs_self (evenError (x : ℝ) z)).trans herr_z
        have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        linarith only [hcnt_le, hEq_z, habs_z, hmain_z, hge1]
      · rw [ite_eq_right hzP]; positivity
    -- Sum `hBin_bound` over `j : Fin richertM`
    have hsum_bins : ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
        ∑ p ∈ binSet j, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k ≤
        (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
          (∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
            ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
              ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000)) +
        (38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
      have hcoeff_nn : ∀ j : Fin richertM, 0 ≤ 1 - richertGrid j.val / richertBeta ∧ 1 - richertGrid j.val / richertBeta ≤ 1 := fun j => by
        dsimp [richertGrid, richertBeta]
        have hjlt : j.val < 38 := j.isLt
        have hj1 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        have hj2 : (j.val : ℝ) ≤ 38 := by exact_mod_cast (show j.val ≤ 38 by omega)
        constructor <;> linarith only [hj1, hj2]
      calc ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
              ∑ p ∈ binSet j, ∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k
          ≤ ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
              ((fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
                ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
                  ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000) +
              ((Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hBin_bound j) (hcoeff_nn j).1
        _ = (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
              (∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
                ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
                  ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000)) +
            ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
              (((Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) := by
            conv_rhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ _ := by
            have hrem_le : ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
                (((Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) ≤
                (38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
              calc _ ≤ ∑ _j : Fin richertM,
                      (((Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) :=
                    Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (hcoeff_nn j).2
                _ = (38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    dsimp [richertM]; push_cast; ring
            linarith only [hrem_le]
    have hgrid_num : (1 / richertLam) * ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
        ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
          ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000) ≤ 260 / 1000 := by
      have hsplit : (1 / richertLam) * ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
          ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
            ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000) =
          (1 / richertLam) * ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
            (richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
              ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) +
          (1 / richertLam) * ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) * (1 / 20000) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]; congr 2
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsplit]
      have hmain_num := richert_upper_grid_sum_lt
      have herr_num : (1 / richertLam) * ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) * (1 / 20000) ≤ 6 / 1000 := by
        have hsum38 : ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) * (1 / 20000) ≤ 38 / 20000 := by
          calc _ ≤ ∑ _j : Fin richertM, (1 / 20000 : ℝ) := by
                apply Finset.sum_le_sum; intro j _
                have hle1 : 1 - richertGrid j.val / richertBeta ≤ 1 := by
                  dsimp [richertGrid, richertBeta]; have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith only [this]
                linarith only [hle1]
            _ = 38 / 20000 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp [richertM]; norm_num
        have hinv_nn : 0 ≤ 1 / richertLam := by positivity
        nlinarith only [hinv_lam, hsum38, hinv_nn]
      linarith only [hmain_num, herr_num]
    have htot_inner :
        ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
          (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) ≤
        3 * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
          ((fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
            (∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
              ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
                ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000)) +
          (38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) := by
      linarith only [hdrop0, hz_single, hsum_bins]
    have htot_step := mul_le_mul_of_nonneg_left htot_inner (by positivity : (0 : ℝ) ≤ 1 / richertLam)
    refine htot_step.trans ?_
    have hmain_comb : (1 / richertLam) * ((fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude *
        (∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
          ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
            ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000))) ≤
        (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (260 / 1000) := by
      have hfac_nn : 0 ≤ (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude := by
        have := fixedIntegral_bounds.1; positivity
      calc _ = ((fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude) *
              ((1 / richertLam) * ∑ j : Fin richertM, (1 - richertGrid j.val / richertBeta) *
                ((richertAlpha / (richertTheta - richertGrid (j.val + 1))) *
                  ((richertGrid (j.val + 1) - richertGrid j.val) / richertGrid j.val) + 1 / 20000)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgrid_num hfac_nn
    have herr_comb : (1 / richertLam) * (3 * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
        (38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) ≤
        (150 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hCcost])
          (one_le_pow₀ (by have : (0 : ℝ) ≤ (Nat.log 2 (x ^ 2) : ℝ) := Nat.cast_nonneg _; linarith only [this]))
      have h1 : 3 + 38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) ≤
          75 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
        linarith only [hge1]
      have h2 : (1 / richertLam) * (3 + 38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) ≤
          150 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by
        have hnn : 0 ≤ 3 + 38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) := by positivity
        nlinarith only [hinv_lam, h1, hnn]
      calc _ = ((1 / richertLam) * (3 + 38 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2))) *
              (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith only [hmain_comb, herr_comb]
  -- Step 3: Combine `hLower_sum`, `hUpper_sum`, `weighted_W_ge_richert`, and `SieveSquareTail`
  have hz_le_y : z ≤ y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [richertAlpha, richertBeta]))
  have hy_lt : 2 < y := by omega
  have hrich := weighted_W_ge_richert (K := K) (x := x) (z := z) (y := y) (lamR := richertLam) (w := w)
    (by omega) (by omega) (by omega) (by norm_num [richertLam, richertBeta]) hw_unit hnp
    (by dsimp [richertLam]; linarith only [hlam_x])
  have hsq_bd := hSqTail x (z - 1) (by omega) (by omega)
  have hmain_diff : 2 * c₀ * (x : ℝ) / Real.log (x : ℝ) ≤
      (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000) -
      (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (260 / 1000) := by
    have hdiff_eq :
        (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000) -
        (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (260 / 1000) =
        (fixedIntegral / 2) * (1 / 100) * (x : ℝ) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude := by ring
    rw [hdiff_eq]
    have hfi : (1 / 4 : ℝ) ≤ fixedIntegral / 2 := by linarith only [fixedIntegral_bounds.1]
    have h1 : (1 / 400 : ℝ) * (x : ℝ) * (cV / Real.log (x : ℝ)) * suzukiLowerSieveAmplitude ≤
        (fixedIntegral / 2) * (1 / 100) * (x : ℝ) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude := by
      have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
      have hmul1 : (1 / 400 : ℝ) * (x : ℝ) ≤ (fixedIntegral / 2) * (1 / 100) * (x : ℝ) := by nlinarith only [hfi, hx0]
      have hmul2 : ((1 / 400 : ℝ) * (x : ℝ)) * (cV / Real.log (x : ℝ)) ≤
          ((fixedIntegral / 2) * (1 / 100) * (x : ℝ)) * quadEvenProduct (quadPrimesBelow z) :=
        mul_le_mul hmul1 hVz_ge (div_nonneg hcV.le hlogx_pos.le) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul2 hApos.le
    refine (le_of_eq ?_).trans ((show 2 * c₀ * (x : ℝ) / Real.log (x : ℝ) ≤ (1 / 400 : ℝ) * (x : ℝ) * (cV / Real.log (x : ℝ)) * suzukiLowerSieveAmplitude by
      dsimp [c₀]
      have hnn : 0 ≤ cV * suzukiLowerSieveAmplitude * ((x : ℝ) / Real.log (x : ℝ)) := by
        have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
        positivity
      have heq1 : 2 * (1 / 1000 * cV * suzukiLowerSieveAmplitude) * (x : ℝ) / Real.log (x : ℝ) =
          (2 / 1000) * (cV * suzukiLowerSieveAmplitude * ((x : ℝ) / Real.log (x : ℝ))) := by ring
      have heq2 : (1 / 400 : ℝ) * (x : ℝ) * (cV / Real.log (x : ℝ)) * suzukiLowerSieveAmplitude =
          (1 / 400) * (cV * suzukiLowerSieveAmplitude * ((x : ℝ) / Real.log (x : ℝ))) := by ring
      rw [heq1, heq2]; nlinarith only [hnn]).trans h1)
    rfl
  have herr_sum_le :
      (3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
      (150 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2)) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) +
      Csq * ((x : ℝ) / ((z - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ)) ≤
      c₀ * (x : ℝ) / Real.log (x : ℝ) := by
    have hnn : 0 ≤ (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) := by positivity
    linarith only [hErr_tot, hnn]
  have hsq_bd' : (((Finset.Ioc (x / 2) x).filter fun k =>
      ((Finset.Ioc (z - 1) (2 * x)).filter fun p => p.Prime ∧ p ^ 2 ∣ Fq k).Nonempty).card : ℝ) ≤
      Csq * ((x : ℝ) / ((z - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ)) := by
    refine (le_of_eq ?_).trans hsq_bd
    congr 1
  have hrich' : (∑ k ∈ roughSet, w k) -
      (1 / richertLam) * ∑ p ∈ (Finset.Ico z y).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / Real.log (y : ℝ)) * (∑ k ∈ roughSet.filter (fun k => p ∣ Fq k), w k) -
      (((Finset.Ioc (x / 2) x).filter fun k =>
        ((Finset.Ioc (z - 1) (2 * x)).filter fun p => p.Prime ∧ p ^ 2 ∣ Fq k).Nonempty).card : ℝ) ≤
      (((Finset.Ioc (x / 2) x).filter isSemiprimeSample).card : ℝ) := hrich
  have hstep : (fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (270 / 1000) -
      3 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ) -
      ((fixedIntegral * (x : ℝ) / 2) * quadEvenProduct (quadPrimesBelow z) * suzukiLowerSieveAmplitude * (260 / 1000) +
       150 * (Ccost + 1) * (1 + (Nat.log 2 (x ^ 2) + 1 : ℝ)) ^ ((R_rosser + 1) ^ 2) * (x : ℝ) ^ (1 - 1 / 20000 : ℝ)) -
      Csq * ((x : ℝ) / ((z - 1 : ℕ) : ℝ) + (x : ℝ) ^ (2 / 3 : ℝ)) ≤
      (((Finset.Ioc (x / 2) x).filter isSemiprimeSample).card : ℝ) :=
    (sub_le_sub (sub_le_sub hLower_sum hUpper_sum) hsq_bd').trans hrich'
  have h2c : 2 * c₀ * (x : ℝ) / Real.log (x : ℝ) = 2 * (c₀ * (x : ℝ) / Real.log (x : ℝ)) := by ring
  linarith only [hstep, hmain_diff, herr_sum_le, h2c]

end FinalAssembly

end

end Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux

/-- Target theorem `Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass`. -/
theorem Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass :
  by
    classical
    exact
      let F := fun k : ℕ => 4*k^2+1
      (∃ K : ℕ, ∀ k>K, ¬(F k).Prime) →
        ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 3≤X₀ ∧ ∀ X≥X₀,
          let W := (Finset.Ioc X (X^2)).filter (fun k =>
            let p := (F k).minFac
            let q := F k/p
            p.Prime ∧ q.Prime ∧ p<q ∧ F k=p*q ∧ p≠229)
          c ≤ ∑ k ∈ W, (k : ℝ)⁻¹ := by
  classical
  dsimp only
  rintro ⟨K, hnp⟩
  obtain ⟨c₀, hc₀, X₁, _, hblock⟩ :=
    Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux.block_semiprime_lower K hnp
  obtain ⟨c, hc, X₀, hX₀, hsum⟩ :=
    Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux.dyadic_harmonic_mass_of_block_lower hc₀ hblock
  refine ⟨c, hc, X₀, hX₀, fun X hX => ?_⟩
  convert hsum X hX using 2
  ext k
  simp only [Finset.mem_filter,
    Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux.isSemiprimeSample,
    Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux.Fq]


