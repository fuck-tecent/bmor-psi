import Mathlib
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2SiegelWalfisz
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV

/-!
# Bombieri–Vinogradov Theorems on `ℤ[i]`

This file proves the Gaussian Bombieri–Vinogradov theorems required for Chen's theorem on `ℤ[i]`:
1. Gaussian Vaughan identity and Type I congruence error estimates via `congruence_disk_card`.
2. Uniform Siegel–Walfisz character sum bounds for `gLambda` and unweighted primary primes.
3. Gaussian Bombieri–Vinogradov for `gLambda` (`gaussian_bv_gLambda`), log-weighted primes
   (`gaussian_bv_primeBall_log`), and unweighted prime counts (`gaussian_bv_primeBall_count`).
4. Bilinear Bombieri–Vinogradov for Chen's triple-prime set `B̃` (`gaussian_bv_chen_bilinear`).
-/

namespace Zneg2Chen

noncomputable section

open scoped BigOperators
open Finset Filter Topology
open Classical

/-! ### Section 1: Elementary arithmetic and congruence-lattice helpers -/

/-- Helper: product of nonnegative reals is monotone in factors. -/
private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

/-- Helper: real power of a finite product of nonnegative reals. -/
private lemma finset_prod_rpow_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (r : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Helper: distribute a finite sum over seven summands without unfolding terms. -/
lemma sum_add7 {ι : Type*} (s : Finset ι) (f1 f2 f3 f4 f5 f6 f7 : ι → ℝ) :
    ∑ x ∈ s, (f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x) =
      ∑ x ∈ s, f1 x + ∑ x ∈ s, f2 x + ∑ x ∈ s, f3 x + ∑ x ∈ s, f4 x +
      ∑ x ∈ s, f5 x + ∑ x ∈ s, f6 x + ∑ x ∈ s, f7 x := by
  simp only [Finset.sum_add_distrib]

/-- Helper: if a prime divides a prime, they are associated. -/
lemma assoc_of_prime_dvd_prime {p q : ZInt} (hp : Prime p) (hq : Prime q)
    (hdvd : p ∣ q) : Associated p q := by
  rcases hdvd with ⟨c, hc⟩
  have hcu : IsUnit c := (hq.irreducible.isUnit_or_isUnit hc).resolve_left hp.not_unit
  exact ⟨hcu.unit, by rw [IsUnit.unit_spec, ← hc]⟩

/-- Helper: multiplying by a unit preserves `IsCoprime`. -/
lemma isCoprime_unit_mul_left_iff {u x d : ZInt} (hu : IsUnit u) :
    IsCoprime (u * x) d ↔ IsCoprime x d := by
  constructor
  · intro h; exact h.of_mul_left_right
  · intro h
    rcases hu with ⟨u', rfl⟩
    have hu_cop : IsCoprime (u' : ZInt) d :=
      ⟨(u'⁻¹ : ZIntˣ).val, 0, by simp⟩
    exact hu_cop.mul_left h

/-- Helper: coprimality passes to divisors. -/
lemma isCoprime_of_dvd_left {x y d : ZInt} (hxy : x ∣ y) (hy : IsCoprime y d) :
    IsCoprime x d := by
  rcases hxy with ⟨c, rfl⟩
  exact hy.of_mul_left_left

/-- Helper: cancel a nonzero common left factor from `Associated`. -/
lemma assoc_cancel_left {a b c : ZInt} (ha : a ≠ 0) (h : Associated (a * b) (a * c)) :
    Associated b c := by
  rcases h with ⟨u, hu⟩
  exact ⟨u, mul_left_cancel₀ ha (by linear_combination hu)⟩

/-- Helper: cancel a nonzero common right factor from `Associated`. -/
private lemma assoc_cancel_right {a b c : ZInt} (hc : c ≠ 0) (h : Associated (a * c) (b * c)) :
    Associated a b := by
  rcases h with ⟨u, hu⟩
  exact ⟨u, mul_right_cancel₀ hc (by linear_combination hu)⟩

/-- Helper: `(primaryUnit_isUnit z).unit⁻¹.val * primaryUnit z = 1`. -/
lemma primaryUnit_inv_mul (z : ZInt) :
    (primaryUnit_isUnit z).unit⁻¹.val * primaryUnit z = 1 := by
  simpa using Units.inv_mul (primaryUnit_isUnit z).unit

/-- Helper: `(primaryUnit_isUnit z).unit⁻¹.val * (primaryUnit_isUnit z).unit.val = 1`. -/
lemma primaryUnit_inv_mul_unit (z : ZInt) :
    (primaryUnit_isUnit z).unit⁻¹.val * (primaryUnit_isUnit z).unit.val = 1 :=
  Units.inv_mul (primaryUnit_isUnit z).unit

/-- Real Möbius coprimality indicator on `ℤ[i]`. -/
lemma gMu_coprime_indicator_real {m r : ZInt} (hm : m ≠ 0) (hr : r ≠ 0) :
    (if IsCoprime m r then (1 : ℝ) else 0) =
      ∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℝ) else 0 := by
  have h := congrArg Complex.re (gMu_coprime_indicator hm hr)
  have hL : (if IsCoprime m r then (1 : ℂ) else 0).re = if IsCoprime m r then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  have hR : (∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℂ) else 0).re =
      ∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℝ) else 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  rw [hL, hR] at h
  exact h

/-- Elementary divisor bound `gTau z ≪ (gnorm z)^(1/8)` for all `z ≠ 0`. -/
lemma gTau_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ZInt, z ≠ 0 →
      (gTau z : ℝ) ≤ C * (gnorm z : ℝ) ^ (1 / 8 : ℝ) := by
  let Psmall : Finset ZInt := gPrimaryPrimes 255
  let C : ℝ := (16 : ℝ) ^ Psmall.card
  have hC : 0 < C := pow_pos (by norm_num) _
  refine ⟨C, hC, fun z hz => ?_⟩
  have h2pow : ∀ v : ℕ, (v + 1 : ℝ) ≤ (2 : ℝ) ^ v := by
    intro v
    induction v with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith only [ih, hk1]
  have hr_ge : (17 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := by
    have h8 : ((17 / 16 : ℝ) ^ 8) ≤ ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 8 : ℝ)) 8,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h1 : (0 : ℝ) ≤ 17 / 16 := by norm_num
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
    by_contra hlt
    push_neg at hlt
    have hlt8 : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 < (17 / 16 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hlt h2 (by norm_num)
    linarith only [h8, hlt8]
  have hsmall_v : ∀ v : ℕ, (v + 1 : ℝ) ≤ 16 * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ v := by
    intro v
    have hbern : 1 + (v : ℝ) * (1 / 16 : ℝ) ≤ (1 + (1 / 16 : ℝ)) ^ v :=
      one_add_mul_le_pow (by norm_num) v
    have hpow : (1 + (1 / 16 : ℝ)) ^ v ≤ ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ v := by
      refine pow_le_pow_left₀ (by norm_num) ?_ v
      linarith only [hr_ge]
    linarith only [hbern, hpow]
  have hfac : ∀ p ∈ gPrimeFactors z,
      ((gVal z p + 1 : ℕ) : ℝ) ≤
        (if p ∈ Psmall then (16 : ℝ) else 1) * ((gnorm p ^ gVal z p : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
    intro p hp
    have hpp := (mem_gPrimeFactors.1 hp).2.1
    have hp2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
    have hgn_nn : (0 : ℝ) ≤ (gnorm p : ℝ) := Nat.cast_nonneg _
    have hrpow_eq : ((gnorm p ^ gVal z p : ℕ) : ℝ) ^ (1 / 8 : ℝ) =
        ((gnorm p : ℝ) ^ (1 / 8 : ℝ)) ^ (gVal z p) := by
      push_cast
      rw [← Real.rpow_natCast (gnorm p : ℝ) (gVal z p),
        ← Real.rpow_mul hgn_nn, ← Real.rpow_natCast ((gnorm p : ℝ) ^ (1 / 8 : ℝ)) (gVal z p),
        ← Real.rpow_mul hgn_nn, mul_comm]
    rw [hrpow_eq]
    by_cases hps : p ∈ Psmall
    · rw [if_pos hps]
      have hge2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (gnorm p : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) (by norm_num)
      calc ((gVal z p + 1 : ℕ) : ℝ)
          = (gVal z p : ℝ) + 1 := by push_cast; ring
        _ ≤ 16 * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ (gVal z p) := hsmall_v (gVal z p)
        _ ≤ 16 * ((gnorm p : ℝ) ^ (1 / 8 : ℝ)) ^ (gVal z p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact pow_le_pow_left₀ (by positivity) hge2 _
    · rw [if_neg hps, one_mul]
      have hp256 : 256 ≤ gnorm p := by
        by_contra hlt
        push_neg at hlt
        exact hps (mem_gPrimaryPrimes.2 ⟨hpp, by omega⟩)
      have hge2 : (2 : ℝ) ≤ (gnorm p : ℝ) ^ (1 / 8 : ℝ) := by
        have h2eq : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
          have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
          rw [h256, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h2eq]
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp256) (by norm_num)
      calc ((gVal z p + 1 : ℕ) : ℝ)
          = (gVal z p : ℝ) + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ (gVal z p) := h2pow (gVal z p)
        _ ≤ ((gnorm p : ℝ) ^ (1 / 8 : ℝ)) ^ (gVal z p) :=
            pow_le_pow_left₀ (by norm_num) hge2 _
  have hprod_le : (gTau z : ℝ) ≤
      (∏ p ∈ gPrimeFactors z, (if p ∈ Psmall then (16 : ℝ) else 1)) *
        (∏ p ∈ gPrimeFactors z, ((gnorm p ^ gVal z p : ℕ) : ℝ) ^ (1 / 8 : ℝ)) := by
    rw [gTau_eq_prod_gPrimeFactors hz, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_of_nonneg _ _ _ (fun _ _ => by positivity) hfac
  have hconst_le : ∏ p ∈ gPrimeFactors z, (if p ∈ Psmall then (16 : ℝ) else 1) ≤ C := by
    rw [← Finset.prod_filter]
    have hcard : ((gPrimeFactors z).filter (fun p => p ∈ Psmall)).card ≤ Psmall.card :=
      Finset.card_le_card fun p hp => (Finset.mem_filter.1 hp).2
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hrpow_prod :
      ∏ p ∈ gPrimeFactors z, ((gnorm p ^ gVal z p : ℕ) : ℝ) ^ (1 / 8 : ℝ) =
        (gnorm z : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← finset_prod_rpow_of_nonneg _ _ _ (fun _ _ => Nat.cast_nonneg _),
      ← Nat.cast_prod, ← gnorm_eq_prod_gPrimeFactors hz]
  rw [hrpow_prod] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))

/-- `∑_{m ∈ gPrimaryBall X} 1 / √(gnorm m) ≤ 80 * √X`. -/
lemma sum_inv_sqrt_gnorm_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ m ∈ gPrimaryBall X, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) ≤ 80 * Real.sqrt (X : ℝ) := by
  let S : ℕ → ℝ := fun n => ((gPrimaryBall n).card : ℝ)
  have hpart : ∑ m ∈ gPrimaryBall X, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, (S n - S (n - 1)) * ((1 : ℝ) / Real.sqrt (n : ℝ)) := by
    have hfib : ∑ m ∈ gPrimaryBall X, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) =
        ∑ n ∈ Finset.Icc 1 X,
          ∑ m ∈ (gPrimaryBall X).filter (fun m => gnorm m = n),
            (1 : ℝ) / Real.sqrt (gnorm m : ℝ) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun m hm => ?_) _
      rcases mem_gPrimaryBall.1 hm with ⟨hpm, hmX⟩
      have hpos : 0 < gnorm m := (gnorm_pos_iff m).2 (isPrimary_ne_zero hpm)
      exact Finset.mem_Icc.2 ⟨hpos, hmX⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
    have hsub : gPrimaryBall (n - 1) ⊆ gPrimaryBall n := fun m hm =>
      mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hm).1, by have := (mem_gPrimaryBall.1 hm).2; omega⟩
    have hsdiff : (gPrimaryBall X).filter (fun m => gnorm m = n) =
        gPrimaryBall n \ gPrimaryBall (n - 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨hpm, _⟩, rfl⟩; exact ⟨⟨hpm, le_rfl⟩, fun h => by omega⟩
      · rintro ⟨⟨hpm, hle⟩, hnot⟩
        refine ⟨⟨hpm, le_trans hle hnX⟩, ?_⟩
        by_contra hne
        exact hnot ⟨hpm, by omega⟩
    rw [hsdiff]
    have hcongr : ∑ m ∈ gPrimaryBall n \ gPrimaryBall (n - 1), (1 : ℝ) / Real.sqrt (gnorm m : ℝ) =
        ∑ _m ∈ gPrimaryBall n \ gPrimaryBall (n - 1), (1 : ℝ) / Real.sqrt (n : ℝ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← hsdiff] at hm
      rw [(Finset.mem_filter.1 hm).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((gPrimaryBall n \ gPrimaryBall (n - 1)).card : ℝ) = S n - S (n - 1) := by
      dsimp only [S]
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hcard]
  rw [hpart, abel_sum_diff S (fun n => (1 : ℝ) / Real.sqrt (n : ℝ)) le_rfl hX]
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    have hempty : gPrimaryBall 0 = ∅ := by
      ext m
      simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
      rintro ⟨hpm, hle⟩
      have := (gnorm_pos_iff m).2 (isPrimary_ne_zero hpm)
      omega
    simp [hempty]
  rw [Nat.sub_self, hS0, zero_mul, sub_zero]
  have hSX : S X * ((1 : ℝ) / Real.sqrt (X : ℝ)) ≤ 20 * Real.sqrt (X : ℝ) := by
    have hle := card_gPrimaryBall_le_twenty hX
    have hsq_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < X))
    calc S X * ((1 : ℝ) / Real.sqrt (X : ℝ))
        ≤ (20 * (X : ℝ)) * ((1 : ℝ) / Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 20 * ((X : ℝ) / Real.sqrt (X : ℝ)) := by ring
      _ = 20 * Real.sqrt (X : ℝ) := by
          rw [Real.div_sqrt]
  have hsum_le : ∑ n ∈ Finset.Ico 1 X,
      S n * ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      20 * Real.sqrt (X : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ico 1 X,
        S n * ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
          20 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
      have hsqn1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n + 1))
      have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ n + 1))
      have hdiff1 : (1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
          1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hnum : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
          have h1 := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
          have h2 := Real.sq_sqrt hn_pos.le
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          nlinarith only [h1, h2, hcast]
        have hsub : Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith only [hnum, hsq_le, hsqn]
        have hrew : (1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) =
            (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
              (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
          field_simp [hsqn.ne', hsqn1.ne']
        rw [hrew]
        have hden : (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
          calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
            _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hsq_le hsqn.le
        calc (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
              (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))
            ≤ (1 / (2 * Real.sqrt (n : ℝ))) / (n : ℝ) := by
              have hnn : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) := sub_nonneg.2 hsq_le
              calc (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
                    (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))
                  ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) / (n : ℝ) :=
                    div_le_div_of_nonneg_left hnn hn_pos hden
                _ ≤ (1 / (2 * Real.sqrt (n : ℝ))) / (n : ℝ) :=
                    div_le_div_of_nonneg_right hsub hn_pos.le
          _ = 1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp [hn_pos.ne', hsqn.ne']
      have hdiff2 : (1 : ℝ) / Real.sqrt (n : ℝ) ≤
          2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
        have hnum : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
          have h1 := Real.sq_sqrt hn_pos.le
          have h2 := Real.sq_sqrt (Nat.cast_nonneg (n - 1))
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn1]; simp
          nlinarith only [h1, h2, hcast]
        have hsq_prev : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
        rw [div_le_iff₀ hsqn]
        nlinarith only [hnum, hsq_prev, hsqn]
      have hSn : S n ≤ 20 * (n : ℝ) := card_gPrimaryBall_le_twenty hn1
      have hdiff_nn : 0 ≤ (1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / Real.sqrt (n : ℝ) :=
          one_div_le_one_div_of_le hsqn hsq_le
        linarith only [this]
      calc S n * ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ))
          ≤ (20 * (n : ℝ)) * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) :=
            mul_le_mul hSn hdiff1 hdiff_nn (by positivity)
        _ = 10 * ((1 : ℝ) / Real.sqrt (n : ℝ)) := by field_simp [hn_pos.ne', hsqn.ne']; ring
        _ ≤ 10 * (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff2 (by norm_num)
        _ = 20 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by ring
    have htele : ∑ n ∈ Finset.Ico 1 X, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
        Real.sqrt ((X - 1 : ℕ) : ℝ) := by
      have hrec : ∀ k : ℕ, 1 ≤ k →
          ∑ n ∈ Finset.Ico 1 k, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
            Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          ring
      exact hrec X hX
    calc ∑ n ∈ Finset.Ico 1 X,
          S n * ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Ico 1 X, 20 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 20 * ∑ n ∈ Finset.Ico 1 X, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ = 20 * Real.sqrt ((X - 1 : ℕ) : ℝ) := by rw [htele]
      _ ≤ 20 * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : X - 1 ≤ X))) (by norm_num)
  linarith only [hSX, hsum_le, Real.sqrt_nonneg (X : ℝ)]

/-- Harmonic sum of `1 / n` for `1 ≤ n ≤ Y` is bounded by `log Y + 1`. -/
private lemma harmonic_sum_le_log_add_one {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) ≤ Real.log (Y : ℝ) + 1 := by
  induction Y, hY using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have hinv : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        field_simp [hk1_pos.ne']
        linarith only [hcast]
      linarith only [h1, heq]
    linarith only [ih, hlog_step]

/-- Coprime lattice-point count in `gPrimaryBall Y`. -/
lemma coprime_primaryBall_card_approx (Y : ℕ) {d : ZInt} (hd : IsPrimary d) :
    |(2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
      (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)| ≤
      ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by
  have hd0 : d ≠ 0 := isPrimary_ne_zero hd
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
  have h4card : 2 * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) =
      ∑ g ∈ gDivisors d, (gMu g : ℝ) * (((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) := by
    have hbij : ((gBallPos Y).filter (fun z => IsCoprime z d)).card =
        2 * ((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card := by
      have hprod : ((gUnits ×ˢ (gPrimaryBall Y).filter (fun k => IsCoprime k d))).card =
          2 * ((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card := by
        rw [Finset.card_product, card_gUnits]
      rw [← hprod]
      symm
      refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hu, hk⟩
        rcases Finset.mem_filter.1 hk with ⟨hkb, hkc⟩
        rcases mem_gPrimaryBall.1 hkb with ⟨hkp, hkn⟩
        have hu' : IsUnit p.1 := (mem_gUnits_iff p.1).1 hu
        have hnz : p.1 * p.2 ≠ 0 := mul_ne_zero hu'.ne_zero (isPrimary_ne_zero hkp)
        have hgn : gnorm (p.1 * p.2) ≤ Y := by rw [gnorm_mul, gnorm_unit hu', one_mul]; exact hkn
        refine Finset.mem_filter.2 ⟨mem_gBallPos.2 ⟨hnz, hgn⟩, ?_⟩
        exact (isCoprime_unit_mul_left_iff hu').2 hkc
      · intro p1 hp1 p2 hp2 heq
        rcases Finset.mem_product.1 hp1 with ⟨hu1, hk1⟩
        rcases Finset.mem_product.1 hp2 with ⟨hu2, hk2⟩
        have h1 := unit_mul_primary_inj ((mem_gUnits_iff p1.1).1 hu1)
          ((mem_gUnits_iff p2.1).1 hu2)
          (mem_gPrimaryBall.1 (Finset.mem_filter.1 hk1).1).1
          (mem_gPrimaryBall.1 (Finset.mem_filter.1 hk2).1).1 heq
        exact Prod.ext h1.1 h1.2
      · intro z hz
        rcases Finset.mem_filter.1 hz with ⟨hzb, hzc⟩
        rcases mem_gBallPos.1 hzb with ⟨hz0, hzn⟩
        let u := (primaryUnit_isUnit z).unit⁻¹.val
        have hu_unit : IsUnit u := ((primaryUnit_isUnit z).unit⁻¹).isUnit
        have huz : u * primary z = z := by
          dsimp only [u, primary]
          rw [← mul_assoc, primaryUnit_inv_mul z, one_mul]
        refine ⟨(u, primary z), Finset.mem_product.2 ⟨(mem_gUnits_iff u).2 hu_unit, ?_⟩, huz⟩
        refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary hz0, ?_⟩, ?_⟩
        · rw [gnorm_primary]; exact hzn
        · rw [← huz] at hzc
          exact (isCoprime_unit_mul_left_iff hu_unit).1 hzc
    have hsum1 : (((gBallPos Y).filter (fun z => IsCoprime z d)).card : ℝ) =
        ∑ z ∈ gBallPos Y, (if IsCoprime z d then (1 : ℝ) else 0) := by
      simp [Finset.sum_boole]
    have hsum2 : ∑ z ∈ gBallPos Y, (if IsCoprime z d then (1 : ℝ) else 0) =
        ∑ z ∈ gBallPos Y, ∑ g ∈ gDivisors d, (if g ∣ z then (gMu g : ℝ) else 0) :=
      Finset.sum_congr rfl fun z hz => gMu_coprime_indicator_real (mem_gBallPos.1 hz).1 hd0
    have hsum3 : ∑ z ∈ gBallPos Y, ∑ g ∈ gDivisors d, (if g ∣ z then (gMu g : ℝ) else 0) =
        ∑ g ∈ gDivisors d, (gMu g : ℝ) * (((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcast : (2 : ℝ) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) =
        (((gBallPos Y).filter (fun z => IsCoprime z d)).card : ℝ) := by
      exact_mod_cast hbij.symm
    rw [hcast, hsum1, hsum2, hsum3]
  have hmain : (Real.pi / Real.sqrt 2) * (Y : ℝ) * ((gPhi d : ℝ) / (gnorm d : ℝ)) =
      ∑ g ∈ gDivisors d, (gMu g : ℝ) * ((Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ)) := by
    rw [← sum_gDivisors_gMu_div_gnorm hd0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hdiff_eq : (2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
      (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ) =
      (1 / (gPhi d : ℝ)) * ∑ g ∈ gDivisors d,
        (gMu g : ℝ) * ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) -
          (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ)) := by
    have h1 : (2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) =
        (1 / (gPhi d : ℝ)) * (2 * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ)) := by ring
    have h2 : (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ) =
        (1 / (gPhi d : ℝ)) * ((Real.pi / Real.sqrt 2) * (Y : ℝ) * ((gPhi d : ℝ) / (gnorm d : ℝ))) := by
      field_simp [hphi_pos.ne']
    rw [h1, h2, h4card, hmain, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.2 hphi_pos)]
  have hsum_abs : |∑ g ∈ gDivisors d, (gMu g : ℝ) *
      ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ))| ≤
      (gTau d : ℝ) * (10 * Real.sqrt (Y : ℝ) + 30) := by
    calc |∑ g ∈ gDivisors d, (gMu g : ℝ) *
          ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ))|
        ≤ ∑ g ∈ gDivisors d, |(gMu g : ℝ) *
            ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ gDivisors d, (10 * Real.sqrt (Y : ℝ) + 30) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg0 : g ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hg).2.1
          have hg1 : 1 ≤ gnorm g := (gnorm_pos_iff g).2 hg0
          have hmu_le : |(gMu g : ℝ)| ≤ 1 := by
            unfold gMu
            split_ifs <;> simp
          have hcard_rel : ((gBall Y).filter (fun z => g ∣ z - 0)).card =
              ((gBallPos Y).filter (fun z => g ∣ z)).card + 1 := by
            have h0 : (0 : ZInt) ∈ (gBall Y).filter (fun z => g ∣ z - 0) :=
              Finset.mem_filter.2 ⟨mem_gBall.2 (by simp [gnorm_zero]), by simp⟩
            have herase : ((gBall Y).filter (fun z => g ∣ z - 0)).erase 0 =
                (gBallPos Y).filter (fun z => g ∣ z) := by
              ext z
              simp only [Finset.mem_erase, Finset.mem_filter, mem_gBall, mem_gBallPos, sub_zero]
              tauto
            rw [← herase, Finset.card_erase_of_mem h0]
            have hpos := Finset.card_pos.2 ⟨0, h0⟩
            omega
          have hdisk := congruence_disk_card Y hg0 0
          have hcast_rel : (((gBall Y).filter (fun z => g ∣ z - 0)).card : ℝ) =
              (((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) + 1 := by exact_mod_cast hcard_rel
          rw [hcast_rel] at hdisk
          have hsqrt_le : Real.sqrt ((Y : ℝ) / (gnorm g : ℝ)) ≤ Real.sqrt (Y : ℝ) := by
            refine Real.sqrt_le_sqrt ?_
            exact div_le_self (Nat.cast_nonneg Y) (by exact_mod_cast hg1)
          have hdiff_le : |(((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) -
              (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ)| ≤ 10 * Real.sqrt (Y : ℝ) + 30 := by
            rw [abs_le] at hdisk ⊢
            constructor <;> linarith only [hdisk.1, hdisk.2, hsqrt_le]
          rw [abs_mul]
          calc |(gMu g : ℝ)| * |(((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) -
                (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ)|
              ≤ 1 * (10 * Real.sqrt (Y : ℝ) + 30) :=
                mul_le_mul hmu_le hdiff_le (abs_nonneg _) zero_le_one
            _ = 10 * Real.sqrt (Y : ℝ) + 30 := one_mul _
      _ = (gTau d : ℝ) * (10 * Real.sqrt (Y : ℝ) + 30) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
  calc (1 / (gPhi d : ℝ)) * |∑ g ∈ gDivisors d, (gMu g : ℝ) *
        ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm g : ℝ))|
      ≤ (1 / (gPhi d : ℝ)) * ((gTau d : ℝ) * (10 * Real.sqrt (Y : ℝ) + 30)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by ring

/-- Congruence lattice count over `gUnits × gPrimaryBall Y` for `d ∣ a - u * m * k`. -/
lemma cong_primaryBall_card_approx (Y : ℕ) {d m a : ZInt}
    (hd : IsPrimary d) (hmd : IsCoprime m d) :
    |(((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
      (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)| ≤
      10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30 := by
  have hd0 : d ≠ 0 := isPrimary_ne_zero hd
  have hum : IsUnit (gModMk d m) := isUnit_gModMk_iff.2 hmd
  obtain ⟨b, hb⟩ := gModMk_surjective d ((hum.unit⁻¹ : (GMod d)ˣ) * gModMk d a)
  have hiff : ∀ u k : ZInt, d ∣ a - u * m * k ↔ d ∣ u * k - b := by
    intro u k
    rw [dvd_sub_comm, ← gModMk_eq_iff, ← gModMk_eq_iff, map_mul, map_mul, hb]
    constructor
    · intro h
      have h1 : gModMk d m * gModMk d (u * k) = gModMk d a := by
        rw [map_mul]; linear_combination h
      have h2 := congrArg (fun x => ((hum.unit⁻¹ : (GMod d)ˣ) : GMod d) * x) h1
      rw [← mul_assoc] at h2
      have hinv : ((hum.unit⁻¹ : (GMod d)ˣ) : GMod d) * gModMk d m = 1 := by
        simpa using Units.inv_mul hum.unit
      rw [hinv, one_mul] at h2
      simpa [map_mul] using h2
    · intro h
      have h2 := congrArg (fun x => gModMk d m * x) h
      rw [← mul_assoc] at h2
      have hinv : gModMk d m * ((hum.unit⁻¹ : (GMod d)ˣ) : GMod d) = 1 := by
        simpa using Units.mul_inv hum.unit
      rw [hinv, one_mul] at h2
      rw [map_mul, ← mul_assoc, mul_comm (gModMk d m) (gModMk d u)] at h2
      exact h2
  have hbij : ((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card =
      ((gBallPos Y).filter (fun z => d ∣ z - b)).card := by
    refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hprod, hdvd⟩
      rcases Finset.mem_product.1 hprod with ⟨hu, hk⟩
      rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkn⟩
      have hu' : IsUnit p.1 := (mem_gUnits_iff p.1).1 hu
      refine Finset.mem_filter.2 ⟨mem_gBallPos.2 ⟨mul_ne_zero hu'.ne_zero (isPrimary_ne_zero hkp), ?_⟩,
        (hiff p.1 p.2).1 hdvd⟩
      rw [gnorm_mul, gnorm_unit hu', one_mul]; exact hkn
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_product.1 (Finset.mem_filter.1 hp1).1 with ⟨hu1, hk1⟩
      rcases Finset.mem_product.1 (Finset.mem_filter.1 hp2).1 with ⟨hu2, hk2⟩
      have h1 := unit_mul_primary_inj ((mem_gUnits_iff p1.1).1 hu1) ((mem_gUnits_iff p2.1).1 hu2)
        (mem_gPrimaryBall.1 hk1).1 (mem_gPrimaryBall.1 hk2).1 heq
      exact Prod.ext h1.1 h1.2
    · intro z hz
      rcases Finset.mem_filter.1 hz with ⟨hzb, hdvd⟩
      rcases mem_gBallPos.1 hzb with ⟨hz0, hzn⟩
      let u := (primaryUnit_isUnit z).unit⁻¹.val
      have hu_unit : IsUnit u := ((primaryUnit_isUnit z).unit⁻¹).isUnit
      have huz : u * primary z = z := by
        dsimp only [u, primary]
        rw [← mul_assoc, primaryUnit_inv_mul z, one_mul]
      refine ⟨(u, primary z), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(mem_gUnits_iff u).2 hu_unit, mem_gPrimaryBall.2 ⟨isPrimary_primary hz0, by rw [gnorm_primary]; exact hzn⟩⟩,
        (hiff u (primary z)).2 (by rw [huz]; exact hdvd)⟩, huz⟩
  rw [hbij]
  have hdiff01 : (((gBall Y).filter (fun z => d ∣ z - b)).card : ℝ) -
      (((gBallPos Y).filter (fun z => d ∣ z - b)).card : ℝ) =
      if d ∣ (0 : ZInt) - b then 1 else 0 := by
    by_cases h0d : d ∣ (0 : ZInt) - b
    · rw [if_pos h0d]
      have h0 : (0 : ZInt) ∈ (gBall Y).filter (fun z => d ∣ z - b) :=
        Finset.mem_filter.2 ⟨mem_gBall.2 (by simp [gnorm_zero]), h0d⟩
      have herase : ((gBall Y).filter (fun z => d ∣ z - b)).erase 0 =
          (gBallPos Y).filter (fun z => d ∣ z - b) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_filter, mem_gBall, mem_gBallPos]
        tauto
      have hcard : ((gBall Y).filter (fun z => d ∣ z - b)).card =
          ((gBallPos Y).filter (fun z => d ∣ z - b)).card + 1 := by
        rw [← herase, Finset.card_erase_of_mem h0]
        have := Finset.card_pos.2 ⟨0, h0⟩
        omega
      have hcast : (((gBall Y).filter (fun z => d ∣ z - b)).card : ℝ) =
          (((gBallPos Y).filter (fun z => d ∣ z - b)).card : ℝ) + 1 := by exact_mod_cast hcard
      linarith only [hcast]
    · rw [if_neg h0d]
      have heq : (gBall Y).filter (fun z => d ∣ z - b) =
          (gBallPos Y).filter (fun z => d ∣ z - b) := by
        ext z
        simp only [Finset.mem_filter, mem_gBall, mem_gBallPos]
        constructor
        · rintro ⟨hgn, hdvd⟩
          refine ⟨⟨?_, hgn⟩, hdvd⟩
          intro hz0; subst hz0; exact h0d hdvd
        · rintro ⟨⟨_, hgn⟩, hdvd⟩; exact ⟨hgn, hdvd⟩
      rw [heq, sub_self]
  have hdisk := congruence_disk_card Y hd0 b
  rw [abs_le] at hdisk ⊢
  by_cases h0d : d ∣ (0 : ZInt) - b
  · rw [if_pos h0d] at hdiff01
    constructor <;> linarith only [hdisk.1, hdisk.2, hdiff01]
  · rw [if_neg h0d] at hdiff01
    constructor <;> linarith only [hdisk.1, hdisk.2, hdiff01]

/-- Difference between congruence count and principal main term on `gPrimaryBall Y`. -/
lemma cong_sub_main_card_bound (Y : ℕ) {d m a : ZInt}
    (hd : IsPrimary d) (hmd : IsCoprime m d) :
    |(((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
      (2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ)| ≤
      (10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30) +
        ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by
  have h1 := cong_primaryBall_card_approx Y hd hmd (a := a)
  have h2 := coprime_primaryBall_card_approx Y hd
  have htri : |((((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)) -
        ((2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
          (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ))| ≤
      |(((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)| +
      |(2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
        (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)| := abs_sub _ _
  have heq : ((((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)) -
      ((2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
        (Real.pi / Real.sqrt 2) * (Y : ℝ) / (gnorm d : ℝ)) =
      (((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        (2 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) := by ring
  rw [heq] at htri
  linarith only [htri, h1, h2]

/-- Difference between log-weighted congruence sum and principal main term on `gPrimaryBall Y`. -/
lemma cong_sub_main_log_bound (Y : ℕ) {d m a : ZInt}
    (hd : IsPrimary d) (hmd : IsCoprime m d) :
    |(∑ p ∈ (gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2),
        Real.log (gnorm p.2 : ℝ)) -
      (2 / (gPhi d : ℝ)) * ∑ k ∈ (gPrimaryBall Y).filter (fun k => IsCoprime k d),
        Real.log (gnorm k : ℝ)| ≤
      (2 * Real.log ((Y : ℝ) + 1) + 3) *
        ((10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30) +
          ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30)) := by
  by_cases hY0 : Y = 0
  · subst hY0
    have hempty : gPrimaryBall 0 = ∅ := by
      ext k; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
      rintro ⟨hpk, hk0⟩; have := (gnorm_pos_iff k).2 (isPrimary_ne_zero hpk); omega
    simp only [hempty, Finset.product_empty, Finset.filter_empty, Finset.sum_empty, mul_zero,
      sub_self, abs_zero]
    have hlog_nn : 0 ≤ Real.log ((0 : ℕ) + 1 : ℝ) := by simp
    positivity
  have hY1 : 1 ≤ Y := Nat.one_le_iff_ne_zero.2 hY0
  let C1 : ℕ → ℝ := fun n =>
    (((gUnits ×ˢ gPrimaryBall n).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ)
  let C2 : ℕ → ℝ := fun n =>
    (2 / (gPhi d : ℝ)) * (((gPrimaryBall n).filter (fun k => IsCoprime k d)).card : ℝ)
  let E : ℕ → ℝ := fun n => C1 n - C2 n
  have hE0 : E 0 = 0 := by
    have hempty : gPrimaryBall 0 = ∅ := by
      ext k; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
      rintro ⟨hpk, hk0⟩; have := (gnorm_pos_iff k).2 (isPrimary_ne_zero hpk); omega
    simp [E, C1, C2, hempty]
  have hS1 : ∑ p ∈ (gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2),
      Real.log (gnorm p.2 : ℝ) =
      ∑ n ∈ Finset.Icc 1 Y, (C1 n - C1 (n - 1)) * Real.log (n : ℝ) := by
    have hfib : ∑ p ∈ (gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2),
        Real.log (gnorm p.2 : ℝ) =
        ∑ n ∈ Finset.Icc 1 Y,
          ∑ p ∈ ((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).filter
            (fun p => gnorm p.2 = n), Real.log (gnorm p.2 : ℝ) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      have hk := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
      rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkn⟩
      exact Finset.mem_Icc.2 ⟨(gnorm_pos_iff p.2).2 (isPrimary_ne_zero hkp), hkn⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnY : n ≤ Y := (Finset.mem_Icc.1 hn).2
    have hsub : (gUnits ×ˢ gPrimaryBall (n - 1)).filter (fun p => d ∣ a - p.1 * m * p.2) ⊆
        (gUnits ×ˢ gPrimaryBall n).filter (fun p => d ∣ a - p.1 * m * p.2) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpr, hdvd⟩
      rcases Finset.mem_product.1 hpr with ⟨hu, hk⟩
      rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkn⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, mem_gPrimaryBall.2 ⟨hkp, by omega⟩⟩, hdvd⟩
    have hsdiff : ((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).filter
        (fun p => gnorm p.2 = n) =
        (gUnits ×ˢ gPrimaryBall n).filter (fun p => d ∣ a - p.1 * m * p.2) \
        (gUnits ×ˢ gPrimaryBall (n - 1)).filter (fun p => d ∣ a - p.1 * m * p.2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hu, hkp, _⟩, hdvd⟩, rfl⟩
        exact ⟨⟨⟨hu, hkp, le_rfl⟩, hdvd⟩, fun h => by omega⟩
      · rintro ⟨⟨⟨hu, hkp, hle⟩, hdvd⟩, hnot⟩
        refine ⟨⟨⟨hu, hkp, le_trans hle hnY⟩, hdvd⟩, ?_⟩
        by_contra hne
        exact hnot ⟨⟨hu, hkp, by omega⟩, hdvd⟩
    rw [hsdiff]
    have hcongr : ∑ p ∈ (gUnits ×ˢ gPrimaryBall n).filter (fun p => d ∣ a - p.1 * m * p.2) \
          (gUnits ×ˢ gPrimaryBall (n - 1)).filter (fun p => d ∣ a - p.1 * m * p.2),
          Real.log (gnorm p.2 : ℝ) =
        ∑ _p ∈ (gUnits ×ˢ gPrimaryBall n).filter (fun p => d ∣ a - p.1 * m * p.2) \
          (gUnits ×ˢ gPrimaryBall (n - 1)).filter (fun p => d ∣ a - p.1 * m * p.2),
          Real.log (n : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← hsdiff] at hp; rw [(Finset.mem_filter.1 hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    dsimp only [C1]
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hS2 : (2 / (gPhi d : ℝ)) * ∑ k ∈ (gPrimaryBall Y).filter (fun k => IsCoprime k d),
      Real.log (gnorm k : ℝ) =
      ∑ n ∈ Finset.Icc 1 Y, (C2 n - C2 (n - 1)) * Real.log (n : ℝ) := by
    have hfib : ∑ k ∈ (gPrimaryBall Y).filter (fun k => IsCoprime k d), Real.log (gnorm k : ℝ) =
        ∑ n ∈ Finset.Icc 1 Y,
          ∑ k ∈ ((gPrimaryBall Y).filter (fun k => IsCoprime k d)).filter (fun k => gnorm k = n),
            Real.log (gnorm k : ℝ) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun k hk => ?_) _
      rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hk).1 with ⟨hkp, hkn⟩
      exact Finset.mem_Icc.2 ⟨(gnorm_pos_iff k).2 (isPrimary_ne_zero hkp), hkn⟩
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnY : n ≤ Y := (Finset.mem_Icc.1 hn).2
    have hsub : (gPrimaryBall (n - 1)).filter (fun k => IsCoprime k d) ⊆
        (gPrimaryBall n).filter (fun k => IsCoprime k d) := by
      intro k hk
      rcases Finset.mem_filter.1 hk with ⟨hkb, hkc⟩
      rcases mem_gPrimaryBall.1 hkb with ⟨hkp, hkn⟩
      exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hkp, by omega⟩, hkc⟩
    have hsdiff : ((gPrimaryBall Y).filter (fun k => IsCoprime k d)).filter (fun k => gnorm k = n) =
        (gPrimaryBall n).filter (fun k => IsCoprime k d) \
        (gPrimaryBall (n - 1)).filter (fun k => IsCoprime k d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hkp, _⟩, hkc⟩, rfl⟩; exact ⟨⟨⟨hkp, le_rfl⟩, hkc⟩, fun h => by omega⟩
      · rintro ⟨⟨⟨hkp, hle⟩, hkc⟩, hnot⟩
        refine ⟨⟨⟨hkp, le_trans hle hnY⟩, hkc⟩, ?_⟩
        by_contra hne; exact hnot ⟨⟨hkp, by omega⟩, hkc⟩
    rw [hsdiff]
    have hcongr : ∑ k ∈ (gPrimaryBall n).filter (fun k => IsCoprime k d) \
          (gPrimaryBall (n - 1)).filter (fun k => IsCoprime k d), Real.log (gnorm k : ℝ) =
        ∑ _k ∈ (gPrimaryBall n).filter (fun k => IsCoprime k d) \
          (gPrimaryBall (n - 1)).filter (fun k => IsCoprime k d), Real.log (n : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hsdiff] at hk; rw [(Finset.mem_filter.1 hk).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    dsimp only [C2]
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    ring
  rw [hS1, hS2, ← Finset.sum_sub_distrib]
  have hsubE : ∑ n ∈ Finset.Icc 1 Y,
      ((C1 n - C1 (n - 1)) * Real.log (n : ℝ) - (C2 n - C2 (n - 1)) * Real.log (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 Y, (E n - E (n - 1)) * Real.log (n : ℝ) :=
    Finset.sum_congr rfl fun n _ => by dsimp only [E]; ring
  rw [hsubE, abel_sum_diff E (fun n => Real.log (n : ℝ)) le_rfl hY1, Nat.sub_self, hE0, zero_mul, sub_zero]
  let A_d : ℝ := 10 / Real.sqrt (gnorm d : ℝ) + ((gTau d : ℝ) / (gPhi d : ℝ)) * 10
  let B_d : ℝ := 30 + ((gTau d : ℝ) / (gPhi d : ℝ)) * 30
  have hAd_nn : 0 ≤ A_d := by positivity
  have hBd_nn : 0 ≤ B_d := by positivity
  have hE_bound : ∀ n : ℕ, |E n| ≤ A_d * Real.sqrt (n : ℝ) + B_d := by
    intro n
    have hb := cong_sub_main_card_bound n hd hmd (a := a)
    have hsq : Real.sqrt ((n : ℝ) / (gnorm d : ℝ)) = Real.sqrt (n : ℝ) / Real.sqrt (gnorm d : ℝ) :=
      Real.sqrt_div (Nat.cast_nonneg n) _
    rw [hsq] at hb
    dsimp only [E, C1, C2, A_d, B_d]
    exact hb.trans_eq (by ring)
  have hEY : |E Y * Real.log (Y : ℝ)| ≤ Real.log ((Y : ℝ) + 1) * (A_d * Real.sqrt (Y : ℝ) + B_d) := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hY1))]
    have hlog_le : Real.log (Y : ℝ) ≤ Real.log ((Y : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by linarith)
    calc |E Y| * Real.log (Y : ℝ)
        ≤ (A_d * Real.sqrt (Y : ℝ) + B_d) * Real.log ((Y : ℝ) + 1) :=
          mul_le_mul (hE_bound Y) hlog_le (Real.log_nonneg (by exact_mod_cast hY1)) (by positivity)
      _ = Real.log ((Y : ℝ) + 1) * (A_d * Real.sqrt (Y : ℝ) + B_d) := mul_comm _ _
  have hsum_rem : |∑ n ∈ Finset.Ico 1 Y, E n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))| ≤
      2 * A_d * Real.sqrt (Y : ℝ) + (Real.log (Y : ℝ) + 1) * B_d := by
    calc |∑ n ∈ Finset.Ico 1 Y, E n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ico 1 Y, |E n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 Y, (A_d * Real.sqrt (n : ℝ) + B_d) * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
          have hlog_diff : |Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)| ≤ 1 / (n : ℝ) := by
            have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
            rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub, ← Real.log_div hn1_pos.ne' hn_pos.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
            have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
              field_simp [hn_pos.ne']; linarith only [hcast]
            linarith only [h1, h2]
          rw [abs_mul]
          exact mul_le_mul (hE_bound n) hlog_diff (abs_nonneg _) (by positivity)
      _ = A_d * (∑ n ∈ Finset.Ico 1 Y, (1 : ℝ) / Real.sqrt (n : ℝ)) +
          B_d * (∑ n ∈ Finset.Ico 1 Y, (1 : ℝ) / (n : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
          have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
          have hrew : Real.sqrt (n : ℝ) * (1 / (n : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
            have hsq := Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n) : (0 : ℝ) ≤ (n : ℝ))
            field_simp [hsqn.ne']
            linarith only [hsq]
          linear_combination A_d * hrew
      _ ≤ A_d * (2 * Real.sqrt (Y : ℝ)) + B_d * (Real.log (Y : ℝ) + 1) := by
          have h1 : ∑ n ∈ Finset.Ico 1 Y, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
            have hstep : ∀ n ∈ Finset.Ico 1 Y,
                (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
              intro n hn
              have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
              have hnum : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
                  (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
                have h1 := Real.sq_sqrt hn_pos.le
                have h2 := Real.sq_sqrt (Nat.cast_nonneg (n - 1))
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; simp
                nlinarith only [h1, h2, hcast]
              have hsq_prev : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
              rw [div_le_iff₀ hsqn]
              nlinarith only [hnum, hsq_prev, hsqn]
            have htele : ∑ n ∈ Finset.Ico 1 Y, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
                Real.sqrt ((Y - 1 : ℕ) : ℝ) := by
              have hrec : ∀ k : ℕ, 1 ≤ k →
                  ∑ n ∈ Finset.Ico 1 k, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) =
                    Real.sqrt ((k - 1 : ℕ) : ℝ) := by
                intro k hk
                induction k, hk using Nat.le_induction with
                | base => simp
                | succ j hj ih =>
                  have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
                    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hIco, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
              exact hrec Y hY1
            calc ∑ n ∈ Finset.Ico 1 Y, (1 : ℝ) / Real.sqrt (n : ℝ)
                ≤ ∑ n ∈ Finset.Ico 1 Y, 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
                  Finset.sum_le_sum hstep
              _ = 2 * Real.sqrt ((Y - 1 : ℕ) : ℝ) := by rw [← Finset.mul_sum, htele]
              _ ≤ 2 * Real.sqrt (Y : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : Y - 1 ≤ Y))) (by norm_num)
          have h2 : ∑ n ∈ Finset.Ico 1 Y, (1 : ℝ) / (n : ℝ) ≤ Real.log (Y : ℝ) + 1 := by
            have hsub : Finset.Ico 1 Y ⊆ Finset.Icc 1 Y := fun n hn =>
              Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hn).1, le_of_lt (Finset.mem_Ico.1 hn).2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (harmonic_sum_le_log_add_one hY1)
          exact (add_le_add (mul_le_mul_of_nonneg_left h1 hAd_nn) (mul_le_mul_of_nonneg_left h2 hBd_nn))
      _ = 2 * A_d * Real.sqrt (Y : ℝ) + (Real.log (Y : ℝ) + 1) * B_d := by ring
  have hlog_le : Real.log (Y : ℝ) ≤ Real.log ((Y : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((Y : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  have hAB_eq : A_d * Real.sqrt (Y : ℝ) + B_d =
      (10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30) +
        ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by
    have hsq : Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) = Real.sqrt (Y : ℝ) / Real.sqrt (gnorm d : ℝ) :=
      Real.sqrt_div (Nat.cast_nonneg Y) _
    dsimp only [A_d, B_d]
    rw [hsq]; ring
  calc |E Y * Real.log (Y : ℝ) +
        ∑ n ∈ Finset.Ico 1 Y, E n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))|
      ≤ |E Y * Real.log (Y : ℝ)| +
        |∑ n ∈ Finset.Ico 1 Y, E n * (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ ≤ Real.log ((Y : ℝ) + 1) * (A_d * Real.sqrt (Y : ℝ) + B_d) +
        (2 * A_d * Real.sqrt (Y : ℝ) + (Real.log (Y : ℝ) + 1) * B_d) :=
        (add_le_add hEY hsum_rem)
    _ ≤ (2 * Real.log ((Y : ℝ) + 1) + 3) * (A_d * Real.sqrt (Y : ℝ) + B_d) := by
        have h1 : 0 ≤ A_d * Real.sqrt (Y : ℝ) := by positivity
        nlinarith only [hlog_le, hlog_nn, hBd_nn, h1]
    _ = (2 * Real.log ((Y : ℝ) + 1) + 3) *
        ((10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30) +
          ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30)) := by rw [hAB_eq]

/-! ### Section 2: Gaussian Vaughan Identity and Type I bounds -/

/-- Vaughan Type II left coefficient `a_U(m) = ∑_{e ∣ m, N(e) ≤ U} μ(e)`. -/
def vaughanA (U : ℕ) (m : ZInt) : ℝ :=
  ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ)

/-- Vaughan Type I_2 coefficient `c_{U,V}(m) = ∑_{ef = m, N(e) ≤ U, N(f) ≤ V} μ(e) Λ(f)`. -/
def vaughanC (U V : ℕ) (m : ZInt) : ℝ :=
  ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
    (gMu e : ℝ) * gLambda (primary (m / e))

lemma abs_vaughanA_le (U : ℕ) (m : ZInt) :
    |vaughanA U m| ≤ (gTau m : ℝ) := by
  unfold vaughanA
  calc |∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ)|
      ≤ ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), |(gMu e : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        unfold gMu; split_ifs <;> simp
    _ ≤ ∑ _e ∈ gDivisors m, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_one
    _ = (gTau m : ℝ) := by simp [gTau]

lemma abs_vaughanC_le (U V : ℕ) {m : ZInt} (hm : m ≠ 0) :
    |vaughanC U V m| ≤ Real.log (gnorm m : ℝ) := by
  unfold vaughanC
  have hbij : ∑ e ∈ gDivisors m, gLambda (primary (m / e)) = ∑ f ∈ gDivisors m, gLambda f := by
    refine Finset.sum_bij (fun e _ => primary (m / e))
      (fun e he => cofactor_mem_gDivisors he) ?_ ?_ (fun _ _ => rfl)
    · intro e1 he1 e2 he2 heq
      have h1 := primary_mul_cofactor he1
      have h2 := primary_mul_cofactor he2
      rw [heq] at h1
      have hmul : primary (e1 * primary (m / e2)) = primary (e2 * primary (m / e2)) := h1.trans h2.symm
      have hass : Associated (e1 * primary (m / e2)) (e2 * primary (m / e2)) :=
        associated_iff_primary_eq.2 hmul
      have hq0 : primary (m / e2) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors he2)).2.1
      have hass' : Associated e1 e2 := assoc_cancel_right hq0 hass
      exact primary_unique (mem_gDivisors.1 he1).2.1 (mem_gDivisors.1 he2).2.1 hass'
    · intro f hf
      refine ⟨primary (m / f), cofactor_mem_gDivisors hf, ?_⟩
      have h1 := primary_mul_cofactor hf
      have h2 := primary_mul_cofactor (cofactor_mem_gDivisors hf)
      rw [primary_mul_comm] at h1
      have hass : Associated (primary (m / f) * primary (m / primary (m / f)))
          (primary (m / f) * f) := associated_iff_primary_eq.2 (h2.trans h1.symm)
      have hq0 : primary (m / f) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors (cofactor_mem_gDivisors hf))).2.1
        (mem_gDivisors.1 hf).2.1 (assoc_cancel_left hq0 hass)
  calc |∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
        (gMu e : ℝ) * gLambda (primary (m / e))|
      ≤ ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
        |(gMu e : ℝ) * gLambda (primary (m / e))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
        gLambda (primary (m / e)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_of_nonneg (gLambda_nonneg _)]
        have hmu : |(gMu e : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
        exact mul_le_of_le_one_left (gLambda_nonneg _) hmu
    _ ≤ ∑ e ∈ gDivisors m, gLambda (primary (m / e)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => gLambda_nonneg _
    _ = ∑ f ∈ gDivisors m, gLambda f := hbij
    _ = Real.log (gnorm m : ℝ) := sum_gDivisors_gLambda hm

/-- Helper: cofactor norm identity `gnorm z = gnorm d * gnorm (primary (z / d))`. -/
lemma gnorm_eq_mul_cofactor {z d : ZInt} (hd : d ∈ gDivisors z) :
    gnorm z = gnorm d * gnorm (primary (z / d)) := by
  rw [← gnorm_primary z, ← primary_mul_cofactor hd, gnorm_primary, gnorm_mul]

/-- Helper: for `m ∈ gDivisors z` and `e ∈ gDivisors m`, `primary (primary (z / e) / primary (m / e)) = primary (z / m)`. -/
private lemma cofactor_quot_eq {z m e : ZInt} (hm : m ∈ gDivisors z) (he : e ∈ gDivisors m) :
    primary (primary (z / e) / primary (m / e)) = primary (z / m) := by
  have hz0 : z ≠ 0 := (mem_gDivisors.1 hm).1
  have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hm).2.1
  have he0 : e ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 he).2.1
  have hez : e ∈ gDivisors z := mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 he).2.1,
    dvd_trans (mem_gDivisors.1 he).2.2 (mem_gDivisors.1 hm).2.2⟩
  have hf_mem : primary (m / e) ∈ gDivisors (primary (z / e)) := by
    have hq0 : primary (z / e) ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hez)).2.1
    refine mem_gDivisors.2 ⟨hq0, (mem_gDivisors.1 (cofactor_mem_gDivisors he)).2.1, ?_⟩
    have h1 : primary (e * primary (m / e)) = m := by
      rw [primary_mul_cofactor he, primary_eq_self (mem_gDivisors.1 hm).2.1]
    have h2 : primary (e * primary (z / e)) = primary z := primary_mul_cofactor hez
    have hdvd : m ∣ z := (mem_gDivisors.1 hm).2.2
    have hdvd1 : e * primary (m / e) ∣ e * primary (z / e) := by
      rw [← (primary_associated _).dvd_iff_dvd_left, h1,
        ← (primary_associated _).dvd_iff_dvd_right, h2,
        (primary_associated _).dvd_iff_dvd_right]
      exact hdvd
    exact (mul_dvd_mul_iff_left he0).1 hdvd1
  have hL : primary (e * primary (m / e) * primary (primary (z / e) / primary (m / e))) = primary z := by
    rw [mul_assoc, ← primary_mul_primary_right (x := e),
      primary_mul_cofactor hf_mem, primary_mul_primary_right, primary_mul_cofactor hez]
  have hR : primary (e * primary (m / e) * primary (z / m)) = primary z := by
    rw [← primary_mul_primary_left (x := e * primary (m / e)), primary_mul_cofactor he,
      primary_eq_self (mem_gDivisors.1 hm).2.1, primary_mul_cofactor hm]
  have hass : Associated (e * primary (m / e) * primary (primary (z / e) / primary (m / e)))
      (e * primary (m / e) * primary (z / m)) := associated_iff_primary_eq.2 (hL.trans hR.symm)
  have hem0 : e * primary (m / e) ≠ 0 :=
    mul_ne_zero he0 (isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors he)).2.1)
  exact primary_unique
    (mem_gDivisors.1 (cofactor_mem_gDivisors hf_mem)).2.1
    (mem_gDivisors.1 (cofactor_mem_gDivisors hm)).2.1
    (assoc_cancel_left hem0 hass)

/-- Gaussian Vaughan identity for primary `z` with `max U V < gnorm z` and `1 ≤ U`. -/
theorem gaussian_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {z : ZInt}
    (hz : IsPrimary z) (hzU : U < gnorm z) (hzV : V < gnorm z) :
    gLambda z =
      (∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
        (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
      (∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m) -
      (∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
        vaughanA U m * gLambda (primary (z / m))) := by
  have hz0 : z ≠ 0 := isPrimary_ne_zero hz
  -- Step 1: Double sum identity ∑_{f | z} ∑_{e | z/f} μ(e) Λ(f) = Λ(z)
  have htotal : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (gMu e : ℝ) * gLambda f = gLambda z := by
    have hinner : ∀ f ∈ gDivisors z,
        ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) * gLambda f =
          if f = z then gLambda z else 0 := by
      intro f hf
      rw [← Finset.sum_mul]
      have hq0 : primary (z / f) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
      have hmu : ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) =
          if IsUnit (primary (z / f)) then 1 else 0 := by
        have h := sum_gDivisors_gMu hq0
        have hc : (∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ)) =
            ((∑ e ∈ gDivisors (primary (z / f)), gMu e : ℤ) : ℝ) := by push_cast; rfl
        rw [hc, h]; split_ifs <;> simp
      rw [hmu]
      have hu_iff : IsUnit (primary (z / f)) ↔ f = z := by
        constructor
        · intro hu
          have h1 : primary (z / f) = 1 := primary_unique
            (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1 isPrimary_one
            (associated_one_iff_isUnit.2 hu)
          have h2 := primary_mul_cofactor hf
          rw [h1, mul_one, primary_eq_self (mem_gDivisors.1 hf).2.1, primary_eq_self hz] at h2
          exact h2
        · intro hfz
          rw [hfz, EuclideanDomain.div_self hz0, primary_eq_self isPrimary_one]
          exact isUnit_one
      by_cases hfz : f = z
      · subst hfz; simp [hu_iff.2 rfl]
      · simp [hfz, show ¬ IsUnit (primary (z / f)) from fun h => hfz (hu_iff.1 h)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [mem_gDivisors.2 ⟨hz0, hz, dvd_refl z⟩]
  -- Step 2: Pointwise partition 1 = 1_{e ≤ U} + 1_{f ≤ V} - 1_{e ≤ U ∧ f ≤ V} + 1_{e > U ∧ f > V}
  have hsplit : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) * gLambda f =
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) +
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) -
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if gnorm e ≤ U ∧ gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) +
      (∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        if U < gnorm e ∧ V < gnorm f then (gMu e : ℝ) * gLambda f else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : gnorm e ≤ U <;> by_cases hf : gnorm f ≤ V
    · have h1 : ¬ (U < gnorm e ∧ V < gnorm f) := by omega
      simp [he, hf, h1]
    · have h1 : ¬ (U < gnorm e ∧ V < gnorm f) := by omega
      simp [he, hf, h1]
    · have h1 : ¬ (U < gnorm e ∧ V < gnorm f) := by omega
      simp [he, hf, h1]
    · have h1 : U < gnorm e ∧ V < gnorm f := by omega
      simp [he, hf, h1]
  -- Step 3: Evaluate Term 2 = 0 (since f ≤ V < z implies z/f is not a unit)
  have hT2 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    by_cases hfV : gnorm f ≤ V
    · simp only [if_pos hfV, ← Finset.sum_mul]
      have hq0 : primary (z / f) ≠ 0 :=
        isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
      have hnotu : ¬ IsUnit (primary (z / f)) := by
        intro hu
        have hgn := gnorm_eq_mul_cofactor hf
        rw [gnorm_unit hu, mul_one] at hgn
        omega
      have hmu : ∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ) = 0 := by
        have h := sum_gDivisors_gMu hq0
        have hc : (∑ e ∈ gDivisors (primary (z / f)), (gMu e : ℝ)) =
            ((∑ e ∈ gDivisors (primary (z / f)), gMu e : ℤ) : ℝ) := by push_cast; rfl
        rw [hc, h, if_neg hnotu]; simp
      rw [hmu, zero_mul]
    · simp [hfV]
  -- Step 4: Evaluate Term 1 = ∑_{e | z, N(e) ≤ U} μ(e) log N(z/e)
  have hT1 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) =
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
        (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) := by
    have hext : ∀ f ∈ gDivisors z,
        ∑ e ∈ gDivisors (primary (z / f)), (if gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) =
        ∑ e ∈ gDivisors z,
          if e ∈ gDivisors (primary (z / f)) ∧ gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0 := by
      intro f hf
      have hsub : gDivisors (primary (z / f)) ⊆ gDivisors z := fun e he => by
        refine mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 he).2.1, ?_⟩
        exact dvd_trans (mem_gDivisors.1 he).2.2 (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.2
      rw [← Finset.sum_subset hsub (fun e _ hne => by simp [hne])]
      refine Finset.sum_congr rfl fun e he => by simp [he]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm, Finset.sum_filter]
    have hinner : ∀ e ∈ gDivisors z,
        (∑ f ∈ gDivisors z,
          if e ∈ gDivisors (primary (z / f)) ∧ gnorm e ≤ U then (gMu e : ℝ) * gLambda f else 0) =
        if gnorm e ≤ U then (gMu e : ℝ) * Real.log (gnorm (primary (z / e)) : ℝ) else 0 := by
      intro e he
      by_cases heU : gnorm e ≤ U
      · rw [if_pos heU]
        have hq0 : primary (z / e) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors he)).2.1
        rw [← sum_gDivisors_gLambda hq0, Finset.mul_sum]
        have hsub : gDivisors (primary (z / e)) ⊆ gDivisors z := fun f hf =>
          mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 hf).2.1,
            dvd_trans (mem_gDivisors.1 hf).2.2 (mem_gDivisors.1 (cofactor_mem_gDivisors he)).2.2⟩
        have hiff : ∀ f ∈ gDivisors z,
            e ∈ gDivisors (primary (z / f)) ↔ f ∈ gDivisors (primary (z / e)) := by
          intro f hf
          have hfe_iff : e * f ∣ z ↔ f * e ∣ z := by rw [mul_comm]
          have hL : e ∈ gDivisors (primary (z / f)) ↔ e * f ∣ z := by
            have hfq0 : primary (z / f) ≠ 0 :=
              isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
            have hf0 : f ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hf).2.1
            rw [mem_gDivisors]
            constructor
            · rintro ⟨_, _, hed⟩
              have := mul_dvd_mul_right hed f
              rw [mul_comm (primary (z / f)) f, ← (primary_associated _).dvd_iff_dvd_right,
                primary_mul_cofactor hf, (primary_associated _).dvd_iff_dvd_right] at this
              exact this
            · intro hef
              refine ⟨hfq0, (mem_gDivisors.1 he).2.1, ?_⟩
              rw [← mul_dvd_mul_iff_right hf0, mul_comm (primary (z / f)) f,
                ← (primary_associated _).dvd_iff_dvd_right, primary_mul_cofactor hf,
                (primary_associated _).dvd_iff_dvd_right]
              exact hef
          have hR : f ∈ gDivisors (primary (z / e)) ↔ f * e ∣ z := by
            have he0 : e ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 he).2.1
            rw [mem_gDivisors]
            constructor
            · rintro ⟨_, _, hfd⟩
              have := mul_dvd_mul_right hfd e
              rw [mul_comm (primary (z / e)) e, ← (primary_associated _).dvd_iff_dvd_right,
                primary_mul_cofactor he, (primary_associated _).dvd_iff_dvd_right] at this
              exact this
            · intro hfe
              refine ⟨hq0, (mem_gDivisors.1 hf).2.1, ?_⟩
              rw [← mul_dvd_mul_iff_right he0, mul_comm (primary (z / e)) e,
                ← (primary_associated _).dvd_iff_dvd_right, primary_mul_cofactor he,
                (primary_associated _).dvd_iff_dvd_right]
              exact hfe
          rw [hL, hR, hfe_iff]
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun f hf => by
            have hfz := hsub hf
            simp [heU, (hiff f hfz).2 hf]
        · intro f hfz hnf
          have hnot : ¬ e ∈ gDivisors (primary (z / f)) := fun h => hnf ((hiff f hfz).1 h)
          simp [hnot]
      · rw [if_neg heU]
        exact Finset.sum_eq_zero fun f _ => by simp [heU]
    exact Finset.sum_congr rfl hinner
  -- Step 5: Evaluate Term 3 = ∑_{m | z, N(m) ≤ U*V} vaughanC U V m
  have hT3 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if gnorm e ≤ U ∧ gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) =
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m := by
    have hL : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        (if gnorm e ≤ U ∧ gnorm f ≤ V then (gMu e : ℝ) * gLambda f else 0) =
        ∑ p ∈ (gDivisors z).sigma (fun f => gDivisors (primary (z / f))),
          if gnorm p.2 ≤ U ∧ gnorm p.1 ≤ V then (gMu p.2 : ℝ) * gLambda p.1 else 0 := by
      rw [Finset.sum_sigma]
    have hR : ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
        ∑ q ∈ ((gDivisors z).filter (fun m => gnorm m ≤ U * V)).sigma (fun m => gDivisors m),
          if gnorm q.2 ≤ U ∧ gnorm (primary (q.1 / q.2)) ≤ V then
            (gMu q.2 : ℝ) * gLambda (primary (q.1 / q.2)) else 0 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => by simp [vaughanC, Finset.sum_filter]
    rw [hL, hR, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun p _ => ⟨primary (p.2 * p.1), p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hsig, heU, hfV⟩
      rcases Finset.mem_sigma.1 hsig with ⟨hfz, hef⟩
      have he0 : p.2 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hef).2.1
      have hf0 : p.1 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hfz).2.1
      have hmul0 : p.2 * p.1 ≠ 0 := mul_ne_zero he0 hf0
      have hm_dvd : primary (p.2 * p.1) ∣ z := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        have := mul_dvd_mul_right (mem_gDivisors.1 hef).2.2 p.1
        rw [mul_comm (primary (z / p.1)) p.1, ← (primary_associated _).dvd_iff_dvd_right,
          primary_mul_cofactor hfz, (primary_associated _).dvd_iff_dvd_right] at this
        exact this
      have hm_mem : primary (p.2 * p.1) ∈ gDivisors z :=
        mem_gDivisors.2 ⟨hz0, isPrimary_primary hmul0, hm_dvd⟩
      have hm_norm : gnorm (primary (p.2 * p.1)) ≤ U * V := by
        rw [gnorm_primary, gnorm_mul]; exact Nat.mul_le_mul heU hfV
      have he_dvd_m : p.2 ∈ gDivisors (primary (p.2 * p.1)) :=
        mem_gDivisors.2 ⟨isPrimary_ne_zero (isPrimary_primary hmul0), (mem_gDivisors.1 hef).2.1,
          by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
      have hcof : primary (primary (p.2 * p.1) / p.2) = p.1 := by
        have h1 := primary_mul_cofactor he_dvd_m
        rw [primary_eq_self (isPrimary_primary hmul0)] at h1
        have hass : Associated (p.2 * primary (primary (p.2 * p.1) / p.2)) (p.2 * p.1) :=
          associated_iff_primary_eq.2 h1
        exact primary_unique
          (mem_gDivisors.1 (cofactor_mem_gDivisors he_dvd_m)).2.1
          (mem_gDivisors.1 hfz).2.1
          (assoc_cancel_left he0 hass)
      exact Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hm_mem, hm_norm⟩, he_dvd_m⟩,
        heU, by rw [hcof]; exact hfV⟩
    · intro p1 hp1 p2 hp2 heq
      have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      have h1 : primary (p1.2 * p1.1) = primary (p2.2 * p2.1) := by simpa using congrArg Sigma.fst heq
      rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp1).1 with ⟨hf1, he1⟩
      rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp2).1 with ⟨hf2, _⟩
      rw [h2] at h1
      have he2_ne : p2.2 ≠ 0 := by rw [← h2]; exact isPrimary_ne_zero (mem_gDivisors.1 he1).2.1
      have hass : Associated (p2.2 * p1.1) (p2.2 * p2.1) := associated_iff_primary_eq.2 h1
      have hf_eq : p1.1 = p2.1 := primary_unique
        (mem_gDivisors.1 hf1).2.1 (mem_gDivisors.1 hf2).2.1 (assoc_cancel_left he2_ne hass)
      cases p1; cases p2; simp only at hf_eq h2; subst hf_eq; subst h2; rfl
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hsig, heU, hfV⟩
      rcases Finset.mem_sigma.1 hsig with ⟨hmf, hem⟩
      have hm_mem := (Finset.mem_filter.1 hmf).1
      let f := primary (q.1 / q.2)
      have hf_mem_m : f ∈ gDivisors q.1 := cofactor_mem_gDivisors hem
      have hf_mem_z : f ∈ gDivisors z := mem_gDivisors.2 ⟨hz0, (mem_gDivisors.1 hf_mem_m).2.1,
        dvd_trans (mem_gDivisors.1 hf_mem_m).2.2 (mem_gDivisors.1 hm_mem).2.2⟩
      have hmul_eq : primary (q.2 * f) = q.1 := by
        rw [primary_mul_cofactor hem, primary_eq_self (mem_gDivisors.1 hm_mem).2.1]
      have he_mem_zf : q.2 ∈ gDivisors (primary (z / f)) := by
        have hq0 : primary (z / f) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf_mem_z)).2.1
        have hf0 : f ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hf_mem_m).2.1
        refine mem_gDivisors.2 ⟨hq0, (mem_gDivisors.1 hem).2.1, ?_⟩
        rw [← mul_dvd_mul_iff_right hf0, mul_comm (primary (z / f)) f,
          ← (primary_associated _).dvd_iff_dvd_right, primary_mul_cofactor hf_mem_z,
          (primary_associated _).dvd_iff_dvd_right,
          ← (primary_associated _).dvd_iff_dvd_left, hmul_eq]
        exact (mem_gDivisors.1 hm_mem).2.2
      refine ⟨⟨f, q.2⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hf_mem_z, he_mem_zf⟩, heU, hfV⟩, ?_⟩
      cases q; simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; exact hmul_eq
    · intro p hp
      rcases Finset.mem_sigma.1 (Finset.mem_filter.1 hp).1 with ⟨hfz, hef⟩
      have he0 : p.2 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hef).2.1
      have hf0 : p.1 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hfz).2.1
      have hmul0 : p.2 * p.1 ≠ 0 := mul_ne_zero he0 hf0
      have he_dvd_m : p.2 ∈ gDivisors (primary (p.2 * p.1)) :=
        mem_gDivisors.2 ⟨isPrimary_ne_zero (isPrimary_primary hmul0), (mem_gDivisors.1 hef).2.1,
          by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
      have hcof : primary (primary (p.2 * p.1) / p.2) = p.1 := by
        have h1 := primary_mul_cofactor he_dvd_m
        rw [primary_eq_self (isPrimary_primary hmul0)] at h1
        exact primary_unique
          (mem_gDivisors.1 (cofactor_mem_gDivisors he_dvd_m)).2.1
          (mem_gDivisors.1 hfz).2.1
          (assoc_cancel_left he0 (associated_iff_primary_eq.2 h1))
      rw [hcof]
  -- Step 6: Evaluate Term 4 = - ∑_{m | z, N(m) > U, N(z/m) > V} vaughanA U m * Λ(z/m)
  have hT4 : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
      (if U < gnorm e ∧ V < gnorm f then (gMu e : ℝ) * gLambda f else 0) =
      - ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
          vaughanA U m * gLambda (primary (z / m)) := by
    have hbij : ∑ f ∈ gDivisors z, ∑ e ∈ gDivisors (primary (z / f)),
        (if U < gnorm e ∧ V < gnorm f then (gMu e : ℝ) * gLambda f else 0) =
        ∑ m ∈ gDivisors z, ∑ e ∈ gDivisors m,
          if U < gnorm e ∧ V < gnorm (primary (z / m)) then
            (gMu e : ℝ) * gLambda (primary (z / m)) else 0 := by
      refine Finset.sum_bij (fun f _ => primary (z / f))
        (fun f hf => cofactor_mem_gDivisors hf) ?_ ?_ ?_
      · intro f1 hf1 f2 hf2 heq
        have h1 := primary_mul_cofactor hf1
        have h2 := primary_mul_cofactor hf2
        rw [heq] at h1
        have hq0 : primary (z / f2) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf2)).2.1
        exact primary_unique (mem_gDivisors.1 hf1).2.1 (mem_gDivisors.1 hf2).2.1
          (assoc_cancel_right hq0 (associated_iff_primary_eq.2 (h1.trans h2.symm)))
      · intro m hm
        refine ⟨primary (z / m), cofactor_mem_gDivisors hm, ?_⟩
        have h1 := primary_mul_cofactor hm
        have h2 := primary_mul_cofactor (cofactor_mem_gDivisors hm)
        rw [primary_mul_comm] at h1
        have hq0 : primary (z / m) ≠ 0 :=
          isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hm)).2.1
        exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors (cofactor_mem_gDivisors hm))).2.1
          (mem_gDivisors.1 hm).2.1 (assoc_cancel_left hq0 (associated_iff_primary_eq.2 (h2.trans h1.symm)))
      · intro f hf
        have hinv : primary (z / primary (z / f)) = f := by
          have h1 := primary_mul_cofactor hf
          have h2 := primary_mul_cofactor (cofactor_mem_gDivisors hf)
          rw [primary_mul_comm] at h1
          have hq0 : primary (z / f) ≠ 0 :=
            isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hf)).2.1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors (cofactor_mem_gDivisors hf))).2.1
            (mem_gDivisors.1 hf).2.1 (assoc_cancel_left hq0 (associated_iff_primary_eq.2 (h2.trans h1.symm)))
        rw [hinv]
    rw [hbij, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hmUV : U < gnorm m ∧ V < gnorm (primary (z / m))
    · rw [if_pos hmUV]
      have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hm).2.1
      have hnotu : ¬ IsUnit m := by
        intro hu; rw [isUnit_iff_gnorm_eq_one] at hu; omega
      have hmu_tot : ∑ e ∈ gDivisors m, (gMu e : ℝ) = 0 := by
        have h := sum_gDivisors_gMu hm0
        have hc : (∑ e ∈ gDivisors m, (gMu e : ℝ)) = ((∑ e ∈ gDivisors m, gMu e : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hc, h, if_neg hnotu]; simp
      have hpart : ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ) +
          ∑ e ∈ (gDivisors m).filter (fun e => ¬ gnorm e ≤ U), (gMu e : ℝ) = 0 := by
        rw [Finset.sum_filter_add_sum_filter_not, hmu_tot]
      have hgt : ∑ e ∈ gDivisors m, (if U < gnorm e ∧ V < gnorm (primary (z / m)) then
          (gMu e : ℝ) * gLambda (primary (z / m)) else 0) =
          (∑ e ∈ (gDivisors m).filter (fun e => ¬ gnorm e ≤ U), (gMu e : ℝ)) *
            gLambda (primary (z / m)) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : (U < gnorm e ∧ V < gnorm (primary (z / m))) ↔ ¬ gnorm e ≤ U := by
          constructor
          · intro h; omega
          · intro h; exact ⟨by omega, hmUV.2⟩
        by_cases h : ¬ gnorm e ≤ U
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
      rw [hgt]
      unfold vaughanA
      have hmul0 := congrArg (fun x => x * gLambda (primary (z / m))) hpart
      rw [add_mul, zero_mul] at hmul0
      linarith only [hmul0]
    · rw [if_neg hmUV]
      refine Finset.sum_eq_zero fun e he => ?_
      have hed : gnorm e ≤ gnorm m :=
        gnorm_le_of_dvd (isPrimary_ne_zero (mem_gDivisors.1 hm).2.1) (mem_gDivisors.1 he).2.2
      have hfalse : ¬ (U < gnorm e ∧ V < gnorm (primary (z / m))) := by
        rintro ⟨h1, h2⟩; exact hmUV ⟨by omega, h2⟩
      simp [hfalse]
  rw [← htotal, hsplit, hT1, hT2, hT3, hT4]
  ring

end

end Zneg2Chen
